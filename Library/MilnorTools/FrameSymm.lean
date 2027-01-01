/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PerRegOfHolFormm
public import Library.MilnorTools.BoxCompact
public import Library.MilnorTools.PfSum

@[expose] public section

/-!
# The period map: its symmetries, and its extension over the mirrors

HAND PROOF. `Φ` is a homeomorphism of the regular part whose coordinates in the flat charts are
local solutions; it takes the chamber to the chamber. Near the fundamental weights a local
homeomorphism (a germ) extends `Φ⁻¹` over the mirrors. Let `κ = (m h + 2)/2`. (1) Symmetries. Two
maps that are affine in the charts and agree near one point agree everywhere (`ident`). The
solutions are homogeneous of degree `κ`, so `Φ(e^t z) = e^(κt) Φ(z)` (`dil`). The rotation commutes
with `Φ` in the same way: first on one cone, by a closed set of angles (`rot_slice`), then
everywhere by the identity theorem (`ze_comm`). The complex conjugation commutes with `Φ` because
`Φ` is real on the chamber (`cj_comm`). (2) Good points. Call a point good if `Φ⁻¹` extends near it
to a local homeomorphism. The germs at the weights and the symmetries of (1) make all points of the
rays good (`ray_good`). (3) Translations. The translation by `y r`, `r` a ray, seen through `Φ`, is
holomorphic and affine in frames (`sh_an`). The determinant of a frame is a constant times the
`m`-th power of the product `P` of the root forms (`frame_det`), so the determinant of the
translation is locally a constant times `(P / P ∘ g)^m` (`sh_det`). (4) Continuation (`engine`,
`cont_g`). Let `D_y`, `0 ≤ y ≤ X`, be the translations by `-y r` near a good point, holomorphic off
finitely many hyperplanes, with `D_0 = id`. Let `S` be the set of `y` for which `D_y` is its own
Cauchy mean on small circles in a direction transverse to the hyperplanes. `S` contains 0, it is
closed, and it is open to the right, because `D_(y+t)` is `D_y` after a map near the identity. So
`D_X` extends to a holomorphic map `g` over the mirrors. (5) The determinant (`det_mir`). Let `c` be
on mirrors. The map `g` keeps each mirror of `c`, so along a line through `c` the quotients of root
forms have finite limits. The determinant times the `m`-th power of their product is a constant that
is not 0. So the determinant of `g` at `c` is not 0. (6) All points. By (4), (5) and the inverse
function theorem, if `z + X r` is good and `r` is a ray of a cone at `z`, then `z` is good
(`cont_good`). For large `X` the point `z + X r` is a multiple of a point near `r`, thus good. So
each `z ≠ 0` with a coordinate on a first ray is good (`good_psi`); if it has none, the rotation
gives it one (`good_ne`). (7) Gluing (`ext_h`, `ext_ex`). The local extensions agree on the dense
regular part, so by homogeneity they glue to one homeomorphism of `V_ℂ` that fixes 0. It has all
clauses of the period theorem, and it is unique because the regular part is dense
(`unitProof_EXTENDM`).

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`. The level is `m ≥ 2`; the germs at the weights are a hypothesis of `UNIT_EXTENDM`,
and `restr` shows that a map with the clauses of the period theorem has them.
-/

namespace HOLM
end HOLM

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

section

open Topology Filter

namespace EXTENDM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP HOLM

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- `Φ` is a PERIOD MAP OF LEVEL `m` ON THE REGULAR PART: the two clauses of `ENDN.PerReg` for this `Φ`. So `ENDN.PerReg cs χ st m` is `∃ Φ, IsPerReg cs χ st m Φ`. -/
def IsPerReg (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Φ : Reg cs ≃ₜ Reg cs) : Prop :=
  (∀ (g : W) (e : Reg cs), Φ (g • e) = g • Φ e) ∧
    ∀ (e : Reg cs) C y f A x, VIII11M.Fct χ st m C y f A → VIII11M.Enu χ st m C x → (∃ w, HOLM.FlatCo cs χ st m C y A x (Φ e).1 w) →
      ∃ G : (B → ℂ) → B → ℂ, (∀ᶠ e' in 𝓝 e, ∀ w, HOLM.FlatCo cs χ st m C y A x (Φ e').1 w → w = G (vc cs e'.1)) ∧ ENDN.IsFramem cs χ m G (vc cs e.1)

/-- `e` is a point of the open chamber `C`: it is real and all simple roots are positive at it -/
def InCh (cs : CoxeterSystem M W) (e : VC cs) : Prop := e.2 = 0 ∧ ∀ j, 0 < (pr M (simpleRoot j) (vc cs e)).re

/-- **(J) THE GERMS AT THE `n` WEIGHTS.** For each node `j`, near the point `ω_j` of the fan (`ω_j` the fundamental weight, a point of `n - 1` mirrors) the inverse of `Φ` extends to a homeomorphism `T` from an open set of `V_ℂ` with `ω_j` in it onto an open set of `V_ℂ`. -/
def Germ (cs : CoxeterSystem M W) (Φ : Reg cs ≃ₜ Reg cs) : Prop :=
  ∀ j, ∃ T : OpenPartialHomeomorph (VC cs) (VC cs), toVC cs (TWM.fundW M j, 0) ∈ T.source ∧ ∀ e : Reg cs, (Φ e).1 ∈ T.source → T (Φ e).1 = e.1

/-- The clauses of `HOLM.HolFormm` for one map `Φ'` of `V_ℂ`. So `HolFormm cs χ st m` is `∃ Φ', IsHolForm cs χ st m Φ'`. -/
def IsHolForm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Φ' : VC cs ≃ₜ VC cs) : Prop :=
  Φ' (toVC cs 0) = toVC cs 0 ∧ (∀ (g : W) e, Φ' (g • e) = g • Φ' e) ∧ (∀ e, Φ' (cj cs e) = cj cs (Φ' e)) ∧
    (∀ e, Φ' (zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) e) = zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) (Φ' e)) ∧
    (∀ e : VC cs, (e.2 = 0 ∧ ∀ j, 0 < (pr M (simpleRoot j) (vc cs e)).re) ↔ ((Φ' e).2 = 0 ∧ ∀ j, 0 < (pr M (simpleRoot j) (vc cs (Φ' e))).re)) ∧
    IsPerm cs χ st m Φ'

end Def

/-- **EXTEND at the level `m ≥ 2`**, both parities. `W` is a finite irreducible Coxeter group, `χ` a two-colouring, `st` the permutation `i ↦ i*`. Let `Φ` be a period map of level `m` on the regular part `V_ℂ^reg` that carries the chamber into the chamber and has the germs (J) at the `n` fundamental weights.
Then `Φ` extends to exactly one homeomorphism `Φ'` of `V_ℂ`, and `Φ'` has all the clauses of the period theorem `HOLM.HolFormm`: it fixes 0, it commutes with `W`, with the complex conjugation and with the multiplication by `ζ = e^(πi/(mh+2))`, a point is in the chamber if and only if its image is, and it is a period map. -/
def UNIT_EXTENDM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m →
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i)) →
    ∀ Φ : Reg cs ≃ₜ Reg cs, IsPerReg cs χ st m Φ → (∀ e : Reg cs, InCh cs e.1 → InCh cs (Φ e).1) → Germ cs Φ →
      ∃! Φ' : VC cs ≃ₜ VC cs, (∀ e : Reg cs, Φ' e.1 = (Φ e).1) ∧ IsHolForm cs χ st m Φ'

end EXTENDM

namespace EXTENDM

open F1 F16 CLCHART HOLM

theorem hol_iff {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {st : B → B} {m : ℕ} : HolFormm cs χ st m ↔ ∃ Φ', IsHolForm cs χ st m Φ' := Iff.rfl

end EXTENDM

end

section

open Topology Filter

namespace EXTENDM

section An

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- a continuous function on a convex open set that has at each point one of the values of finitely many holomorphic functions is one of these functions -/
theorem glue_one {ι : Type*} [Finite ι] {D : Set E} (hD : IsOpen D) (hc : Convex ℝ D) (hne : D.Nonempty) {F : E → ℂ} (hF : ContinuousOn F D) {f : ι → E → ℂ} (hf : ∀ i, AnalyticOnNhd ℂ (f i) D)
    (h : ∀ x ∈ D, ∃ i, F x = f i x) : ∃ i, ∀ x ∈ D, F x = f i x := by
  classical
  have key : ∀ s : Finset ι, ∀ U : Set E, IsOpen U → U.Nonempty → U ⊆ D → (∀ x ∈ U, ∃ i ∈ s, F x = f i x) → ∃ i, ∃ O : Set E, IsOpen O ∧ O.Nonempty ∧ O ⊆ D ∧ ∀ x ∈ O, F x = f i x := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro U _ ⟨x, hx⟩ _ h; obtain ⟨i, hi, -⟩ := h x hx; exact absurd hi (Finset.notMem_empty i)
    | insert i s his ih =>
      intro U hU hUn hUD hs
      by_cases h1 : ∀ x ∈ U, F x = f i x
      · exact ⟨i, U, hU, hUn, hUD, h1⟩
      · push Not at h1
        obtain ⟨x, hx, hx1⟩ := h1
        have hUn' : U ∈ 𝓝 x := hU.mem_nhds hx
        have h2 : ∀ᶠ y in 𝓝 x, F y ≠ f i y := by
          have c1 : ContinuousAt F x := hF.continuousAt (hD.mem_nhds (hUD hx))
          exact ((c1.sub (hf i x (hUD hx)).continuousAt).tendsto.eventually_ne (sub_ne_zero.2 hx1)).mono fun y hy e => hy (sub_eq_zero.2 e)
        obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 (h2.and hUn')
        refine ih V hVo ⟨x, hxV⟩ (fun y hy => hUD (hV hy).2) fun y hy => ?_
        obtain ⟨j, hj, hj1⟩ := hs y (hV hy).2
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact absurd hj1 (hV hy).1
        · exact ⟨j, hj, hj1⟩
  have := Fintype.ofFinite ι
  obtain ⟨i, O, hO, hOn, hOD, h1⟩ := key Finset.univ D hD hne subset_rfl fun x hx => by obtain ⟨i, hi⟩ := h x hx; exact ⟨i, Finset.mem_univ i, hi⟩
  exact ⟨i, ENDA.glue_eq hD hc hF hf (hf i) h hO hOD hOn h1⟩

end An

section Re

variable {B : Type} [Fintype B]

/-- the real points of `ℂ^B` -/
noncomputable def rc (x : B → ℝ) : B → ℂ := fun i => (x i : ℂ)

/-- a holomorphic function that is 0 at all real points near a real point is 0 near this point -/
theorem real_id {f : (B → ℂ) → ℂ} {x : B → ℝ} (hf : AnalyticAt ℂ f (rc x)) (h : ∀ᶠ y in 𝓝 x, f (rc y) = 0) : ∀ᶠ z in 𝓝 (rc x), f z = 0 := by
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1 hf.eventually_analyticAt
  obtain ⟨r', hr', h2⟩ := Metric.eventually_nhds_iff_ball.1 h
  set ρ := min r r' / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : 4 * ρ ≤ r := by rw [hρ]; linarith [min_le_left r r']
  have hρr' : 4 * ρ ≤ r' := by rw [hρ]; linarith [min_le_right r r']
  refine Metric.eventually_nhds_iff_ball.2 ⟨ρ, hρ0, fun z hz => ?_⟩
  let l : ℂ → B → ℂ := fun s i => ((z i).re : ℂ) + s * ((z i).im : ℂ)
  have hz' : ∀ i, ‖z i - x i‖ < ρ := fun i => lt_of_le_of_lt (norm_le_pi_norm (z - rc x) i) (by rwa [← dist_eq_norm])
  have hre : ∀ i, |(z i).re - x i| < ρ := fun i => lt_of_le_of_lt (by have := Complex.abs_re_le_norm (z i - x i); simpa using this) (hz' i)
  have him : ∀ i, |(z i).im| < ρ := fun i => lt_of_le_of_lt (by have := Complex.abs_im_le_norm (z i - x i); simpa using this) (hz' i)
  have hl : ∀ s ∈ Metric.ball (0 : ℂ) 2, l s ∈ Metric.ball (rc x) r := fun s hs => by
    rw [mem_ball_zero_iff] at hs
    rw [mem_ball_iff_norm]
    refine lt_of_lt_of_le ((pi_norm_lt_iff (by positivity : (0 : ℝ) < 4 * ρ)).2 fun i => ?_) hρr
    have e : (l s - rc x) i = (((z i).re - x i : ℝ) : ℂ) + s * ((z i).im : ℂ) := by simp only [l, rc, Pi.sub_apply]; push_cast; ring
    rw [e]
    calc _ ≤ ‖(((z i).re - x i : ℝ) : ℂ)‖ + ‖s * ((z i).im : ℂ)‖ := norm_add_le _ _
      _ < 4 * ρ := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        have : ‖s‖ * |(z i).im| ≤ 2 * ρ := mul_le_mul hs.le (him i).le (abs_nonneg _) (by norm_num)
        linarith [hre i]
  have hla : ∀ s, AnalyticAt ℂ l s := fun s => AnalyticAt.pi fun i => analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have ha : AnalyticOnNhd ℂ (fun s => f (l s)) (Metric.ball 0 2) := fun s hs => AnalyticAt.comp (h1 _ (hl s hs)) (hla s)
  have h3 : ∀ t : ℝ, |t| < 2 → f (l t) = 0 := fun t ht => by
    have : l t = rc fun i => (z i).re + t * (z i).im := by funext i; simp only [l, rc]; push_cast; ring
    rw [this]
    refine h2 _ ?_
    rw [mem_ball_iff_norm]
    refine lt_of_lt_of_le ((pi_norm_lt_iff (by positivity : (0 : ℝ) < 4 * ρ)).2 fun i => ?_) hρr'
    rw [Pi.sub_apply, Real.norm_eq_abs, show (z i).re + t * (z i).im - x i = ((z i).re - x i) + t * (z i).im by ring]
    calc _ ≤ |(z i).re - x i| + |t * (z i).im| := abs_add_le _ _
      _ < 4 * ρ := by
        rw [abs_mul]
        have : |t| * |(z i).im| ≤ 2 * ρ := mul_le_mul ht.le (him i).le (abs_nonneg _) (by norm_num)
        linarith [hre i]
  have h4 : ∃ᶠ s in 𝓝[≠] (0 : ℂ), f (l s) = 0 := by
    rw [frequently_iff_seq_forall]
    refine ⟨fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ), ?_, fun n => h3 _ ?_⟩
    · refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa [Function.comp_def] using this
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        positivity
    · rw [abs_of_pos (by positivity)]
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
      linarith
  have h5 := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball _ _).isPreconnected (Metric.mem_ball_self (by norm_num)) h4 (show Complex.I ∈ Metric.ball (0 : ℂ) 2 by rw [mem_ball_zero_iff, Complex.norm_I]; norm_num)
  have h6 : l Complex.I = z := by funext i; simp only [l]; rw [mul_comm]; exact Complex.re_add_im (z i)
  simpa [h6] using h5

end Re

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open CLMAXI (rv rv_emb ev_iff)

section Id

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {X : Type*} [TopologicalSpace X] [T2Space X]

/-- from `V_ℂ^reg` to `ℂ^B`: a property near `e` holds on a ball, with all points regular -/
theorem ball_of {e : Reg cs} {P : Reg cs → Prop} (h : ∀ᶠ e' in 𝓝 e, P e') : ∃ r > 0, ∀ v ∈ Metric.ball (vc cs e.1) r, ∃ e' : Reg cs, rv cs e' = v ∧ P e' := by
  have h1 : ∀ᶠ v in 𝓝 (vc cs e.1), ∃ e' : Reg cs, rv cs e' = v ∧ P e' := by
    filter_upwards [(rv_emb (cs := cs)).isOpenMap.image_mem_nhds h] with v ⟨e', h, hv⟩ using ⟨e', hv, h⟩
  exact Metric.eventually_nhds_iff_ball.1 h1

/-- **IDENTITY THEOREM.** `F₁`, `F₂` are continuous maps on `V_ℂ^reg`; at each point where they are equal there is a chart in which both are holomorphic; they are equal near one point. Then they are equal. -/
theorem ident {F₁ F₂ : Reg cs → X} (c1 : Continuous F₁) (c2 : Continuous F₂)
    (h : ∀ e, F₁ e = F₂ e → ∃ (c : OpenPartialHomeomorph X (B → ℂ)) (G₁ G₂ : (B → ℂ) → B → ℂ), F₁ e ∈ c.source ∧ AnalyticAt ℂ G₁ (vc cs e.1) ∧ AnalyticAt ℂ G₂ (vc cs e.1) ∧ (∀ᶠ e' in 𝓝 e, c (F₁ e') = G₁ (vc cs e'.1)) ∧ ∀ᶠ e' in 𝓝 e, c (F₂ e') = G₂ (vc cs e'.1))
    {e₀ : Reg cs} (h0 : ∀ᶠ e in 𝓝 e₀, F₁ e = F₂ e) (e : Reg cs) : F₁ e = F₂ e := by
  have : PreconnectedSpace (Reg cs) := isPreconnected_iff_preconnectedSpace.1 (reg_path cs e₀.2).isConnected.isPreconnected
  let S : Set (Reg cs) := {e | ∀ᶠ e' in 𝓝 e, F₁ e' = F₂ e'}
  have hO : IsOpen S := isOpen_iff_mem_nhds.2 fun e he => (eventually_eventually_nhds.2 he)
  have hC : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro e he
    have h1 : F₁ e = F₂ e := (isClosed_eq c1 c2).closure_subset_iff.2 (fun x hx => Eventually.self_of_nhds hx) he
    obtain ⟨c, G₁, G₂, h2, a1, a2, h3, h4⟩ := h e h1
    have h5 : ∀ᶠ e' in 𝓝 e, F₁ e' ∈ c.source ∧ F₂ e' ∈ c.source :=
      (c1.continuousAt.eventually (c.open_source.mem_nhds h2)).and (c2.continuousAt.eventually (c.open_source.mem_nhds (h1 ▸ h2)))
    obtain ⟨r, hr, hb⟩ := ball_of (h3.and (h4.and h5))
    obtain ⟨r1, hr1, hb1⟩ := Metric.eventually_nhds_iff_ball.1 (a1.eventually_analyticAt.and a2.eventually_analyticAt)
    set ρ := min r r1
    have hρ : 0 < ρ := lt_min hr hr1
    have h6 : {e' : Reg cs | rv cs e' ∈ Metric.ball (vc cs e.1) ρ} ∈ 𝓝 e := (rv_emb (cs := cs)).continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hρ)
    obtain ⟨e1, h7, h8⟩ := mem_closure_iff_nhds.1 he _ h6
    have h9 : G₁ =ᶠ[𝓝 (rv cs e1)] G₂ := by
      have : ∀ᶠ e' in 𝓝 e1, G₁ (rv cs e') = G₂ (rv cs e') := by
        filter_upwards [h8, (rv_emb (cs := cs)).continuous.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds h7)] with e' h9 h10
        obtain ⟨e2, i1, i2, i3, -⟩ := hb _ (Metric.ball_subset_ball (min_le_left _ _) h10)
        obtain rfl := (rv_emb (cs := cs)).injective i1
        exact i2.symm.trans ((congrArg c h9).trans i3)
      have h10 := (rv_emb (cs := cs)).map_nhds_eq e1
      have h11 : ∀ᶠ z in map (rv cs) (𝓝 e1), G₁ z = G₂ z := this
      rwa [h10] at h11
    have h12 : Set.EqOn G₁ G₂ (Metric.ball (vc cs e.1) ρ) :=
      AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z hz => (hb1 z (Metric.ball_subset_ball (min_le_right _ _) hz)).1) (fun z hz => (hb1 z (Metric.ball_subset_ball (min_le_right _ _) hz)).2)
        (convex_ball _ _).isPreconnected h7 h9
    show ∀ᶠ e' in 𝓝 e, F₁ e' = F₂ e'
    filter_upwards [h6] with e' h13
    obtain ⟨e2, i1, i2, i3, i4, i5⟩ := hb _ (Metric.ball_subset_ball (min_le_left _ _) h13)
    obtain rfl := (rv_emb (cs := cs)).injective i1
    exact c.injOn i4 i5 (i2.trans ((h12 h13).trans i3.symm))
  have : S = Set.univ := IsClopen.eq_univ ⟨hC, hO⟩ ⟨e₀, h0⟩
  have h1 : ∀ᶠ e' in 𝓝 e, F₁ e' = F₂ e' := (this ▸ Set.mem_univ e : e ∈ S)
  exact h1.self_of_nhds

/-- the seed of the identity theorem at a real point -/
theorem seed {F₁ F₂ : Reg cs → X} (c1 : Continuous F₁) (c2 : Continuous F₂) {e : Reg cs} (he : e.1.2 = 0) (hR : ∀ᶠ e' in 𝓝 e, e'.1.2 = 0 → F₁ e' = F₂ e')
    (h : ∃ (c : OpenPartialHomeomorph X (B → ℂ)) (G₁ G₂ : (B → ℂ) → B → ℂ), F₁ e ∈ c.source ∧ AnalyticAt ℂ G₁ (vc cs e.1) ∧ AnalyticAt ℂ G₂ (vc cs e.1) ∧ (∀ᶠ e' in 𝓝 e, c (F₁ e') = G₁ (vc cs e'.1)) ∧ ∀ᶠ e' in 𝓝 e, c (F₂ e') = G₂ (vc cs e'.1)) :
    ∀ᶠ e' in 𝓝 e, F₁ e' = F₂ e' := by
  obtain ⟨c, G₁, G₂, h2, a1, a2, h3, h4⟩ := h
  have h1 : F₁ e = F₂ e := hR.self_of_nhds he
  have hx : vc cs e.1 = rc e.1.1 := by funext i; unfold vc cx rc; rw [he]; simp
  obtain ⟨r, hr, hb⟩ := ball_of (h3.and (h4.and hR))
  have h5 : ∀ i, ∀ᶠ z in 𝓝 (vc cs e.1), G₁ z i - G₂ z i = 0 := fun i => by
    rw [hx] at a1 a2 ⊢
    refine real_id ((analyticAt_pi_iff.1 a1 i).sub (analyticAt_pi_iff.1 a2 i)) ?_
    have hrc : Continuous (rc : (B → ℝ) → B → ℂ) := by unfold rc; fun_prop
    have h6 : ∀ᶠ y in 𝓝 e.1.1, rc y ∈ Metric.ball (vc cs e.1) r := hrc.continuousAt.eventually (by rw [hx]; exact Metric.ball_mem_nhds _ hr)
    filter_upwards [h6] with y hy
    obtain ⟨e', i1, i2, i3, i4⟩ := hb _ hy
    have h7 : e'.1.2 = 0 := by
      funext i
      have := congrArg Complex.im (congrFun i1 i)
      unfold CLMAXI.rv vc cx rc at this
      simpa using this
    have h8 := i2.symm.trans ((congrArg c (i4 h7)).trans i3)
    rw [show vc cs e'.1 = rc y from i1] at h8
    exact sub_eq_zero.2 (congrFun h8 i)
  have h6 : ∀ᶠ e' in 𝓝 e, ∀ i, G₁ (rv cs e') i - G₂ (rv cs e') i = 0 := (ev_iff (p := fun z => ∀ i, G₁ z i - G₂ z i = 0)).2 (eventually_all.2 h5)
  filter_upwards [h3, h4, h6, c1.continuousAt.eventually (c.open_source.mem_nhds h2), c2.continuousAt.eventually (c.open_source.mem_nhds (h1 ▸ h2))] with e' i1 i2 i3 i4 i5
  exact c.injOn i4 i5 (i1.trans ((funext fun i => sub_eq_zero.1 (i3 i)).trans i2.symm))

end Id

end EXTENDM

end

section

open Topology Filter Set

namespace EXTENDM

section PI

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem cont_int {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {S : Set X} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {K : X → ℝ → G} (hK : ContinuousOn (fun p : X × ℝ => K p.1 p.2) (S ×ˢ univ)) (a b : ℝ) :
    ContinuousOn (fun x => ∫ θ in a..b, K x θ) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : Continuous (Function.uncurry fun (x : S) (θ : ℝ) => K x.1 θ) := by
    have h1 : Continuous fun p : S × ℝ => ((p.1.1, p.2) : X × ℝ) := by fun_prop
    exact hK.comp_continuous h1 fun p => ⟨p.1.2, mem_univ _⟩
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h a b

/-- an integral over a path of translates of a `C¹` function is a `C¹` function -/
theorem c1_int {H : E → F} {V : Set E} (hV : IsOpen V) (hH : ContDiffOn ℂ 1 H V) {γ : ℝ → E} (hγ : Continuous γ) {w : ℝ → ℂ} (hw : Continuous w) {N : Set E} (hN : IsOpen N) (h : ∀ o ∈ N, ∀ θ, o + γ θ ∈ V) (a b : ℝ) :
    ContDiffOn ℂ 1 (fun o => ∫ θ in a..b, w θ • H (o + γ θ)) N := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have m1 : MapsTo (fun p : E × ℝ => p.1 + γ p.2) (N ×ˢ univ) V := fun p hp => h p.1 hp.1 p.2
  have c0 : ContinuousOn (fun p : E × ℝ => p.1 + γ p.2) (N ×ˢ univ) := by fun_prop
  have cw : ContinuousOn (fun p : E × ℝ => w p.2) (N ×ˢ univ) := by fun_prop
  have hH' : ContinuousOn (fderiv ℂ H) V := hH.continuousOn_fderiv_of_isOpen hV le_rfl
  have k1 : ContinuousOn (fun p : E × ℝ => w p.2 • H (p.1 + γ p.2)) (N ×ˢ univ) := cw.smul (hH.continuousOn.comp c0 m1)
  have k2 : ContinuousOn (fun p : E × ℝ => w p.2 • fderiv ℂ H (p.1 + γ p.2)) (N ×ˢ univ) := cw.smul (hH'.comp c0 m1)
  have hd : ∀ o ∈ N, HasFDerivAt (fun o => ∫ θ in a..b, w θ • H (o + γ θ)) (∫ θ in a..b, w θ • fderiv ℂ H (o + γ θ)) o := by
    intro o ho
    obtain ⟨r, hr, hr1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hN.mem_nhds ho)
    have hc : IsCompact (Metric.closedBall o r ×ˢ uIcc a b) := (isCompact_closedBall o r).prod isCompact_uIcc
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (k2.mono (prod_mono hr1 (subset_univ _)))
    have s1 : ∀ x ∈ N, Continuous fun θ => w θ • H (x + γ θ) := fun x hx => k1.comp_continuous (by fun_prop : Continuous fun θ : ℝ => ((x, θ) : E × ℝ)) fun θ => ⟨hx, mem_univ _⟩
    have s2 : ∀ x ∈ N, Continuous fun θ => w θ • fderiv ℂ H (x + γ θ) := fun x hx => k2.comp_continuous (by fun_prop : Continuous fun θ : ℝ => ((x, θ) : E × ℝ)) fun θ => ⟨hx, mem_univ _⟩
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x θ => w θ • H (x + γ θ)) (F' := fun x θ => w θ • fderiv ℂ H (x + γ θ)) (bound := fun _ => C) (Metric.closedBall_mem_nhds o hr) ?_ ((s1 o ho).intervalIntegrable _ _) (s2 o ho).aestronglyMeasurable ?_ intervalIntegrable_const ?_
    · filter_upwards [hN.mem_nhds ho] with x hx using (s1 x hx).aestronglyMeasurable
    · exact Eventually.of_forall fun θ hθ x hx => hC (x, θ) ⟨hx, uIoc_subset_uIcc hθ⟩
    · refine Eventually.of_forall fun θ _ x hx => ?_
      have h1 : HasFDerivAt H (fderiv ℂ H (x + γ θ)) (x + γ θ) := ((hH.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds (h x (hr1 hx) θ))).hasFDerivAt
      have h2 : HasFDerivAt (fun x : E => x + γ θ) (ContinuousLinearMap.id ℂ E) x := (hasFDerivAt_id x).add_const _
      have h3 := (h1.comp x h2).const_smul (w θ)
      rwa [ContinuousLinearMap.comp_id] at h3
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by rw [zero_add], contDiffOn_succ_iff_fderiv_of_isOpen hN]
  refine ⟨fun o ho => (hd o ho).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact (cont_int k2 a b).congr fun o ho => (hd o ho).fderiv

end PI

section Hy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {J : Type*} [Finite J]

/-- the points on no hyperplane `α j = 0` -/
def Rr (α : J → E →L[ℂ] ℂ) : Set E := {z | ∀ j, α j z ≠ 0}

theorem Rr_open (α : J → E →L[ℂ] ℂ) : IsOpen (Rr α) := by
  have : Rr α = ⋂ j, {z | α j z ≠ 0} := by ext z; simp [Rr]
  rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_ne_fun (α j).continuous continuous_const

/-- the identity theorem on a convex open set without finitely many hyperplanes -/
theorem hyp_id {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (α : J → E →L[ℂ] ℂ) {N : Set E} (hN : IsOpen N) (hc : Convex ℝ N) {q : E → F} (hq : DifferentiableOn ℂ q (N ∩ Rr α)) {O : Set E} (hO : IsOpen O) (hOn : (O ∩ (N ∩ Rr α)).Nonempty) (h : ∀ x ∈ O ∩ (N ∩ Rr α), q x = 0) :
    ∀ x ∈ N ∩ Rr α, q x = 0 := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨p, hpO, hp, hp'⟩ := hOn
  let l : ℂ → E := fun t => p + t • (x - p)
  have hl : Continuous l := by fun_prop
  have hV : IsOpen (N ∩ Rr α) := hN.inter (Rr_open α)
  let c : ℝ → ℝ → ℂ := fun μ s => (s : ℂ) + ((μ * (s * (1 - s)) : ℝ) : ℂ) * Complex.I
  have hcc : Continuous fun z : ℝ × ℝ => c z.1 z.2 := by fun_prop
  have h1 : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, l (c μ s) ∈ N := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    refine (hl.comp hcc).continuousAt.eventually (hN.mem_nhds ?_)
    have : l (c 0 s) = (1 - s) • p + s • x := by
      simp only [l, c, zero_mul, Complex.ofReal_zero, add_zero]
      rw [Complex.coe_smul]; module
    show l (c 0 s) ∈ N
    rw [this]
    exact hc hp hx (by linarith [hs.2]) hs.1 (by ring)
  have h2 : ∀ j, ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, α j (l (c μ s)) ≠ 0 := by
    intro j
    set u := α j p with hu
    set v := α j x with hv
    have hu0 : u ≠ 0 := hp' j
    have hv0 : v ≠ 0 := hx' j
    have e : ∀ t, α j (l t) = u + t * (v - u) := fun t => by simp only [l, map_add, map_smul, map_sub, smul_eq_mul]; rw [← hu, ← hv]
    by_cases hvu : v = u
    · exact Eventually.of_forall fun μ s _ => by rw [e, hvu, sub_self, mul_zero, add_zero]; exact hu0
    have hvu' : v - u ≠ 0 := sub_ne_zero.2 hvu
    set t₀ : ℂ := -u / (v - u) with ht
    have hz : ∀ t, u + t * (v - u) = 0 → t = t₀ := fun t h => by rw [ht, eq_div_iff hvu']; linear_combination h
    have h3 : ∀ᶠ μ in 𝓝[>] (0 : ℝ), μ ≠ t₀.im / (t₀.re * (1 - t₀.re)) := by
      by_cases h4 : t₀.im / (t₀.re * (1 - t₀.re)) = 0
      · rw [h4]; exact eventually_mem_nhdsWithin.mono fun μ hμ => (ne_of_gt hμ)
      · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds (Ne.symm h4))
    filter_upwards [h3] with μ hμ s hs h5
    rw [e] at h5
    have h6 := hz _ h5
    have r1 : s = t₀.re := by have := congrArg Complex.re h6; simpa [c] using this
    have r2 : μ * (s * (1 - s)) = t₀.im := by have := congrArg Complex.im h6; simpa [c] using this
    rcases eq_or_ne (s * (1 - s)) 0 with h7 | h7
    · rcases mul_eq_zero.1 h7 with h8 | h8
      · apply hu0; simpa [c, h8] using h5
      · have : s = 1 := by linarith
        apply hv0; simpa [c, this] using h5
    · apply hμ; rw [← r1, ← r2, mul_div_assoc, div_self h7, mul_one]
  obtain ⟨μ, h3, h4⟩ := ((eventually_all.2 h2).and (mem_nhdsWithin_of_mem_nhds h1)).exists
  let U : Set ℂ := c μ '' Icc 0 1
  have hU : IsPreconnected U := isPreconnected_Icc.image _ (by fun_prop : Continuous (c μ)).continuousOn
  have hUV : ∀ t ∈ U, l t ∈ N ∩ Rr α := by rintro _ ⟨s, hs, rfl⟩; exact ⟨h4 s hs, fun j => h3 j s hs⟩
  have han : AnalyticOnNhd ℂ (fun t => q (l t)) U := fun t ht => by
    have hW : IsOpen (l ⁻¹' (N ∩ Rr α)) := hV.preimage hl
    exact (hq.comp (by fun_prop : DifferentiableOn ℂ l _) fun t ht => ht).analyticAt (hW.mem_nhds (hUV t ht))
  have l0 : l 0 = p := by simp [l]
  have l1 : l 1 = x := by simp [l]
  have h0U : (0 : ℂ) ∈ U := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [c]⟩
  have h1U : (1 : ℂ) ∈ U := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [c]⟩
  have hz : (fun t => q (l t)) =ᶠ[𝓝 0] fun _ => 0 := by
    have : ∀ᶠ t in 𝓝 (0 : ℂ), l t ∈ O ∩ (N ∩ Rr α) := hl.continuousAt.eventually ((hO.inter hV).mem_nhds (by rw [l0]; exact ⟨hpO, hp, hp'⟩))
    exact this.mono fun t ht => h _ ht
  have := han.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => (0 : F)) (fun _ _ => analyticAt_const) hU h0U hz h1U
  simpa [l1] using this

end Hy

section Eng

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {J : Type*} [Finite J]

/-- the small discs in a good direction -/
theorem disc (α : J → E →L[ℂ] ℂ) {d : E} (hd : d ∈ Rr α) (c : E) {O : Set E} (hO : IsOpen O) (hc : c ∈ O) :
    ∃ ρ > 0, (∀ s : ℂ, ‖s‖ ≤ ρ → c + s • d ∈ O) ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ ρ → c + s • d ∈ Rr α := by
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), c + s • d ∈ O := by
    have : Continuous fun s : ℂ => c + s • d := by fun_prop
    exact this.continuousAt.eventually (hO.mem_nhds (by simpa using hc))
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ j, s ≠ 0 → α j (c + s • d) ≠ 0 := by
    refine eventually_all.2 fun j => ?_
    by_cases h : α j c = 0
    · exact Eventually.of_forall fun s hs => by rw [map_add, map_smul, h, zero_add, smul_eq_mul]; exact mul_ne_zero hs (hd j)
    · have : Continuous fun s : ℂ => α j (c + s • d) := by fun_prop
      exact (this.continuousAt.eventually_ne (by simpa using h)).mono fun s hs _ => hs
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  have h4 : ∀ s : ℂ, ‖s‖ ≤ r / 2 → s ∈ Metric.ball (0 : ℂ) r := fun s hs => by rw [mem_ball_zero_iff]; linarith
  exact ⟨r / 2, half_pos hr, fun s hs => (h3 s (h4 s hs)).1, fun s h0 hs j => (h3 s (h4 s hs)).2 j h0⟩

/-- the Cauchy mean of `H` on the circle of radius `ρ` in the direction `d` -/
noncomputable def cm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (H : E → F) (d : E) (ρ : ℝ) (o : E) : F := (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ s in C(0, ρ), (s - 0)⁻¹ • H (o + s • d)

/-- **CAUCHY CONTINUATION.** `D y`, `0 ≤ y ≤ X`, is a path of maps, holomorphic off finitely many hyperplanes; `φ` is a flow with `D (y + t) = D y ∘ φ t` for small `t`; `D 0` is the identity. Then `D X` has a holomorphic extension over the hyperplanes near `c`. -/
theorem engine (α : J → E →L[ℂ] ℂ) {d : E} (hd : d ∈ Rr α) {c : E} {O : Set E} (hO : IsOpen O) (hcO : c ∈ O) {X : ℝ} (hX : 0 ≤ X) {D : ℝ → E → E}
    (D1 : ContinuousOn (fun p : ℝ × E => D p.1 p.2) (Icc 0 X ×ˢ (O ∩ Rr α))) (D2 : ∀ y ∈ Icc 0 X, ContDiffOn ℂ 1 (D y) (O ∩ Rr α)) (D3 : ∀ o ∈ O ∩ Rr α, D 0 o = o)
    {φ : ℝ → E → E} {S : Set (ℝ × E)} (hS : IsOpen S) (hS0 : ∀ o ∈ O, ((0 : ℝ), o) ∈ S) (φ1 : ContinuousOn (fun p : ℝ × E => φ p.1 p.2) S) (φ2 : ∀ o ∈ O, φ 0 o = o)
    (φ3 : ∀ y ∈ Icc 0 X, ∀ t, y + t ∈ Icc 0 X → ∀ o ∈ O ∩ Rr α, (t, o) ∈ S → φ t o ∈ O → φ t o ∈ Rr α ∧ D (y + t) o = D y (φ t o)) :
    ∃ N g, IsOpen N ∧ c ∈ N ∧ N ⊆ O ∧ ContDiffOn ℂ 1 g N ∧ ∀ o ∈ N ∩ Rr α, g o = D X o := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hV : IsOpen (O ∩ Rr α) := hO.inter (Rr_open α)
  obtain ⟨ρ, hρ, a1, a2⟩ := disc α hd c hO hcO
  have cad : Continuous fun p : E × ℂ => p.1 + p.2 • d := by fun_prop
  have b1 : ∀ᶠ o in 𝓝 c, ∀ s ∈ Metric.sphere (0 : ℂ) ρ, o + s • d ∈ O ∩ Rr α := (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun s hs => by
    rw [mem_sphere_zero_iff_norm] at hs
    exact cad.continuousAt.eventually (hV.mem_nhds ⟨a1 s hs.le, a2 s (norm_ne_zero_iff.1 (by rw [hs]; exact hρ.ne')) hs.le⟩)
  obtain ⟨η, hη, b2⟩ := Metric.eventually_nhds_iff_ball.1 (b1.and (hO.mem_nhds hcO))
  set N := Metric.ball c η with hN
  have hNo : IsOpen N := Metric.isOpen_ball
  have hNO : N ⊆ O := fun o ho => (b2 o ho).2
  have cc : Continuous (circleMap (0 : ℂ) ρ) := continuous_circleMap 0 ρ
  have hcs : ∀ θ, circleMap (0 : ℂ) ρ θ ∈ Metric.sphere (0 : ℂ) ρ := fun θ => circleMap_mem_sphere 0 hρ.le θ
  have cw : Continuous fun θ => deriv (circleMap (0 : ℂ) ρ) θ * (circleMap (0 : ℂ) ρ θ - 0)⁻¹ := by
    refine Continuous.mul ?_ (Continuous.inv₀ (cc.sub continuous_const) fun θ h => ?_)
    · exact (cc.mul continuous_const : Continuous fun θ => circleMap (0 : ℂ) ρ θ * Complex.I).congr fun θ => (deriv_circleMap 0 ρ θ).symm
    · exact circleMap_ne_center hρ.ne' (sub_eq_zero.1 h)
  have ecm : ∀ (H : E → E) o, cm H d ρ o = (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, (deriv (circleMap (0 : ℂ) ρ) θ * (circleMap (0 : ℂ) ρ θ - 0)⁻¹) • H (o + circleMap (0 : ℂ) ρ θ • d) := fun H o => by
    unfold cm circleIntegral
    congr 1
    exact intervalIntegral.integral_congr fun θ _ => (mul_smul _ _ _).symm
  have cgd : Continuous fun θ : ℝ => circleMap (0 : ℂ) ρ θ • d := cc.smul continuous_const
  have e1 : ∀ y ∈ Icc 0 X, ContDiffOn ℂ 1 (cm (D y) d ρ) N := fun y hy => by
    have := (c1_int hV (D2 y hy) cgd cw hNo (fun o ho θ => (b2 o ho).1 _ (hcs θ)) 0 (2 * Real.pi)).const_smul ((2 * Real.pi * Complex.I : ℂ)⁻¹)
    exact this.congr fun o _ => ecm (D y) o
  have e2 : ∀ o ∈ N, ContinuousOn (fun y => cm (D y) d ρ o) (Icc 0 X) := fun o ho => by
    simp only [ecm]
    refine ContinuousOn.const_smul (cont_int (K := fun y θ => (deriv (circleMap (0 : ℂ) ρ) θ * (circleMap (0 : ℂ) ρ θ - 0)⁻¹) • D y (o + circleMap (0 : ℂ) ρ θ • d)) ?_ 0 (2 * Real.pi)) _
    have h1 : ContinuousOn (fun p : ℝ × ℝ => ((p.1, o + circleMap (0 : ℂ) ρ p.2 • d) : ℝ × E)) (Icc 0 X ×ˢ univ) := (continuous_fst.prodMk (continuous_const.add (cgd.comp continuous_snd))).continuousOn
    exact ((cw.comp continuous_snd).continuousOn).smul (D1.comp h1 fun p hp => ⟨hp.1, (b2 o ho).1 _ (hcs _)⟩)
  let P : Set ℝ := {y | ∀ o ∈ N ∩ Rr α, D y o = cm (D y) d ρ o}
  have step : ∀ y₀ ∈ Icc 0 X, ∀ (N' : Set E) (G₀ : E → E), IsOpen N' → c ∈ N' → N' ⊆ O → ContinuousOn G₀ N' → (∀ o ∈ N' ∩ Rr α, D y₀ o = G₀ o) → ∀ᶠ t in 𝓝 (0 : ℝ), y₀ + t ∈ Icc 0 X → y₀ + t ∈ P := by
    intro y₀ hy₀ N' G₀ hN' hcN' hN'O hG hDG
    obtain ⟨ε', hε', f1, -⟩ := disc α hd c hN' hcN'
    set ε := min ε' ρ with hε
    have hε0 : 0 < ε := lt_min hε' hρ
    have cad' : Continuous fun p : (ℝ × E) × ℂ => p.1.2 + p.2 • d := by fun_prop
    have g1 : ∀ᶠ p : ℝ × E in 𝓝 (0, c), ∀ s ∈ Metric.closedBall (0 : ℂ) ε, p.2 + s • d ∈ O ∧ (p.1, p.2 + s • d) ∈ S ∧ φ p.1 (p.2 + s • d) ∈ N' := by
      refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun s hs => ?_
      rw [mem_closedBall_zero_iff] at hs
      have h1 : c + s • d ∈ N' := f1 s (hs.trans (min_le_left _ _))
      have c1 : Continuous fun q : (ℝ × E) × ℂ => ((q.1.1, q.1.2 + q.2 • d) : ℝ × E) := by fun_prop
      have h2 : ContinuousAt (fun q : (ℝ × E) × ℂ => φ q.1.1 (q.1.2 + q.2 • d)) ((0, c), s) :=
        ContinuousAt.comp (g := fun p : ℝ × E => φ p.1 p.2) (f := fun q : (ℝ × E) × ℂ => ((q.1.1, q.1.2 + q.2 • d) : ℝ × E)) (φ1.continuousAt (hS.mem_nhds (hS0 _ (hN'O h1)))) c1.continuousAt
      exact (cad'.continuousAt.eventually (hO.mem_nhds (hN'O h1))).and ((c1.continuousAt.eventually (hS.mem_nhds (hS0 _ (hN'O h1)))).and (h2.eventually (hN'.mem_nhds (by show φ 0 (c + s • d) ∈ N'; rw [φ2 _ (hN'O h1)]; exact h1))))
    have g2 : ∀ᶠ o in 𝓝 c, ∀ s ∈ Metric.closedBall (0 : ℂ) ρ \ Metric.ball 0 ε, o + s • d ∈ O ∩ Rr α := by
      refine ((isCompact_closedBall _ _).diff Metric.isOpen_ball).eventually_forall_of_forall_eventually fun s hs => ?_
      have h1 : ‖s‖ ≤ ρ := mem_closedBall_zero_iff.1 hs.1
      have h2 : ε ≤ ‖s‖ := by have := hs.2; rw [mem_ball_zero_iff, not_lt] at this; exact this
      exact cad.continuousAt.eventually (hV.mem_nhds ⟨a1 s h1, a2 s (norm_pos_iff.1 (hε0.trans_le h2)) h1⟩)
    rw [nhds_prod_eq] at g1
    obtain ⟨pt, hpt, po, hpo, g3⟩ := eventually_prod_iff.1 g1
    obtain ⟨O₁, hO₁, hO₁o, hcO₁⟩ := eventually_nhds_iff.1 (hpo.and (g2.and (hNo.mem_nhds (Metric.mem_ball_self hη))))
    filter_upwards [hpt] with t ht hyt
    have key : ∀ o ∈ O₁ ∩ (N ∩ Rr α), D (y₀ + t) o - cm (D (y₀ + t)) d ρ o = 0 := by
      rintro o ⟨ho, hoN, hoR⟩
      obtain ⟨o1, o2, -⟩ := hO₁ o ho
      have g4 := g3 ht o1
      classical
      let f : ℂ → E := fun s => if o + s • d ∈ Rr α then D (y₀ + t) (o + s • d) else G₀ (φ t (o + s • d))
      have cl : Continuous fun s : ℂ => o + s • d := by fun_prop
      have i1 : ∀ s : ℂ, ‖s‖ ≤ ρ → o + s • d ∈ O := fun s hs => by
        by_cases hse : ‖s‖ ≤ ε
        · exact (g4 s (mem_closedBall_zero_iff.2 hse)).1
        · exact (o2 s ⟨mem_closedBall_zero_iff.2 hs, fun h' => hse (le_of_lt (mem_ball_zero_iff.1 h'))⟩).1
      have i2 : ∀ s : ℂ, ‖s‖ ≤ ρ → o + s • d ∈ Rr α → DifferentiableAt ℂ f s := fun s hs h => by
        have h1 : f =ᶠ[𝓝 s] fun s => D (y₀ + t) (o + s • d) := (cl.continuousAt.eventually ((Rr_open α).mem_nhds h)).mono fun s' h' => ite_eq_left h'
        have h2 : DifferentiableAt ℂ (D (y₀ + t)) (o + s • d) := ((D2 _ hyt).differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds ⟨i1 s hs, h⟩)
        exact (h2.comp s (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => o + s • d) s)).congr_of_eventuallyEq h1
      have i3 : ∀ s : ℂ, ‖s‖ ≤ ρ → ContinuousAt f s := fun s hs => by
        by_cases h : o + s • d ∈ Rr α
        · exact (i2 s hs h).continuousAt
        · have h1 : ‖s‖ < ε := by
            by_contra h1
            exact h (o2 s ⟨mem_closedBall_zero_iff.2 hs, fun h' => h1 (mem_ball_zero_iff.1 h')⟩).2
          have h2 : f =ᶠ[𝓝 s] fun s => G₀ (φ t (o + s • d)) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h1)] with s' hs'
            obtain ⟨k1, k2, k3⟩ := g4 s' (Metric.ball_subset_closedBall hs')
            by_cases h' : o + s' • d ∈ Rr α
            · have k4 := φ3 y₀ hy₀ t hyt _ ⟨k1, h'⟩ k2 (hN'O k3)
              show (if _ then _ else _) = _
              rw [ite_eq_left h', k4.2, hDG _ ⟨k3, k4.1⟩]
            · exact ite_eq_right h'
          obtain ⟨k1, k2, k3⟩ := g4 s (mem_closedBall_zero_iff.2 h1.le)
          have h3 : ContinuousAt (fun s => φ t (o + s • d)) s :=
            ContinuousAt.comp (g := fun p : ℝ × E => φ p.1 p.2) (f := fun s : ℂ => ((t, o + s • d) : ℝ × E)) (φ1.continuousAt (hS.mem_nhds k2)) (by fun_prop)
          exact (ContinuousAt.comp (g := G₀) (f := fun s : ℂ => φ t (o + s • d)) (hG.continuousAt (hN'.mem_nhds k3)) h3).congr h2.symm
      have hfin : {s : ℂ | o + s • d ∉ Rr α}.Countable := by
        refine Set.Countable.mono (s₂ := ⋃ j, {-(α j o) / α j d}) (fun s hs => ?_) (Set.countable_iUnion fun j => Set.countable_singleton _)
        simp only [Rr, mem_ofPred_eq, not_forall, not_not] at hs
        obtain ⟨j, hj⟩ := hs
        rw [map_add, map_smul, smul_eq_mul] at hj
        exact mem_iUnion.2 ⟨j, by rw [mem_singleton_iff, eq_div_iff (hd j)]; linear_combination hj⟩
      have hcau := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable (R := ρ) (c := 0) (w := 0) (f := f) hfin (Metric.mem_ball_self hρ)
        (fun s hs => (i3 s (mem_closedBall_zero_iff.1 hs)).continuousWithinAt) fun s hs => i2 s (mem_ball_zero_iff.1 hs.1).le (not_not.1 hs.2)
      have h0 : f 0 = D (y₀ + t) o := by
        have : o + (0 : ℂ) • d = o := by rw [zero_smul, add_zero]
        show (if _ then _ else _) = _
        rw [this, ite_eq_left hoR]
      rw [h0] at hcau
      rw [← hcau, sub_eq_zero]
      unfold cm
      congr 1
      refine circleIntegral.integral_congr hρ.le fun s hs => ?_
      show _ • (if _ then _ else _) = _
      rw [ite_eq_left ((b2 o hoN).1 s hs).2]
    have hne : (O₁ ∩ (N ∩ Rr α)).Nonempty := by
      obtain ⟨ρ', hρ', k1, k2⟩ := disc α hd c (hO₁o.inter hNo) ⟨hcO₁, Metric.mem_ball_self hη⟩
      have h1 : ‖((ρ' : ℝ) : ℂ)‖ ≤ ρ' := by rw [Complex.norm_real, Real.norm_of_nonneg hρ'.le]
      exact ⟨_, (k1 _ h1).1, (k1 _ h1).2, k2 _ (Complex.ofReal_ne_zero.2 hρ'.ne') h1⟩
    have hq : DifferentiableOn ℂ (fun o => D (y₀ + t) o - cm (D (y₀ + t)) d ρ o) (N ∩ Rr α) :=
      (((D2 _ hyt).differentiableOn one_ne_zero).mono (inter_subset_inter_left _ hNO)).sub (((e1 _ hyt).differentiableOn one_ne_zero).mono inter_subset_left)
    exact fun o ho => sub_eq_zero.1 (hyp_id α hNo (convex_ball _ _) hq hO₁o hne key o ho)
  have h0 : (0 : ℝ) ∈ P := by
    have := (step 0 ⟨le_rfl, hX⟩ O id hO hcO subset_rfl continuousOn_id D3).self_of_nhds
    rw [add_zero] at this
    exact this ⟨le_rfl, hX⟩
  have hcl : IsClosed (P ∩ Icc 0 X) := by
    refine isClosed_of_closure_subset fun y hy => ?_
    have hy' : y ∈ Icc 0 X := isClosed_Icc.closure_subset_iff.2 inter_subset_right hy
    refine ⟨fun o ho => ?_, hy'⟩
    have k1 : ContinuousWithinAt (fun y => D y o - cm (D y) d ρ o) (Icc 0 X) y := by
      refine ContinuousWithinAt.sub ?_ (e2 o ho.1 y hy')
      have h1 : ContinuousOn (fun y => D y o) (Icc 0 X) := D1.comp (f := fun y : ℝ => ((y, o) : ℝ × E)) (by fun_prop) fun y hy => ⟨hy, hNO ho.1, ho.2⟩
      exact h1 y hy'
    have k2 := (k1.mono inter_subset_right).mem_closure (t := {0}) hy fun y' h => sub_eq_zero.2 (h.1 o ho)
    rw [closure_singleton] at k2
    exact sub_eq_zero.1 k2
  have hP : Icc 0 X ⊆ P := hcl.Icc_subset_of_forall_mem_nhdsWithin h0 fun y hy => by
    have hy' : y ∈ Icc 0 X := ⟨hy.2.1, hy.2.2.le⟩
    have h1 := step y hy' N (cm (D y) d ρ) hNo (Metric.mem_ball_self hη) hNO (e1 y hy').continuousOn hy.1
    have h2 : Tendsto (fun y' => y' - y) (𝓝[>] y) (𝓝 0) := by
      have : Tendsto (fun y' => y' - y) (𝓝 y) (𝓝 (y - y)) := (continuous_id.sub continuous_const).tendsto y
      rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
    have h3 : ∀ᶠ y' in 𝓝[>] y, y' ∈ Icc 0 X := by
      filter_upwards [Ioo_mem_nhdsGT hy.2.2] with y' h using ⟨hy.2.1.trans h.1.le, h.2.le⟩
    show ∀ᶠ y' in 𝓝[>] y, y' ∈ P
    filter_upwards [h2.eventually h1, h3] with y' h4 h5
    have := h4 (by rwa [add_sub_cancel])
    rwa [add_sub_cancel] at this
  exact ⟨N, cm (D X) d ρ, hNo, Metric.mem_ball_self hη, hNO, e1 X ⟨hX, le_rfl⟩, fun o ho => (hP ⟨hX, le_rfl⟩ o ho).symm⟩

end Eng

end EXTENDM

end

section

open Topology Filter

namespace EXTENDM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open CLMAXI (rv_emb ev_iff)

section Ch

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "crv" => CLMAXI.rv

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- `c` is a flat chart at `z₀`: on each star `St(A)` the coordinates of `c` and the `Q^A_a` are linear in each other, with real matrices -/
structure FCh (χ : Bicolouring cs) (st : B → B) (m : ℕ) (z₀ : V × V) (c : OpenPartialHomeomorph (V × V) (B → ℂ)) : Prop where
  src : z₀ ∈ c.source
  dn : ∃ T : Finset Cl → B → Cl → ℝ, ∀ z ∈ c.source, ∀ A, z ∈ Stc χ st m A → ∀ i, c z i = ∑ a ∈ A, (T A i a : ℂ) * QU χ st m A z a
  up : ∃ S : Finset Cl → Cl → B → ℝ, ∀ z ∈ c.source, ∀ A, z ∈ Stc χ st m A → ∀ a ∈ A, QU χ st m A z a = ∑ i, (S A a i : ℂ) * c z i

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
/-- a labelled facet at each point -/
theorem lab_ex {A : Finset Cl} {z : V × V} (hz : z ∈ Stc χ st m A) : ∃ D : B → Cl, Function.Injective D ∧ vs D = A := by
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hF⟩ := fcs_ex hM χ hm hst (stc_fac hM χ hm2 hst hz)
  obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hF.clu
  exact ⟨fun i => VIII11M.cl χ st m (x i) (y (x i)), vert_inj hM χ hst hF hx, Finset.coe_injective ((vs_coe _).trans (vert_rng hM χ hst hF hx).symm)⟩

include hM hst hm2 in
theorem stc_ex (z : V × V) : ∃ A, z ∈ Stc χ st m A := by
  obtain ⟨A, B', h⟩ := (MP hM χ hm2 hst).at_ex z
  exact ⟨A, by rw [Stc_eq hM χ hm2 hst]; exact ⟨B', h⟩⟩

include hM hst hm2 in
/-- **the flat chart at a point off the mirrors**, and the period map in this chart is a frame of solutions -/
theorem ch_exD {z₀ : V × V} (hz : ¬ OnMir cs z₀) {D : B → Cl} (hD : Function.Injective D) (hA₀ : z₀ ∈ Stc χ st m (vs D)) : ∃ c, FCh χ st m z₀ c ∧ (∀ z ∈ c.source, z ∈ Stc χ st m (vs D) → ∀ i, c z i = QU χ st m (vs D) z (D i)) ∧ ∀ Φ : Reg cs ≃ₜ Reg cs, IsPerReg cs χ st m Φ → ∀ e, TT Φ 1 e = z₀ → ∃ G, IsFramem cs χ m G (vc cs e.1) ∧ ∀ᶠ e' in 𝓝 e, c (TT Φ 1 e') = G (vc cs e'.1) := by
  classical
  obtain ⟨T, hT, e, e0, e1, e2, e3, -⟩ := (flat4 hM χ hm2 hst hz).2 _ hA₀
  let E : B ≃ vs D := Equiv.ofBijective (fun i => ⟨D i, mem_vs D i⟩) ⟨fun i j h => hD (congrArg Subtype.val h), fun ⟨a, ha⟩ => by obtain ⟨i, rfl⟩ := vs_mem ha; exact ⟨i, rfl⟩⟩
  let H : (vs D → ℂ) ≃ₜ (B → ℂ) := (Homeomorph.piCongrLeft (Y := fun _ => ℂ) E).symm
  have hH : ∀ q i, H q i = q (E i) := fun q i => rfl
  have hsum : ∀ F : Cl → ℂ, ∑ a ∈ vs D, F a = ∑ i, F (D i) := vs_sum hD
  refine ⟨e.transHomeomorph H, ⟨e0, ⟨fun A i a => T A (D i) a, fun z h A hA i => ?_⟩, ?_⟩, fun z h hzD i => e2 z h hzD ⟨D i, mem_vs D i⟩, ?_⟩
  · exact e3 A ((e1 z h).2 A hA) z h hA ⟨D i, mem_vs D i⟩
  · have h1 : ∀ A : Finset Cl, ∃ S : Cl → B → ℝ, ∀ z ∈ e.source, z ∈ Stc χ st m A → ∀ a ∈ A, QU χ st m A z a = ∑ i, (S a i : ℂ) * (e.transHomeomorph H) z i := fun A => by
      by_cases hA : z₀ ∈ Stc χ st m A
      · obtain ⟨-, S, -, -, s1, s2⟩ := hT A hA
        refine ⟨fun a i => S a (D i), fun z h hzA a ha => ?_⟩
        have h2 : ∀ i, (e.transHomeomorph H) z i = ∑ a ∈ A, (T A (D i) a : ℂ) * QU χ st m A z a := fun i => e3 A hA z h hzA ⟨D i, mem_vs D i⟩
        simp only [h2, Finset.mul_sum]
        rw [Finset.sum_comm, Finset.sum_eq_single a]
        · have h3 := s1 a ha
          have h4 := congrArg (fun r : ℝ => (r : ℂ)) h3
          simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_one] at h4
          rw [hsum] at h4
          calc _ = (∑ i, (S a (D i) : ℂ) * (T A (D i) a : ℂ)) * QU χ st m A z a := by rw [h4, one_mul]
            _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
        · intro a₁ ha₁ hne
          have h3 := s2 a ha a₁ ha₁ (Ne.symm hne)
          have h4 := congrArg (fun r : ℝ => (r : ℂ)) h3
          simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero] at h4
          rw [hsum] at h4
          calc _ = (∑ i, (S a (D i) : ℂ) * (T A (D i) a₁ : ℂ)) * QU χ st m A z a₁ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
            _ = 0 := by rw [h4, zero_mul]
        · exact fun h => absurd ha h
      · exact ⟨0, fun z h hzA => absurd ((e1 z h).2 A hzA) hA⟩
    choose S hS using h1
    exact ⟨S, fun z h A hA a ha => hS A z h hA a ha⟩
  · rintro Φ hP e₁ rfl
    obtain ⟨G, g1, g2⟩ := key hM χ hm2 hst hP.2 e₁ 1 hD hA₀ (ch := e) ⟨e0, e2, fun A hA => ⟨T A, fun z h h' => e3 A hA z h h'⟩⟩ e1
    exact ⟨G, g1, g2.mono fun e' h => funext fun i => h.2 i⟩

include hM hst hm2 in
theorem ch_ex {z₀ : V × V} (hz : ¬ OnMir cs z₀) : ∃ c, FCh χ st m z₀ c ∧ ∀ Φ : Reg cs ≃ₜ Reg cs, IsPerReg cs χ st m Φ → ∀ e, TT Φ 1 e = z₀ → ∃ G, IsFramem cs χ m G (vc cs e.1) ∧ ∀ᶠ e' in 𝓝 e, c (TT Φ 1 e') = G (vc cs e'.1) := by
  obtain ⟨A₀, hA₀⟩ := stc_ex hM χ hm2 hst z₀
  obtain ⟨D, hD, rfl⟩ := lab_ex hM χ hm2 hst hA₀
  obtain ⟨c, h1, -, h2⟩ := ch_exD hM χ hm2 hst hz hD hA₀
  exact ⟨c, h1, h2⟩

/-- **gluing in a chart**: a continuous map of `V_ℂ^reg` to the fan that has in the chart `c` at each point one of finitely many holomorphic values has one of them for each coordinate -/
theorem glr {ι : Type*} [Finite ι] {e : Reg cs} {F : Reg cs → V × V} (hF : Continuous F) {c : OpenPartialHomeomorph (V × V) (B → ℂ)} (hc : F e ∈ c.source) {f : ι → (B → ℂ) → B → ℂ} (hf : ∀ i, AnalyticAt ℂ (f i) (vc cs e.1))
    (h : ∀ᶠ e' in 𝓝 e, ∃ i, c (F e') = f i (vc cs e'.1)) : ∃ k : B → ι, ∀ᶠ e' in 𝓝 e, ∀ j, c (F e') j = f (k j) (vc cs e'.1) j := by
  have h1 : ∀ᶠ e' in 𝓝 e, F e' ∈ c.source := hF.continuousAt.eventually (c.open_source.mem_nhds hc)
  obtain ⟨r, hr, hb⟩ := ball_of (h.and h1)
  obtain ⟨r1, hr1, hb1⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 fun i => (hf i).eventually_analyticAt)
  set r2 := min r r1
  have hr2 : 0 < r2 := lt_min hr hr1
  have hre := rv_emb (cs := cs)
  have : Nonempty (Reg cs) := ⟨e⟩
  let κ : (B → ℂ) → Reg cs := Function.invFun (crv cs)
  have hκ : ∀ e' : Reg cs, κ (crv cs e') = e' := Function.leftInverse_invFun hre.injective
  have h2 : ∀ j, ∃ i, ∀ v ∈ Metric.ball (vc cs e.1) r2, c (F (κ v)) j = f i v j := fun j => by
    refine glue_one (F := fun v => c (F (κ v)) j) (f := fun i v => f i v j) Metric.isOpen_ball (convex_ball _ _) ⟨_, Metric.mem_ball_self hr2⟩ (fun v hv => ?_) (fun i v hv => ?_) fun v hv => ?_
    · obtain ⟨e', rfl, -, h3⟩ := hb v (Metric.ball_subset_ball (min_le_left _ _) hv)
      refine ContinuousAt.continuousWithinAt ?_
      rw [← hre.continuousAt_iff]
      have : (fun v => c (F (κ v)) j) ∘ crv cs = fun e' => c (F e') j := by funext e'; show c (F (κ _)) j = _; rw [hκ]
      rw [this]
      exact (continuous_apply j).continuousAt.comp ((c.continuousAt h3).comp hF.continuousAt)
    · exact analyticAt_pi_iff.1 (hb1 v (Metric.ball_subset_ball (min_le_right _ _) hv) i) j
    · obtain ⟨e', rfl, ⟨i, h3⟩, -⟩ := hb v (Metric.ball_subset_ball (min_le_left _ _) hv)
      exact ⟨i, by show c (F (κ _)) j = _; rw [hκ]; exact congrFun h3 j⟩
  choose k hk using h2
  refine ⟨k, ?_⟩
  filter_upwards [hre.continuous.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr2))] with e' he j
  have := hk j _ he
  rwa [hκ] at this

/-- a rule for a map `σ` of the fan at the points near `z₂`: in the charts of the stars `σ` is one of finitely many affine maps -/
def Aff (χ : Bicolouring cs) (st : B → B) (m : ℕ) (σ : V × V → V × V) (z₂ : V × V) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (A A₁ : ι → Finset Cl) (K : ι → Cl → Cl → ℂ) (k : ι → Cl → ℂ), ∀ᶠ z in 𝓝 z₂, ∃ p, z ∈ Stc χ st m (A p) ∧ σ z ∈ Stc χ st m (A₁ p) ∧ ∀ a₁ ∈ A₁ p, QU χ st m (A₁ p) (σ z) a₁ = ∑ a ∈ A p, K p a₁ a * QU χ st m (A p) z a + k p a₁

/-- the affine rule in two flat charts, after the period map -/
theorem aff_ch {σ : V × V → V × V} (hσ : Continuous σ) {Φ : Reg cs ≃ₜ Reg cs} {e : Reg cs} (ha : Aff χ st m σ (TT Φ 1 e)) {c₁ c₂ : OpenPartialHomeomorph (V × V) (B → ℂ)} (h1 : FCh χ st m (σ (TT Φ 1 e)) c₁) (h2 : FCh χ st m (TT Φ 1 e) c₂)
    {G : (B → ℂ) → B → ℂ} (hG : AnalyticAt ℂ G (vc cs e.1)) (hG2 : ∀ᶠ e' in 𝓝 e, c₂ (TT Φ 1 e') = G (vc cs e'.1)) :
    ∃ (L : Matrix B B ℂ) (b : B → ℂ), ∀ᶠ e' in 𝓝 e, c₁ (σ (TT Φ 1 e')) = L.mulVec (G (vc cs e'.1)) + b := by
  obtain ⟨ι, hι, A, A₁, K, k, hK⟩ := ha
  obtain ⟨T, hT⟩ := h1.dn
  obtain ⟨S, hS⟩ := h2.up
  let L : ι → Matrix B B ℂ := fun p i j => ∑ a₁ ∈ A₁ p, (T (A₁ p) i a₁ : ℂ) * ∑ a ∈ A p, K p a₁ a * (S (A p) a j : ℂ)
  let b : ι → B → ℂ := fun p i => ∑ a₁ ∈ A₁ p, (T (A₁ p) i a₁ : ℂ) * k p a₁
  have hc := (TT_emb (cs := cs) Φ 1).continuous
  have h3 := glr (cs := cs) (F := fun e' => σ (TT Φ 1 e')) (hσ.comp hc) h1.src (f := fun p v => (L p).mulVec (G v) + b p) (fun p => by
      refine AnalyticAt.add ?_ analyticAt_const
      exact AnalyticAt.pi fun i => Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticAt_pi_iff.1 hG j)) (by
    filter_upwards [hG2, hc.continuousAt.eventually hK, hc.continuousAt.eventually (c₂.open_source.mem_nhds h2.src), (hσ.comp hc).continuousAt.eventually (c₁.open_source.mem_nhds h1.src)] with e' g1 ⟨p, g2, g3, g4⟩ g5 g6
    refine ⟨p, funext fun i => ?_⟩
    refine (hT _ g6 (A₁ p) g3 i).trans ?_
    rw [← g1]
    show _ = ∑ j, (∑ a₁ ∈ A₁ p, (T (A₁ p) i a₁ : ℂ) * ∑ a ∈ A p, K p a₁ a * (S (A p) a j : ℂ)) * c₂ (TT Φ 1 e') j + ∑ a₁ ∈ A₁ p, (T (A₁ p) i a₁ : ℂ) * k p a₁
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a₁ ha₁ => ?_
    show (T (A₁ p) i a₁ : ℂ) * QU χ st m (A₁ p) (σ (TT Φ 1 e')) a₁ = _
    rw [g4 a₁ ha₁, mul_add]
    congr 1
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hS _ g5 (A p) g2 a ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring)
  obtain ⟨q, hq⟩ := h3
  exact ⟨fun i j => L (q i) i j, fun i => b (q i) i, hq.mono fun e' h => funext fun i => h i⟩

include hM hst hm2 in
theorem tr_at {z : V × V} {v : Cl} {y : ℝ} (h0 : 0 < psiV χ st m z v) (hy : 0 < psiV χ st m z v + y) {A A' : Finset Cl} (h : (MP hM χ hm2 hst).At z A A') :
    psiV χ st m (z + y • VIII11M.rv χ m false v) = (fun i => psiV χ st m z i + if i = v then y else 0) ∧ phiV χ st m (z + y • VIII11M.rv χ m false v) = phiV χ st m z ∧ (MP hM χ hm2 hst).At (z + y • VIII11M.rv χ m false v) A A' := by
  have hv : v ∈ A := by by_contra hv; exact h0.ne' (h.2.1 v hv)
  have h1 : psiV χ st m (z + y • VIII11M.rv χ m false v) = (fun i => psiV χ st m z i + if i = v then y else 0) ∧ phiV χ st m (z + y • VIII11M.rv χ m false v) = phiV χ st m z := by
    refine (MP hM χ hm2 hst).uni h.1 _ _ (fun i => ?_) ((MP hM χ hm2 hst).phi0 z) (fun i hi => ?_) h.2.2 _ ?_
    · split_ifs with hi
      · rw [hi]; exact hy.le
      · rw [add_zero]; exact (MP hM χ hm2 hst).psi0 z i
    · rw [show psiV χ st m z i = 0 from h.2.1 i hi, ite_eq_right fun e : i = v => hi (e ▸ hv), add_zero]
    · simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', ite_eq_left hv]
      conv_lhs => rw [h.eq]
      exact add_right_comm _ _ _
  refine ⟨h1.1, h1.2, h.1, fun i hi => ?_, fun i hi => ?_⟩
  · show psiV χ st m _ i = 0
    rw [h1.1]; show psiV χ st m z i + _ = 0
    rw [show psiV χ st m z i = 0 from h.2.1 i hi, ite_eq_right fun e : i = v => hi (e ▸ hv), add_zero]
  · show phiV χ st m _ i = 0
    rw [h1.2]; exact h.2.2 i hi

include hM hst hm2 in
theorem tr_psi {z : V × V} {v : Cl} {y : ℝ} (h0 : 0 < psiV χ st m z v) (hy : 0 < psiV χ st m z v + y) :
    psiV χ st m (z + y • VIII11M.rv χ m false v) = (fun i => psiV χ st m z i + if i = v then y else 0) ∧ phiV χ st m (z + y • VIII11M.rv χ m false v) = phiV χ st m z := by
  obtain ⟨A, A', h⟩ := (MP hM χ hm2 hst).at_ex z
  exact ⟨(tr_at hM χ hm2 hst h0 hy h).1, (tr_at hM χ hm2 hst h0 hy h).2.1⟩

include hM hst hm2 in
theorem tr_stc {z : V × V} {v : Cl} {y : ℝ} (h0 : 0 < psiV χ st m z v) (hy : 0 < psiV χ st m z v + y) {A : Finset Cl} (h : z ∈ Stc χ st m A) :
    z + y • VIII11M.rv χ m false v ∈ Stc χ st m A ∧ ∀ a, QU χ st m A (z + y • VIII11M.rv χ m false v) a = QU χ st m A z a + if a = v then (y : ℂ) else 0 := by
  obtain ⟨p1, p2⟩ := tr_psi hM χ hm2 hst h0 hy
  constructor
  · rw [Stc_eq hM χ hm2 hst] at h ⊢
    obtain ⟨A', h⟩ := h
    exact ⟨A', (tr_at hM χ hm2 hst h0 hy h).2.2⟩
  · intro a
    unfold QU
    rw [p1, p2]
    by_cases h : a = v
    · simp only [ite_eq_left h]; push_cast; ring
    · simp only [ite_eq_right h, add_zero]

theorem tr_back (z : V × V) (v : Cl) (y : ℝ) : z + y • VIII11M.rv χ m false v + (-y) • VIII11M.rv χ m false v = z := by
  have h : ∀ r : V × V, z + y • r + (-y) • r = z := fun r => by ext <;> simp
  exact h _

include hM hst hm2 in
theorem tr_mir1 {z : V × V} {v : Cl} {y : ℝ} (h0 : 0 < psiV χ st m z v) (hy : 0 < psiV χ st m z v + y) (h : OnMir cs z) : OnMir cs (z + y • VIII11M.rv χ m false v) := by
  have h5 := (flat3 hM χ hm2 hst).2.2.2.2.1
  obtain ⟨A, hA, a, ha, h1, h2⟩ := (h5 z).1 h
  have hav : a ≠ v := fun e => h0.ne' (e ▸ h1)
  obtain ⟨g1, g2⟩ := tr_stc hM χ hm2 hst h0 hy hA
  refine (h5 _).2 ⟨A, g1, a, ha, ?_, ?_⟩
  · rw [(tr_psi hM χ hm2 hst h0 hy).1]; show psiV χ st m z a + _ = 0; rw [h1, ite_eq_right hav, add_zero]
  · rw [g2, ite_eq_right hav, add_zero, h2]

include hM hst hm2 in
/-- a translation along a ray of the cones at `z` keeps the mirrors -/
theorem tr_mir {z : V × V} {v : Cl} {y : ℝ} (h0 : 0 < psiV χ st m z v) (hy : 0 < psiV χ st m z v + y) : OnMir cs (z + y • VIII11M.rv χ m false v) ↔ OnMir cs z := by
  refine ⟨fun h => ?_, tr_mir1 hM χ hm2 hst h0 hy⟩
  have h1 : psiV χ st m (z + y • VIII11M.rv χ m false v) v = psiV χ st m z v + y := by rw [(tr_psi hM χ hm2 hst h0 hy).1]; simp
  have := tr_mir1 hM χ hm2 hst (y := -y) (by rw [h1]; exact hy) (by rw [h1]; linarith) h
  rwa [tr_back] at this

include hM hst hm2 in
theorem aff_tr {z : V × V} {v : Cl} {y : ℝ} (h0 : 0 < psiV χ st m z v) (hy : 0 < psiV χ st m z v + y) : Aff χ st m (fun z => z + y • VIII11M.rv χ m false v) z := by
  classical
  have hm : 1 ≤ m := by omega
  refine ⟨Fs χ st m, inferInstance, fun p => p.1, fun p => p.1, fun _ a₁ a => if a₁ = a then 1 else 0, fun _ a₁ => if a₁ = v then (y : ℂ) else 0, ?_⟩
  have hc := ((flat2 hM χ hm2 hst).2.1 v).1
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h0), (hc.add continuous_const).continuousAt.eventually (lt_mem_nhds hy)] with z' g1 g2
  obtain ⟨A, hA⟩ := stc_ex hM χ hm2 hst z'
  obtain ⟨g3, g4⟩ := tr_stc hM χ hm2 hst g1 g2 hA
  refine ⟨⟨A, (mem_Fs hM χ hm hst).2 (stc_fac hM χ hm2 hst hA)⟩, hA, g3, fun a₁ ha₁ => ?_⟩
  show QU χ st m A _ a₁ = _
  rw [g4]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, ite_eq_left ha₁]

include hM hst hm2 in
theorem aff_dil {s : ℝ} (hs : 0 < s) (z : V × V) : Aff χ st m (fun z => s • z) z := by
  classical
  have hm : 1 ≤ m := by omega
  refine ⟨Fs χ st m, inferInstance, fun p => p.1, fun p => p.1, fun _ a₁ a => if a₁ = a then (s : ℂ) else 0, fun _ _ => 0, Eventually.of_forall fun z' => ?_⟩
  obtain ⟨A, hA⟩ := stc_ex hM χ hm2 hst z'
  obtain ⟨g3, g4⟩ := (flat5 hM χ hm2 hst).2.1 s hs.le z' A hA
  refine ⟨⟨A, (mem_Fs hM χ hm hst).2 (stc_fac hM χ hm2 hst hA)⟩, hA, g3, fun a₁ ha₁ => ?_⟩
  show QU χ st m A _ a₁ = _
  rw [g4 a₁ ha₁]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, ite_eq_left ha₁, add_zero]

include hM hst hm2 in
/-- the second chart is linear in the first chart on each cone -/
theorem QL_lin {z : V × V} {A A' : Finset Cl} (h : (MP hM χ hm2 hst).At z A A') {b : Cl} (hb : b ∈ A') : QL χ st m A' z b = ∑ a ∈ A, (hV χ st m (A' : Set Cl) b a : ℂ) * QU χ st m A z a := by
  have h1 := ((flat2 hM χ hm2 hst).2.2.1 A A' h.1 z ((tau_iff hM χ hm2 hst h.1 z).2 h)).2.2.2.2.2
  rw [Finset.sum_congr rfl fun a ha => by rw [h1 a ha, Finset.mul_sum], Finset.sum_comm, Finset.sum_eq_single b]
  · have h2 := (MP hM χ hm2 hst).HG h.1 b hb b hb
    rw [ite_eq_left rfl] at h2
    have h3 := congrArg (fun r : ℝ => (r : ℂ)) h2
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_one] at h3
    calc _ = (∑ a ∈ A, (hV χ st m (A' : Set Cl) b a : ℂ) * (gV χ st m (A : Set Cl) a b : ℂ)) * QL χ st m A' z b := by
          rw [show (∑ a ∈ A, (hV χ st m (A' : Set Cl) b a : ℂ) * (gV χ st m (A : Set Cl) a b : ℂ)) = 1 from h3, one_mul]
      _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
  · intro b' hb' hne
    have h2 := (MP hM χ hm2 hst).HG h.1 b hb b' hb'
    rw [ite_eq_right (Ne.symm hne)] at h2
    have h3 := congrArg (fun r : ℝ => (r : ℂ)) h2
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero] at h3
    calc _ = (∑ a ∈ A, (hV χ st m (A' : Set Cl) b a : ℂ) * (gV χ st m (A : Set Cl) a b' : ℂ)) * QL χ st m A' z b' := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
      _ = 0 := by rw [show (∑ a ∈ A, (hV χ st m (A' : Set Cl) b a : ℂ) * (gV χ st m (A : Set Cl) a b' : ℂ)) = 0 from h3, zero_mul]
  · exact fun h => absurd hb h

include hM hst hm2 in
theorem aff_ze (z : V × V) : Aff χ st m (ze χ m) z := by
  classical
  have hm : 1 ≤ m := by omega
  refine ⟨Fs χ st m × Fs χ st m, inferInstance, fun p => p.1.1, fun p => img (Rm χ st) p.2.1, fun p a₁ a => if h : ∃ b ∈ p.2.1, Rm χ st b = a₁ then -Complex.I * (hV χ st m (p.2.1 : Set Cl) h.choose a : ℂ) else 0, fun _ _ => 0, Eventually.of_forall fun z' => ?_⟩
  obtain ⟨A, A', h⟩ := (MP hM χ hm2 hst).at_ex z'
  have h1 : z' ∈ Stc χ st m A := by rw [Stc_eq hM χ hm2 hst]; exact ⟨A', h⟩
  have h2 : z' ∈ Std χ st m A' := ⟨A, h.1, (tau_iff hM χ hm2 hst h.1 z').2 h⟩
  obtain ⟨g3, g4⟩ := (flat5 hM χ hm2 hst).2.2.1 z' A' h2
  refine ⟨⟨⟨A, (mem_Fs hM χ hm hst).2 h.1.1⟩, ⟨A', (mem_Fs hM χ hm hst).2 h.1.2.1⟩⟩, h1, g3, fun a₁ ha₁ => ?_⟩
  have h3 : ∃ b ∈ A', Rm χ st b = a₁ := by
    have ha₁' : a₁ ∈ img (Rm χ st) A' := ha₁
    rw [img_eq] at ha₁'; exact Finset.mem_image.1 ha₁'
  show QU χ st m (img (Rm χ st) A') (ze χ m z') a₁ = ∑ a ∈ A, (if h : ∃ b ∈ A', Rm χ st b = a₁ then -Complex.I * (hV χ st m (A' : Set Cl) h.choose a : ℂ) else 0) * QU χ st m A z' a + 0
  rw [Finset.sum_congr rfl fun a _ => by rw [dite_eq_left h3]]
  obtain ⟨k1, k2⟩ := h3.choose_spec
  conv_lhs => rw [← k2]
  rw [g4 _ k1, QL_lin hM χ hm2 hst h k1, Finset.mul_sum, add_zero]
  exact Finset.sum_congr rfl fun a _ => by ring

end Ch

end EXTENDM

end

section

open Topology Filter

namespace EXTENDM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open CLMAXI (rv_emb ev_iff)

section Sym

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "crv" => CLMAXI.rv

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- the multiple `e^τ e` of a regular point -/
noncomputable def ex (τ : ℂ) (e : Reg cs) : Reg cs := ⟨mv cs τ e.1, reg_mv cs e.2⟩

theorem ex_rv (τ : ℂ) (e : Reg cs) : crv cs (ex τ e) = Complex.exp τ • crv cs e := vc_mv cs τ e.1

theorem ex_add (s t : ℂ) (e : Reg cs) : ex (s + t) e = ex s (ex t e) := Subtype.ext (mv_add cs s t e.1)

theorem ex_zero (e : Reg cs) : ex 0 e = e := Subtype.ext (mv_zero cs e.1)

theorem ex_cont : Continuous fun p : ℂ × Reg cs => ex p.1 p.2 := by
  have h := (rv_emb (cs := cs)).isInducing
  refine h.continuous_iff.2 ?_
  have : crv cs ∘ (fun p : ℂ × Reg cs => ex p.1 p.2) = fun p => Complex.exp p.1 • crv cs p.2 := funext fun p => ex_rv p.1 p.2
  rw [this]
  exact (Complex.continuous_exp.comp continuous_fst).smul (h.continuous.comp continuous_snd)

theorem ex_cont1 (e : Reg cs) : Continuous fun τ : ℂ => ex τ e := ex_cont.comp (continuous_id.prodMk continuous_const)

theorem ex_cont2 (τ : ℂ) : Continuous fun e : Reg cs => ex τ e := ex_cont.comp (continuous_const.prodMk continuous_id)

/-- `κ = (m h + 2)/2` -/
noncomputable def ka (χ : Bicolouring cs) (m : ℕ) : ℝ := ((m : ℝ) * (χ.order : ℝ) + 2) / 2

theorem ka_pos (χ : Bicolouring cs) (m : ℕ) : 0 < ka χ m := by unfold ka; positivity

variable {χ : Bicolouring cs} {m : ℕ}

/-- a solution is homogeneous of the degree `κ` -/
theorem hom_c {f : (B → ℂ) → ℂ} {z₁ : B → ℂ} (h : SOLM.IsSolm cs χ m f z₁) : ∀ᶠ τ : ℂ in 𝓝 0, f (Complex.exp τ • z₁) = Complex.exp (ka χ m * τ) * f z₁ := by
  have hkc : (ka χ m : ℂ) = ((m : ℂ) * (χ.order : ℂ) + 2) / 2 := by unfold ka; push_cast; rfl
  let γ : ℂ → B → ℂ := fun τ => Complex.exp τ • z₁
  have hγ : Continuous γ := by fun_prop
  have h0 : γ 0 = z₁ := by simp [γ]
  have h1 : ∀ᶠ z in 𝓝 z₁, DifferentiableAt ℂ f z ∧ fderiv ℂ f z z = (ka χ m : ℂ) * f z := by
    filter_upwards [h.1.eventually_analyticAt, h.2] with z a1 a2
    exact ⟨a1.differentiableAt, by rw [hkc]; exact a2.2⟩
  have h2 : ∀ᶠ τ in 𝓝 (0 : ℂ), DifferentiableAt ℂ f (γ τ) ∧ fderiv ℂ f (γ τ) (γ τ) = (ka χ m : ℂ) * f (γ τ) := by
    have := hγ.tendsto 0; rw [h0] at this; exact this.eventually h1
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  let H : ℂ → ℂ := fun τ => Complex.exp (-(ka χ m * τ)) * f (γ τ)
  have hd : ∀ τ ∈ Metric.ball (0 : ℂ) δ, HasDerivAt H 0 τ := fun τ hτ => by
    obtain ⟨d1, d2⟩ := h3 τ hτ
    have e1 : HasDerivAt (fun τ : ℂ => Complex.exp (-(ka χ m * τ))) (Complex.exp (-(ka χ m * τ)) * (-(ka χ m * 1))) τ := (((hasDerivAt_id τ).const_mul (ka χ m : ℂ)).neg).cexp
    have e3 : HasDerivAt γ (Complex.exp τ • z₁) τ := (Complex.hasDerivAt_exp τ).smul_const z₁
    have e4 : HasDerivAt (fun τ => f (γ τ)) (fderiv ℂ f (γ τ) (γ τ)) τ := d1.hasFDerivAt.comp_hasDerivAt τ e3
    rw [d2] at e4
    have e6 := e1.mul e4
    have e7 : Complex.exp (-(ka χ m * τ)) * (-(ka χ m * 1)) * f (γ τ) + Complex.exp (-(ka χ m * τ)) * ((ka χ m : ℂ) * f (γ τ)) = 0 := by ring
    rw [e7] at e6; exact e6
  have h4 : ∀ τ ∈ Metric.ball (0 : ℂ) δ, H τ = H 0 := fun τ hτ => Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) δ).isPreconnected (fun τ hτ => (hd τ hτ).differentiableAt.differentiableWithinAt) (fun τ hτ => (hd τ hτ).deriv) hτ (Metric.mem_ball_self hδ)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with τ hτ
  have h5 : H τ = H 0 := h4 τ hτ
  have h6 : H 0 = f z₁ := by show Complex.exp (-(ka χ m * 0)) * f (γ 0) = _; rw [h0]; simp
  rw [h6] at h5
  rw [← h5]
  show f (γ τ) = _ * (Complex.exp (-(ka χ m * τ)) * f (γ τ))
  rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

variable (hM : F16.IsIrreducible M) (χ) (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

theorem TT_off (Φ : Reg cs ≃ₜ Reg cs) (e : Reg cs) : ¬ OnMir cs (TT Φ 1 e) := (rm cs ((1 : W) • Φ e)).2

variable {Φ : Reg cs ≃ₜ Reg cs} (hP : IsPerReg cs χ st m Φ)

include hM hst hm2 hP in
/-- near each regular point the period map carries the multiplication by `e^τ` to the multiplication by `e^(κτ)` in the flat chart -/
theorem loc_hom (e : Reg cs) : ∃ c, FCh χ st m (TT Φ 1 e) c ∧ ∀ᶠ τ in 𝓝 (0 : ℂ), TT Φ 1 (ex τ e) ∈ c.source ∧ c (TT Φ 1 (ex τ e)) = Complex.exp (ka χ m * τ) • c (TT Φ 1 e) := by
  obtain ⟨c, h1, h2⟩ := ch_ex hM χ hm2 hst (TT_off Φ e)
  obtain ⟨G, g1, g2⟩ := h2 Φ hP e rfl
  refine ⟨c, h1, ?_⟩
  have ht : Tendsto (fun τ : ℂ => ex τ e) (𝓝 0) (𝓝 e) := by
    have := (ex_cont1 e).tendsto 0; rwa [ex_zero] at this
  have hs := ((TT_emb (cs := cs) Φ 1).continuous.continuousAt (x := e)).eventually (c.open_source.mem_nhds h1.src)
  filter_upwards [ht.eventually g2, ht.eventually hs, eventually_all.2 fun i => hom_c (g1.1 i)] with τ k1 k2 k3
  refine ⟨k2, k1.trans ?_⟩
  rw [show vc cs (ex τ e).1 = Complex.exp τ • vc cs e.1 from vc_mv cs τ e.1, g2.self_of_nhds]
  exact funext fun i => k3 i

include hM hst hm2 in
theorem FCh.dil {z₀ : V × V} {c : OpenPartialHomeomorph (V × V) (B → ℂ)} (h : FCh χ st m z₀ c) {z : V × V} (hz : z ∈ c.source) {s : ℝ} (hs : 0 ≤ s) (hz' : s • z ∈ c.source) : c (s • z) = (s : ℂ) • c z := by
  obtain ⟨T, hT⟩ := h.dn
  obtain ⟨A, hA⟩ := stc_ex hM χ hm2 hst z
  obtain ⟨g3, g4⟩ := (flat5 hM χ hm2 hst).2.1 s hs z A hA
  funext i
  rw [hT _ hz' A g3 i, Pi.smul_apply, hT _ hz A hA i, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [g4 a ha]; ring

include hM hst hm2 hP in
/-- **DILATION**: `Φ(e^t e) = e^(κt) Φ(e)` for real `t` -/
theorem dil (e : Reg cs) (t : ℝ) : TT Φ 1 (ex t e) = Real.exp (ka χ m * t) • TT Φ 1 e := by
  have hTc := (TT_emb (cs := cs) Φ 1).continuous
  let S : Set ℝ := {t | TT Φ 1 (ex t e) = Real.exp (ka χ m * t) • TT Φ 1 e}
  have hR : Continuous fun t : ℝ => Real.exp (ka χ m * t) • TT Φ 1 e := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const
  have hC : IsClosed S := isClosed_eq (hTc.comp ((ex_cont1 e).comp Complex.continuous_ofReal)) hR
  have hO : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    obtain ⟨c, h1, h2⟩ := loc_hom χ hM hm2 hst hP (ex t₀ e)
    have k1 : Tendsto (fun t : ℝ => ((t - t₀ : ℝ) : ℂ)) (𝓝 t₀) (𝓝 0) := by
      have : Continuous fun t : ℝ => ((t - t₀ : ℝ) : ℂ) := by fun_prop
      have := this.tendsto t₀; simpa using this
    have k2 : ∀ᶠ t in 𝓝 t₀, Real.exp (ka χ m * t) • TT Φ 1 e ∈ c.source := hR.continuousAt.eventually (c.open_source.mem_nhds (by
      have : Real.exp (ka χ m * t₀) • TT Φ 1 e = TT Φ 1 (ex t₀ e) := ht₀.symm
      show Real.exp (ka χ m * t₀) • TT Φ 1 e ∈ c.source
      rw [this]; exact h1.src))
    filter_upwards [k1.eventually h2, k2] with t ⟨k3, k4⟩ k5
    have k6 : ex ((t - t₀ : ℝ) : ℂ) (ex t₀ e) = ex t e := by rw [← ex_add]; congr 1; push_cast; ring
    have k7 : Real.exp (ka χ m * t) • TT Φ 1 e = Real.exp (ka χ m * (t - t₀)) • TT Φ 1 (ex t₀ e) := by
      have : TT Φ 1 (ex t₀ e) = Real.exp (ka χ m * t₀) • TT Φ 1 e := ht₀
      rw [this, smul_smul, ← Real.exp_add]; congr 2; ring
    rw [k6] at k3 k4
    rw [k7] at k5
    show TT Φ 1 (ex t e) = _
    rw [k7]
    refine c.injOn k3 k5 (k4.trans ?_)
    rw [h1.dil χ hM hm2 hst h1.src (Real.exp_pos _).le k5]
    congr 1; push_cast; rfl
  have h : S = Set.univ := IsClopen.eq_univ ⟨hC, hO⟩ ⟨0, by show TT Φ 1 (ex ((0 : ℝ) : ℂ) e) = _; rw [Complex.ofReal_zero, ex_zero, mul_zero, Real.exp_zero, one_smul]⟩
  exact (h ▸ Set.mem_univ t : t ∈ S)

include hM hst hm2 in
/-- the points of the cone of `ρ_1(A)`: the rotation goes through `cone(A, A)` to `ζ z` -/
theorem rot_z {A : Finset Cl} (hA : A ∈ (MP hM χ hm2 hst).F) {z : V × V} (h1 : ∀ i, i ∉ A → psiV χ st m z i = 0) (h2 : phiV χ st m z = 0) {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) :
    psiV χ st m (c • z + s • ze χ m z) = (fun i => c * psiV χ st m z i) ∧ c • z + s • ze χ m z ∈ Stc χ st m A ∧ ∀ a ∈ A, QU χ st m A (c • z + s • ze χ m z) a = (c + s * Complex.I) * psiV χ st m z a := by
  have hl := (MP hM χ hm2 hst).self hA
  have hVx : ∀ a ∈ A, a ∈ Vtx χ st m := fun a ha => fcs_vtx χ hl.1 (Finset.mem_coe.2 ha)
  have hz : (MP hM χ hm2 hst).At z A A := ⟨hl, h1, fun i _ => congrFun h2 i⟩
  have he : z = ∑ a ∈ A, psiV χ st m z a • VIII11M.rv χ m false a := by
    have := hz.eq
    rw [Finset.sum_eq_zero (s := A) (f := fun b => (MP hM χ hm2 hst).phi z b • (MP hM χ hm2 hst).r2 b) fun b _ => by rw [show (MP hM χ hm2 hst).phi z b = 0 from congrFun h2 b, zero_smul], add_zero] at this
    exact this
  have hze : ze χ m z = ∑ a ∈ A, psiV χ st m z a • VIII11M.rv χ m true a := by
    conv_lhs => rw [he]
    rw [map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul]; congr 1; exact ze_1 χ (hVx a ha)
  have hu := (MP hM χ hm2 hst).uni hl (fun i => c * psiV χ st m z i) (fun i => s * psiV χ st m z i) (fun i => mul_nonneg hc ((MP hM χ hm2 hst).psi0 z i)) (fun i => mul_nonneg hs ((MP hM χ hm2 hst).psi0 z i))
    (fun i hi => by rw [h1 i hi, mul_zero]) (fun i hi => by rw [h1 i hi, mul_zero]) (c • z + s • ze χ m z) (by
      have e1 : c • z = ∑ a ∈ A, (c * psiV χ st m z a) • VIII11M.rv χ m false a := by
        conv_lhs => rw [he]
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ => smul_smul _ _ _
      have e2 : s • ze χ m z = ∑ a ∈ A, (s * psiV χ st m z a) • VIII11M.rv χ m true a := by
        rw [hze, Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ => smul_smul _ _ _
      rw [e1, e2]; rfl)
  have hat : (MP hM χ hm2 hst).At (c • z + s • ze χ m z) A A := ⟨hl, fun i hi => by rw [hu.1]; show c * psiV χ st m z i = 0; rw [h1 i hi, mul_zero], fun i hi => by rw [hu.2]; show s * psiV χ st m z i = 0; rw [h1 i hi, mul_zero]⟩
  refine ⟨hu.1, by rw [Stc_eq hM χ hm2 hst]; exact ⟨A, hat⟩, fun a ha => ?_⟩
  rw [QU_eq hM χ hm2 hst, PM.QA, PM.im_eq hat, hu.1, hu.2, Finset.sum_congr rfl fun b hb => by rw [(MP hM χ hm2 hst).gs hA a ha b hb]]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, ite_eq_left ha]
  push_cast; ring

include hM hst hm2 hP in
/-- on the cone of `ρ_1(A)` the period map carries the multiplication by `ζ` to the multiplication by `ζ` -/
theorem rot_slice {A : Finset Cl} (hA : A ∈ (MP hM χ hm2 hst).F) (e : Reg cs) (h1 : ∀ i, i ∉ A → psiV χ st m (TT Φ 1 e) i = 0) (h2 : phiV χ st m (TT Φ 1 e) = 0) :
    TT Φ 1 (ex (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) e) = ze χ m (TT Φ 1 e) := by
  have hTc := (TT_emb (cs := cs) Φ 1).continuous
  have hk := (ka_pos χ m).ne'
  have hkc : (ka χ m : ℂ) ≠ 0 := by exact_mod_cast hk
  set z := TT Φ 1 e with hz
  let q : ℝ → ℂ := fun θ => ((θ / ka χ m : ℝ) : ℂ) * Complex.I
  have hq : Continuous q := by fun_prop
  let r : ℝ → V × V := fun θ => Real.cos θ • z + Real.sin θ • ze χ m z
  have hr : Continuous r := (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  let S : Set ℝ := {θ | TT Φ 1 (ex (q θ) e) = r θ}
  have hC : IsClosed S := isClosed_eq (hTc.comp ((ex_cont1 e).comp hq)) hr
  have h0 : (0 : ℝ) ∈ S := by
    show TT Φ 1 (ex (((0 / ka χ m : ℝ) : ℂ) * Complex.I) e) = Real.cos 0 • z + Real.sin 0 • ze χ m z
    rw [zero_div, Complex.ofReal_zero, zero_mul, ex_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
  have hI : Set.Icc 0 (Real.pi / 2) ⊆ S := (hC.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin h0 fun θ₀ ⟨hθ, hθ0, hθ1⟩ => by
    have hθ' : TT Φ 1 (ex (q θ₀) e) = r θ₀ := hθ
    obtain ⟨c, g1, g2⟩ := loc_hom χ hM hm2 hst hP (ex (q θ₀) e)
    have k1 : Tendsto (fun θ : ℝ => q (θ - θ₀)) (𝓝 θ₀) (𝓝 0) := by
      have : Continuous fun θ : ℝ => q (θ - θ₀) := by fun_prop
      have := this.tendsto θ₀; simpa [q] using this
    have k2 : ∀ᶠ θ in 𝓝 θ₀, r θ ∈ c.source := hr.continuousAt.eventually (c.open_source.mem_nhds (by rw [← hθ']; exact g1.src))
    have k3 : ∀ᶠ θ in 𝓝[>] θ₀, θ ∈ Set.Ioo θ₀ (Real.pi / 2) := Ioo_mem_nhdsGT hθ1
    filter_upwards [mem_nhdsWithin_of_mem_nhds (k1.eventually g2), mem_nhdsWithin_of_mem_nhds k2, k3] with θ ⟨k4, k5⟩ k6 k7
    have e1 : ex (q (θ - θ₀)) (ex (q θ₀) e) = ex (q θ) e := by rw [← ex_add]; congr 1; simp only [q]; push_cast; ring
    rw [e1] at k4 k5
    show TT Φ 1 (ex (q θ) e) = r θ
    refine c.injOn k4 k6 (k5.trans ?_)
    obtain ⟨T, hT⟩ := g1.dn
    have hf : ∀ θ ∈ Set.Icc 0 (Real.pi / 2), r θ ∈ c.source → ∀ i, c (r θ) i = Complex.exp (θ * Complex.I) * ∑ a ∈ A, (T A i a : ℂ) * psiV χ st m z a := fun θ hθ hs i => by
      obtain ⟨-, j1, j2⟩ := rot_z χ hM hm2 hst hA h1 h2 (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩) (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))
      rw [hT _ hs A j1 i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [j2 a ha, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
    funext i
    rw [hθ', Pi.smul_apply, hf θ₀ ⟨hθ0, hθ1.le⟩ (by rw [← hθ']; exact g1.src) i, hf θ ⟨hθ0.trans k7.1.le, k7.2.le⟩ k6 i, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [q]; push_cast; field_simp; ring
  have h3 : TT Φ 1 (ex (q (Real.pi / 2)) e) = r (Real.pi / 2) := hI ⟨by positivity, le_rfl⟩
  have h4 : q (Real.pi / 2) = ((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I := by
    simp only [q]; congr 2; unfold ka; field_simp
  rw [h4] at h3
  rw [h3]
  show Real.cos (Real.pi / 2) • z + Real.sin (Real.pi / 2) • ze χ m z = _
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add]

theorem TT_surj {z : V × V} (hz : ¬ OnMir cs z) : ∃ e, TT Φ 1 e = z := by
  refine ⟨Φ.symm ((rm cs).symm ⟨z, hz⟩), ?_⟩
  unfold ENDN.TT
  rw [one_smul, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

/-- the seed of the identity theorem at a point that is real in some holomorphic coordinates -/
theorem seed_w {X : Type*} [TopologicalSpace X] [T2Space X] {F₁ F₂ : Reg cs → X} (c1 : Continuous F₁) (c2 : Continuous F₂) {e : Reg cs} {H : OpenPartialHomeomorph (B → ℂ) (B → ℂ)} (hH : vc cs e.1 ∈ H.source)
    (hHa : AnalyticAt ℂ H (vc cs e.1)) (hHs : AnalyticAt ℂ H.symm (H (vc cs e.1))) {x : B → ℝ} (hx : H (vc cs e.1) = rc x) (hR : ∀ᶠ e' in 𝓝 e, (∃ y, H (vc cs e'.1) = rc y) → F₁ e' = F₂ e')
    (h : ∃ (c : OpenPartialHomeomorph X (B → ℂ)) (G₁ G₂ : (B → ℂ) → B → ℂ), F₁ e ∈ c.source ∧ AnalyticAt ℂ G₁ (vc cs e.1) ∧ AnalyticAt ℂ G₂ (vc cs e.1) ∧ (∀ᶠ e' in 𝓝 e, c (F₁ e') = G₁ (vc cs e'.1)) ∧ ∀ᶠ e' in 𝓝 e, c (F₂ e') = G₂ (vc cs e'.1)) :
    ∀ᶠ e' in 𝓝 e, F₁ e' = F₂ e' := by
  obtain ⟨c, G₁, G₂, h2, a1, a2, h3, h4⟩ := h
  have h1 : F₁ e = F₂ e := hR.self_of_nhds ⟨x, hx⟩
  have hs : H.symm (H (vc cs e.1)) = vc cs e.1 := H.left_inv hH
  obtain ⟨r, hr, hb⟩ := ball_of (h3.and (h4.and hR))
  have hrc : Continuous (rc : (B → ℝ) → B → ℂ) := by unfold rc; fun_prop
  have h5 : ∀ i, ∀ᶠ w in 𝓝 (H (vc cs e.1)), G₁ (H.symm w) i - G₂ (H.symm w) i = 0 := fun i => by
    have b1 : AnalyticAt ℂ (fun w => G₁ (H.symm w) i - G₂ (H.symm w) i) (H (vc cs e.1)) := by
      refine AnalyticAt.sub ?_ ?_
      · exact analyticAt_pi_iff.1 (AnalyticAt.comp (g := G₁) (by rw [hs]; exact a1) hHs) i
      · exact analyticAt_pi_iff.1 (AnalyticAt.comp (g := G₂) (by rw [hs]; exact a2) hHs) i
    have b2 : ∀ᶠ w in 𝓝 (H (vc cs e.1)), H.symm w ∈ Metric.ball (vc cs e.1) r ∧ w ∈ H.target := by
      refine Filter.Eventually.and (hHs.continuousAt.eventually (by rw [hs]; exact Metric.ball_mem_nhds _ hr)) (H.open_target.mem_nhds (H.map_source hH))
    rw [hx] at b1 b2 ⊢
    refine real_id b1 ?_
    filter_upwards [hrc.continuousAt.eventually b2] with y ⟨hy, hy'⟩
    obtain ⟨e', i1, i2, i3, i4⟩ := hb _ hy
    have i1' : vc cs e'.1 = H.symm (rc y) := i1
    have h7 : H (vc cs e'.1) = rc y := by rw [i1']; exact H.right_inv hy'
    have h8 := i2.symm.trans ((congrArg c (i4 ⟨y, h7⟩)).trans i3)
    rw [i1'] at h8
    exact sub_eq_zero.2 (congrFun h8 i)
  have h6 : ∀ᶠ e' in 𝓝 e, ∀ i, G₁ (crv cs e') i - G₂ (crv cs e') i = 0 := by
    refine (ev_iff (p := fun z => ∀ i, G₁ z i - G₂ z i = 0)).2 ?_
    filter_upwards [hHa.continuousAt.eventually (eventually_all.2 h5), H.open_source.mem_nhds hH] with z j1 j2 i
    have := j1 i
    rwa [H.left_inv j2] at this
  filter_upwards [h3, h4, h6, c1.continuousAt.eventually (c.open_source.mem_nhds h2), c2.continuousAt.eventually (c.open_source.mem_nhds (h1 ▸ h2))] with e' i1 i2 i3 i4 i5
  exact c.injOn i4 i5 (i1.trans ((funext fun i => sub_eq_zero.1 (i3 i)).trans i2.symm))

theorem frame_symm {G : (B → ℂ) → B → ℂ} {z₀ : B → ℂ} (h : IsFramem cs χ m G z₀) : ∃ H : OpenPartialHomeomorph (B → ℂ) (B → ℂ), z₀ ∈ H.source ∧ (∀ z, H z = G z) ∧ AnalyticAt ℂ H.symm (G z₀) := by
  obtain ⟨H, h1, h2, h3⟩ := frame_loc h
  exact ⟨H, h1, h2, h3.analyticAt⟩

include hM hst hm2 in
/-- a point of `St(A)` with real coordinates `Q^A` is in the cone of `ρ_1(A)` -/
theorem phi_zero {A : Finset Cl} {z : V × V} (hz : z ∈ Stc χ st m A) (h : ∀ a ∈ A, (QU χ st m A z a).im = 0) : phiV χ st m z = 0 := by
  rw [Stc_eq hM χ hm2 hst] at hz
  obtain ⟨A', hz⟩ := hz
  funext b
  by_cases hb : b ∈ A'
  · have h1 : ∀ a ∈ A, ∑ b ∈ A', (MP hM χ hm2 hst).g A a b * (MP hM χ hm2 hst).phi z b = 0 := fun a ha => by
      rw [← PM.im_eq hz]
      have := h a ha
      rwa [QU_im hM χ hm2 hst] at this
    have h2 : ∑ a ∈ A, (MP hM χ hm2 hst).h A' b a * ∑ b' ∈ A', (MP hM χ hm2 hst).g A a b' * (MP hM χ hm2 hst).phi z b' = 0 := Finset.sum_eq_zero fun a ha => by rw [h1 a ha, mul_zero]
    simp only [Finset.mul_sum] at h2
    rw [Finset.sum_comm] at h2
    have h3 : ∀ b' ∈ A', ∑ a ∈ A, (MP hM χ hm2 hst).h A' b a * ((MP hM χ hm2 hst).g A a b' * (MP hM χ hm2 hst).phi z b') = if b = b' then (MP hM χ hm2 hst).phi z b' else 0 := fun b' hb' => by
      rw [show (if b = b' then (MP hM χ hm2 hst).phi z b' else 0) = (if b = b' then 1 else 0) * (MP hM χ hm2 hst).phi z b' by split_ifs <;> simp, ← (MP hM χ hm2 hst).HG hz.1 b hb b' hb', Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [Finset.sum_congr rfl h3, Finset.sum_ite_eq, ite_eq_left hb] at h2
    exact h2
  · exact hz.2.2 b hb

theorem ze_cont : Continuous (ze χ m) := LinearMap.continuous_of_finiteDimensional _

include hM hst hm2 hP in
/-- **THE MULTIPLICATION BY `ζ`**: `Φ(ζ e) = ζ Φ(e)` on `V_ℂ^reg` -/
theorem ze_comm (e : Reg cs) : TT Φ 1 (ex (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) e) = ze χ m (TT Φ 1 e) := by
  set q : ℂ := ((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I with hq
  have hTc := (TT_emb (cs := cs) Φ 1).continuous
  have c1 : Continuous fun e => TT Φ 1 (ex q e) := hTc.comp (ex_cont2 q)
  have c2 : Continuous fun e => ze χ m (TT Φ 1 e) := (ze_cont χ).comp hTc
  have dat : ∀ e, TT Φ 1 (ex q e) = ze χ m (TT Φ 1 e) → ∃ (c : OpenPartialHomeomorph (V × V) (B → ℂ)) (G₁ G₂ : (B → ℂ) → B → ℂ), TT Φ 1 (ex q e) ∈ c.source ∧ AnalyticAt ℂ G₁ (vc cs e.1) ∧ AnalyticAt ℂ G₂ (vc cs e.1) ∧
      (∀ᶠ e' in 𝓝 e, c (TT Φ 1 (ex q e')) = G₁ (vc cs e'.1)) ∧ ∀ᶠ e' in 𝓝 e, c (ze χ m (TT Φ 1 e')) = G₂ (vc cs e'.1) := fun e he => by
    obtain ⟨c, h1, h2⟩ := ch_ex hM χ hm2 hst (TT_off Φ (ex q e))
    obtain ⟨G, g1, g2⟩ := h2 Φ hP _ rfl
    obtain ⟨c', h1', h2'⟩ := ch_ex hM χ hm2 hst (TT_off Φ e)
    obtain ⟨G', g1', g2'⟩ := h2' Φ hP _ rfl
    obtain ⟨L, b, hL⟩ := aff_ch χ (ze_cont χ) (aff_ze hM χ hm2 hst _) (by rw [← he]; exact h1) h1' (frame_an g1') g2'
    refine ⟨c, fun v => G (Complex.exp q • v), fun v => L.mulVec (G' v) + b, h1.src, ?_, ?_, ?_, hL⟩
    · refine AnalyticAt.comp (g := G) (f := fun v : B → ℂ => Complex.exp q • v) ?_ (AnalyticAt.pi fun i => analyticAt_const.mul (analyticAt_pi_iff.1 analyticAt_id i))
      show AnalyticAt ℂ G (Complex.exp q • vc cs e.1)
      rw [← vc_mv]; exact frame_an g1
    · refine AnalyticAt.add ?_ analyticAt_const
      exact AnalyticAt.pi fun i => Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticAt_pi_iff.1 (frame_an g1') j)
    · filter_upwards [(ex_cont2 q).continuousAt.eventually g2] with e' h
      rw [h, show vc cs (ex q e').1 = Complex.exp q • vc cs e'.1 from vc_mv cs q e'.1]
  obtain ⟨A, A', hA, -⟩ := (MP hM χ hm2 hst).at_ex 0
  have hAF := ((MP hM χ hm2 hst).lkF hA).1
  have hl := (MP hM χ hm2 hst).self hAF
  set z₀ : V × V := ∑ a ∈ A, (1 : ℝ) • VIII11M.rv χ m false a with hz₀
  have hu := (MP hM χ hm2 hst).uni hl (fun i => if i ∈ A then 1 else 0) (fun _ => 0) (fun i => by split_ifs <;> norm_num) (fun _ => le_rfl) (fun i hi => ite_eq_right hi) (fun _ _ => rfl) z₀ (by
    rw [Finset.sum_eq_zero (s := A) (f := fun b => (0 : ℝ) • (MP hM χ hm2 hst).r2 b) fun b _ => zero_smul _ _, add_zero, hz₀]
    exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left ha]; rfl)
  have u1 : psiV χ st m z₀ = fun i => if i ∈ A then 1 else 0 := hu.1
  have u2 : phiV χ st m z₀ = fun _ => 0 := hu.2
  have hpos : ∀ a ∈ A, 0 < psiV χ st m z₀ a := fun a ha => by rw [u1]; simp [ha]
  have hoff : ¬ OnMir cs z₀ := off_int hM χ hm2 hst hl.1 hpos
  have hat : (MP hM χ hm2 hst).At z₀ A A := ⟨hl, fun i hi => by rw [hu.1]; exact ite_eq_right hi, fun i _ => by rw [hu.2]⟩
  have hst0 : z₀ ∈ Stc χ st m A := by rw [Stc_eq hM χ hm2 hst]; exact ⟨A, hat⟩
  have hnear : ∀ᶠ z in 𝓝 z₀, z ∈ Stc χ st m A := by
    filter_upwards [PM.near (P := MP hM χ hm2 hst) (fun i => ((flat2 hM χ hm2 hst).2.1 i).1) (fun i => ((flat2 hM χ hm2 hst).2.1 i).2) z₀] with z hz
    obtain ⟨A₁, B₁, h1⟩ := (MP hM χ hm2 hst).at_ex z
    have h2 := hz A₁ B₁ h1
    have h3 : A ⊆ A₁ := fun a ha => by by_contra h; exact (hpos a ha).ne' (h2.2.1 a h)
    have h4 : A = A₁ := Finset.eq_of_subset_of_card_le h3 (by rw [(MP hM χ hm2 hst).cd hAF, (MP hM χ hm2 hst).cd ((MP hM χ hm2 hst).lkF h1.1).1])
    rw [Stc_eq hM χ hm2 hst, h4]; exact ⟨B₁, h1⟩
  obtain ⟨D, hD, hDA⟩ := lab_ex hM χ hm2 hst hst0
  obtain ⟨c, h1, h2, h3⟩ := ch_exD hM χ hm2 hst hoff hD (by rw [hDA]; exact hst0)
  obtain ⟨e₀, he₀⟩ := TT_surj (Φ := Φ) hoff
  obtain ⟨G, g1, g2⟩ := h3 Φ hP e₀ he₀
  obtain ⟨H, k1, k2, k3⟩ := frame_symm χ g1
  have hTe : Tendsto (TT Φ 1) (𝓝 e₀) (𝓝 z₀) := by rw [← he₀]; exact hTc.continuousAt
  have hsl : ∀ᶠ e' in 𝓝 e₀, (∃ y, H (vc cs e'.1) = rc y) → TT Φ 1 (ex q e') = ze χ m (TT Φ 1 e') := by
    filter_upwards [g2, hTe.eventually hnear, hTe.eventually (c.open_source.mem_nhds h1.src)] with e' j1 j2 j3 ⟨y, hy⟩
    rw [k2, ← j1] at hy
    refine rot_slice χ hM hm2 hst hP hAF e' (fun i hi => ?_) (phi_zero χ hM hm2 hst j2 fun a ha => ?_)
    · obtain ⟨A₁, h5, h6⟩ := j2
      exact ((flat2 hM χ hm2 hst).2.2.1 A A₁ h5 _ h6).1 i hi
    · rw [← hDA] at ha
      obtain ⟨i, rfl⟩ := vs_mem ha
      have := congrFun hy i
      rw [h2 _ j3 (by rw [hDA]; exact j2) i, hDA] at this
      rw [this]; exact Complex.ofReal_im _
  have hx : H (vc cs e₀.1) = rc fun _ => 1 := by
    rw [k2, ← g2.self_of_nhds, he₀]
    funext i
    have hDi : D i ∈ A := by rw [← hDA]; exact mem_vs D i
    rw [h2 _ h1.src (by rw [hDA]; exact hst0) i, hDA, QU_eq hM χ hm2 hst, PM.QA, PM.im_eq hat, hu.1, hu.2]
    simp [hDi, rc]
  have hsd := seed_w c1 c2 k1 (by have : (H : (B → ℂ) → B → ℂ) = G := funext k2; rw [this]; exact frame_an g1) (by rw [k2]; exact k3) hx hsl (dat e₀ (hsl.self_of_nhds ⟨_, hx⟩))
  exact ident c1 c2 dat hsd e

open CLBOUND (CJ CJ_CJ) in
/-- the conjugate of a holomorphic function in the conjugate variable is holomorphic -/
theorem conj_an {f : (B → ℂ) → ℂ} {v : B → ℂ} (hf : AnalyticAt ℂ f (CJ B v)) : AnalyticAt ℂ (fun z => (starRingEnd ℂ) (f (CJ B z))) v := by
  obtain ⟨p, r, h⟩ := hf
  have hn : ∀ z : B → ℂ, ‖CJ B z‖ = ‖z‖ := fun z => by
    have h1 : ∀ z : B → ℂ, ‖CJ B z‖ ≤ ‖z‖ := fun z => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      show ‖(starRingEnd ℂ) (z i)‖ ≤ _
      rw [Complex.norm_conj]; exact norm_le_pi_norm z i
    exact le_antisymm (h1 z) (by have := h1 (CJ B z); rwa [CJ_CJ] at this)
  let q : FormalMultilinearSeries ℂ (B → ℂ) ℂ := fun n =>
    { toFun := fun x => (starRingEnd ℂ) (p n fun i => CJ B (x i))
      map_update_add' := fun x i a b => by
        have h1 : ∀ c, (fun j => CJ B (Function.update x i c j)) = Function.update (fun j => CJ B (x j)) i (CJ B c) := fun c => by
          funext j; by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        rw [h1, h1, h1, map_add, (p n).map_update_add, map_add]
      map_update_smul' := fun x i a b => by
        have h1 : ∀ c, (fun j => CJ B (Function.update x i c j)) = Function.update (fun j => CJ B (x j)) i (CJ B c) := fun c => by
          funext j; by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        have h2 : CJ B (a • b) = (starRingEnd ℂ) a • CJ B b := funext fun j => map_mul (starRingEnd ℂ) a (b j)
        rw [h1, h1, h2, (p n).map_update_smul, smul_eq_mul, map_mul, Complex.conj_conj, smul_eq_mul]
      cont := Complex.continuous_conj.comp ((p n).cont.comp (continuous_pi fun i => (CJ B).continuous.comp (continuous_apply i))) }
  have hq : ∀ n x, q n x = (starRingEnd ℂ) (p n fun i => CJ B (x i)) := fun n x => rfl
  refine ⟨q, r, ?_, h.r_pos, fun {y} hy => ?_⟩
  · refine h.r_le.trans (FormalMultilinearSeries.radius_le_of_le fun n => ?_)
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun x => ?_
    rw [hq, Complex.norm_conj]
    refine ((p n).le_opNorm _).trans (le_of_eq ?_)
    simp only [hn]
  · have h1 := h.hasSum (y := CJ B y) (by
      rw [Metric.mem_eball, edist_zero_right] at hy ⊢
      rwa [← ofReal_norm, hn, ofReal_norm])
    have h2 := h1.map (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj
    rw [← map_add] at h2
    exact h2

theorem cj_vc (e : VC cs) : vc cs (CLHALF.cj cs e) = CLBOUND.CJ B (vc cs e) := by
  obtain ⟨u, rfl⟩ := (toVC cs).surjective e
  unfold CLHALF.cj; rw [LinearEquiv.symm_apply_apply]
  funext i
  show ((u.1 i : ℝ) : ℂ) + (((-u.2) i : ℝ) : ℂ) * Complex.I = (starRingEnd ℂ) (((u.1 i : ℝ) : ℂ) + ((u.2 i : ℝ) : ℂ) * Complex.I)
  simp

theorem cj_reg {e : VC cs} (he : e ∈ Reg cs) : CLHALF.cj cs e ∈ Reg cs := by
  have h1 : CLBOUND.CJ B (vc cs e) ∈ CLFLOW.Rg cs := fun b hb h => by
    rw [CLBOUND.pr_conj] at h
    exact (CLFLOW.Rg_iff cs).2 ⟨⟨e, he⟩, rfl⟩ b hb ((map_eq_zero _).1 h)
  obtain ⟨e1, h2⟩ := (CLFLOW.Rg_iff cs).1 h1
  rw [← cj_vc] at h2
  rw [← vc_inj cs h2]; exact e1.2

/-- the complex conjugate of a regular point -/
noncomputable def cjR (e : Reg cs) : Reg cs := ⟨CLHALF.cj cs e.1, cj_reg e.2⟩

theorem cjR_vc (e : Reg cs) : vc cs (cjR e).1 = CLBOUND.CJ B (vc cs e.1) := cj_vc e.1

theorem cjR_cjR (e : Reg cs) : cjR (cjR e) = e := Subtype.ext (vc_inj cs (by rw [cjR_vc, cjR_vc, CLBOUND.CJ_CJ]))

theorem cjR_cont : Continuous (cjR : Reg cs → Reg cs) := by
  have h := (rv_emb (cs := cs)).isInducing
  refine h.continuous_iff.2 ?_
  have : crv cs ∘ (cjR : Reg cs → Reg cs) = fun e => CLBOUND.CJ B (crv cs e) := funext fun e => cjR_vc e
  rw [this]; exact (CLBOUND.CJ B).continuous.comp h.continuous

theorem cjL_cont : Continuous (cjL B) := LinearMap.continuous_of_finiteDimensional _

include hM hst hm2 hP in
/-- **THE COMPLEX CONJUGATION**: if `Φ` carries the chamber into the chamber, `Φ(conj e) = conj Φ(e)` on `V_ℂ^reg`; here `h0` gives one real point near which `Φ` is real -/
theorem cj_comm {e₀ : Reg cs} (h0 : ∀ᶠ e in 𝓝 e₀, cjR e = e → cjL B (TT Φ 1 e) = TT Φ 1 e) (h00 : e₀.1.2 = 0) (e : Reg cs) : TT Φ 1 e = cjL B (TT Φ 1 (cjR e)) := by
  classical
  have hm : 1 ≤ m := by omega
  have hTc := (TT_emb (cs := cs) Φ 1).continuous
  have c2 : Continuous fun e => cjL B (TT Φ 1 (cjR e)) := cjL_cont.comp (hTc.comp cjR_cont)
  have dat : ∀ e, TT Φ 1 e = cjL B (TT Φ 1 (cjR e)) → ∃ (c : OpenPartialHomeomorph (V × V) (B → ℂ)) (G₁ G₂ : (B → ℂ) → B → ℂ), TT Φ 1 e ∈ c.source ∧ AnalyticAt ℂ G₁ (vc cs e.1) ∧ AnalyticAt ℂ G₂ (vc cs e.1) ∧
      (∀ᶠ e' in 𝓝 e, c (TT Φ 1 e') = G₁ (vc cs e'.1)) ∧ ∀ᶠ e' in 𝓝 e, c (cjL B (TT Φ 1 (cjR e'))) = G₂ (vc cs e'.1) := fun e he => by
    obtain ⟨c, h1, h2⟩ := ch_ex hM χ hm2 hst (TT_off Φ e)
    obtain ⟨G, g1, g2⟩ := h2 Φ hP _ rfl
    obtain ⟨c', h1', h2'⟩ := ch_ex hM χ hm2 hst (TT_off Φ (cjR e))
    obtain ⟨G', g1', g2'⟩ := h2' Φ hP _ rfl
    obtain ⟨T, hT⟩ := h1.dn
    obtain ⟨S, hS⟩ := h1'.up
    let nb : Finset Cl → Cl → Cl := fun A a₁ => if h : ∃ a ∈ A, S1 a = a₁ then h.choose else a₁
    let L : Fs χ st m → B → B → ℂ := fun p i j => ∑ a₁ ∈ img S1 p.1, (T (img S1 p.1) i a₁ : ℂ) * (S p.1 (nb p.1 a₁) j : ℂ)
    let f : Fs χ st m → (B → ℂ) → B → ℂ := fun p v i => ∑ j, L p i j * (starRingEnd ℂ) (G' (CLBOUND.CJ B v) j)
    have hc := h1.src
    have hs' : ∀ᶠ e' in 𝓝 e, TT Φ 1 (cjR e') ∈ c'.source := (hTc.comp cjR_cont).continuousAt.eventually (c'.open_source.mem_nhds h1'.src)
    have hs : ∀ᶠ e' in 𝓝 e, cjL B (TT Φ 1 (cjR e')) ∈ c.source := c2.continuousAt.eventually (c.open_source.mem_nhds (by show cjL B (TT Φ 1 (cjR e)) ∈ c.source; rw [← he]; exact h1.src))
    have hf : ∀ p, AnalyticAt ℂ (f p) (vc cs e.1) := fun p => AnalyticAt.pi fun i => Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (conj_an (f := fun v => G' v j) (by
      rw [← cjR_vc]; exact analyticAt_pi_iff.1 (frame_an g1') j))
    obtain ⟨k, hk⟩ := glr (cs := cs) (F := fun e' => cjL B (TT Φ 1 (cjR e'))) c2 (c := c) (by show cjL B (TT Φ 1 (cjR e)) ∈ _; rw [← he]; exact h1.src) hf (by
      filter_upwards [hs, hs', (cjR_cont (cs := cs)).continuousAt.eventually g2'] with e' j1 j2 j3
      obtain ⟨A, hA⟩ := stc_ex hM χ hm2 hst (TT Φ 1 (cjR e'))
      obtain ⟨j4, j5⟩ := (flat5 hM χ hm2 hst).2.2.2 _ A hA
      refine ⟨⟨A, (mem_Fs hM χ hm hst).2 (stc_fac hM χ hm2 hst hA)⟩, funext fun i => ?_⟩
      rw [hT _ j1 _ j4 i]
      show _ = ∑ j, (∑ a₁ ∈ img S1 A, (T (img S1 A) i a₁ : ℂ) * (S A (nb A a₁) j : ℂ)) * (starRingEnd ℂ) (G' (CLBOUND.CJ B (vc cs e'.1)) j)
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ ha₁ => ?_
      have h3 : ∃ a ∈ A, S1 a = a₁ := by rw [img_eq] at ha₁; exact Finset.mem_image.1 ha₁
      have h4 : nb A a₁ = h3.choose := dite_eq_left h3
      obtain ⟨q1, q2⟩ := h3.choose_spec
      rw [h4]
      conv_lhs => rw [← q2]
      rw [j5 _ q1, hS _ j2 A hA _ q1, map_sum, q2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, Complex.conj_ofReal, j3, cjR_vc, mul_assoc])
    refine ⟨c, G, fun v i => f (k i) v i, h1.src, frame_an g1, AnalyticAt.pi fun i => analyticAt_pi_iff.1 (hf (k i)) i, g2, hk.mono fun e' h => funext fun i => h i⟩
  have hR : ∀ e : Reg cs, e.1.2 = 0 → cjR e = e := fun e he => Subtype.ext (vc_inj cs (by
    rw [cjR_vc]; funext i
    show (starRingEnd ℂ) (vc cs e.1 i) = vc cs e.1 i
    rw [show vc cs e.1 = rc e.1.1 by funext i; unfold vc cx rc; rw [he]; simp]
    exact Complex.conj_ofReal _))
  have h3 : ∀ᶠ e in 𝓝 e₀, e.1.2 = 0 → TT Φ 1 e = cjL B (TT Φ 1 (cjR e)) := h0.mono fun e h he => by rw [hR e he, h (hR e he)]
  exact ident hTc c2 dat (seed hTc c2 h00 h3 (dat e₀ (h3.self_of_nhds h00))) e

end Sym

end EXTENDM

end

section

open Topology Filter

namespace EXTENDM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open CLMAXI (rv_emb ev_iff)

section Gd

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "crv" => CLMAXI.rv

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- the root forms, one for each label -/
noncomputable def al (cs : CoxeterSystem M W) (u : Lbl cs) : (B → ℂ) →L[ℂ] ℂ := pr M u.1

theorem reg_Rr {z : B → ℂ} : z ∈ Rr (al cs) ↔ ∃ e : Reg cs, vc cs e.1 = z := by
  constructor
  · intro h
    refine (CLFLOW.Rg_iff cs).1 fun b hb => h ⟨b, (F16.CpfApi.mem_aPos cs b).2 (Or.inl ?_)⟩
    exact (CLHREAL.mem_PR cs).1 hb
  · rintro ⟨e, rfl⟩ u
    rcases (F16.CpfApi.mem_aPos cs u.1).1 u.2 with h | ⟨i, hi⟩
    · exact pr_ne cs h.1 e.2
    · have h1 : pr M (simpleRoot i) (vc cs e.1) ≠ 0 := pr_ne cs ⟨1, i, by rw [map_one]; rfl⟩ e.2
      intro h2
      apply h1
      have h3 : pr M (u.1) (vc cs e.1) = 0 := h2
      rw [hi, CLHREAL.pr_neg] at h3
      exact neg_eq_zero.1 h3

/-- the reflection of a label -/
theorem mirr (u : Lbl cs) : ∃ t : W, ∀ x : VC cs, t • x = x ↔ al cs u (vc cs x) = 0 := by
  have h0 : ∃ g : W, ∃ i, u.1 = ρ cs g (simpleRoot i) ∨ u.1 = -ρ cs g (simpleRoot i) := by
    rcases (F16.CpfApi.mem_aPos cs u.1).1 u.2 with h | ⟨i, hi⟩
    · obtain ⟨g, i, h⟩ := h.1; exact ⟨g, i, Or.inl h.symm⟩
    · exact ⟨1, i, Or.inr (by rw [map_one, hi]; rfl)⟩
  obtain ⟨g, i, hu⟩ := h0
  have hpr : ∀ x : VC cs, al cs u (vc cs x) = 0 ↔ pr M (ρ cs g (simpleRoot i)) (vc cs x) = 0 := fun x => by
    unfold al
    rcases hu with h | h
    · rw [h]
    · rw [h, CLHREAL.pr_neg, neg_eq_zero]
  have key : ∀ y : V, ρ cs (g * cs.simple i * g⁻¹) y = y ↔ F16.CoxeterMatrix.geometricForm M (ρ cs g (simpleRoot i)) y = 0 := fun y => by
    have h3 : F16.CoxeterMatrix.geometricForm M (ρ cs g (simpleRoot i)) y = F16.CoxeterMatrix.geometricForm M (simpleRoot i) (ρ cs g⁻¹ y) := by
      rw [← F16.Glue.geometricForm_geometricRepresentation cs g (simpleRoot i) (ρ cs g⁻¹ y), ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, map_one]; rfl
    have h4 : ρ cs (g * cs.simple i * g⁻¹) y = y ↔ ρ cs (cs.simple i) (ρ cs g⁻¹ y) = ρ cs g⁻¹ y := by
      constructor
      · intro h
        have := congrArg (ρ cs g⁻¹) h
        rwa [← F16.Glue.geometricRepresentation_mul_apply, mul_assoc, inv_mul_cancel_left, F16.Glue.geometricRepresentation_mul_apply] at this
      · intro h
        rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, h, ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, map_one]; rfl
    rw [h4, h3, F16.Glue.geometricRepresentation_simple, F16.Glue.geometricReflection_apply]
    constructor
    · intro h
      generalize (F16.CoxeterMatrix.geometricForm M (simpleRoot i)) (ρ cs g⁻¹ y) = k at h
      have h5 := sub_eq_self.1 h
      have h6 : (simpleRoot i : V) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
      rcases smul_eq_zero.1 h5 with h7 | h7
      · linarith
      · exact absurd h7 h6
    · intro h; rw [h]; simp
  refine ⟨g * cs.simple i * g⁻¹, fun x => ?_⟩
  rw [hpr]
  obtain ⟨v, rfl⟩ := (toVC cs).surjective x
  rw [smul_toVC, pr_vc, (toVC cs).injective.eq_iff]
  constructor
  · intro h
    have h1 := (key v.1).1 (congrArg Prod.fst h)
    have h2 := (key v.2).1 (congrArg Prod.snd h)
    rw [h1, h2]; simp
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    exact Prod.ext ((key _).2 h1) ((key _).2 h2)

/-- `V × V` and `ℂ^B` are one space -/
noncomputable def mc (cs : CoxeterSystem M W) : (V × V) ≃ₜ (B → ℂ) := (tv cs).trans (vcH cs)

theorem mc_apply (z : V × V) : mc cs z = vc cs (toVC cs z) := rfl

theorem off_iff {z : V × V} : ¬ OnMir cs z ↔ mc cs z ∈ Rr (al cs) := by
  have h := reg_mir (cs := cs) (toVC cs z)
  rw [LinearEquiv.symm_apply_apply] at h
  rw [h, reg_Rr]
  constructor
  · exact fun h => ⟨⟨_, h⟩, rfl⟩
  · rintro ⟨e, he⟩; rw [← vc_inj cs (show vc cs e.1 = vc cs (toVC cs z) from he)]; exact e.2

/-- there is a regular point in the chamber -/
theorem ch_ne (hM : F16.IsIrreducible M) (χ : Bicolouring cs) : ∃ e : Reg cs, InCh cs e.1 := by
  let L : (B → ℂ) →ₗ[ℂ] (B → ℂ) := LinearMap.pi fun i => (pr M (simpleRoot i)).toLinearMap
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    exact CLFLOW.pr_inj cs hM χ fun i => congrFun hz i
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.1 hL) fun _ => 1
  have h1 : ∀ i, pr M (simpleRoot i) (rc fun i => (z i).re) = 1 := fun i => by
    have h2 := congrArg Complex.re (congrFun hz i)
    have h3 : (L z i).re = ∑ k, F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot k) * (z k).re := by
      show (pr M (simpleRoot i) z).re = _
      rw [pr_apply, Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [Complex.re_ofReal_mul]
    rw [h3, Complex.one_re] at h2
    rw [pr_apply, ← Complex.ofReal_one, ← h2]
    push_cast; rfl
  have h2 : (rc fun i => (z i).re) ∈ CLFLOW.Rg cs := fun b hb => by
    obtain ⟨h3, h4⟩ := (CLHREAL.mem_PR cs).1 hb
    rw [CLHREAL.pr_sum]
    simp only [h1, mul_one]
    rw [← Complex.ofReal_sum]
    refine Complex.ofReal_ne_zero.2 (ne_of_gt ?_)
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => h4 i) fun h => ?_
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h4 i).1 h.symm
    have h6 : b = 0 := Finsupp.ext fun i => h5 i (Finset.mem_univ i)
    rw [h6] at h3
    obtain ⟨g, i, h7⟩ := h3
    have h8 : (simpleRoot i : V) = 0 := by
      have := congrArg (ρ cs g⁻¹) h7
      rwa [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel, map_one, map_zero] at this
    exact Finsupp.single_ne_zero.2 one_ne_zero h8
  obtain ⟨e, he⟩ := (CLFLOW.Rg_iff cs).1 h2
  refine ⟨e, funext fun i => ?_, fun j => by rw [he, h1]; norm_num⟩
  have := congrArg Complex.im (congrFun he i)
  unfold vc cx rc at this
  simpa using this

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs)

include hM χ in
/-- the regular points are dense in `ℂ^B` -/
theorem Rr_dense : Dense (Rr (al cs)) := by
  intro c
  obtain ⟨e, -⟩ := ch_ne hM χ
  rw [mem_closure_iff]
  intro O hO hc
  obtain ⟨r, hr, h1, h2⟩ := disc (al cs) (reg_Rr.2 ⟨e, rfl⟩) c hO hc
  have h3 : ‖((r : ℝ) : ℂ)‖ ≤ r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  exact ⟨_, h1 _ h3, h2 _ (Complex.ofReal_ne_zero.2 hr.ne') h3⟩

include hM χ in
theorem off_dense : Dense {z : V × V | ¬ OnMir cs z} := by
  have h := (Rr_dense hM χ).preimage (mc cs).isOpenMap
  have h2 : {z : V × V | ¬ OnMir cs z} = mc cs ⁻¹' Rr (al cs) := Set.ext fun z => off_iff
  rw [h2]; exact h

/-- near the point `z` of the fan the inverse of `Φ` extends to a local homeomorphism to `V_ℂ` -/
def Good (Φ : Reg cs ≃ₜ Reg cs) (z : V × V) : Prop := ∃ T : OpenPartialHomeomorph (V × V) (VC cs), z ∈ T.source ∧ ∀ e : Reg cs, TT Φ 1 e ∈ T.source → T (TT Φ 1 e) = e.1

theorem Good.near {Φ : Reg cs ≃ₜ Reg cs} {z : V × V} (h : Good Φ z) : ∀ᶠ z' in 𝓝 z, Good Φ z' := by
  obtain ⟨T, h1, h2⟩ := h
  exact eventually_of_mem (T.open_source.mem_nhds h1) fun z' hz' => ⟨T, hz', h2⟩

/-- the transport of the good points by a symmetry -/
theorem Good.tr {Φ : Reg cs ≃ₜ Reg cs} {z : V × V} (h : Good Φ z) (S : V × V ≃ₜ V × V) (S' : VC cs ≃ₜ VC cs) (R : Reg cs → Reg cs) (hR : Function.Surjective R) (h1 : ∀ e, (R e).1 = S' e.1) (h2 : ∀ e, TT Φ 1 (R e) = S (TT Φ 1 e)) : Good Φ (S z) := by
  obtain ⟨T, h3, h4⟩ := h
  refine ⟨S.symm.toOpenPartialHomeomorph.trans (T.trans S'.toOpenPartialHomeomorph), ?_, fun e he => ?_⟩
  · simp [h3]
  · obtain ⟨e, rfl⟩ := hR e
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source, Set.univ_inter, Set.preimage_univ, Set.inter_univ, Homeomorph.toOpenPartialHomeomorph_apply, Set.mem_preimage] at he
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, Homeomorph.toOpenPartialHomeomorph_apply]
    rw [h2] at he ⊢
    rw [Homeomorph.symm_apply_apply] at he ⊢
    rw [h4 e he, h1]

/-- the multiplication by `e^τ` -/
noncomputable def mvH (cs : CoxeterSystem M W) (τ : ℂ) : VC cs ≃ₜ VC cs where
  toFun := mv cs τ
  invFun := mv cs (-τ)
  left_inv e := by rw [← mv_add, neg_add_cancel, mv_zero]
  right_inv e := by rw [← mv_add, add_neg_cancel, mv_zero]
  continuous_toFun := by
    refine (vcH cs).isInducing.continuous_iff.2 ?_
    have : vcH cs ∘ mv cs τ = fun e => Complex.exp τ • vcH cs e := funext fun e => vc_mv cs τ e
    rw [this]; exact (continuous_const_smul (Complex.exp τ) : Continuous fun v : B → ℂ => Complex.exp τ • v).comp (vcH cs).continuous
  continuous_invFun := by
    refine (vcH cs).isInducing.continuous_iff.2 ?_
    have : vcH cs ∘ mv cs (-τ) = fun e => Complex.exp (-τ) • vcH cs e := funext fun e => vc_mv cs (-τ) e
    rw [this]; exact (continuous_const_smul (Complex.exp (-τ)) : Continuous fun v : B → ℂ => Complex.exp (-τ) • v).comp (vcH cs).continuous

theorem rotL_zero (z : V × V) : ROTCM.rotL B 0 z = z := by rw [ROTCM.rotL_apply]; simp

/-- the rotation of the fan -/
noncomputable def roH (B : Type) [Fintype B] [DecidableEq B] (θ : ℝ) : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)) where
  toFun := ROTCM.rotL B θ
  invFun := ROTCM.rotL B (-θ)
  left_inv z := by rw [← ROTCM.rotL_add, neg_add_cancel, rotL_zero]
  right_inv z := by rw [← ROTCM.rotL_add, add_neg_cancel, rotL_zero]
  continuous_toFun := LinearMap.continuous_of_finiteDimensional _
  continuous_invFun := LinearMap.continuous_of_finiteDimensional _

instance : ContinuousConstSMul W (VC cs) := ⟨fun g => cont_smul cs g⟩

/-- `w ∈ W` on the fan -/
noncomputable def wLH (cs : CoxeterSystem M W) (w : W) : (V × V) ≃ₜ (V × V) := (tv cs).trans ((Homeomorph.smul w).trans (tv cs).symm)

theorem wLH_apply (w : W) (z : V × V) : wLH cs w z = FUSSRAY.wL cs w z := by
  show (tv cs).symm (w • tv cs z) = _
  rw [tv_symm, tv_smul]; congr 1; exact (toVC cs).symm_apply_apply z

theorem ex_surj (τ : ℂ) : Function.Surjective (ex τ : Reg cs → Reg cs) := fun e => ⟨ex (-τ) e, by rw [← ex_add, add_neg_cancel, ex_zero]⟩

variable {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ : Reg cs ≃ₜ Reg cs} (hP : IsPerReg cs χ st m Φ)

include hP in
theorem TT_W (g : W) (e : Reg cs) : TT Φ 1 (g • e) = FUSSRAY.wL cs g (TT Φ 1 e) := by
  rw [TT_eq, TT_eq, hP.1, rm_smul]
  have h1 : ∀ z : V × V, FUSSRAY.wL cs (1 : W) z = z := fun z => by
    have := wLH_apply (cs := cs) 1 z
    rw [← this]; show (tv cs).symm ((1 : W) • tv cs z) = z; rw [one_smul, Homeomorph.symm_apply_apply]
  rw [h1, h1]

include hM hst hm2 hP in
theorem ze_pow (n : ℤ) (e : Reg cs) : TT Φ 1 (ex ((n : ℂ) * (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I)) e) = ROTCM.rotL B (n * (Real.pi / ((m : ℝ) * χ.order + 2))) (TT Φ 1 e) := by
  have hz := ze_comm χ hM hm2 hst hP
  set q : ℂ := ((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I with hq
  set θ := Real.pi / ((m : ℝ) * χ.order + 2) with hθ
  have hz' : ∀ e, TT Φ 1 (ex q e) = ROTCM.rotL B θ (TT Φ 1 e) := hz
  induction n using Int.induction_on generalizing e with
  | zero => simp only [Int.cast_zero, zero_mul, ex_zero, rotL_zero]
  | succ n ih =>
    have h1 : (((n : ℤ) + 1 : ℤ) : ℂ) * q = q + ((n : ℤ) : ℂ) * q := by push_cast; ring
    have h2 : (((n : ℤ) + 1 : ℤ) : ℝ) * θ = θ + ((n : ℤ) : ℝ) * θ := by push_cast; ring
    rw [h1, ex_add, hz', ih, h2, ROTCM.rotL_add]
  | pred n ih =>
    have h1 : ((-(n : ℤ) : ℤ) : ℂ) * q = q + ((-(n : ℤ) - 1 : ℤ) : ℂ) * q := by push_cast; ring
    have h2 : ((-(n : ℤ) - 1 : ℤ) : ℝ) * θ = -θ + ((-(n : ℤ) : ℤ) : ℝ) * θ := by push_cast; ring
    have h3 := ih e
    rw [h1, ex_add, hz'] at h3
    rw [h2, ROTCM.rotL_add, ← h3, ← ROTCM.rotL_add, neg_add_cancel, rotL_zero]

include hM hst hm2 hP in
/-- **the germs at every ray of the first family** -/
theorem ray_good (hG : Germ cs Φ) {v : Cl} (hv : v ∈ Vtx χ st m) {x : ℝ} (hx : 0 < x) : Good Φ (x • VIII11M.rv χ m false v) := by
  obtain ⟨a, g, -, rfl⟩ := hv
  have h0 : Good Φ (TWM.fundW M a.2, 0) := by
    obtain ⟨T, h1, h2⟩ := hG a.2
    refine ⟨(tv cs).toOpenPartialHomeomorph.trans T, ?_, fun e he => ?_⟩
    · exact ⟨trivial, h1⟩
    · have h3 : tv cs (TT Φ 1 e) = (Φ e).1 := by
        rw [TT_eq, rm_val]
        have : ∀ z : V × V, FUSSRAY.wL cs (1 : W) z = z := fun z => by
          rw [← wLH_apply]; show (tv cs).symm ((1 : W) • tv cs z) = z; rw [one_smul, Homeomorph.symm_apply_apply]
        rw [this]; exact (toVC cs).apply_symm_apply _
      simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source, Set.univ_inter, Homeomorph.toOpenPartialHomeomorph_apply, Set.mem_preimage] at he
      simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, Homeomorph.toOpenPartialHomeomorph_apply]
      rw [h3] at he ⊢
      exact h2 e he
  have h1 : Good Φ (FUSSRAY.wL cs (g * Fw χ a.1) (TWM.fundW M a.2, 0)) := by
    rw [← wLH_apply]
    exact h0.tr (wLH cs _) (Homeomorph.smul (g * Fw χ a.1)) (fun e => (g * Fw χ a.1) • e) (MulAction.surjective _) (fun _ => rfl) fun e => by rw [TT_W χ hP, wLH_apply]
  have h2 := h1.tr (roH B (((m : ℤ) * a.1 : ℤ) * (Real.pi / ((m : ℝ) * χ.order + 2)))) (mvH cs ((((m : ℤ) * a.1 : ℤ) : ℂ) * (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I))) (ex _) (ex_surj _) (fun _ => rfl) fun e => ze_pow hM χ hm2 hst hP _ e
  have h3 := h2.tr (Homeomorph.smulOfNeZero x hx.ne') (mvH cs ((Real.log x / ka χ m : ℝ) : ℂ)) (ex _) (ex_surj _) (fun _ => rfl) fun e => by
    rw [dil χ hM hm2 hst hP, mul_div_cancel₀ _ (ka_pos χ m).ne', Real.exp_log hx]; rfl
  have h4 : VIII11M.rv χ m false (cl χ st m a (ρ cs g (lv χ a))) = ROTCM.rotL B (((m : ℤ) * a.1 : ℤ) * (Real.pi / ((m : ℝ) * χ.order + 2))) (FUSSRAY.wL cs (g * Fw χ a.1) (TWM.fundW M a.2, 0)) := by
    rw [((p114 χ hM hm2 hst).2.2.2.2.1 a _).1]
    have h5 : ((ρ cs g (lv χ a), 0) : V × V) = FUSSRAY.wL cs (g * Fw χ a.1) (TWM.fundW M a.2, 0) := by
      refine Prod.ext ?_ ?_
      · show ρ cs g (ρ cs (Fw χ a.1) (TWM.fundW M a.2)) = ρ cs (g * Fw χ a.1) (TWM.fundW M a.2)
        rw [F16.Glue.geometricRepresentation_mul_apply]
      · show (0 : V) = ρ cs (g * Fw χ a.1) 0
        rw [map_zero]
    rw [h5]
    congr 2
    push_cast; ring
  rw [h4]; exact h3

end Gd

end EXTENDM

end

section

open Topology Filter

namespace EXTENDM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open CLMAXI (rv_emb ev_iff)

open CLSOL (prodF prodF_ne prodF_deriv NoMirror)

section Sh

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "crv" => CLMAXI.rv

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

theorem TT_inj {Φ : Reg cs ≃ₜ Reg cs} {e e' : Reg cs} (h : TT Φ 1 e = TT Φ 1 e') : e = e' := (TT_emb (cs := cs) Φ 1).injective h

open Classical in
/-- the inverse of the period map on the fan, with values in `ℂ^B` (0 on the mirrors) -/
noncomputable def pv (Φ : Reg cs ≃ₜ Reg cs) (z : V × V) : B → ℂ := if h : ¬ OnMir cs z then vc cs (TT_surj (Φ := Φ) h).choose.1 else 0

theorem pv_TT (Φ : Reg cs ≃ₜ Reg cs) (e : Reg cs) : pv Φ (TT Φ 1 e) = vc cs e.1 := by
  unfold pv
  rw [dite_eq_left (TT_off Φ e)]
  rw [TT_inj (TT_surj (Φ := Φ) (TT_off Φ e)).choose_spec]

theorem pv_cont (Φ : Reg cs ≃ₜ Reg cs) (e : Reg cs) : ContinuousAt (pv Φ) (TT Φ 1 e) := by
  rw [← (TT_emb (cs := cs) Φ 1).continuousAt_iff]
  have : pv Φ ∘ TT Φ 1 = crv cs := funext fun e => pv_TT Φ e
  rw [this]; exact (rv_emb (cs := cs)).continuous.continuousAt

open Classical in
/-- the period map from `ℂ^B` to the fan (0 on the mirrors) -/
noncomputable def tp (Φ : Reg cs ≃ₜ Reg cs) (w : B → ℂ) : V × V := if h : w ∈ Rr (al cs) then TT Φ 1 (reg_Rr.1 h).choose else 0

theorem tp_vc (Φ : Reg cs ≃ₜ Reg cs) (e : Reg cs) : tp Φ (vc cs e.1) = TT Φ 1 e := by
  unfold tp
  have h : vc cs e.1 ∈ Rr (al cs) := reg_Rr.2 ⟨e, rfl⟩
  rw [dite_eq_left h]
  congr 1
  exact (rv_emb (cs := cs)).injective (reg_Rr.1 h).choose_spec

theorem tp_cont (Φ : Reg cs ≃ₜ Reg cs) (e : Reg cs) : ContinuousAt (tp Φ) (vc cs e.1) := by
  show ContinuousAt (tp Φ) (crv cs e)
  rw [← (rv_emb (cs := cs)).continuousAt_iff]
  have : tp Φ ∘ crv cs = TT Φ 1 := funext fun e => tp_vc Φ e
  rw [this]; exact (TT_emb (cs := cs) Φ 1).continuous.continuousAt

/-- the translation by `y ρ_1(v)` of the fan, seen in `ℂ^B` by the period map -/
noncomputable def sh (Φ : Reg cs ≃ₜ Reg cs) (χ : Bicolouring cs) (m : ℕ) (v : Cl) (y : ℝ) (w : B → ℂ) : B → ℂ := pv Φ (tp Φ w + y • VIII11M.rv χ m false v)

variable {χ : Bicolouring cs} {m : ℕ} {Φ : Reg cs ≃ₜ Reg cs}

theorem sh_val {v : Cl} {y : ℝ} {e e₁ : Reg cs} (h : TT Φ 1 e₁ = TT Φ 1 e + y • VIII11M.rv χ m false v) : sh Φ χ m v y (vc cs e.1) = vc cs e₁.1 := by
  unfold sh; rw [tp_vc, ← h, pv_TT]

variable (hM : F16.IsIrreducible M) (χ) (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable (hP : IsPerReg cs χ st m Φ)

include hM hst hm2 hP in
/-- **the translations are holomorphic**, and in frames they are affine -/
theorem sh_an {v : Cl} {y : ℝ} {e : Reg cs} (h0 : 0 < psiV χ st m (TT Φ 1 e) v) (hy : 0 < psiV χ st m (TT Φ 1 e) v + y) :
    ∃ e₁, TT Φ 1 e₁ = TT Φ 1 e + y • VIII11M.rv χ m false v ∧ AnalyticAt ℂ (sh Φ χ m v y) (vc cs e.1) ∧ ∃ (G₁ G₂ : (B → ℂ) → B → ℂ) (L : Matrix B B ℂ) (b : B → ℂ), IsFramem cs χ m G₁ (vc cs e₁.1) ∧ IsFramem cs χ m G₂ (vc cs e.1) ∧
      ∀ᶠ w in 𝓝 (vc cs e.1), G₁ (sh Φ χ m v y w) = L.mulVec (G₂ w) + b := by
  let σ : V × V → V × V := fun z => z + y • VIII11M.rv χ m false v
  have hσ : Continuous σ := continuous_id.add continuous_const
  have hoff : ¬ OnMir cs (σ (TT Φ 1 e)) := fun h => TT_off Φ e ((tr_mir hM χ hm2 hst h0 hy).1 h)
  obtain ⟨e₁, he₁⟩ := TT_surj (Φ := Φ) hoff
  obtain ⟨c₁, h1, h2⟩ := ch_ex hM χ hm2 hst hoff
  obtain ⟨G₁, g1, g2⟩ := h2 Φ hP e₁ he₁
  obtain ⟨c₂, h1', h2'⟩ := ch_ex hM χ hm2 hst (TT_off Φ e)
  obtain ⟨G₂, g1', g2'⟩ := h2' Φ hP e rfl
  obtain ⟨L, b, hL⟩ := aff_ch χ hσ (aff_tr hM χ hm2 hst h0 hy) h1 h1' (frame_an g1') g2'
  obtain ⟨H, k1, k2, k3⟩ := frame_symm χ g1
  have hTe := TT_emb (cs := cs) Φ 1
  have n1 : ∀ᶠ z in 𝓝 (σ (TT Φ 1 e)), ∃ e' : Reg cs, TT Φ 1 e' = z ∧ c₁ (TT Φ 1 e') = G₁ (vc cs e'.1) ∧ vc cs e'.1 ∈ H.source := by
    rw [← he₁]
    filter_upwards [hTe.isOpenMap.image_mem_nhds (g2.and ((rv_emb (cs := cs)).continuous.continuousAt.eventually (H.open_source.mem_nhds k1)))] with z ⟨e', h, hz⟩ using ⟨e', hz, h⟩
  have n2 : ∀ᶠ e' in 𝓝 e, G₁ (sh Φ χ m v y (vc cs e'.1)) = L.mulVec (G₂ (vc cs e'.1)) + b ∧ sh Φ χ m v y (vc cs e'.1) ∈ H.source := by
    filter_upwards [hL, (hσ.comp hTe.continuous).continuousAt.eventually n1] with e' j1 ⟨e₂, j2, j3, j4⟩
    have j5 : sh Φ χ m v y (vc cs e'.1) = vc cs e₂.1 := sh_val j2
    rw [j5]
    exact ⟨by rw [← j3, j2]; exact j1, j4⟩
  have n3 : ∀ᶠ w in 𝓝 (vc cs e.1), G₁ (sh Φ χ m v y w) = L.mulVec (G₂ w) + b ∧ sh Φ χ m v y w ∈ H.source := (ev_iff (p := fun w => G₁ (sh Φ χ m v y w) = L.mulVec (G₂ w) + b ∧ sh Φ χ m v y w ∈ H.source)).1 n2
  refine ⟨e₁, he₁, ?_, G₁, G₂, L, b, g1, g1', n3.mono fun w h => h.1⟩
  have hval : L.mulVec (G₂ (vc cs e.1)) + b = G₁ (vc cs e₁.1) := by rw [← n3.self_of_nhds.1, sh_val he₁]
  have h3 : AnalyticAt ℂ (fun w => H.symm (L.mulVec (G₂ w) + b)) (vc cs e.1) := by
    refine AnalyticAt.comp (g := H.symm) (by show AnalyticAt ℂ H.symm (L.mulVec (G₂ (vc cs e.1)) + b); rw [hval]; exact k3) ?_
    refine AnalyticAt.add ?_ analyticAt_const
    exact AnalyticAt.pi fun i => Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticAt_pi_iff.1 (frame_an g1') j)
  refine h3.congr ?_
  filter_upwards [n3] with w ⟨j1, j2⟩
  rw [← j1, ← k2, H.left_inv j2]

theorem jm_det {G : (B → ℂ) → B → ℂ} {z : B → ℂ} (h : DifferentiableAt ℂ G z) : (CLSOL.Jm (fun i z => G z i) z).det = (fderiv ℂ G z).det := by
  have h1 : CLSOL.Jm (fun i z => G z i) z = LinearMap.toMatrix' (fderiv ℂ G z : (B → ℂ) →ₗ[ℂ] (B → ℂ)) := by
    ext i k
    rw [LinearMap.toMatrix'_apply]
    show fderiv ℂ (fun z => G z i) z (Pi.single k 1) = fderiv ℂ G z (Pi.single k 1) i
    rw [fderiv_apply h i]; rfl
  rw [h1, LinearMap.det_toMatrix']

/-- the determinant of a frame is a constant times the `m`-th power of the product of the root forms -/
theorem frame_det {G : (B → ℂ) → B → ℂ} {e : Reg cs} (h : IsFramem cs χ m G (vc cs e.1)) : ∃ c : ℂ, c ≠ 0 ∧ ∀ᶠ w in 𝓝 (vc cs e.1), (fderiv ℂ G w).det = c * prodF cs w ^ m := by
  have h1 : ∀ᶠ w in 𝓝 (vc cs e.1), (∀ i, SOLM.IsSolm cs χ m (fun z => G z i) w) ∧ AnalyticAt ℂ G w ∧ w ∈ Rr (al cs) := by
    refine (eventually_all.2 fun i => ?_).and ((frame_an h).eventually_analyticAt.and ((Rr_open (al cs)).mem_nhds (reg_Rr.2 ⟨e, rfl⟩)))
    obtain ⟨a1, a2⟩ := h.1 i
    filter_upwards [a1.eventually_analyticAt, eventually_eventually_nhds.2 a2] with w b1 b2 using ⟨b1, b2⟩
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  obtain ⟨c, hc⟩ := SOLM.det_const cs χ m (U := Metric.ball (vc cs e.1) r) Metric.isOpen_ball (convex_ball _ _) (fun z hz u _ => (hb z hz).2.2 u) (p := fun i z => G z i) fun i z hz => (hb z hz).1 i
  have h2 : ∀ w ∈ Metric.ball (vc cs e.1) r, (fderiv ℂ G w).det = c * prodF cs w ^ m := fun w hw => by rw [← jm_det (hb w hw).2.1.differentiableAt]; exact hc w hw
  refine ⟨c, fun h0 => ?_, eventually_of_mem (Metric.ball_mem_nhds _ hr) h2⟩
  have h3 := h2 _ (Metric.mem_ball_self hr)
  obtain ⟨E, hE⟩ := h.2.1
  rw [h0, zero_mul, ← hE] at h3
  exact (LinearEquiv.isUnit_det' E.toLinearEquiv).ne_zero h3

include hM hst hm2 hP in
/-- the determinant of a translation, near a regular point -/
theorem sh_det {v : Cl} {y : ℝ} {e : Reg cs} (h0 : 0 < psiV χ st m (TT Φ 1 e) v) (hy : 0 < psiV χ st m (TT Φ 1 e) v + y) :
    (∃ c : ℂ, ∀ᶠ w in 𝓝 (vc cs e.1), (fderiv ℂ (sh Φ χ m v y) w).det * prodF cs (sh Φ χ m v y w) ^ m = c * prodF cs w ^ m) ∧ (fderiv ℂ (sh Φ χ m v y) (vc cs e.1)).det ≠ 0 ∧ sh Φ χ m v y (vc cs e.1) ∈ Rr (al cs) := by
  obtain ⟨e₁, he₁, han, G₁, G₂, L, b, g1, g2, h1⟩ := sh_an χ hM hm2 hst hP h0 hy
  have hv := sh_val (χ := χ) he₁
  refine ⟨?_, ?_, by rw [hv]; exact reg_Rr.2 ⟨e₁, rfl⟩⟩
  · obtain ⟨c₁, k1, k2⟩ := frame_det χ g1
    obtain ⟨c₂, k3, k4⟩ := frame_det χ g2
    have hc : ContinuousAt (sh Φ χ m v y) (vc cs e.1) := han.continuousAt
    refine ⟨L.det * c₂ / c₁, ?_⟩
    have k5 : ∀ᶠ w in 𝓝 (vc cs e.1), (fderiv ℂ G₁ (sh Φ χ m v y w)).det = c₁ * prodF cs (sh Φ χ m v y w) ^ m ∧ AnalyticAt ℂ G₁ (sh Φ χ m v y w) := by
      have : ∀ᶠ w in 𝓝 (sh Φ χ m v y (vc cs e.1)), (fderiv ℂ G₁ w).det = c₁ * prodF cs w ^ m ∧ AnalyticAt ℂ G₁ w := by rw [hv]; exact k2.and (frame_an g1).eventually_analyticAt
      exact hc.eventually this
    filter_upwards [k4, k5, eventually_eventually_nhds.2 h1, han.eventually_analyticAt, (frame_an g2).eventually_analyticAt] with w j1 ⟨j2, j3⟩ j4 j5 j6
    have a1 : fderiv ℂ (fun w => G₁ (sh Φ χ m v y w)) w = (fderiv ℂ G₁ (sh Φ χ m v y w)).comp (fderiv ℂ (sh Φ χ m v y) w) := fderiv_comp w j3.differentiableAt j5.differentiableAt
    have a2 : HasFDerivAt (fun w => L.mulVec (G₂ w) + b) ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin L)).comp (fderiv ℂ G₂ w)) w :=
      ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin L)).hasFDerivAt.comp w j6.differentiableAt.hasFDerivAt).add_const b
    have a3 : fderiv ℂ (fun w => G₁ (sh Φ χ m v y w)) w = fderiv ℂ (fun w => L.mulVec (G₂ w) + b) w := Filter.EventuallyEq.fderiv_eq j4
    rw [a1, a2.fderiv] at a3
    have a4 := congrArg ContinuousLinearMap.det a3
    have a5 : ∀ A C : (B → ℂ) →L[ℂ] (B → ℂ), (A.comp C).det = A.det * C.det := fun A C => LinearMap.det_comp _ _
    have a6 : (LinearMap.toContinuousLinearMap (Matrix.mulVecLin L)).det = L.det := by
      show LinearMap.det (Matrix.mulVecLin L) = _
      rw [← Matrix.toLin'_apply', LinearMap.det_toLin']
    rw [a5, a5, a6, j1, j2] at a4
    field_simp
    linear_combination a4
  · have h2 : 0 < psiV χ st m (TT Φ 1 e₁) v := by rw [he₁, (tr_psi hM χ hm2 hst h0 hy).1]; simpa using hy
    have h3 : 0 < psiV χ st m (TT Φ 1 e₁) v + -y := by rw [he₁, (tr_psi hM χ hm2 hst h0 hy).1]; simpa using h0
    obtain ⟨e₂, he₂, han', -⟩ := sh_an χ hM hm2 hst hP h2 h3
    have h4 : ∀ᶠ w in 𝓝 (vc cs e.1), sh Φ χ m v (-y) (sh Φ χ m v y w) = w := by
      refine (ev_iff (p := fun w => sh Φ χ m v (-y) (sh Φ χ m v y w) = w)).1 ?_
      have hc := ((flat2 hM χ hm2 hst).2.1 v).1.comp (TT_emb (cs := cs) Φ 1).continuous
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h0), (hc.add continuous_const).continuousAt.eventually (lt_mem_nhds hy)] with e' j1 j2
      have hoff : ¬ OnMir cs (TT Φ 1 e' + y • VIII11M.rv χ m false v) := fun h => TT_off Φ e' ((tr_mir hM χ hm2 hst j1 j2).1 h)
      obtain ⟨e₃, h5⟩ := TT_surj (Φ := Φ) hoff
      show sh Φ χ m v (-y) (sh Φ χ m v y (vc cs e'.1)) = vc cs e'.1
      rw [sh_val h5]
      exact sh_val (by rw [h5, tr_back])
    have h5 : HasFDerivAt (fun w => sh Φ χ m v (-y) (sh Φ χ m v y w)) ((fderiv ℂ (sh Φ χ m v (-y)) (sh Φ χ m v y (vc cs e.1))).comp (fderiv ℂ (sh Φ χ m v y) (vc cs e.1))) (vc cs e.1) :=
      HasFDerivAt.comp (g := sh Φ χ m v (-y)) (f := sh Φ χ m v y) (vc cs e.1) (by rw [hv]; exact han'.differentiableAt.hasFDerivAt) han.differentiableAt.hasFDerivAt
    have h6 : HasFDerivAt (fun w : B → ℂ => w) ((fderiv ℂ (sh Φ χ m v (-y)) (sh Φ χ m v y (vc cs e.1))).comp (fderiv ℂ (sh Φ χ m v y) (vc cs e.1))) (vc cs e.1) := h5.congr_of_eventuallyEq (h4.mono fun w h => h.symm)
    have h7 := h6.unique (hasFDerivAt_id _)
    intro h8
    have h9 := congrArg ContinuousLinearMap.det h7
    rw [show ∀ A C : (B → ℂ) →L[ℂ] (B → ℂ), (A.comp C).det = A.det * C.det from fun A C => LinearMap.det_comp _ _, h8, mul_zero] at h9
    have h10 : (ContinuousLinearMap.id ℂ (B → ℂ)).det = 1 := LinearMap.det_id
    rw [h10] at h9
    exact zero_ne_one h9

end Sh

end EXTENDM

end

section

open Topology Filter

namespace EXTENDM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open CLMAXI (rv_emb ev_iff)

open CLSOL (prodF prodF_ne prodF_deriv NoMirror)

section Ct

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "crv" => CLMAXI.rv

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ : Reg cs ≃ₜ Reg cs} (hP : IsPerReg cs χ st m Φ)

include hM χ in
/-- a germ: its points with a regular image are regular -/
theorem germ_reg {T : OpenPartialHomeomorph (V × V) (B → ℂ)} (hT : ∀ e : Reg cs, TT Φ 1 e ∈ T.source → T (TT Φ 1 e) = vc cs e.1) {z : V × V} (hz : z ∈ T.source) (h : T z ∈ Rr (al cs)) : ∃ e : Reg cs, TT Φ 1 e = z ∧ T z = vc cs e.1 := by
  obtain ⟨e, he⟩ := reg_Rr.1 h
  refine ⟨e, ?_, he.symm⟩
  have hne : (𝓝[{z : V × V | ¬ OnMir cs z}] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (off_dense hM χ z)
  have h1 : Tendsto (fun z' => tp Φ (T z')) (𝓝[{z : V × V | ¬ OnMir cs z}] z) (𝓝 (TT Φ 1 e)) := by
    have h2 : Tendsto (tp Φ) (𝓝 (T z)) (𝓝 (TT Φ 1 e)) := by rw [← he, ← tp_vc]; exact tp_cont Φ e
    exact (h2.comp (T.continuousAt hz)).mono_left nhdsWithin_le_nhds
  have h3 : (fun z' => tp Φ (T z')) =ᶠ[𝓝[{z : V × V | ¬ OnMir cs z}] z] fun z' => z' := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (T.open_source.mem_nhds hz)] with z' h4 h5
    obtain ⟨e', rfl⟩ := TT_surj (Φ := Φ) h4
    rw [hT e' h5, tp_vc]
  exact tendsto_nhds_unique (h1.congr' h3) (tendsto_id.mono_left nhdsWithin_le_nhds) |>.symm ▸ rfl

include hM hst hm2 hP in
/-- **the Cauchy continuation of the germs** from `b = z₀ + X r` to `z₀`, `r = ρ_1(v)`: near `c₀ = T(b)` the map `T(z) ↦ Φ⁻¹(z - X r)` is holomorphic, mirrors included -/
theorem cont_g {v : Cl} {X : ℝ} (hX : 0 ≤ X) {T : OpenPartialHomeomorph (V × V) (B → ℂ)} (hT : ∀ e : Reg cs, TT Φ 1 e ∈ T.source → T (TT Φ 1 e) = vc cs e.1) {b : V × V} (hb : b ∈ T.source) (hv : X < psiV χ st m b v) :
    ∃ N g, IsOpen N ∧ T b ∈ N ∧ N ⊆ T.target ∧ (∀ o ∈ N, X < psiV χ st m (T.symm o) v) ∧ ContDiffOn ℂ 1 g N ∧ ∀ o ∈ N ∩ Rr (al cs), g o = pv Φ (T.symm o + (-X) • VIII11M.rv χ m false v) := by
  set r := VIII11M.rv χ m false v with hr
  have hψ := ((flat2 hM χ hm2 hst).2.1 v).1
  let O : Set (B → ℂ) := T.target ∩ T.symm ⁻¹' {z | X < psiV χ st m z v}
  have hO : IsOpen O := T.symm.isOpen_inter_preimage (isOpen_lt continuous_const hψ)
  have hcO : T b ∈ O := ⟨T.map_source hb, by show X < psiV χ st m (T.symm (T b)) v; rw [T.left_inv hb]; exact hv⟩
  have reg : ∀ o ∈ O ∩ Rr (al cs), ∃ e : Reg cs, TT Φ 1 e = T.symm o ∧ o = vc cs e.1 := fun o ho => by
    obtain ⟨e, h1, h2⟩ := germ_reg hM χ hT (T.map_target ho.1.1) (by rw [T.right_inv ho.1.1]; exact ho.2)
    exact ⟨e, h1, by rw [← h2, T.right_inv ho.1.1]⟩
  have pos : ∀ o ∈ O, ∀ y ≤ X, 0 < psiV χ st m (T.symm o) v ∧ 0 < psiV χ st m (T.symm o) v + -y := fun o ho y hy => by
    have h1 : X < psiV χ st m (T.symm o) v := ho.2
    exact ⟨hX.trans_lt h1, by linarith⟩
  have sub : ∀ o ∈ O ∩ Rr (al cs), ∀ y ≤ X, ∃ e₁ : Reg cs, TT Φ 1 e₁ = T.symm o + (-y) • r := fun o ho y hy => by
    obtain ⟨e, h1, -⟩ := reg o ho
    obtain ⟨p1, p2⟩ := pos o ho.1 y hy
    refine TT_surj fun h => TT_off Φ e ?_
    rw [h1]; exact (tr_mir hM χ hm2 hst p1 p2).1 h
  obtain ⟨e₀, -⟩ := ch_ne hM χ
  have hd : vc cs e₀.1 ∈ Rr (al cs) := reg_Rr.2 ⟨e₀, rfl⟩
  have cT : ∀ o ∈ T.target, ContinuousAt T.symm o := fun o ho => T.continuousAt_symm ho
  let S : Set (ℝ × (B → ℂ)) := (Set.univ ×ˢ T.target) ∩ (fun p : ℝ × (B → ℂ) => T.symm p.2 + (-p.1) • r) ⁻¹' T.source
  have cS : ContinuousOn (fun p : ℝ × (B → ℂ) => T.symm p.2 + (-p.1) • r) (Set.univ ×ˢ T.target) := fun p hp =>
    ContinuousAt.continuousWithinAt (((cT p.2 hp.2).comp continuousAt_snd).add ((continuous_fst.neg.smul continuous_const).continuousAt))
  suffices hE : ∃ N g, IsOpen N ∧ T b ∈ N ∧ N ⊆ O ∧ ContDiffOn ℂ 1 g N ∧ ∀ o ∈ N ∩ Rr (al cs), g o = pv Φ (T.symm o + (-X) • r) by
    obtain ⟨N, g, n1, n2, n3, n4, n5⟩ := hE
    exact ⟨N, g, n1, n2, fun o ho => (n3 ho).1, fun o ho => (n3 ho).2, n4, n5⟩
  refine engine (al cs) hd hO hcO hX (D := fun y o => pv Φ (T.symm o + (-y) • r)) ?_ ?_ ?_ (φ := fun t o => T (T.symm o + (-t) • r)) (S := S) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨y, o⟩ ⟨hy, ho⟩
    obtain ⟨e₁, he₁⟩ := sub o ho y hy.2
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.comp (g := pv Φ) (f := fun p : ℝ × (B → ℂ) => T.symm p.2 + (-p.1) • r) ?_ ?_
    · show ContinuousAt (pv Φ) (T.symm o + (-y) • r)
      rw [← he₁]; exact pv_cont Φ e₁
    · exact (cS (y, o) ⟨trivial, ho.1.1⟩).continuousAt ((isOpen_univ.prod T.open_target).mem_nhds ⟨trivial, ho.1.1⟩)
  · intro y hy o ho
    obtain ⟨e, h1, rfl⟩ := reg o ho
    obtain ⟨p1, p2⟩ := pos _ ho.1 y hy.2
    rw [← h1] at p1 p2
    obtain ⟨-, -, han, -⟩ := sh_an χ hM hm2 hst hP p1 p2
    refine ContDiffAt.contDiffWithinAt ?_
    refine (han.contDiffAt (n := 1)).congr_of_eventuallyEq ?_
    filter_upwards [(hO.inter (Rr_open (al cs))).mem_nhds ho] with w hw
    obtain ⟨e', h2, rfl⟩ := reg w hw
    show pv Φ (T.symm (vc cs e'.1) + (-y) • r) = pv Φ (tp Φ (vc cs e'.1) + (-y) • r)
    rw [tp_vc, h2]
  · intro o ho
    obtain ⟨e, h1, h2⟩ := reg o ho
    show pv Φ (T.symm o + (-0 : ℝ) • r) = o
    have h3 : T.symm o + (-0 : ℝ) • r = TT Φ 1 e := by rw [h1, neg_zero]; ext <;> simp
    rw [h3, pv_TT, ← h2]
  · exact cS.isOpen_inter_preimage (isOpen_univ.prod T.open_target) T.open_source
  · intro o ho
    refine ⟨⟨trivial, ho.1⟩, ?_⟩
    show T.symm o + (-0 : ℝ) • r ∈ T.source
    have h3 : T.symm o + (-0 : ℝ) • r = T.symm o := by rw [neg_zero]; ext <;> simp
    rw [h3]; exact T.map_target ho.1
  · intro p hp
    exact ContinuousAt.continuousWithinAt (ContinuousAt.comp (g := T) (f := fun p : ℝ × (B → ℂ) => T.symm p.2 + (-p.1) • r) (T.continuousAt hp.2) ((cS p hp.1).continuousAt ((isOpen_univ.prod T.open_target).mem_nhds hp.1)))
  · intro o ho
    show T (T.symm o + (-0 : ℝ) • r) = o
    have h3 : T.symm o + (-0 : ℝ) • r = T.symm o := by rw [neg_zero]; ext <;> simp
    rw [h3]; exact T.right_inv ho.1
  · intro y hy t hyt o ho hS hφ
    have hs : T.symm o + (-t) • r ∈ T.source := hS.2
    obtain ⟨e₁, he₁⟩ := sub o ho t (by have := hyt.2; linarith [hy.1])
    have h1 : T (T.symm o + (-t) • r) = vc cs e₁.1 := by rw [← he₁]; exact hT e₁ (by rw [he₁]; exact hs)
    refine ⟨by show T (T.symm o + (-t) • r) ∈ _; rw [h1]; exact reg_Rr.2 ⟨e₁, rfl⟩, ?_⟩
    show pv Φ (T.symm o + (-(y + t)) • r) = pv Φ (T.symm (T (T.symm o + (-t) • r)) + (-y) • r)
    rw [T.left_inv hs]
    congr 1
    have : ∀ a c : V × V, a + (-(y + t)) • c = a + (-t) • c + (-y) • c := fun a c => by ext <;> simp <;> ring
    exact this _ _

end Ct

end EXTENDM

end

section

open Topology Filter

namespace EXTENDM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open CLMAXI (rv_emb ev_iff)

open CLSOL (prodF prodF_ne prodF_deriv NoMirror)

section Dt

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "crv" => CLMAXI.rv

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

theorem prodF_Rr {w : B → ℂ} (h : w ∈ Rr (al cs)) : prodF cs w ≠ 0 := prodF_ne cs fun u _ => h u

/-- **the determinant at a point of the mirrors**: `g` is `C¹` near `c`; off the mirrors its determinant times `P(g)^m` is locally a constant times `P^m`; `g(c)` is on each mirror of `c`. Then the determinant of `g` at `c` is not 0. -/
theorem det_mir {m : ℕ} {N : Set (B → ℂ)} (hN : IsOpen N) {c : B → ℂ} (hc : c ∈ N) {g : (B → ℂ) → B → ℂ} (hg : ContDiffOn ℂ 1 g N) {d : B → ℂ} (hd : d ∈ Rr (al cs))
    (h1 : ∀ w ∈ N ∩ Rr (al cs), (∃ k : ℂ, ∀ᶠ w' in 𝓝 w, (fderiv ℂ g w').det * prodF cs (g w') ^ m = k * prodF cs w' ^ m) ∧ (fderiv ℂ g w).det ≠ 0 ∧ g w ∈ Rr (al cs))
    (h2 : ∀ u, al cs u c = 0 → al cs u (g c) = 0) : (fderiv ℂ g c).det ≠ 0 := by
  classical
  obtain ⟨r, hr, a1, a2⟩ := disc (al cs) hd c hN hc
  let p : ℝ → B → ℂ := fun s => c + (s : ℂ) • d
  have hp : Continuous p := by fun_prop
  have p0 : p 0 = c := by simp [p]
  have hpI : ∀ s ∈ Set.Ioc 0 r, p s ∈ N ∩ Rr (al cs) := fun s hs => by
    have h3 : ‖(s : ℂ)‖ ≤ r := by rw [Complex.norm_real, Real.norm_of_nonneg hs.1.le]; exact hs.2
    exact ⟨a1 _ h3, a2 _ (Complex.ofReal_ne_zero.2 hs.1.ne') h3⟩
  let F : ℝ → ℂ := fun s => (fderiv ℂ g (p s)).det * (prodF cs (g (p s)) / prodF cs (p s)) ^ m
  have hF : ∀ s ∈ Set.Ioc 0 r, F s = F r := by
    have : PreconnectedSpace (Set.Ioc 0 r) := Subtype.preconnectedSpace isPreconnected_Ioc
    have hl : IsLocallyConstant fun s : Set.Ioc 0 r => F s.1 := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_
      obtain ⟨⟨k, h3⟩, -, -⟩ := h1 _ (hpI s.1 s.2)
      have h4 : ∀ᶠ w' in 𝓝 (p s.1), w' ∈ Rr (al cs) → (fderiv ℂ g w').det * (prodF cs (g w') / prodF cs w') ^ m = k := by
        filter_upwards [h3] with w' h5 h6
        have h7 := pow_ne_zero m (prodF_Rr h6)
        rw [div_pow, ← mul_div_assoc, h5, mul_div_assoc, div_self h7, mul_one]
      have h5 : ∀ᶠ s' : Set.Ioc 0 r in 𝓝 s, F s'.1 = k := by
        filter_upwards [(hp.comp continuous_subtype_val).continuousAt.eventually h4] with s' h6 using h6 (hpI s'.1 s'.2).2
      filter_upwards [h5] with s' h6
      rw [h6, h5.self_of_nhds]
    intro s hs
    exact hl.apply_eq_of_preconnectedSpace ⟨s, hs⟩ ⟨r, hr, le_rfl⟩
  have hF0 : F r ≠ 0 := by
    obtain ⟨-, h3, h4⟩ := h1 _ (hpI r ⟨hr, le_rfl⟩)
    exact mul_ne_zero h3 (pow_ne_zero m (div_ne_zero (prodF_Rr h4) (prodF_Rr (hpI r ⟨hr, le_rfl⟩).2)))
  have hgc : ContDiffAt ℂ 1 g c := hg.contDiffAt (hN.mem_nhds hc)
  have hps : Tendsto p (𝓝[>] 0) (𝓝 c) := by rw [← p0]; exact hp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have lim : ∀ u : Lbl cs, ∃ l : ℂ, Tendsto (fun s => al cs u (g (p s)) / al cs u (p s)) (𝓝[>] 0) (𝓝 l) := fun u => by
    by_cases hu : al cs u c = 0
    · have h3 : HasDerivAt p d 0 := by
        have : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt (x := 0)
        have := (this.smul_const d).const_add c
        rwa [one_smul] at this
      have h4 : HasFDerivAt g (fderiv ℂ g c) (p 0) := by rw [p0]; exact (hgc.differentiableAt one_ne_zero).hasFDerivAt
      have h5 : HasDerivAt (fun s => al cs u (g (p s))) (al cs u (fderiv ℂ g c d)) 0 :=
        (((al cs u).hasFDerivAt.comp (p 0) h4).restrictScalars ℝ).comp_hasDerivAt 0 h3
      have h6 := h5.tendsto_slope_zero_right
      refine ⟨al cs u (fderiv ℂ g c d) / al cs u d, (h6.div_const (al cs u d)).congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hs)
      have h7 : al cs u (p s) = s * al cs u d := by simp only [p, map_add, map_smul, hu, zero_add, smul_eq_mul]
      rw [h7, zero_add, p0, h2 u hu, sub_zero, Complex.real_smul, Complex.ofReal_inv]
      have h8 := hd u
      field_simp
    · refine ⟨al cs u (g c) / al cs u c, Tendsto.div ?_ (((al cs u).continuous.tendsto c).comp hps) hu⟩
      exact (((al cs u).continuous.tendsto _).comp hgc.continuousAt.tendsto).comp hps
  choose l hl using lim
  have h3 : Tendsto (fun s => prodF cs (g (p s)) / prodF cs (p s)) (𝓝[>] 0) (𝓝 (∏ u : Lbl cs, if IsNonneg u.1 then l u else 1)) := by
    have h4 : (fun s => prodF cs (g (p s)) / prodF cs (p s)) = fun s => ∏ u : Lbl cs, if IsNonneg u.1 then al cs u (g (p s)) / al cs u (p s) else 1 := by
      funext s
      unfold prodF
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun u _ => ?_
      by_cases hu : IsNonneg u.1
      · simp only [ite_eq_left hu]; rfl
      · simp only [ite_eq_right hu, div_one]
    rw [h4]
    refine tendsto_finsetProd _ fun u _ => ?_
    by_cases hu : IsNonneg u.1
    · simp only [ite_eq_left hu]; exact hl u
    · simp only [ite_eq_right hu]; exact tendsto_const_nhds
  have h4 : Tendsto (fun s => (fderiv ℂ g (p s)).det) (𝓝[>] 0) (𝓝 (fderiv ℂ g c).det) := by
    have h5 : ContinuousAt (fderiv ℂ g) c := (hg.continuousOn_fderiv_of_isOpen hN le_rfl).continuousAt (hN.mem_nhds hc)
    exact (ContinuousLinearMap.continuous_det.continuousAt.tendsto.comp h5.tendsto).comp hps
  have h5 : Tendsto F (𝓝[>] 0) (𝓝 ((fderiv ℂ g c).det * (∏ u : Lbl cs, if IsNonneg u.1 then l u else 1) ^ m)) := h4.mul (h3.pow m)
  have h6 : F =ᶠ[𝓝[>] 0] fun _ => F r := by
    filter_upwards [Ioc_mem_nhdsGT hr] with s hs using hF s hs
  have h7 := tendsto_nhds_unique (h5.congr' h6) tendsto_const_nhds
  intro h8
  rw [h8, zero_mul] at h7
  exact hF0 h7.symm

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ : Reg cs ≃ₜ Reg cs} (hP : IsPerReg cs χ st m Φ)

theorem smulW_cont (t : W) : Continuous fun x : VC cs => t • x := cont_smul cs t

include hM hst hm2 hP in
/-- **the continuation of the good points**: if `z₀ + X r` is good, `r = ρ_1(v)` a ray of the cones at `z₀`, then `z₀` is good -/
theorem cont_good {v : Cl} {X : ℝ} (hX : 0 < X) {z₀ : V × V} (h0 : 0 < psiV χ st m z₀ v) (hG : Good Φ (z₀ + X • VIII11M.rv χ m false v)) : Good Φ z₀ := by
  obtain ⟨T', hb', hT'⟩ := hG
  set r := VIII11M.rv χ m false v with hr
  set b := z₀ + X • r with hbdef
  let T : OpenPartialHomeomorph (V × V) (B → ℂ) := T'.transHomeomorph (vcH cs)
  have hb : b ∈ T.source := hb'
  have hT : ∀ e : Reg cs, TT Φ 1 e ∈ T.source → T (TT Φ 1 e) = vc cs e.1 := fun e he => by
    show vc cs (T' (TT Φ 1 e)) = _; rw [hT' e he]
  obtain ⟨q1, q2⟩ := tr_psi hM χ hm2 hst h0 (y := X) (by linarith)
  have hbv : psiV χ st m b v = psiV χ st m z₀ v + X := by rw [hbdef, q1]; simp
  obtain ⟨N, g, n1, n2, n3, n4, n5, n6⟩ := cont_g hM χ hm2 hst hP hX.le hT hb (by rw [hbv]; linarith)
  have hoffd := off_dense (cs := cs) hM χ
  have fr : ∀ e : Reg cs, TT Φ 1 e + X • r ∈ T.source → T (TT Φ 1 e + X • r) ∈ N → g (T (TT Φ 1 e + X • r)) = vc cs e.1 ∧ T (TT Φ 1 e + X • r) ∈ Rr (al cs) := fun e he hN => by
    have h1 := n4 _ hN
    rw [T.left_inv he] at h1
    have h2 : ¬ OnMir cs (TT Φ 1 e + X • r) := fun h => by
      have h3 := (tr_mir hM χ hm2 hst (z := TT Φ 1 e + X • r) (v := v) (y := -X) (hX.trans h1) (by linarith)).2 h
      rw [tr_back] at h3; exact TT_off Φ e h3
    obtain ⟨e₂, he₂⟩ := TT_surj (Φ := Φ) h2
    have h4 : T (TT Φ 1 e + X • r) ∈ Rr (al cs) := by rw [← he₂, hT e₂ (by rw [he₂]; exact he)]; exact reg_Rr.2 ⟨e₂, rfl⟩
    refine ⟨?_, h4⟩
    rw [n6 _ ⟨hN, h4⟩, T.left_inv he, tr_back, pv_TT]
  have cT : ContinuousAt (fun z : V × V => T (z + X • r)) z₀ := ContinuousAt.comp (g := T) (f := fun z : V × V => z + X • r) (T.continuousAt hb) (continuous_id.add continuous_const).continuousAt
  have hgc : ContDiffAt ℂ 1 g (T b) := n5.contDiffAt (n1.mem_nhds n2)
  have nb : ∀ᶠ z in 𝓝 z₀, z + X • r ∈ T.source ∧ T (z + X • r) ∈ N := by
    refine Filter.Eventually.and ?_ (cT.eventually (n1.mem_nhds n2))
    exact (continuous_id.add continuous_const : Continuous fun z : V × V => z + X • r).continuousAt.eventually (T.open_source.mem_nhds hb)
  have hmir : ∀ u, al cs u (T b) = 0 → al cs u (g (T b)) = 0 := fun u hu => by
    obtain ⟨t, ht⟩ := mirr u
    have hx : t • T' b = T' b := (ht (T' b)).2 hu
    have nebb : (𝓝[{z : V × V | ¬ OnMir cs z}] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hoffd b)
    have neb0 : (𝓝[{z : V × V | ¬ OnMir cs z}] z₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hoffd z₀)
    have hbt : wLH cs t b = b := by
      have c1 : ContinuousAt (fun z => t • T' z) b := (smulW_cont t).continuousAt.comp (T'.continuousAt hb')
      have c1' : Tendsto (fun z => t • T' z) (𝓝 b) (𝓝 (T' b)) := by have := c1.tendsto; rwa [hx] at this
      have l1 : Tendsto (fun z => T'.symm (t • T' z)) (𝓝[{z : V × V | ¬ OnMir cs z}] b) (𝓝 b) := by
        have h1 : Tendsto T'.symm (𝓝 (T' b)) (𝓝 b) := by have := (T'.continuousAt_symm (T'.map_source hb')).tendsto; rwa [T'.left_inv hb'] at this
        exact (h1.comp c1').mono_left nhdsWithin_le_nhds
      have l2 : Tendsto (wLH cs t) (𝓝[{z : V × V | ¬ OnMir cs z}] b) (𝓝 (wLH cs t b)) := (wLH cs t).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique (l2.congr' ?_) l1
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (T'.open_source.mem_nhds hb'), mem_nhdsWithin_of_mem_nhds (c1'.eventually (T'.open_target.mem_nhds (T'.map_source hb')))] with z h1 h2 h3
      obtain ⟨e, rfl⟩ := TT_surj (Φ := Φ) h1
      rw [hT' e h2] at h3 ⊢
      have h4 : T (T'.symm (t • e.1)) = vc cs (t • e).1 := by show vc cs (T' (T'.symm (t • e.1))) = _; rw [T'.right_inv h3]; rfl
      obtain ⟨e₂, h5, h6⟩ := germ_reg hM χ hT (z := T'.symm (t • e.1)) (T'.map_target h3) (by rw [h4]; exact reg_Rr.2 ⟨_, rfl⟩)
      have h7 : e₂ = t • e := (rv_emb (cs := cs)).injective (h6.symm.trans h4)
      rw [← h5, h7, TT_W χ hP, wLH_apply]
    have hzt : wLH cs t z₀ = z₀ := by
      rw [wLH_apply] at hbt ⊢
      have h1 := (fix_iff' hM χ hm2 hst t b).1 hbt
      refine (fix_iff' hM χ hm2 hst t z₀).2 fun x hx => h1 x ?_
      rw [hbdef, q1, q2]
      rcases hx with h2 | h2
      · by_cases hxv : x = v
        · left; subst hxv; simp only [ite_true]; linarith
        · left; simp only [ite_eq_right hxv, add_zero]; exact h2
      · right; exact h2
    let F : V × V → VC cs := fun z => (vcH cs).symm (g (T (z + X • r)))
    have cF : ContinuousAt F z₀ := (vcH cs).symm.continuous.continuousAt.comp (ContinuousAt.comp (g := g) (f := fun z : V × V => T (z + X • r)) hgc.continuousAt cT)
    have hF : ∀ e : Reg cs, TT Φ 1 e + X • r ∈ T.source → T (TT Φ 1 e + X • r) ∈ N → F (TT Φ 1 e) = e.1 := fun e h1 h2 => by
      show (vcH cs).symm (g (T (TT Φ 1 e + X • r))) = _
      rw [(fr e h1 h2).1]; exact (vcH cs).symm_apply_apply e.1
    have cw : Tendsto (wLH cs t) (𝓝 z₀) (𝓝 z₀) := by have := (wLH cs t).continuous.tendsto z₀; rwa [hzt] at this
    have l1 : Tendsto (fun z => F (wLH cs t z)) (𝓝[{z : V × V | ¬ OnMir cs z}] z₀) (𝓝 (F z₀)) := (cF.tendsto.comp cw).mono_left nhdsWithin_le_nhds
    have l2 : Tendsto (fun z => t • F z) (𝓝[{z : V × V | ¬ OnMir cs z}] z₀) (𝓝 (t • F z₀)) := ((smulW_cont t).continuousAt.tendsto.comp cF.tendsto).mono_left nhdsWithin_le_nhds
    have h8 : t • F z₀ = F z₀ := by
      refine tendsto_nhds_unique (l2.congr' ?_) l1
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds nb, mem_nhdsWithin_of_mem_nhds (cw.eventually nb)] with z h1 h2 h3
      obtain ⟨e, rfl⟩ := TT_surj (Φ := Φ) h1
      rw [wLH_apply, ← TT_W χ hP] at h3 ⊢
      rw [hF e h2.1 h2.2, hF _ h3.1 h3.2]; rfl
    have h9 := (ht _).1 h8
    have h10 : vc cs (F z₀) = g (T b) := (vcH cs).apply_symm_apply _
    rwa [h10] at h9
  obtain ⟨e₀, -⟩ := ch_ne hM χ
  have hdet : (fderiv ℂ g (T b)).det ≠ 0 := by
    refine det_mir (m := m) n1 n2 n5 (reg_Rr.2 ⟨e₀, rfl⟩) (fun w hw => ?_) hmir
    have hw2 : ∀ w ∈ N ∩ Rr (al cs), ∃ e : Reg cs, TT Φ 1 e = T.symm w ∧ w = vc cs e.1 := fun w hw => by
      obtain ⟨e, h1, h2⟩ := germ_reg hM χ hT (T.map_target (n3 hw.1)) (by rw [T.right_inv (n3 hw.1)]; exact hw.2)
      exact ⟨e, h1, by rw [← h2, T.right_inv (n3 hw.1)]⟩
    have hgs : ∀ w ∈ N ∩ Rr (al cs), g w = sh Φ χ m v (-X) w := fun w hw => by
      obtain ⟨e, h1, h2⟩ := hw2 w hw
      rw [n6 w hw]; unfold sh; rw [← h1]
      conv_rhs => rw [h2, tp_vc]
    obtain ⟨e, h1, h2⟩ := hw2 w hw
    have h3 := n4 w hw.1
    rw [← h1] at h3
    obtain ⟨⟨k, h4⟩, h5, h6⟩ := sh_det χ hM hm2 hst hP (v := v) (y := -X) (e := e) (hX.trans h3) (by linarith)
    have h7 : ∀ᶠ w' in 𝓝 w, g =ᶠ[𝓝 w'] sh Φ χ m v (-X) := by
      have : ∀ᶠ w' in 𝓝 w, g w' = sh Φ χ m v (-X) w' := eventually_of_mem ((n1.inter (Rr_open (al cs))).mem_nhds hw) hgs
      exact eventually_eventually_nhds.2 this
    rw [← h2] at h4 h5 h6
    refine ⟨⟨k, ?_⟩, ?_, ?_⟩
    · filter_upwards [h4, h7] with w' j1 j2
      rw [j2.fderiv_eq, j2.self_of_nhds]; exact j1
    · rw [h7.self_of_nhds.fderiv_eq]; exact h5
    · rw [hgs w hw]; exact h6
  have hs : HasStrictFDerivAt g ((ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero (fderiv ℂ g (T b)) hdet : (B → ℂ) ≃L[ℂ] (B → ℂ)) : (B → ℂ) →L[ℂ] (B → ℂ)) (T b) := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hgc.hasStrictFDerivAt one_ne_zero
  let H := hs.toOpenPartialHomeomorph g
  have hHg : ∀ w, H w = g w := fun w => rfl
  have hHs : T b ∈ H.source := hs.mem_toOpenPartialHomeomorph_source
  let τ : (V × V) ≃ₜ (V × V) := Homeomorph.addRight (X • r)
  let T5 := τ.transOpenPartialHomeomorph (T.trans ((H.restrOpen N n1).transHomeomorph (vcH cs).symm))
  have h5s : ∀ z, z ∈ T5.source ↔ z + X • r ∈ T.source ∧ T (z + X • r) ∈ H.source ∧ T (z + X • r) ∈ N := fun z => Iff.rfl
  refine ⟨T5, (h5s z₀).2 ⟨hb, hHs, n2⟩, fun e he => ?_⟩
  obtain ⟨j1, j2, j3⟩ := (h5s _).1 he
  show (vcH cs).symm (g (T (TT Φ 1 e + X • r))) = e.1
  rw [(fr e j1 j3).1]; exact (vcH cs).symm_apply_apply e.1

end Dt

end EXTENDM

end

section

open Topology Filter

namespace EXTENDM

/-- **The gluing of the germs**: `s` and `t` are open embeddings of `R` in `E` with dense images. Near each `w ≠ 0` the map `t e ↦ s e` extends to a local homeomorphism, and it is homogeneous of degree `1/κ`. Then it extends to one homeomorphism of `E` that fixes 0. -/
theorem ext_h {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace R] {s t : R → E} (hs : IsOpenEmbedding s) (ht : IsOpenEmbedding t) (ds : Dense (Set.range s)) (dt : Dense (Set.range t))
    (t0 : ∀ e, t e ≠ 0) {κ : ℝ} (hκ : 0 < κ) (h1 : ∀ w : E, w ≠ 0 → ∃ T : OpenPartialHomeomorph E E, w ∈ T.source ∧ ∀ e, t e ∈ T.source → T (t e) = s e)
    (h2 : ∀ (τ : ℝ) e, ∃ e', t e' = Real.exp (κ * τ) • t e ∧ s e' = Real.exp τ • s e) : ∃ F : E ≃ₜ E, F 0 = 0 ∧ ∀ e, F (t e) = s e := by
  classical
  have : Nonempty (OpenPartialHomeomorph E E) := ⟨OpenPartialHomeomorph.refl E⟩
  choose! T hT hTe using h1
  let f : E → E := fun w => if w = 0 then 0 else T w w
  have f0 : f 0 = 0 := by simp [f]
  have fT : ∀ w, w ≠ 0 → f w = T w w := fun w hw => by simp [f, hw]
  have nb : ∀ w, (𝓝[Set.range t] w).NeBot := fun w => mem_closure_iff_nhdsWithin_neBot.1 (dt w)
  have fA : ∀ w, w ≠ 0 → ∀ z, z ≠ 0 → z ∈ (T w).source → f z = T w z := fun w hw z hz hzw => by
    rw [fT z hz]
    have a1 : Tendsto (T z) (𝓝[Set.range t] z) (𝓝 (T z z)) := ((T z).continuousAt (hT z hz)).tendsto.mono_left nhdsWithin_le_nhds
    have a2 : Tendsto (T w) (𝓝[Set.range t] z) (𝓝 (T w z)) := ((T w).continuousAt hzw).tendsto.mono_left nhdsWithin_le_nhds
    have := nb z
    refine tendsto_nhds_unique (a1.congr' ?_) a2
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((T z).open_source.mem_nhds (hT z hz)), mem_nhdsWithin_of_mem_nhds ((T w).open_source.mem_nhds hzw)] with z' ⟨e, he⟩ b1 b2
    subst he
    rw [hTe z hz e b1, hTe w hw e b2]
  have fE : ∀ w, w ≠ 0 → f =ᶠ[𝓝 w] T w := fun w hw => by
    filter_upwards [(T w).open_source.mem_nhds (hT w hw), isOpen_ne.mem_nhds hw] with z b1 b2 using fA w hw z b2 b1
  have fc : ∀ w, w ≠ 0 → ContinuousAt f w := fun w hw => ((T w).continuousAt (hT w hw)).congr (fE w hw).symm
  have ft : ∀ e, f (t e) = s e := fun e => by rw [fT _ (t0 e)]; exact hTe _ (t0 e) e (hT _ (t0 e))
  have fh : ∀ (τ : ℝ) w, w ≠ 0 → f (Real.exp (κ * τ) • w) = Real.exp τ • f w := fun τ w hw => by
    have hne : Real.exp (κ * τ) • w ≠ 0 := smul_ne_zero (Real.exp_pos _).ne' hw
    have a1 : Tendsto (fun z => f (Real.exp (κ * τ) • z)) (𝓝[Set.range t] w) (𝓝 (f (Real.exp (κ * τ) • w))) :=
      (ContinuousAt.comp (g := f) (f := fun z => Real.exp (κ * τ) • z) (fc _ hne) (continuous_const_smul _).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    have a2 : Tendsto (fun z => Real.exp τ • f z) (𝓝[Set.range t] w) (𝓝 (Real.exp τ • f w)) := ((fc w hw).const_smul _).tendsto.mono_left nhdsWithin_le_nhds
    have := nb w
    refine tendsto_nhds_unique (a1.congr' ?_) a2
    filter_upwards [self_mem_nhdsWithin] with z ⟨e, he⟩
    obtain ⟨e', b1, b2⟩ := h2 τ e
    rw [← he, ← b1, ft, ft, b2]
  have fne : ∀ w, w ≠ 0 → f w ≠ 0 := fun w hw h => by
    have a1 : ∀ᶠ τ : ℝ in 𝓝[≠] 0, Real.exp (κ * τ) • w ∈ (T w).source := by
      have : Tendsto (fun τ : ℝ => Real.exp (κ * τ) • w) (𝓝 0) (𝓝 w) := by
        have h3 : Continuous fun τ : ℝ => Real.exp (κ * τ) • w := by fun_prop
        have := h3.tendsto 0; simpa using this
      exact nhdsWithin_le_nhds (this.eventually ((T w).open_source.mem_nhds (hT w hw)))
    obtain ⟨τ, b1, b2⟩ := (a1.and self_mem_nhdsWithin).exists
    have b2 : τ ≠ 0 := b2
    have hne : Real.exp (κ * τ) • w ≠ 0 := smul_ne_zero (Real.exp_pos _).ne' hw
    have b3 : T w (Real.exp (κ * τ) • w) = T w w := by rw [← fA w hw _ hne b1, fh τ w hw, h, smul_zero, ← fT w hw, h]
    have b4 := (T w).injOn b1 (hT w hw) b3
    have b5 : (Real.exp (κ * τ) - 1) • w = 0 := by rw [sub_smul, b4, one_smul, sub_self]
    rcases smul_eq_zero.1 b5 with b6 | b6
    · have : κ * τ = 0 := Real.exp_eq_one_iff _ |>.1 (by linarith)
      exact (mul_ne_zero hκ.ne' b2) this
    · exact hw b6
  have fr : ∀ w, w ≠ 0 → ∀ e, f w = s e → w = t e := fun w hw e he => by
    have := nb w
    have a1 : Tendsto f (𝓝[Set.range t] w) (𝓝 (s e)) := by rw [← he]; exact (fc w hw).tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (tendsto_id.mono_left nhdsWithin_le_nhds) (?_ : Tendsto id (𝓝[Set.range t] w) (𝓝 (t e)))
    rw [Filter.tendsto_def]
    intro N hN
    have a2 : s '' (t ⁻¹' N) ∈ 𝓝 (s e) := hs.isOpenMap.image_mem_nhds (ht.continuous.continuousAt hN)
    filter_upwards [a1 a2, self_mem_nhdsWithin] with z ⟨e', b1, b2⟩ ⟨e'', b3⟩
    subst b3
    rw [ft] at b2
    rw [hs.injective b2] at b1
    exact b1
  have finj : Function.Injective f := fun a b hab => by
    by_cases ha : a = 0
    · subst ha; by_contra hb; exact fne b (Ne.symm hb) (by rw [← hab, f0])
    by_cases hb : b = 0
    · subst hb; exact absurd (hab.trans f0) (fne a ha)
    by_contra hne
    obtain ⟨U, U', c1, c2, c3, c4, c5⟩ := t2_separation hne
    have im : ∀ w, w ≠ 0 → ∀ U : Set E, IsOpen U → w ∈ U → f '' (U ∩ {0}ᶜ) ∈ 𝓝 (f w) := fun w hw U hU hwU => by
      rw [fT w hw]
      have h3 : (U ∩ {0}ᶜ) ∩ (T w).source ∈ 𝓝 w := inter_mem (inter_mem (hU.mem_nhds hwU) (isOpen_ne.mem_nhds hw)) ((T w).open_source.mem_nhds (hT w hw))
      have h4 := (T w).image_mem_nhds (hT w hw) h3
      refine mem_of_superset h4 ?_
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, hz.1, fA w hw z hz.1.2 hz.2⟩
    have d1 := im a ha U c1 c3
    have d2 := im b hb U' c2 c4
    rw [← hab] at d2
    obtain ⟨x, ⟨⟨a', e1, e2⟩, ⟨b', e3, e4⟩⟩, e, he⟩ := mem_closure_iff_nhds.1 (ds (f a)) _ (inter_mem d1 d2)
    have g1 := fr a' e1.2 e (by rw [e2, he])
    have g2 := fr b' e3.2 e (by rw [e4, he])
    exact Set.disjoint_left.1 c5 e1.1 (by rw [g1, ← g2]; exact e3.1)
  have hSc : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere _ _
  have hSn : ∀ x ∈ Metric.sphere (0 : E) 1, x ≠ 0 := fun x hx h => by rw [h] at hx; simp at hx
  have cS : ContinuousOn f (Metric.sphere (0 : E) 1) := fun x hx => (fc x (hSn x hx)).continuousWithinAt
  obtain ⟨C, hC⟩ := hSc.exists_bound_of_continuousOn cS
  obtain ⟨C', hC'⟩ := hSc.exists_bound_of_continuousOn (f := fun x => ‖f x‖⁻¹) (cS.norm.inv₀ fun x hx => norm_ne_zero_iff.2 (fne x (hSn x hx)))
  have key : ∀ w, w ≠ 0 → ∃ u ∈ Metric.sphere (0 : E) 1, ‖f w‖ = ‖w‖ ^ (1 / κ) * ‖f u‖ := fun w hw => by
    have hp : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hu : ‖w‖⁻¹ • w ≠ 0 := smul_ne_zero (inv_pos.2 hp).ne' hw
    refine ⟨‖w‖⁻¹ • w, by simp [norm_smul, hp.ne'], ?_⟩
    have h3 := fh (Real.log ‖w‖ / κ) _ hu
    rw [mul_div_cancel₀ _ hκ.ne', Real.exp_log hp, smul_smul, mul_inv_cancel₀ hp.ne', one_smul] at h3
    rw [h3, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_def_of_pos hp]
    congr 2; ring
  have hC0 : ∀ w, ‖f w‖ ≤ max C 0 * ‖w‖ ^ (1 / κ) := fun w => by
    by_cases hw : w = 0
    · subst hw; rw [f0, norm_zero]; positivity
    · obtain ⟨u, hu, h3⟩ := key w hw
      rw [h3, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hC u hu).trans (le_max_left _ _)) (by positivity)
  have hC1 : ∀ w, ‖w‖ ^ (1 / κ) ≤ max C' 0 * ‖f w‖ := fun w => by
    by_cases hw : w = 0
    · subst hw; rw [f0, norm_zero, Real.zero_rpow (one_div_pos.2 hκ).ne', mul_zero]
    · obtain ⟨u, hu, h3⟩ := key w hw
      have h4 : 0 < ‖f u‖ := norm_pos_iff.2 (fne u (hSn u hu))
      have h5 := hC' u hu
      rw [Real.norm_of_nonneg (inv_pos.2 h4).le] at h5
      have h6 : 1 ≤ max C' 0 * ‖f u‖ := by
        have := mul_le_mul_of_nonneg_right (h5.trans (le_max_left C' 0)) h4.le
        rwa [inv_mul_cancel₀ h4.ne'] at this
      have h7 : 0 ≤ ‖w‖ ^ (1 / κ) := by positivity
      rw [h3]; nlinarith
  have hc : Continuous f := continuous_iff_continuousAt.2 fun w => by
    by_cases hw : w = 0
    · subst hw
      have h3 : Tendsto (fun w : E => max C 0 * ‖w‖ ^ (1 / κ)) (𝓝 0) (𝓝 0) := by
        have h4 : Continuous fun w : E => max C 0 * ‖w‖ ^ (1 / κ) := continuous_const.mul (continuous_norm.rpow_const fun _ => Or.inr (one_div_pos.2 hκ).le)
        have := h4.tendsto 0
        rwa [norm_zero, Real.zero_rpow (one_div_pos.2 hκ).ne', mul_zero] at this
      show Tendsto f (𝓝 0) (𝓝 (f 0))
      rw [f0]
      exact squeeze_zero_norm hC0 h3
    · exact fc w hw
  have hpr : IsProperMap f := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨hc, ?_⟩
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have h3 : Tendsto (fun w : E => ‖w‖ ^ (1 / κ)) (Bornology.cobounded E) atTop := (tendsto_rpow_atTop (one_div_pos.2 hκ)).comp tendsto_norm_cobounded_atTop
    have h4 : Tendsto (fun w : E => max C' 0 * ‖f w‖) (Bornology.cobounded E) atTop := tendsto_atTop_mono hC1 h3
    rcases eq_or_lt_of_le (le_max_right C' 0) with h5 | h5
    · rw [← h5] at h4
      simp only [zero_mul] at h4
      rcases (Bornology.cobounded E).eq_or_neBot with h6 | h6
      · rw [h6]; exact tendsto_bot
      · exact absurd h4 (not_tendsto_const_atTop _ _)
    · have := h4.const_mul_atTop (inv_pos.2 h5)
      refine this.congr fun w => ?_
      rw [← mul_assoc, inv_mul_cancel₀ h5.ne', one_mul]
  have hsurj : Function.Surjective f := by
    rw [← Set.range_eq_univ, ← hpr.isClosedMap.isClosed_range.closure_eq]
    refine (ds.mono ?_).closure_eq
    rintro _ ⟨e, rfl⟩; exact ⟨t e, ft e⟩
  exact ⟨(Equiv.ofBijective f ⟨finj, hsurj⟩).toHomeomorphOfContinuousClosed hc hpr.isClosedMap, f0, ft⟩

end EXTENDM

end

section

open Topology Filter

namespace EXTENDM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open CLMAXI (rv_emb ev_iff)

section As

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "crv" => CLMAXI.rv

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ : Reg cs ≃ₜ Reg cs} (hP : IsPerReg cs χ st m Φ)

include hM hst hm2 hP in
theorem Good.smul {z : V × V} (h : Good Φ z) {x : ℝ} (hx : 0 < x) : Good Φ (x • z) :=
  h.tr (Homeomorph.smulOfNeZero x hx.ne') (mvH cs ((Real.log x / ka χ m : ℝ) : ℂ)) (ex _) (ex_surj _) (fun _ => rfl) fun e => by
    rw [dil χ hM hm2 hst hP, mul_div_cancel₀ _ (ka_pos χ m).ne', Real.exp_log hx]; rfl

include hM hst hm2 hP in
theorem good_psi (hG : Germ cs Φ) {z : V × V} {v : Cl} (hv : 0 < psiV χ st m z v) : Good Φ z := by
  obtain ⟨A, A', h⟩ := (MP hM χ hm2 hst).at_ex z
  have hvA : v ∈ A := by by_contra h1; exact hv.ne' (h.2.1 v h1)
  have hV : v ∈ Vtx χ st m := fcs_vtx χ h.1.1 (Finset.mem_coe.2 hvA)
  have h1 := (ray_good hM χ hm2 hst hP hG hV one_pos).near
  have h2 : Tendsto (fun s : ℝ => (1 : ℝ) • VIII11M.rv χ m false v + s • z) (𝓝[>] 0) (𝓝 ((1 : ℝ) • VIII11M.rv χ m false v)) := by
    have h3 : Continuous fun s : ℝ => (1 : ℝ) • VIII11M.rv χ m false v + s • z := continuous_const.add (continuous_id.smul continuous_const)
    have h4 := h3.tendsto 0
    have h5 : (1 : ℝ) • VIII11M.rv χ m false v + (0 : ℝ) • z = (1 : ℝ) • VIII11M.rv χ m false v := by ext <;> simp
    simp only [h5] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  obtain ⟨s, h3, h4⟩ := ((h2.eventually h1).and self_mem_nhdsWithin).exists
  have h4 : 0 < s := h4
  have h5 := h3.smul hM χ hm2 hst hP (inv_pos.2 h4)
  refine cont_good hM χ hm2 hst hP (inv_pos.2 h4) hv ?_
  have h6 : s⁻¹ • ((1 : ℝ) • VIII11M.rv χ m false v + s • z) = z + s⁻¹ • VIII11M.rv χ m false v := by
    have h7 := h4.ne'
    ext <;> simp <;> field_simp <;> ring
  rwa [h6] at h5

include hM hst hm2 hP in
/-- **every point other than 0 is good** -/
theorem good_ne (hG : Germ cs Φ) {z : V × V} (hz : z ≠ 0) : Good Φ z := by
  by_cases h : ∃ v, 0 < psiV χ st m z v
  · obtain ⟨v, hv⟩ := h; exact good_psi hM χ hm2 hst hP hG hv
  push Not at h
  obtain ⟨A, A', hat⟩ := (MP hM χ hm2 hst).at_ex z
  have h0 : ∀ v, psiV χ st m z v = 0 := fun v => le_antisymm (h v) ((MP hM χ hm2 hst).psi0 z v)
  have h1 : ∃ b ∈ A', 0 < phiV χ st m z b := by
    by_contra h2
    push Not at h2
    refine hz ?_
    have h3 : ∀ b ∈ A', phiV χ st m z b = 0 := fun b hb => le_antisymm (h2 b hb) ((MP hM χ hm2 hst).phi0 z b)
    have h4 := hat.eq
    rw [h4]
    have e1 : ∀ a ∈ A, (MP hM χ hm2 hst).psi z a • (MP hM χ hm2 hst).r1 a = 0 := fun a _ => by
      have : (MP hM χ hm2 hst).psi z a = 0 := h0 a
      rw [this]; ext <;> simp
    have e2 : ∀ b ∈ A', (MP hM χ hm2 hst).phi z b • (MP hM χ hm2 hst).r2 b = 0 := fun b hb => by
      have : (MP hM χ hm2 hst).phi z b = 0 := h3 b hb
      rw [this]; ext <;> simp
    rw [Finset.sum_eq_zero e1, Finset.sum_eq_zero e2, add_zero]
  obtain ⟨b, hb, h2⟩ := h1
  have hl : LK χ st m (A'.image (Rm χ st)) (A.image id) := by rw [Finset.image_id]; exact (lk_RF hM χ hm2 hst hat.1.1 hat.1.2.1).2 hat.1
  obtain ⟨u1, -⟩ := push2 hM χ hm2 hst hat hl (φ := ze χ m) (fun a ha => ze_1 χ (fcs_vtx χ hat.1.1 ha)) (fun a ha => ze_2 hM χ hst (fcs_vtx χ hat.1.2.1 ha))
  have h3 : 0 < psiV χ st m (ze χ m z) (Rm χ st b) := by
    rw [u1, pf_at _ _ _ (fun a ha b hb e => Rm_inj hM χ hst (fcs_vtx χ hat.1.2.1 ha) (fcs_vtx χ hat.1.2.1 hb) e) hb]; exact h2
  have h4 := good_psi hM χ hm2 hst hP hG h3
  have h5 := h4.tr (roH B (((-1 : ℤ) : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2)))) (mvH cs (((-1 : ℤ) : ℂ) * (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I))) (ex _) (ex_surj _) (fun _ => rfl) fun e => ze_pow hM χ hm2 hst hP _ e
  have h6 : roH B (((-1 : ℤ) : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2))) (ze χ m z) = z := by
    show ROTCM.rotL B _ (ROTCM.rotL B _ z) = z
    rw [← ROTCM.rotL_add]
    have : ((-1 : ℤ) : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2)) + Real.pi / ((m : ℝ) * χ.order + 2) = 0 := by push_cast; ring
    rw [this, rotL_zero]
  rwa [h6] at h5

theorem vc_smul (r : ℝ) (z : V × V) : vc cs (toVC cs (r • z)) = r • vc cs (toVC cs z) := by
  funext i
  have h1 : ∀ z : V × V, vc cs (toVC cs z) i = (z.1 i : ℂ) + (z.2 i : ℂ) * Complex.I := fun z => rfl
  rw [h1, Pi.smul_apply, h1, Complex.real_smul]
  simp only [Prod.smul_fst, Prod.smul_snd, Finsupp.smul_apply, smul_eq_mul]
  push_cast; ring

theorem mc_TT (e : Reg cs) : mc cs (TT Φ 1 e) = vc cs (Φ e).1 := by
  rw [mc_apply]
  congr 1
  rw [TT_eq, rm_val]
  have : ∀ z : V × V, FUSSRAY.wL cs (1 : W) z = z := fun z => by
    rw [← wLH_apply]; show (tv cs).symm ((1 : W) • tv cs z) = z; rw [one_smul, Homeomorph.symm_apply_apply]
  rw [this]; exact (toVC cs).apply_symm_apply _

include hM χ in
theorem reg_dense : Dense (Reg cs : Set (VC cs)) := by
  have h := (Rr_dense hM χ).preimage (vcH cs).isOpenMap
  have h2 : (Reg cs : Set (VC cs)) = vcH cs ⁻¹' Rr (al cs) := Set.ext fun e => by
    constructor
    · exact fun h => reg_Rr.2 ⟨⟨e, h⟩, rfl⟩
    · intro h; obtain ⟨e', he⟩ := reg_Rr.1 h
      rw [← vc_inj cs (show vc cs e'.1 = vc cs e from he)]; exact e'.2
  rw [h2]; exact h

include hM hst hm2 hP in
/-- **the homeomorphism of `V_ℂ`** -/
theorem ext_ex (hG : Germ cs Φ) : ∃ Φ' : VC cs ≃ₜ VC cs, Φ' (toVC cs 0) = toVC cs 0 ∧ ∀ e : Reg cs, Φ' e.1 = (Φ e).1 := by
  have v0 : vc cs (toVC cs 0) = 0 := by have := vc_smul (cs := cs) 0 0; simpa using this
  have s1 : IsOpenEmbedding (crv cs) := rv_emb (cs := cs)
  have s2 : IsOpenEmbedding fun e : Reg cs => vc cs (Φ e).1 := s1.comp Φ.isOpenEmbedding
  have r1 : Set.range (crv cs) = Rr (al cs) := Set.ext fun w => reg_Rr.symm
  have r2 : (Set.range fun e : Reg cs => vc cs (Φ e).1) = Rr (al cs) := by
    rw [← r1]; exact Φ.surjective.range_comp (crv cs)
  have hoff : ∀ e : Reg cs, vc cs e.1 ≠ 0 := fun e h => by
    have h1 : vc cs e.1 ∈ Rr (al cs) := reg_Rr.2 ⟨e, rfl⟩
    rw [h] at h1
    obtain ⟨i⟩ : Nonempty B := hM.1
    exact h1 ⟨simpleRoot i, (F16.CpfApi.mem_aPos cs _).2 (Or.inl ⟨⟨1, i, by rw [map_one]; rfl⟩, fun j => by unfold simpleRoot; rw [Finsupp.single_apply]; split_ifs <;> norm_num⟩)⟩ (map_zero _)
  suffices hE : ∃ F : (B → ℂ) ≃ₜ (B → ℂ), F 0 = 0 ∧ ∀ e : Reg cs, F (vc cs (Φ e).1) = crv cs e by
    obtain ⟨F, h0, h1⟩ := hE
    refine ⟨(vcH cs).trans (F.symm.trans (vcH cs).symm), ?_, fun e => ?_⟩
    · show (vcH cs).symm (F.symm (vc cs (toVC cs 0))) = _
      rw [v0, ← h0, F.symm_apply_apply, ← v0]; exact (vcH cs).symm_apply_apply _
    · show (vcH cs).symm (F.symm (vc cs e.1)) = _
      have := h1 e
      rw [show vc cs e.1 = F (vc cs (Φ e).1) from this.symm, F.symm_apply_apply]; exact (vcH cs).symm_apply_apply _
  refine ext_h s1 s2 (by rw [r1]; exact Rr_dense hM χ) (by rw [r2]; exact Rr_dense hM χ) (fun e => hoff (Φ e)) (ka_pos χ m) (fun w hw => ?_) fun τ e => ?_
  · have hz : (mc cs).symm w ≠ 0 := fun h => hw (by rw [← (mc cs).apply_symm_apply w, h, mc_apply, v0])
    obtain ⟨T, k1, k2⟩ := good_ne hM χ hm2 hst hP hG hz
    refine ⟨(mc cs).symm.transOpenPartialHomeomorph (T.transHomeomorph (vcH cs)), k1, fun e he => ?_⟩
    have he' : (mc cs).symm (vc cs (Φ e).1) ∈ T.source := he
    show vcH cs (T ((mc cs).symm (vc cs (Φ e).1))) = vc cs e.1
    rw [← mc_TT, Homeomorph.symm_apply_apply] at he' ⊢
    rw [k2 e he']; rfl
  · refine ⟨ex τ e, ?_, ?_⟩
    · show vc cs (Φ (ex τ e)).1 = _ • vc cs (Φ e).1
      rw [← mc_TT, ← mc_TT, dil χ hM hm2 hst hP, mc_apply, vc_smul]; rfl
    · rw [ex_rv]; funext i
      show _ = ((Real.exp τ : ℝ) : ℂ) * _
      rw [Complex.ofReal_exp]; rfl

end As

end EXTENDM

end

section

open Topology Filter

namespace EXTENDM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open CLMAXI (rv_emb ev_iff)

section Fi

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "crv" => CLMAXI.rv

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

theorem vc_t2 : T2Space (VC cs) := (vcH cs).isEmbedding.t2Space

theorem rot_vc (θ : ℝ) (z : V × V) : vc cs (toVC cs (ROTCM.rotL B θ z)) = Complex.exp (θ * Complex.I) • vc cs (toVC cs z) := by
  funext i
  have h1 : ∀ z : V × V, vc cs (toVC cs z) i = (z.1 i : ℂ) + (z.2 i : ℂ) * Complex.I := fun z => rfl
  rw [h1, Pi.smul_apply, h1, smul_eq_mul, ROTCM.rotL_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  push_cast
  linear_combination (-(Complex.sin θ : ℂ) * (z.2 i : ℂ)) * Complex.I_mul_I

/-- `zc θ` is the multiplication by `e^(iθ)` -/
theorem zc_mv (θ : ℝ) (e : VC cs) : zc cs θ e = mv cs ((θ : ℂ) * Complex.I) e := vc_inj cs (by
  rw [vc_mv]
  show vc cs (toVC cs (ROTCM.rotL B θ ((toVC cs).symm e))) = _
  rw [rot_vc, LinearEquiv.apply_symm_apply])

theorem cjH (e : VC cs) : cj cs e = toVC cs (cjL B ((toVC cs).symm e)) := rfl

theorem cj_contV : Continuous (cj cs : VC cs → VC cs) := by
  have : (cj cs : VC cs → VC cs) = fun e => tv cs (cjL B ((tv cs).symm e)) := rfl
  rw [this]; exact (tv cs).continuous.comp (cjL_cont.comp (tv cs).symm.continuous)

theorem cj_re {e : VC cs} : cj cs e = e ↔ e.2 = 0 := by
  constructor
  · intro h
    have h1 : (cj cs e).2 = -e.2 := by
      have h2 : (toVC cs ((toVC cs).symm e)).2 = e.2 := by rw [LinearEquiv.apply_symm_apply]
      rw [← h2]; rfl
    rw [h] at h1
    funext i
    have := congrFun h1 i
    simp only [Pi.neg_apply] at this
    simp only [Pi.zero_apply]; linarith
  · intro h
    refine vc_inj cs ?_
    rw [cj_vc]
    have : vc cs e = rc e.1 := by funext i; unfold vc cx rc; rw [h]; simp
    rw [this]; funext i
    exact Complex.conj_ofReal _

theorem sr_PR (j : B) : (simpleRoot j : V) ∈ CLHREAL.PR cs :=
  (CLHREAL.mem_PR cs).2 ⟨⟨1, j, by rw [map_one]; rfl⟩, fun k => by unfold simpleRoot; rw [Finsupp.single_apply]; split_ifs <;> norm_num⟩

/-- a point of the chamber is regular -/
theorem inCh_reg {e : VC cs} (h : InCh cs e) : e ∈ Reg cs := by
  have h1 : ∀ i, pr M (simpleRoot i) (vc cs e) = ((pr M (simpleRoot i) (vc cs e)).re : ℂ) := fun i => by
    have h2 := CLBOUND.pr_conj (M := M) (simpleRoot i) (vc cs e)
    rw [← cj_vc, cj_re.2 h.1] at h2
    exact (Complex.conj_eq_iff_re.1 h2.symm).symm
  have h2 : vc cs e ∈ CLFLOW.Rg cs := fun b hb => by
    obtain ⟨h3, h4⟩ := (CLHREAL.mem_PR cs).1 hb
    rw [CLHREAL.pr_sum]
    have h9 : ∑ i, (b i : ℂ) * pr M (simpleRoot i) (vc cs e) = ((∑ i, b i * (pr M (simpleRoot i) (vc cs e)).re : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun i _ => by rw [← h1 i]
    rw [h9]
    refine Complex.ofReal_ne_zero.2 (ne_of_gt ?_)
    have hn : ∀ i ∈ Finset.univ, 0 ≤ b i * (pr M (simpleRoot i) (vc cs e)).re := fun i _ => mul_nonneg (h4 i) (h.2 i).le
    refine lt_of_le_of_ne (Finset.sum_nonneg hn) fun h => ?_
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg hn).1 h.symm
    have h6 : b = 0 := Finsupp.ext fun i => (mul_eq_zero.1 (h5 i (Finset.mem_univ i))).resolve_right (by rename_i h0; exact (h0.2 i).ne')
    rw [h6] at h3
    obtain ⟨g, i, h7⟩ := h3
    have h8 : (simpleRoot i : V) = 0 := by
      have := congrArg (ρ cs g⁻¹) h7
      rwa [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel, map_one, map_zero] at this
    exact Finsupp.single_ne_zero.2 one_ne_zero h8
  obtain ⟨e', he⟩ := (CLFLOW.Rg_iff cs).1 h2
  rw [← vc_inj cs he]; exact e'.2

/-- the chamber is connected -/
theorem ch_conn : IsPreconnected {e : VC cs | InCh cs e} := by
  let p : (B → ℝ) → VC cs := fun x => (vcH cs).symm (rc x)
  have hp : Continuous p := (vcH cs).symm.continuous.comp (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))
  have hpv : ∀ x, vc cs (p x) = rc x := fun x => (vcH cs).apply_symm_apply _
  have h1 : {e : VC cs | InCh cs e} = p '' {x : B → ℝ | ∀ j, 0 < (pr M (simpleRoot j) (rc x)).re} := by
    ext e
    constructor
    · intro h
      have h2 : vc cs e = rc e.1 := by funext i; unfold vc cx rc; rw [h.1]; simp
      have h3 : p e.1 = e := vc_inj cs (by rw [hpv, h2])
      exact ⟨e.1, fun j => by rw [← h2]; exact h.2 j, h3⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨cj_re.1 (vc_inj cs ?_), fun j => by rw [hpv]; exact hx j⟩
      rw [cj_vc, hpv]; funext i; exact Complex.conj_ofReal _
  rw [h1]
  refine (Convex.isPreconnected ?_).image _ hp.continuousOn
  intro x hx y hy a b ha hb hab j
  have h2 : rc (a • x + b • y) = (a : ℂ) • rc x + (b : ℂ) • rc y := by funext i; unfold rc; simp
  rw [h2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have h3 := hx j; have h4 := hy j
  rcases ha.eq_or_lt with h5 | h5
  · rw [← h5] at hab ⊢; have : b = 1 := by linarith
    rw [this]; linarith
  · nlinarith [mul_pos h5 h3, mul_nonneg hb h4.le]

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ : Reg cs ≃ₜ Reg cs} (hP : IsPerReg cs χ st m Φ)

include hM hst hm2 hP in
/-- the conjugation, on the regular part -/
theorem cj_reg_comm (hC : ∀ e : Reg cs, InCh cs e.1 → InCh cs (Φ e).1) (e : Reg cs) : (Φ (cjR e)).1 = cj cs (Φ e).1 := by
  obtain ⟨e₀, h0⟩ := ch_ne hM χ
  have hv : ∀ e : Reg cs, TT Φ 1 e = (toVC cs).symm (Φ e).1 := fun e => by
    have := mc_TT (Φ := Φ) e
    rw [mc_apply] at this
    rw [← vc_inj cs this, LinearEquiv.symm_apply_apply]
  have h1 := cj_comm χ hM hm2 hst hP (e₀ := e₀) ?_ h0.1 (cjR e)
  · rw [cjR_cjR, hv, hv] at h1
    rw [cjH, ← h1, LinearEquiv.apply_symm_apply]
  · have h2 : ∀ᶠ e : Reg cs in 𝓝 e₀, ∀ j, 0 < (pr M (simpleRoot j) (vc cs e.1)).re := eventually_all.2 fun j => by
      have h3 : Continuous fun e : Reg cs => (pr M (simpleRoot j) (vc cs e.1)).re := Complex.continuous_re.comp ((pr M (simpleRoot j)).continuous.comp (rv_emb (cs := cs)).continuous)
      exact h3.continuousAt.eventually (lt_mem_nhds (h0.2 j))
    filter_upwards [h2] with e h3 h4
    have h5 : cj cs e.1 = e.1 := congrArg Subtype.val h4
    have h6 := hC e ⟨cj_re.1 h5, h3⟩
    have h7 := cj_re.2 h6.1
    rw [cjH] at h7
    rw [hv]
    have := congrArg (toVC cs).symm h7
    rwa [LinearEquiv.symm_apply_apply] at this

/-- **EXTEND at the level `m ≥ 2`** -/
theorem unitProof_EXTENDM : UNIT_EXTENDM := by
  intro B W _ _ M _ _ cs hM χ m hm2 st hst Φ hP hC hG
  have := vc_t2 (cs := cs)
  obtain ⟨Φ', h0, h1⟩ := ext_ex hM χ hm2 hst hP hG
  have dn := reg_dense (cs := cs) hM χ
  have dn' : ∀ {F G : VC cs → VC cs}, Continuous F → Continuous G → (∀ e : Reg cs, F e.1 = G e.1) → ∀ e, F e = G e := fun hF hG h => congrFun (Continuous.ext_on dn hF hG fun e he => h ⟨e, he⟩)
  have hcj : ∀ e, Φ' (cj cs e) = cj cs (Φ' e) := dn' (Φ'.continuous.comp cj_contV) (cj_contV.comp Φ'.continuous) fun e => by
    rw [h1 e, ← cj_reg_comm hM χ hm2 hst hP hC e]; exact h1 (cjR e)
  have hre : ∀ e, e.2 = 0 ↔ (Φ' e).2 = 0 := fun e => by
    rw [← cj_re, ← cj_re, ← hcj]; exact Φ'.injective.eq_iff.symm
  have hch : ∀ e, InCh cs e ↔ InCh cs (Φ' e) := by
    have fwd : ∀ e, InCh cs e → InCh cs (Φ' e) := fun e he => by
      have := h1 ⟨e, inCh_reg he⟩
      rw [show Φ' e = _ from this]; exact hC ⟨e, inCh_reg he⟩ he
    refine fun e => ⟨fwd e, fun he => ?_⟩
    obtain ⟨e₀, k0⟩ := ch_ne hM χ
    refine ⟨(hre e).2 he.1, fun j => ?_⟩
    let F : VC cs → ℝ := fun e' => (pr M (simpleRoot j) (vc cs (Φ'.symm e'))).re
    have hF : Continuous F := Complex.continuous_re.comp ((pr M (simpleRoot j)).continuous.comp ((vcH cs).continuous.comp Φ'.symm.continuous))
    have hne : ∀ e' ∈ {e : VC cs | InCh cs e}, F e' ≠ 0 := fun e' he' h => by
      obtain ⟨e₁, k1⟩ := Φ.surjective ⟨e', inCh_reg he'⟩
      have k2 : Φ'.symm e' = e₁.1 := by rw [Homeomorph.symm_apply_eq, h1, k1]
      have k3 : e₁.1.2 = 0 := (hre _).2 (by rw [h1, k1]; exact he'.1)
      have k4 : (pr M (simpleRoot j) (vc cs e₁.1)).re = 0 := by rw [← k2]; exact h
      have k5 := CLBOUND.pr_conj (M := M) (simpleRoot j) (vc cs e₁.1)
      rw [← cj_vc, cj_re.2 k3] at k5
      have k6 := Complex.conj_eq_iff_re.1 k5.symm
      rw [k4, Complex.ofReal_zero] at k6
      exact (CLFLOW.Rg_iff cs).2 ⟨e₁, rfl⟩ _ (sr_PR j) k6.symm
    have k7 : 0 < F (Φ' e₀.1) := by show 0 < (pr M (simpleRoot j) (vc cs (Φ'.symm (Φ' e₀.1)))).re; rw [Φ'.symm_apply_apply]; exact k0.2 j
    have k8 : 0 < F (Φ' e) := by
      by_contra h
      obtain ⟨e', k9, k10⟩ := ch_conn.intermediate_value he (fwd _ k0) hF.continuousOn ⟨not_lt.1 h, k7.le⟩
      exact hne e' k9 k10
    have k9 : F (Φ' e) = (pr M (simpleRoot j) (vc cs e)).re := by show (pr M (simpleRoot j) (vc cs (Φ'.symm (Φ' e)))).re = _; rw [Φ'.symm_apply_apply]
    rwa [k9] at k8
  refine ⟨Φ', ⟨h1, h0, fun g => ?_, hcj, ?_, hch, ?_⟩, ?_⟩
  · refine dn' (Φ'.continuous.comp (smulW_cont g)) ((smulW_cont g).comp Φ'.continuous) fun e => ?_
    rw [h1 e]
    have := h1 (g • e)
    rw [hP.1] at this; exact this
  · have hz : (zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) : VC cs → VC cs) = mvH cs (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) := funext fun e => zc_mv _ e
    have hzc : Continuous (zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) : VC cs → VC cs) := by rw [hz]; exact Homeomorph.continuous _
    refine dn' (Φ'.continuous.comp hzc) (hzc.comp Φ'.continuous) fun e => ?_
    rw [h1 e]
    have h2 : zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) e.1 = (ex (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) e).1 := zc_mv _ _
    rw [h2, h1]
    refine vc_inj cs ?_
    rw [← mc_TT, ze_comm χ hM hm2 hst hP]
    show vc cs (toVC cs (ROTCM.rotL B _ (TT Φ 1 e))) = vc cs (toVC cs (ROTCM.rotL B _ ((toVC cs).symm (Φ e).1)))
    rw [rot_vc, rot_vc, ← mc_apply, mc_TT, LinearEquiv.apply_symm_apply]
  · intro e he C y f A x h2 h3 h4
    rw [show Φ' e = _ from h1 ⟨e, he⟩] at h4
    obtain ⟨G, h5, h6⟩ := hP.2 ⟨e, he⟩ C y f A x h2 h3 h4
    refine ⟨G, ?_, h6⟩
    have h7 : ∀ᶠ e' in 𝓝 e, ∀ h : e' ∈ Reg cs, ∀ w, HOLM.FlatCo cs χ st m C y A x (Φ ⟨e', h⟩).1 w → w = G (vc cs e') := by
      rw [nhds_subtype_eq_comap, eventually_comap] at h5
      filter_upwards [h5] with e' h8 h using h8 ⟨e', h⟩ rfl
    filter_upwards [h7, (isOpen_reg cs).mem_nhds he] with e' h8 h9 w h10
    exact h8 h9 w (by rw [show Φ' e' = _ from h1 ⟨e', h9⟩] at h10; exact h10)
  · rintro Φ₂ ⟨k1, -⟩
    exact Homeomorph.ext (dn' Φ₂.continuous Φ'.continuous fun e => by rw [k1, h1])

end Fi

end EXTENDM

end

section

open Topology Filter

namespace EXTENDM

open F1 F16 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP HOLM

section Cv

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {st : B → B} {m : ℕ}

/-- a map with the clauses of the period theorem maps the regular part to itself, and its restriction has the three hypotheses of EXTEND -/
theorem restr {Φ' : VC cs ≃ₜ VC cs} (h : IsHolForm cs χ st m Φ') : ∃ Φ : Reg cs ≃ₜ Reg cs, (∀ e : Reg cs, Φ' e.1 = (Φ e).1) ∧ IsPerReg cs χ st m Φ ∧ (∀ e : Reg cs, InCh cs e.1 → InCh cs (Φ e).1) ∧ Germ cs Φ := by
  obtain ⟨-, hW, -, -, hC, hP⟩ := h
  have hr : ∀ e : VC cs, e ∈ Reg cs ↔ Φ' e ∈ Reg cs := fun e => forall_congr' fun t => imp_congr_right fun _ => not_congr (by rw [← hW, Φ'.injective.eq_iff])
  refine ⟨Φ'.subtype hr, fun _ => rfl, ⟨fun g e => Subtype.ext (hW g e.1), fun e C y f A x hA hx hw => ?_⟩, fun e he => (hC e.1).1 he, fun j => ⟨Φ'.symm.toOpenPartialHomeomorph, trivial, fun e _ => Φ'.symm_apply_apply e.1⟩⟩
  obtain ⟨G, g1, g2⟩ := hP e.1 e.2 C y f A x hA hx hw
  exact ⟨G, continuous_subtype_val.continuousAt.eventually g1, g2⟩

end Cv

end EXTENDM

end
