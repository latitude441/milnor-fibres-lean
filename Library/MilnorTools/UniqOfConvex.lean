/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ClosedWord

@[expose] public section

/-!
# Continuation of a chamber section to an invariant section

HAND PROOF. (1) `eqon`: two sections of the orbit map that agree near one point of a connected set agree on this set. (2) `seg`: a section continues along a segment, because the set of the parameters that are reached is open and closed. `tors`: on a star-shaped set the sections along the segments from the centre fit together. (3) `reg_loc`: the regular part of a convex open set is connected; two points lie on a complex line that meets the mirrors in isolated points.
(4) `slit_star`, `mid_wall`, `full_wall`: the condition at a wall gives a section on the full region around this wall. (5) `adj`, `chain`: near a point `z` two chambers are joined by a product of reflections that fix `z`. Induction on the word gives a section near `z`. (6) `ch_ex`, `ch_uniq`: so there are local sections at all points, and two of them agree because they agree near a point over the chamber. They fit together to one section on the full space. It is invariant under `W` and unique by (1).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.style.longLine false

namespace GEN

open Topology F1 F16 CLCHART CLSHEET

section Statement

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- `G x h`: "`h` is a section at `x`". `IsLoc cs O G`: `G` is A SHEAF OF LOCAL SECTIONS on the regular points of `O`, with values in any set `Y`. -/
structure IsLoc (cs : CoxeterSystem M W) {Y : Type} (O : Set (VC cs)) (G : VC cs → (VC cs → Y) → Prop) : Prop where
  /-- only the germ of `h` at `x` counts -/
  germ : ∀ x ∈ O ∩ Reg cs, ∀ h h' : VC cs → Y, h =ᶠ[𝓝 x] h' → G x h → G x h'
  /-- a section at `x` is a section at the points near `x` -/
  opn : ∀ x ∈ O ∩ Reg cs, ∀ h, G x h → ∀ᶠ y in 𝓝 x, G y h
  /-- (ball): `x` has a neighbourhood on which each germ of a section at one of its points extends to a section -/
  ball : ∀ x ∈ O ∩ Reg cs, ∃ V ∈ 𝓝 x, ∀ y ∈ V, y ∈ O ∩ Reg cs → ∀ h, G y h → ∃ h', (∀ z ∈ V, z ∈ O ∩ Reg cs → G z h') ∧ h' =ᶠ[𝓝 y] h
  /-- (uniq): two sections at `x` that agree near points arbitrarily close to `x` agree near `x` -/
  uniq : ∀ x ∈ O ∩ Reg cs, ∀ h h', G x h → G x h' → (∃ᶠ y in 𝓝 x, h =ᶠ[𝓝 y] h') → h =ᶠ[𝓝 x] h'

/-- `G` is `W`-invariant: if `h` is a section at `g x`, then `h ∘ g` is a section at `x` -/
def IsInv (cs : CoxeterSystem M W) {Y : Type} (O : Set (VC cs)) (G : VC cs → (VC cs → Y) → Prop) : Prop :=
  ∀ (g : W), ∀ x ∈ O ∩ Reg cs, ∀ h, G (g • x) h → G x fun y => h (g • y)

/-- (wall) at the simple reflection `s_j`, in the local form: there are one connected open set `N` in the half-turn region `Ω_j ∩ O` and a section `θ` on `N` that has the germ of `h₀` at one point `y₁` of the chamber tube
and the germ of `h₀ ∘ s_j` at one point `y₂` with `s_j y₂` in the chamber tube. (`N = Ω_j ∩ O` is permitted; `N` can also be a small neighbourhood of one point of the wall `j`, cut by `Ω_j`.) -/
def IsWall (cs : CoxeterSystem M W) {Y : Type} (O : Set (VC cs)) (G : VC cs → (VC cs → Y) → Prop) (h₀ : VC cs → Y) (j : B) : Prop :=
  ∃ (N : Set (VC cs)) (θ : VC cs → Y), IsOpen N ∧ IsPreconnected N ∧ N ⊆ Om cs j ∩ O ∧ (∀ x ∈ N, G x θ) ∧
    (∃ y₁ ∈ N, y₁ ∈ CT cs ∧ θ =ᶠ[𝓝 y₁] h₀) ∧ ∃ y₂ ∈ N, cs.simple j • y₂ ∈ CT cs ∧ θ =ᶠ[𝓝 y₂] fun y => h₀ (cs.simple j • y)

end Statement

/-- **GEN.** `W` is any finite Coxeter group (reducible is permitted), `O` an open, convex, `W`-invariant set in `V_ℂ`, `G` a `W`-invariant sheaf of local sections on the regular points of `O`, `h₀` a section on the part of the chamber tube
`C + iV` in `O`, with (wall) at each simple reflection. Then there is a function `H` that is a section at each regular point of `O`, is `h₀` on the chamber tube, and is `W`-invariant.
It is the only one: a section on all regular points of `O` that has the germ of `H` at one point is `H`. -/
def UNIT_GEN : Prop :=
  ∀ (B W Y : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (O : Set (VC cs)) (G : VC cs → (VC cs → Y) → Prop), IsLoc cs O G → IsInv cs O G →
    IsOpen O → Convex ℝ O → (∀ (g : W), ∀ x ∈ O, g • x ∈ O) → ∀ h₀ : VC cs → Y, (∀ x ∈ CT cs ∩ O, G x h₀) → (∀ j, IsWall cs O G h₀ j) →
      ∃ H : VC cs → Y, (∀ x ∈ O ∩ Reg cs, G x H) ∧ (∀ x ∈ CT cs ∩ O, H x = h₀ x) ∧ (∀ (g : W), ∀ x ∈ O ∩ Reg cs, H (g • x) = H x) ∧
        ∀ H', (∀ x ∈ O ∩ Reg cs, G x H') → ∀ y ∈ O ∩ Reg cs, H' =ᶠ[𝓝 y] H → Set.EqOn H' H (O ∩ Reg cs)

end GEN

namespace GEN

open Topology Filter Set

section Tors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Type*} {S : Set E} {G : E → (E → Y) → Prop}

/-- two sections on a connected open set that agree near one point agree -/
theorem eqon (uniq : ∀ x ∈ S, ∀ h h', G x h → G x h' → (∃ᶠ y in 𝓝 x, h =ᶠ[𝓝 y] h') → h =ᶠ[𝓝 x] h') {U : Set E} (hU : IsPreconnected U) (hUS : U ⊆ S) {h h' : E → Y} (h1 : ∀ x ∈ U, G x h) (h2 : ∀ x ∈ U, G x h')
    {y : E} (hy : y ∈ U) (e : h =ᶠ[𝓝 y] h') : ∀ z ∈ U, h =ᶠ[𝓝 z] h' := by
  have ho : IsOpen {z | h =ᶠ[𝓝 z] h'} := isOpen_iff_mem_nhds.2 fun z hz => eventually_eventually_nhds.2 hz
  exact hU.subset_of_closure_inter_subset ho ⟨y, hy, e⟩ fun z ⟨hz, hzU⟩ => uniq z (hUS hzU) h h' (h1 z hzU) (h2 z hzU) (mem_closure_iff_frequently.1 hz)

/-- continuation along a segment: a section on a convex open set round it -/
theorem seg (hSo : IsOpen S) (germ : ∀ x ∈ S, ∀ h h' : E → Y, h =ᶠ[𝓝 x] h' → G x h → G x h') (opn : ∀ x ∈ S, ∀ h, G x h → ∀ᶠ y in 𝓝 x, G y h)
    (ball : ∀ x ∈ S, ∃ V ∈ 𝓝 x, ∀ y ∈ V, y ∈ S → ∀ h, G y h → ∃ h', (∀ z ∈ V, z ∈ S → G z h') ∧ h' =ᶠ[𝓝 y] h)
    (uniq : ∀ x ∈ S, ∀ h h', G x h → G x h' → (∃ᶠ y in 𝓝 x, h =ᶠ[𝓝 y] h') → h =ᶠ[𝓝 x] h') {c z : E} (hz : segment ℝ c z ⊆ S) {h : E → Y} (hc : G c h) :
    ∃ (N : Set E) (h' : E → Y), IsOpen N ∧ Convex ℝ N ∧ N ⊆ S ∧ c ∈ N ∧ z ∈ N ∧ (∀ x ∈ N, G x h') ∧ h' =ᶠ[𝓝 c] h := by
  classical
  let γ : ℝ → E := fun t => c + t • (z - c)
  have γc : Continuous γ := by fun_prop
  have γS : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := fun t ht => hz (by rw [segment_eq_image']; exact ⟨t, ht, rfl⟩)
  let P : Set ℝ := {t | ∃ (N : Set E) (h' : E → Y), IsOpen N ∧ Convex ℝ N ∧ N ⊆ S ∧ c ∈ N ∧ γ t ∈ N ∧ (∀ x ∈ N, G x h') ∧ h' =ᶠ[𝓝 c] h}
  have Po : IsOpen P := isOpen_iff_mem_nhds.2 fun t ⟨N, h', a1, a2, a3, a4, a5, a6, a7⟩ => by
    filter_upwards [γc.continuousAt.preimage_mem_nhds (a1.mem_nhds a5)] with s hs
    exact ⟨N, h', a1, a2, a3, a4, hs, a6, a7⟩
  have γ0 : γ 0 = c := by simp [γ]
  have γ1 : γ 1 = z := by simp [γ]
  have cS : c ∈ S := by rw [← γ0]; exact γS 0 ⟨le_rfl, zero_le_one⟩
  have P0 : (0 : ℝ) ∈ P := by
    obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1 ((opn c cS h hc).and (hSo.mem_nhds cS))
    exact ⟨Metric.ball c δ, h, Metric.isOpen_ball, convex_ball _ _, fun x hx => (h1 x hx).2, Metric.mem_ball_self hδ, by rw [γ0]; exact Metric.mem_ball_self hδ, fun x hx => (h1 x hx).1, .rfl⟩
  have key : Icc (0 : ℝ) 1 ⊆ P := isPreconnected_Icc.subset_of_closure_inter_subset Po ⟨0, ⟨le_rfl, zero_le_one⟩, P0⟩ fun t ⟨ht, htI⟩ => by
    obtain ⟨V, hV, hb⟩ := ball _ (γS t htI)
    obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1 (Filter.Eventually.and hV (hSo.mem_nhds (γS t htI)))
    have h2 : ∀ᶠ s in 𝓝 t, γ s ∈ Metric.ball (γ t) δ := γc.continuousAt.eventually (Metric.ball_mem_nhds _ hδ)
    obtain ⟨s, ⟨N, h', a1, a2, a3, a4, a5, a6, a7⟩, hs⟩ := ((mem_closure_iff_frequently.1 ht).and_eventually h2).exists
    set D := Metric.ball (γ t) δ with hD
    have DS : D ⊆ S := fun x hx => (h1 x hx).2
    obtain ⟨g, g1, g2⟩ := hb _ (h1 _ hs).1 (DS hs) h' (a6 _ a5)
    have g1' : ∀ x ∈ D, G x g := fun x hx => g1 x (h1 x hx).1 (DS hx)
    have e1 : ∀ x ∈ D ∩ N, g =ᶠ[𝓝 x] h' := eqon uniq ((convex_ball _ _).inter a2).isPreconnected (fun x hx => DS hx.1) (fun x hx => g1' x hx.1) (fun x hx => a6 x hx.2) ⟨hs, a5⟩ g2
    rcases le_or_gt t s with hts | hts
    · refine ⟨N, h', a1, a2, a3, a4, ?_, a6, a7⟩
      rcases htI.1.eq_or_lt with h0 | h0
      · rw [← h0, γ0]; exact a4
      · have hs0 : 0 < s := h0.trans_le hts
        have := a2 a4 a5 (a := 1 - t / s) (b := t / s) (sub_nonneg.2 ((div_le_one hs0).2 hts)) (by positivity) (by ring)
        have e : γ t = (1 - t / s) • c + (t / s) • γ s := by
          show c + t • (z - c) = (1 - t / s) • c + (t / s) • (c + s • (z - c))
          rw [smul_add, smul_smul, div_mul_cancel₀ _ hs0.ne']; module
        rw [e]; exact this
    ·
      let f : E → Y := fun x => if x ∈ N then h' x else g x
      have f1 : ∀ x ∈ N, f =ᶠ[𝓝 x] h' := fun x hx => by
        filter_upwards [a1.mem_nhds hx] with w hw
        exact ite_eq_left hw
      have f2 : ∀ x ∈ D, f =ᶠ[𝓝 x] g := fun x hx => by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with w hw
        by_cases hwN : w ∈ N
        · show (if w ∈ N then h' w else g w) = g w
          rw [ite_eq_left hwN]; exact (e1 w ⟨hw, hwN⟩).eq_of_nhds.symm
        · exact ite_eq_right hwN
      have f3 : ∀ x ∈ N ∪ D, G x f := fun x hx => by
        rcases hx with hx | hx
        · exact germ x (a3 hx) _ _ (f1 x hx).symm (a6 x hx)
        · exact germ x (DS hx) _ _ (f2 x hx).symm (g1' x hx)
      have K : segment ℝ c (γ t) ⊆ N ∪ D := by
        rw [segment_eq_image']
        rintro _ ⟨r, hr, rfl⟩
        have e : c + r • (γ t - c) = γ (r * t) := by show c + r • (c + t • (z - c) - c) = c + (r * t) • (z - c); module
        show c + r • (γ t - c) ∈ _
        rw [e]
        have r0 : 0 ≤ r * t := mul_nonneg hr.1 htI.1
        have r1 : r * t ≤ t := mul_le_of_le_one_left htI.1 hr.2
        rcases le_or_gt (r * t) s with h3 | h3
        · left
          rcases r0.eq_or_lt with h4 | h4
          · rw [← h4, γ0]; exact a4
          · have hs0 : 0 < s := h4.trans_le h3
            have := a2 a4 a5 (a := 1 - r * t / s) (b := r * t / s) (sub_nonneg.2 ((div_le_one hs0).2 h3)) (by positivity) (by ring)
            have e : γ (r * t) = (1 - r * t / s) • c + (r * t / s) • γ s := by
              show c + (r * t) • (z - c) = (1 - r * t / s) • c + (r * t / s) • (c + s • (z - c))
              rw [smul_add, smul_smul, div_mul_cancel₀ _ hs0.ne']; module
            rw [e]; exact this
        · right
          have hd : 0 < t - s := sub_pos.2 hts
          have cb : Convex ℝ (Metric.ball (γ t) δ) := convex_ball _ _
          have := cb hs (Metric.mem_ball_self hδ) (a := (t - r * t) / (t - s)) (b := (r * t - s) / (t - s)) (div_nonneg (by linarith) hd.le) (div_nonneg (by linarith) hd.le) (by rw [← add_div]; rw [show t - r * t + (r * t - s) = t - s by ring, div_self hd.ne'])
          have e : γ (r * t) = ((t - r * t) / (t - s)) • γ s + ((r * t - s) / (t - s)) • γ t := by
            show c + (r * t) • (z - c) = ((t - r * t) / (t - s)) • (c + s • (z - c)) + ((r * t - s) / (t - s)) • (c + t • (z - c))
            have q1 : (t - r * t) / (t - s) + (r * t - s) / (t - s) = 1 := by rw [← add_div, show t - r * t + (r * t - s) = t - s by ring, div_self hd.ne']
            have q2 : (t - r * t) / (t - s) * s + (r * t - s) / (t - s) * t = r * t := by field_simp; ring
            calc c + (r * t) • (z - c) = ((t - r * t) / (t - s) + (r * t - s) / (t - s)) • c + ((t - r * t) / (t - s) * s + (r * t - s) / (t - s) * t) • (z - c) := by rw [q1, q2, one_smul]
              _ = _ := by module
          rw [e]; exact this
      have Kc : IsCompact (segment ℝ c (γ t)) := by rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)
      obtain ⟨η, hη, h5⟩ := Kc.exists_thickening_subset_open (a1.union Metric.isOpen_ball) K
      have m1 := Metric.self_subset_thickening hη (segment ℝ c (γ t))
      exact ⟨Metric.thickening η (segment ℝ c (γ t)), f, Metric.isOpen_thickening, (convex_segment _ _).thickening η, h5.trans (union_subset a3 DS), m1 (left_mem_segment _ _ _), m1 (right_mem_segment _ _ _), fun x hx => f3 x (h5 hx), (f1 c a4).trans a7⟩
  obtain ⟨N, h', a1, a2, a3, a4, a5, a6, a7⟩ := key ⟨zero_le_one, le_rfl⟩
  exact ⟨N, h', a1, a2, a3, a4, by rwa [γ1] at a5, a6, a7⟩

/-- **TORS** -/
theorem tors (hSo : IsOpen S) (germ : ∀ x ∈ S, ∀ h h' : E → Y, h =ᶠ[𝓝 x] h' → G x h → G x h') (opn : ∀ x ∈ S, ∀ h, G x h → ∀ᶠ y in 𝓝 x, G y h)
    (ball : ∀ x ∈ S, ∃ V ∈ 𝓝 x, ∀ y ∈ V, y ∈ S → ∀ h, G y h → ∃ h', (∀ z ∈ V, z ∈ S → G z h') ∧ h' =ᶠ[𝓝 y] h)
    (uniq : ∀ x ∈ S, ∀ h h', G x h → G x h' → (∃ᶠ y in 𝓝 x, h =ᶠ[𝓝 y] h') → h =ᶠ[𝓝 x] h') {c : E} (hs : StarConvex ℝ c S) {y : E} (hy : y ∈ S) {h : E → Y} (hG : G y h) :
    ∃ h', (∀ x ∈ S, G x h') ∧ h' =ᶠ[𝓝 y] h := by
  have hcS : c ∈ S := by simpa using hs hy zero_le_one le_rfl (by norm_num : (1 : ℝ) + 0 = 1)
  have sg : ∀ z ∈ S, segment ℝ c z ⊆ S := fun z hz => hs.segment_subset hz
  obtain ⟨N₁, h₁, a1, a2, a3, a4, a5, a6, a7⟩ := seg hSo germ opn ball uniq (c := y) (z := c) (by rw [segment_symm]; exact sg y hy) hG
  choose N f b1 b2 b3 b4 b5 b6 b7 using fun z : S => seg hSo germ opn ball uniq (sg z.1 z.2) (a6 c a5)
  classical
  let F : E → Y := fun z => if hz : z ∈ S then f ⟨z, hz⟩ z else h z
  have F1 : ∀ z : S, F =ᶠ[𝓝 z.1] f z := fun z => by
    filter_upwards [(b1 z).mem_nhds (b5 z)] with w hw
    have hwS := b3 z hw
    show (if hz : w ∈ S then f ⟨w, hz⟩ w else h w) = _
    rw [dite_eq_left hwS]
    exact (eqon uniq ((b2 ⟨w, hwS⟩).inter (b2 z)).isPreconnected (fun x hx => b3 z hx.2) (fun x hx => b6 _ x hx.1) (fun x hx => b6 _ x hx.2) ⟨b4 _, b4 _⟩ ((b7 _).trans (b7 z).symm) w ⟨b5 ⟨w, hwS⟩, hw⟩).eq_of_nhds
  refine ⟨F, fun x hx => germ x hx _ _ (F1 ⟨x, hx⟩).symm (b6 _ _ (b5 _)), (F1 ⟨y, hy⟩).trans (EventuallyEq.trans ?_ a7)⟩
  exact eqon uniq ((b2 ⟨y, hy⟩).inter a2).isPreconnected (fun x hx => a3 hx.2) (fun x hx => b6 _ x hx.1) (fun x hx => a6 x hx.2) ⟨b4 _, a5⟩ (b7 _) y ⟨b5 ⟨y, hy⟩, a4⟩

end Tors

end GEN

namespace GEN

open Topology Filter Set F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLMAXI CLSHEET

section Rl

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

theorem reg_loc {U : Set (VC cs)} (hU : IsOpen U) (hc : Convex ℝ U) : IsPreconnected (U ∩ Reg cs) := by
  refine isPreconnected_of_forall_pair fun u hu v hv => ?_
  let f : ℂ → VC cs := fun z => u + z.re • (v - u) + z.im • J cs (v - u)
  have hf : Continuous f := by
    have h1 : Continuous fun z : ℂ => z.re • (v - u) := Complex.continuous_re.smul continuous_const
    have h2 : Continuous fun z : ℂ => z.im • J cs (v - u) := Complex.continuous_im.smul continuous_const
    exact (continuous_const.add h1).add h2
  have f0 : f 0 = u := by simp [f]
  have f1 : f 1 = v := by simp [f]
  let bad : Set ℂ := ⋃ t : {t : W // cs.IsReflection t}, {z | t.1 • f z = f z}
  have hbad : bad.Finite := finite_iUnion fun t => (line_once cs (hu.2 t.1 t.2)).finite
  have hg : ∀ z, z ∉ bad ↔ f z ∈ Reg cs := fun z => by
    simp only [bad, Set.mem_iUnion, not_exists]
    exact ⟨fun h t ht => h ⟨t, ht⟩, fun h t => h t.1 t.2⟩
  let pt : ℝ → ℝ → ℂ := fun η t => ⟨t, η * (t * (1 - t))⟩
  have cpt : Continuous fun v : ℝ × ℝ => pt v.1 v.2 := by
    have : (fun v : ℝ × ℝ => pt v.1 v.2) = fun v => Complex.equivRealProdCLM.symm (v.2, v.1 * (v.2 * (1 - v.2))) := by funext v; apply Complex.ext <;> simp [pt]
    rw [this]; fun_prop
  have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, f (pt η t) ∈ U := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    refine (hf.comp cpt).continuousAt.eventually (hU.mem_nhds ?_)
    show f (pt 0 t) ∈ U
    have h2 := hc hu.1 hv.1 (sub_nonneg.2 ht.2) ht.1 (by ring)
    have h3 : f (pt 0 t) = (1 - t) • u + t • v := by simp only [f, pt, zero_mul, zero_smul, add_zero]; module
    rw [h3]; exact h2
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨η, ⟨e1, e2⟩, e3⟩ := ((Ioo_infinite hδ).diff (hbad.image fun b : ℂ => b.im / (b.re * (1 - b.re)))).nonempty
  have h3 := h2 (y := η) (by rw [Real.dist_eq, sub_zero, abs_of_pos e1]; exact e2)
  refine ⟨(fun t => f (pt η t)) '' Icc 0 1, ?_, ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, isPreconnected_Icc.image _ (hf.comp (cpt.comp (by fun_prop : Continuous fun t : ℝ => (η, t)))).continuousOn⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨h3 t ht, (hg _).1 fun hb => ?_⟩
    rcases ht.1.eq_or_lt with h | h
    · have : pt η t = 0 := by rw [← h]; apply Complex.ext <;> simp [pt]
      rw [this] at hb; exact (hg 0).2 (by rw [f0]; exact hu.2) hb
    rcases ht.2.eq_or_lt with h' | h'
    · have : pt η t = 1 := by rw [h']; apply Complex.ext <;> simp [pt]
      rw [this] at hb; exact (hg 1).2 (by rw [f1]; exact hv.2) hb
    · refine e3 ⟨_, hb, ?_⟩
      show η * (t * (1 - t)) / (t * (1 - t)) = η
      have : t * (1 - t) ≠ 0 := (mul_pos h (by linarith)).ne'
      field_simp
  · show f (pt η 0) = u
    have : pt η 0 = 0 := by apply Complex.ext <;> simp [pt]
    rw [this, f0]
  · show f (pt η 1) = v
    have : pt η 1 = 1 := by apply Complex.ext <;> simp [pt]
    rw [this, f1]

include cs in
/-- a point of the open chamber: the sum of the fundamental weights (copy of `INHAB.ch_ex`) -/
theorem ch_pt : ∃ x : B →₀ ℝ, IsCh M x := by
  obtain ⟨u, hu⟩ := F8.exists_isFundamentalWeights cs
  refine ⟨∑ i, u i, fun j => ?_⟩
  rw [map_sum, Finset.sum_eq_single j (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ _) h]
  · have := hu j j
    rw [ite_eq_left rfl] at this
    exact this ▸ one_pos
  · have := hu i j
    rwa [ite_eq_right hi.symm] at this

end Rl

section Gl

variable {B W Y : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {O : Set (VC cs)} {G : VC cs → (VC cs → Y) → Prop}

local notation "β" => F16.CoxeterMatrix.geometricForm M

theorem IsLoc.eqn (hG : IsLoc cs O G) {U : Set (VC cs)} (hU : IsPreconnected U) (hUS : U ⊆ O ∩ Reg cs) {h h' : VC cs → Y} (h1 : ∀ x ∈ U, G x h) (h2 : ∀ x ∈ U, G x h') {y : VC cs} (hy : y ∈ U) (e : h =ᶠ[𝓝 y] h') : ∀ z ∈ U, h =ᶠ[𝓝 z] h' :=
  eqon (E := (B → ℝ) × (B → ℝ)) hG.uniq hU hUS h1 h2 hy e

theorem IsLoc.ext (hG : IsLoc cs O G) {S : Set (VC cs)} (hSo : IsOpen S) (hS : S ⊆ O ∩ Reg cs) {c : VC cs} (hs : StarConvex ℝ c S) {y : VC cs} (hy : y ∈ S) {h : VC cs → Y} (h1 : G y h) : ∃ h', (∀ x ∈ S, G x h') ∧ h' =ᶠ[𝓝 y] h :=
  tors (E := (B → ℝ) × (B → ℝ)) (S := S) hSo (fun x hx => hG.germ x (hS hx)) (fun x hx => hG.opn x (hS hx)) (fun x hx => by
    obtain ⟨V, hV, hb⟩ := hG.ball x (hS hx)
    exact ⟨V, hV, fun y hy hyS h hh => by
      obtain ⟨h', a1, a2⟩ := hb y hy (hS hyS) h hh
      exact ⟨h', fun z hz hzS => a1 z hz (hS hzS), a2⟩⟩) (fun x hx => hG.uniq x (hS hx)) hs hy h1

/-- the germ of a translate -/
theorem gtr {h h' : VC cs → Y} (w : W) {y : VC cs} (e : h =ᶠ[𝓝 (w • y)] h') : (fun y => h (w • y)) =ᶠ[𝓝 y] fun y => h' (w • y) := ((cont_smul cs w).tendsto y).eventually e

theorem ss (i : B) (y : VC cs) : cs.simple i • cs.simple i • y = y := by rw [← mul_smul, cs.simple_mul_simple_self, one_smul]

/-- the translate of a section is a section -/
theorem sec_tr (hI : IsInv cs O G) (hOW : ∀ (g : W), ∀ x ∈ O, g • x ∈ O) {U : Set (VC cs)} (hU : U ⊆ O) {h : VC cs → Y} (h1 : ∀ x ∈ U, x ∈ Reg cs → G x h) (w : W) : ∀ x, w • x ∈ U → x ∈ Reg cs → G x fun y => h (w • y) := fun x hx hr =>
  hI w x ⟨by have := hOW w⁻¹ _ (hU hx); rwa [inv_smul_smul] at this, hr⟩ h (h1 _ hx (reg_smul cs w hr))

/-- `Ω_j ∩ N` is star-shaped, if the convex set `N` contains a point of the wall `j` and of no other wall -/
theorem slit_star {N : Set (VC cs)} (hNo : IsOpen N) (hNc : Convex ℝ N) {z₀ : VC cs} (hz : z₀ ∈ N) {j : B} (h1 : ∀ u ∈ positiveRoots cs, u ≠ simpleRoot j → 0 < ro cs u z₀) (h2 : ro cs (simpleRoot j) z₀ = 0) (h3 : io cs (simpleRoot j) z₀ = 0) :
    ∃ c, StarConvex ℝ c (Om cs j ∩ N) := by
  let e : VC cs := toVC cs (0, simpleRoot j)
  have e1 : ∀ u, ro cs u e = 0 := fun u => by rw [ro_to]; simp
  have e2 : io cs (simpleRoot j) e = 1 := by rw [io_to]; exact form_self j
  obtain ⟨t, a1, a2⟩ := ((push (v := e) (hNo.mem_nhds hz)).and self_mem_nhdsWithin).exists
  have a2 : (0 : ℝ) < t := a2
  obtain ⟨c, hc⟩ : ∃ c, c = z₀ + t • e := ⟨_, rfl⟩
  rw [← hc] at a1
  have c1 : ∀ u, ro cs u c = ro cs u z₀ := fun u => by rw [hc, map_add, map_smul, e1]; simp
  have c2 : io cs (simpleRoot j) c = t := by rw [hc, map_add, map_smul, e2, h3]; simp
  refine ⟨c, fun y hy a b ha hb hab => ⟨⟨fun u hu h => ?_, ?_⟩, hNc a1 hy.2 ha hb hab⟩⟩
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, c1]
    have h4 := h1 u hu h
    have h5 := hy.1.1 u hu h
    rcases ha.eq_or_lt with h6 | h6
    · have : b = 1 := by linarith
      rw [← h6, this]; linarith
    · have := mul_pos h6 h4
      have := mul_nonneg hb h5.le
      linarith
  · rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, c1, c2, h2]
    simp only [smul_eq_mul, mul_zero, zero_add]
    rcases hb.eq_or_lt with h4 | h4
    · right; rw [← h4]; have : a = 1 := by linarith
      rw [this]; linarith
    · rcases hy.1.2 with h5 | h5
      · left; exact mul_ne_zero h4.ne' h5
      · right; have := mul_pos h4 h5; have := mul_nonneg ha a2.le; linarith

/-- the middle of `y` and `s_j y`, `y` in the chamber tube: a point of the wall `j` only -/
theorem mid_wall {y : VC cs} (hy : y ∈ CT cs) (j : B) : ∃ z₀ : VC cs, z₀ = (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • cs.simple j • y ∧ (∀ u ∈ positiveRoots cs, u ≠ simpleRoot j → 0 < ro cs u z₀) ∧ ro cs (simpleRoot j) z₀ = 0 ∧ io cs (simpleRoot j) z₀ = 0 := by
  refine ⟨_, rfl, fun u hu hne => ?_, ?_, ?_⟩
  · rw [map_add, map_smul, map_smul, ro_smul, simple_inv, smul_eq_mul, smul_eq_mul]
    have := CT_pos cs hu hy
    have := CT_pos cs (perm_pos cs hu hne) hy
    linarith
  · rw [map_add, map_smul, map_smul, ro_smul, simple_inv, simple_neg]
    have : ro cs (-(simpleRoot j : B →₀ ℝ)) y = -ro cs (simpleRoot j) y := by unfold ro; simp
    rw [this]; simp
  · rw [map_add, map_smul, map_smul, io_smul, simple_inv, simple_neg]
    have : io cs (-(simpleRoot j : B →₀ ℝ)) y = -io cs (simpleRoot j) y := by unfold io; simp
    rw [this]; simp

/-- **the section on the whole half-turn region of `O`**, from the local form of (wall) -/
theorem full_wall (hG : IsLoc cs O G) (hI : IsInv cs O G) (hOo : IsOpen O) (hOc : Convex ℝ O) (hOW : ∀ (g : W), ∀ x ∈ O, g • x ∈ O) {h₀ : VC cs → Y} (h0 : ∀ x ∈ CT cs ∩ O, G x h₀) {j : B} (hw : IsWall cs O G h₀ j) :
    ∃ θ : VC cs → Y, (∀ x ∈ Om cs j ∩ O, G x θ) ∧ (∀ y ∈ CT cs ∩ O, θ =ᶠ[𝓝 y] h₀) ∧ ∀ y ∈ O, cs.simple j • y ∈ CT cs → θ =ᶠ[𝓝 y] fun y => h₀ (cs.simple j • y) := by
  obtain ⟨N, η, hNo, hNc, hN, n1, ⟨y₁, b1, b2, b3⟩, y₂, c1, c2, c3⟩ := hw
  have hR : Om cs j ∩ O ⊆ O ∩ Reg cs := fun x hx => ⟨hx.2, Om_reg cs j hx.1⟩
  obtain ⟨z₀, hz, z1, z2, z3⟩ := mid_wall b2 j
  have hzO : z₀ ∈ O := by rw [hz]; exact hOc (hN b1).2 (hOW _ _ (hN b1).2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c, hc⟩ := slit_star hOo hOc hzO z1 z2 z3
  obtain ⟨θ, t1, t2⟩ := hG.ext ((Om_open cs j).inter hOo) hR hc (hN b1) (n1 y₁ b1)
  have t3 : ∀ z ∈ N, θ =ᶠ[𝓝 z] η := hG.eqn hNc (hN.trans hR) (fun x hx => t1 x (hN hx)) n1 b1 t2
  refine ⟨θ, t1, fun y hy => ?_, fun y hy hy' => ?_⟩
  · exact hG.eqn ((CT_convex cs).inter hOc).isPreconnected (fun x hx => ⟨hx.2, CT_reg cs hx.1⟩) (fun x hx => t1 x ⟨CT_Om cs j hx.1, hx.2⟩) h0 ⟨b2, (hN b1).2⟩ (t2.trans b3) y hy
  · have r1 : ∀ x, cs.simple j • x ∈ CT cs → x ∈ Reg cs := fun x hx => Om_reg cs j (side_Om cs hx).1
    exact hG.eqn (U := {y | cs.simple j • y ∈ CT cs} ∩ O) ((CT_tr_convex (cs.simple j)).inter hOc).isPreconnected (fun x hx => ⟨hx.2, r1 x hx.1⟩) (fun x hx => t1 x ⟨(side_Om cs hx.1).1, hx.2⟩)
      (fun x hx => sec_tr hI hOW (U := CT cs ∩ O) (fun _ h => h.2) (fun x hx _ => h0 x hx) (cs.simple j) x ⟨hx.1, hOW _ _ hx.2⟩ (r1 x hx.1)) ⟨c2, (hN c1).2⟩ ((t3 y₂ c1).trans c3) y ⟨hy', hy⟩

/-- **one wall**: a section on a convex set that is `h₀` on the chamber tube is `h₀ ∘ s_i` on the other side of a wall `i` of the point `z` -/
theorem adj (hG : IsLoc cs O G) (hI : IsInv cs O G) (hOo : IsOpen O) (hOW : ∀ (g : W), ∀ x ∈ O, g • x ∈ O) {h₀ : VC cs → Y} (h0 : ∀ x ∈ CT cs ∩ O, G x h₀) {x : B →₀ ℝ} (hx : IsCh M x) {i : B}
    {θ : VC cs → Y} (t1 : ∀ x ∈ Om cs i ∩ O, G x θ) (t2 : ∀ y ∈ CT cs ∩ O, θ =ᶠ[𝓝 y] h₀) (t3 : ∀ y ∈ O, cs.simple i • y ∈ CT cs → θ =ᶠ[𝓝 y] fun y => h₀ (cs.simple i • y))
    {U : Set (VC cs)} (hUo : IsOpen U) (hU : Convex ℝ U) (hUR : U ⊆ O ∩ Reg cs) {z : VC cs} (hz : z ∈ U) (hz0 : ∀ j, 0 ≤ ro cs (simpleRoot j) z) (hzi : ro cs (simpleRoot i) z = 0)
    {τ : VC cs → Y} (hτ : ∀ x ∈ U, G x τ) (h : ∀ y ∈ U, y ∈ CT cs → τ =ᶠ[𝓝 y] h₀) : ∀ y ∈ U, cs.simple i • y ∈ CT cs → τ =ᶠ[𝓝 y] fun y => h₀ (cs.simple i • y) := by
  have hs : ∀ y : VC cs, cs.simple i • cs.simple i • y = y := ss i
  let v : VC cs := toVC cs (x - (1 * β (simpleRoot i) x) • simpleRoot i, 0)
  have v1 : ∀ u ∈ positiveRoots cs, u ≠ simpleRoot i → 0 < ro cs u v := fun u hu hne => by rw [ro_to]; exact wallpt cs hx hu hne zero_le_one one_le_two
  have v2 : ro cs (simpleRoot i) v = 0 := by rw [ro_to, map_sub, map_smul, form_self]; simp
  have v3 : io cs (simpleRoot i) v = 0 := by rw [io_to]; simp
  obtain ⟨t, h1, ht⟩ := ((push (v := v) (hUo.mem_nhds hz)).and self_mem_nhdsWithin).exists
  have ht' : (0 : ℝ) < t := ht
  set z1 := z + t • v
  have w1 : ro cs (simpleRoot i) z1 = 0 := by rw [map_add, map_smul, v2, hzi]; simp
  have w2 : io cs (simpleRoot i) z1 ≠ 0 := by rw [map_add, map_smul, v3]; simpa using io_ne cs (hUR hz).2 hzi
  have hz0' : ∀ u ∈ positiveRoots cs, 0 ≤ ro cs u z := fun u hu => by
    rw [ro_expand]; exact Finset.sum_nonneg fun j _ => mul_nonneg (hu.2 j) (hz0 j)
  have w3 : ∀ u ∈ positiveRoots cs, u ≠ simpleRoot i → 0 < ro cs u z1 := fun u hu hne => by
    rw [map_add, map_smul, smul_eq_mul]; have := mul_pos ht' (v1 u hu hne); linarith [hz0' u hu]
  obtain ⟨V, Θ, hVo, hz1V, k1, k2, k3⟩ : ∃ (V : Set (VC cs)) (Θ : VC cs → Y), IsOpen V ∧ z1 ∈ V ∧ (∀ y ∈ V ∩ (O ∩ Reg cs), G y Θ) ∧ (∀ y ∈ CT cs ∩ O, Θ =ᶠ[𝓝 y] h₀) ∧ ∀ y ∈ O, cs.simple i • y ∈ CT cs → Θ =ᶠ[𝓝 y] fun y => h₀ (cs.simple i • y) := by
    rcases lt_or_gt_of_ne w2 with h2 | h2
    · refine ⟨{y | cs.simple i • y ∈ Om cs i}, fun y => θ (cs.simple i • y), (Om_open cs i).preimage (cont_smul cs _), ⟨fun u hu hne => ?_, Or.inr ?_⟩,
        fun y hy => sec_tr hI hOW (U := Om cs i ∩ O) (fun _ h => h.2) (fun x hx _ => t1 x hx) (cs.simple i) y ⟨hy.1, hOW _ _ hy.2.1⟩ hy.2.2, fun y hy => ?_, fun y hy hy' => gtr _ (t2 _ ⟨hy', hOW _ _ hy⟩)⟩
      · rw [wall_fix cs w1]; exact w3 u hu hne
      · rw [io_smul, simple_inv, simple_neg]
        have : io cs (-(simpleRoot i : B →₀ ℝ)) z1 = -io cs (simpleRoot i) z1 := by unfold io; simp
        rw [this]; linarith
      · have := gtr (cs.simple i) (t3 (cs.simple i • y) (hOW _ _ hy.2) (by rw [hs]; exact hy.1))
        simpa only [hs] using this
    · exact ⟨Om cs i, θ, Om_open cs i, ⟨w3, Or.inr h2⟩, fun y hy => t1 y ⟨hy.1, hy.2.1⟩, t2, t3⟩
  obtain ⟨N, hNo, hNc, hzN, hN⟩ := cnv (Filter.Eventually.and (hUo.mem_nhds h1) (hVo.mem_nhds hz1V))
  have hN1 : N ⊆ U := fun y hy => (hN y hy).1
  have w4 : ∀ j, 0 ≤ ro cs (simpleRoot j) z1 := fun j => by
    by_cases hj : j = i
    · rw [hj, w1]
    · exact (w3 _ (simple_pos cs j) (simple_ne hj)).le
  obtain ⟨r, r1, hr⟩ := ((push (v := toVC cs (x, 0)) (hNo.mem_nhds hzN)).and self_mem_nhdsWithin).exists
  have r2 := push_CT w4 (base_CT (cs := cs) hx) hr
  have m1 := hG.eqn hNc.isPreconnected (hN1.trans hUR) (fun y hy => hτ y (hN1 hy)) (fun y hy => k1 y ⟨(hN y hy).2, hUR (hN1 hy)⟩) r1 ((h _ (hN1 r1) r2).trans (k2 _ ⟨r2, (hUR (hN1 r1)).1⟩).symm)
  have r3 : cs.simple i • z1 ∈ {y : VC cs | cs.simple i • y ∈ N} := by show cs.simple i • cs.simple i • z1 ∈ N; rw [hs]; exact hzN
  obtain ⟨q, q1, hq⟩ := ((push (v := toVC cs (x, 0)) ((hNo.preimage (cont_smul cs (cs.simple i))).mem_nhds r3)).and self_mem_nhdsWithin).exists
  have q2 : cs.simple i • z1 + q • toVC cs (x, 0) ∈ CT cs := push_CT (fun j => by rw [wall_fix cs w1]; exact w4 j) (base_CT (cs := cs) hx) hq
  set y2 := cs.simple i • (cs.simple i • z1 + q • toVC cs (x, 0))
  have q3 : cs.simple i • y2 ∈ CT cs := by show cs.simple i • cs.simple i • (cs.simple i • z1 + q • toVC cs (x, 0)) ∈ CT cs; rw [hs]; exact q2
  have q4 : y2 ∈ N := q1
  have m2 := hG.eqn (U := U ∩ {y | cs.simple i • y ∈ CT cs}) (hU.inter (CT_tr_convex (cs.simple i))).isPreconnected (fun y hy => hUR hy.1) (fun y hy => hτ y hy.1)
    (fun y hy => sec_tr hI hOW (U := CT cs ∩ O) (fun _ h => h.2) (fun x hx _ => h0 x hx) (cs.simple i) y ⟨hy.2, hOW _ _ (hUR hy.1).1⟩ (hUR hy.1).2) (y := y2) ⟨hN1 q4, q3⟩ ((m1 _ q4).trans (k3 _ (hUR (hN1 q4)).1 q3))
  exact fun y hy hy' => m2 y ⟨hy, hy'⟩

/-- the sections on the half-turn regions of `O` -/
def HL (cs : CoxeterSystem M W) (O : Set (VC cs)) (G : VC cs → (VC cs → Y) → Prop) (h₀ : VC cs → Y) : Prop :=
  ∀ j, ∃ θ : VC cs → Y, (∀ x ∈ Om cs j ∩ O, G x θ) ∧ (∀ y ∈ CT cs ∩ O, θ =ᶠ[𝓝 y] h₀) ∧ ∀ y ∈ O, cs.simple j • y ∈ CT cs → θ =ᶠ[𝓝 y] fun y => h₀ (cs.simple j • y)

/-- **the walls of one point**: products of reflections in the walls of `z` -/
theorem chain (hG : IsLoc cs O G) (hI : IsInv cs O G) (hOo : IsOpen O) (hOW : ∀ (g : W), ∀ x ∈ O, g • x ∈ O) {h₀ : VC cs → Y} (h0 : ∀ x ∈ CT cs ∩ O, G x h₀) {x : B →₀ ℝ} (hx : IsCh M x) (hL : HL cs O G h₀)
    {U : Set (VC cs)} (hUo : IsOpen U) (hU : Convex ℝ U) (hUR : U ⊆ O ∩ Reg cs) {z : VC cs} (hz : z ∈ U)
    (hz0 : ∀ j, 0 ≤ ro cs (simpleRoot j) z) {τ : VC cs → Y} (hτ : ∀ x ∈ U, G x τ) (h : ∀ y ∈ U, y ∈ CT cs → τ =ᶠ[𝓝 y] h₀) :
    ∀ (l : List B), (∀ i ∈ l, ro cs (simpleRoot i) z = 0) → ∀ y ∈ U, cs.wordProd l • y ∈ CT cs → τ =ᶠ[𝓝 y] fun y => h₀ (cs.wordProd l • y)
  | [], _, y, hy, hy' => by simp only [cs.wordProd_nil, one_smul] at hy' ⊢; exact h y hy hy'
  | i :: l, hl, y, hy, hy' => by
    have hl' : ∀ j ∈ l, ro cs (simpleRoot j) z = 0 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have ih := chain hG hI hOo hOW h0 hx hL hUo hU hUR hz hz0 hτ h l hl'
    set v := cs.wordProd l with hv
    have hf := word_fix l hl'
    obtain ⟨θ, t1, t2, t3⟩ := hL i
    have hvv : ∀ y : VC cs, v⁻¹ • v • y = y := fun y => inv_smul_smul v y
    have hOv : ∀ y : VC cs, v⁻¹ • y ∈ U → y ∈ O ∩ Reg cs := fun y hy => ⟨by have := hOW v _ (hUR hy).1; rwa [smul_inv_smul] at this, (reg_smul_iff cs v⁻¹ y).1 (hUR hy).2⟩
    have key := adj hG hI hOo hOW h0 hx t1 t2 t3 (U := {y | v⁻¹ • y ∈ U}) (hUo.preimage (cont_smul cs _)) (hU.linear_preimage (rho cs v⁻¹)) hOv (z := v • z)
      (by show v⁻¹ • v • z ∈ U; rw [hvv]; exact hz) (fun j => by rw [hf]; exact hz0 j) (by rw [hf]; exact hl i List.mem_cons_self)
      (fun y hy => sec_tr hI hOW (fun _ h => (hUR h).1) (fun x hx _ => hτ x hx) v⁻¹ y hy (hOv y hy).2) (fun y hy hy' => by
        have := gtr v⁻¹ (ih (v⁻¹ • y) hy (by rw [smul_inv_smul]; exact hy'))
        simpa only [smul_inv_smul] using this) (v • y) (by show v⁻¹ • v • y ∈ U; rw [hvv]; exact hy) (by rw [← mul_smul, ← cs.wordProd_cons]; exact hy')
    have := gtr v key
    simpa only [hvv, cs.wordProd_cons, ← hv, mul_smul] using this

/-- `(U, τ)` is a chart of the global section near `z` -/
def Ch (O : Set (VC cs)) (G : VC cs → (VC cs → Y) → Prop) (h₀ : VC cs → Y) (z : VC cs) (U : Set (VC cs)) (τ : VC cs → Y) : Prop :=
  IsOpen U ∧ Convex ℝ U ∧ z ∈ U ∧ U ⊆ O ∩ Reg cs ∧ (∀ x ∈ U, G x τ) ∧ ∀ (w : W), ∀ y ∈ U, w • y ∈ CT cs → τ =ᶠ[𝓝 y] fun y => h₀ (w • y)

theorem ch_ex (hG : IsLoc cs O G) (hI : IsInv cs O G) (hOo : IsOpen O) (hOW : ∀ (g : W), ∀ x ∈ O, g • x ∈ O) {h₀ : VC cs → Y} (h0 : ∀ x ∈ CT cs ∩ O, G x h₀) {x : B →₀ ℝ} (hx : IsCh M x) (hL : HL cs O G h₀)
    {z : VC cs} (hz : z ∈ O ∩ Reg cs) : ∃ U τ, Ch O G h₀ z U τ := by
  have h1 : ∀ᶠ y in 𝓝 z, y ∈ O ∩ Reg cs ∧ ∀ w : W, w • y ∈ CT cs → ∀ i, 0 ≤ ro cs (simpleRoot i) (w • z) := by
    refine Filter.Eventually.and ((hOo.inter (isOpen_reg cs)).mem_nhds hz) (eventually_all.2 fun w => ?_)
    by_cases h : ∀ i, 0 ≤ ro cs (simpleRoot i) (w • z)
    · exact Filter.Eventually.of_forall fun y _ => h
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have hc : Continuous fun y : VC cs => ro cs (simpleRoot i) (w • y) := (ro_cont cs _).comp (cont_smul cs w)
      filter_upwards [(hc.tendsto z).eventually (gt_mem_nhds hi)] with y hy h
      exact absurd (h i) (not_lt.2 hy.le)
  obtain ⟨V, hV, hb⟩ := hG.ball z hz
  obtain ⟨U, hUo, hU, hzU, h2⟩ := cnv (h1.and hV)
  have hUR : U ⊆ O ∩ Reg cs := fun y hy => (h2 y hy).1.1
  obtain ⟨w₁, hw₁, y₁, hy₁, hy₁'⟩ := near_ch hx z (hUo.mem_nhds hzU)
  obtain ⟨τ, hτ, e1⟩ := hb y₁ (h2 _ hy₁).2 (hUR hy₁) _ (sec_tr hI hOW (U := CT cs ∩ O) (fun _ h => h.2) (fun x hx _ => h0 x hx) w₁ y₁ ⟨hy₁', hOW _ _ (hUR hy₁).1⟩ (hUR hy₁).2)
  have hτ : ∀ x ∈ U, G x τ := fun x hx => hτ x (h2 x hx).2 (hUR hx)
  refine ⟨U, τ, hUo, hU, hzU, hUR, hτ, fun w y hy hwy => ?_⟩
  have hO1 : ∀ y : VC cs, w₁⁻¹ • y ∈ U → y ∈ O ∩ Reg cs := fun y hy => ⟨by have := hOW w₁ _ (hUR hy).1; rwa [smul_inv_smul] at this, (reg_smul_iff cs w₁⁻¹ y).1 (hUR hy).2⟩
  have b1 : ∀ y ∈ {y : VC cs | w₁⁻¹ • y ∈ U}, G y fun y => τ (w₁⁻¹ • y) := fun y hy => sec_tr hI hOW (fun _ h => (hUR h).1) (fun x hx _ => hτ x hx) w₁⁻¹ y hy (hO1 y hy).2
  have b2 : Convex ℝ {y : VC cs | w₁⁻¹ • y ∈ U} := hU.linear_preimage (rho cs w₁⁻¹)
  have b3 : ∀ y ∈ {y : VC cs | w₁⁻¹ • y ∈ U}, y ∈ CT cs → (fun y => τ (w₁⁻¹ • y)) =ᶠ[𝓝 y] h₀ := fun y hy hy' => by
    have e2 := gtr (h := τ) (h' := fun y => h₀ (w₁ • y)) w₁⁻¹ (y := w₁ • y₁) (by rw [inv_smul_smul]; exact e1)
    simp only [smul_inv_smul] at e2
    exact hG.eqn (b2.inter (CT_convex cs)).isPreconnected (fun y hy => hO1 y hy.1) (fun y hy => b1 y hy.1) (fun y hy => h0 y ⟨hy.2, (hO1 y hy.1).1⟩) (y := w₁ • y₁) ⟨by show w₁⁻¹ • w₁ • y₁ ∈ U; rw [inv_smul_smul]; exact hy₁, hy₁'⟩
      e2 y ⟨hy, hy'⟩
  have b4 : (w * w₁⁻¹) • w₁ • z = w • z := by rw [mul_smul, inv_smul_smul]
  obtain ⟨l, l1, l2⟩ := closed_word cs (e := w₁ • z) (w := w * w₁⁻¹) hw₁ (by rw [b4]; exact (h2 y hy).1.2 w hwy)
  have b5 : ∀ y : VC cs, (w * w₁⁻¹) • w₁ • y = w • y := fun y => by rw [mul_smul, inv_smul_smul]
  have key := chain hG hI hOo hOW h0 hx hL (hUo.preimage (cont_smul cs w₁⁻¹)) b2 hO1 (z := w₁ • z) (by show w₁⁻¹ • w₁ • z ∈ U; rw [inv_smul_smul]; exact hzU) hw₁ b1 b3 l l1 (w₁ • y)
    (by show w₁⁻¹ • w₁ • y ∈ U; rw [inv_smul_smul]; exact hy) (by rw [l2, b5]; exact hwy)
  have := gtr w₁ key
  simpa only [l2, b5, inv_smul_smul] using this

/-- two charts agree -/
theorem ch_uniq (hG : IsLoc cs O G) {h₀ : VC cs → Y} {x : B →₀ ℝ} (hx : IsCh M x) {z z' : VC cs} {U U' : Set (VC cs)} {τ τ' : VC cs → Y} (h : Ch O G h₀ z U τ) (h' : Ch O G h₀ z' U' τ') {y : VC cs} (hy : y ∈ U) (hy' : y ∈ U') : τ =ᶠ[𝓝 y] τ' := by
  obtain ⟨a1, a2, -, a4, a5, a6⟩ := h
  obtain ⟨b1, b2, -, -, b5, b6⟩ := h'
  obtain ⟨w, -, y1, hy1, hw⟩ := near_ch hx y ((a1.inter b1).mem_nhds ⟨hy, hy'⟩)
  exact hG.eqn (a2.inter b2).isPreconnected (fun y hy => a4 hy.1) (fun y hy => a5 y hy.1) (fun y hy => b5 y hy.2) hy1 ((a6 w y1 hy1.1 hw).trans (b6 w y1 hy1.2 hw).symm) y ⟨hy, hy'⟩

theorem unitProof_GEN : UNIT_GEN := by
  intro B W Y _ _ M _ _ cs O G hG hI hOo hOc hOW h₀ h0 hw
  classical
  obtain ⟨x, hx⟩ := ch_pt cs
  have hL : HL cs O G h₀ := fun j => full_wall hG hI hOo hOc hOW h0 (hw j)
  choose U τ hC using fun z : (O ∩ Reg cs : Set (VC cs)) => ch_ex hG hI hOo hOW h0 hx hL z.2
  let H : VC cs → Y := fun z => if hz : z ∈ O ∩ Reg cs then τ ⟨z, hz⟩ z else h₀ z
  have H1 : ∀ z : (O ∩ Reg cs : Set (VC cs)), H =ᶠ[𝓝 z.1] τ z := fun z => by
    filter_upwards [(hC z).1.mem_nhds (hC z).2.2.1] with y hy
    have hyR := (hC z).2.2.2.1 hy
    show (if hz : y ∈ O ∩ Reg cs then τ ⟨y, hz⟩ y else h₀ y) = _
    rw [dite_eq_left hyR]
    exact (ch_uniq hG hx (hC ⟨y, hyR⟩) (hC z) (hC ⟨y, hyR⟩).2.2.1 hy).eq_of_nhds
  have H2 : ∀ x ∈ O ∩ Reg cs, G x H := fun x hx => hG.germ x hx _ _ (H1 ⟨x, hx⟩).symm ((hC ⟨x, hx⟩).2.2.2.2.1 x (hC ⟨x, hx⟩).2.2.1)
  refine ⟨H, H2, fun y hy => ?_, fun w y hy => ?_, fun H' h1 y hy h2 => fun z hz => ?_⟩
  · have hyR : y ∈ O ∩ Reg cs := ⟨hy.2, CT_reg cs hy.1⟩
    have := (hC ⟨y, hyR⟩).2.2.2.2.2 1 y (hC ⟨y, hyR⟩).2.2.1 (by rw [one_smul]; exact hy.1)
    simp only [one_smul] at this
    exact ((H1 ⟨y, hyR⟩).trans this).eq_of_nhds
  · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hC ⟨y, hy⟩
    have hwy : w • y ∈ O ∩ Reg cs := ⟨hOW _ _ hy.1, reg_smul cs w hy.2⟩
    have hR : ∀ y', w⁻¹ • y' ∈ U ⟨y, hy⟩ → y' ∈ O ∩ Reg cs := fun y' h => ⟨by have := hOW w _ (c4 h).1; rwa [smul_inv_smul] at this, (reg_smul_iff cs w⁻¹ y').1 (c4 h).2⟩
    have h1 : Ch O G h₀ (w • y) {y' | w⁻¹ • y' ∈ U ⟨y, hy⟩} fun y' => τ ⟨y, hy⟩ (w⁻¹ • y') :=
      ⟨c1.preimage (cont_smul cs _), c2.linear_preimage (rho cs w⁻¹), by show w⁻¹ • w • y ∈ U _; rw [inv_smul_smul]; exact c3, hR, fun y' h => sec_tr hI hOW (fun _ h => (c4 h).1) (fun x hx _ => c5 x hx) w⁻¹ y' h (hR y' h).2, fun w' y' h hw' => by
        have := gtr w⁻¹ (c6 (w' * w) (w⁻¹ • y') h (by rw [mul_smul, smul_inv_smul]; exact hw'))
        simpa only [mul_smul, smul_inv_smul] using this⟩
    have h2 := ((H1 ⟨w • y, hwy⟩).trans (ch_uniq hG hx (hC ⟨w • y, hwy⟩) h1 (hC _).2.2.1 h1.2.2.1)).eq_of_nhds
    rw [h2, (H1 ⟨y, hy⟩).eq_of_nhds]
    show τ _ (w⁻¹ • w • y) = _
    rw [inv_smul_smul]
  · exact (hG.eqn (reg_loc cs hOo hOc) (fun _ h => h) h1 H2 hy h2 z hz).eq_of_nhds

end Gl

end GEN
