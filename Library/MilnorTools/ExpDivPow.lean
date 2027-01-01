/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.CellSmul
public import Library.MilnorTools.ImgFlip
public import Library.MilnorTools.CoordCont
public import Library.MilnorTools.PlanCloses
public import Library.MilnorTools.CvSmul
public import Library.MilnorTools.ExistsLog

@[expose] public section

/-!
# Plane maps, cells and the belt step at the even levels

HAND PROOF. The result (`unitProof_BELT`): let the rank be at least 3 and `m ≥ 1` even. If the labels of a belt facet at its vertices of one time are one cell,
and those at its vertices of the next time are one cell, then the two cells are equal.

PART 1, plane maps. A plane map (`PM`) is a continuous map of `ℂ²`, homogeneous of degree `d`, with 0 only at 0, with finite fibres, real, which keeps the two
axes and is a local homeomorphism where the ratio `v = z₂/z₁` is not real or is positive.

(1) Lifts are unique (`lift_uniq`) and extend along rays (`ext_ray`). `sepa`: a curve in the upper half plane from 0 to infinity separates the negative from the
positive reals, by the lemma that disjoint arcs do not cross.

(2) `stay`, `strip`: take a lift over the points `(1, a e^(it))`, `0 ≤ t ≤ jπ`, for small `a`, with ratio in the upper half plane, whose two border lines extend
to all `a > 0`. Then the lift extends to all `a > 0`. At a first exit the ratio would be real and not 0. If it is negative, follow the lift back to a small `a`
and then the arc back to the positive border line: by (1) this path meets the other border curve, and uniqueness of lifts gives a contradiction near `a = 0`. If
it is positive, the map is a real local homeomorphism there, so the ratio would be real before the exit also.

(3) `germ_exists`, `germ_lift`: near the first axis the map is, in the ratio, `c k(w)^κ` with `k(w) = w (1 + …)` and `1 ≤ κ ≤ d`. So `k` of the ratio of a lift
is `(a/c)^(1/κ) e^(it/κ)` times a root of unity.

(4) `edge`: two lifts over the edge between the axes that have the same real ends are equal, if one of them is real with positive ratio. By (3) the quotient of
the two germs is a `κ`-th root of unity `ω`. If `ω` is not real, take the lift or its conjugate in the upper half plane; the strip of (2) joins the two lifts,
and at the second axis it gives `e^(ijπ/d) = 1` with `0 < j < 2d`, which is false. If `ω` is real, the signs show that the two lifts agree near 0, and so
everywhere.

(5) `Hub.turn`: if `2p` successive half turns round a centre have different germs, then `p < κ`. `compare`: so the lift round one centre can be carried along
the strip and gives the sections round the other centre.

PART 2, cells. The equivariant flat map `Q` has finitely many cells and finite fibres, and its cells cover (`cells_fin`, `cover`, `fib_fin`). On a plane cut out
by mirrors `Q` is a plane map (`Pl.pm`); its differential is onto the plane there, by the average over the reflections (`Pl.dsurj`). Near a vertex the section
of a cell stays in the plane (`Nr.plane`), and a half turn over a wall keeps the section on the wall (`flip_keep`).

PART 3, the belt. The cells at the vertices of one time are a star, and its chains of half turns are the hub of (5) (`star_of`, `Star.hub`). `bridge` uses
`compare` and `edgeB` uses `edge`: the section of the belt cell and that of the label at a vertex of the other time agree over the edges near that vertex
(`coreB`). By `fin`, a cell with these section values is the label (`side`). As the rank is at least 3, one of the two times has at least two vertices, and the
two directions are symmetric.

FIDELITY. Support file: it states no printed result of a paper.
-/

set_option linter.style.longLine false

section

set_option linter.style.longLine false

set_option linter.unusedVariables false

set_option linter.deprecated false

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

namespace PLN

open Set Filter Topology Complex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- the points at which `P` is a local homeomorphism -/
def Lh (P : E → F) : Set E := {z | ∃ e : OpenPartialHomeomorph E F, (∀ y, e y = P y) ∧ z ∈ e.source}

theorem lh_nhds {P : E → F} {z : E} (h : z ∈ Lh P) : Lh P ∈ 𝓝 z := by
  obtain ⟨e, h1, h2⟩ := h
  exact mem_of_superset (e.open_source.mem_nhds h2) fun y hy => ⟨e, h1, hy⟩

theorem lh_open (P : E → F) : IsOpen (Lh P) := isOpen_iff_mem_nhds.2 fun _ h => lh_nhds h

theorem lh_inj {P : E → F} {z : E} (h : z ∈ Lh P) : ∃ U ∈ 𝓝 z, InjOn P U := by
  obtain ⟨e, h1, h2⟩ := h
  exact ⟨e.source, e.open_source.mem_nhds h2, fun a ha b hb hab => e.injOn ha hb (by rw [h1, h1, hab])⟩

theorem lhR (P : E → F) : IsLocalHomeomorph fun z : Lh P => P z.1 := by
  have hloc : IsLocalHomeomorphOn P (Lh P) := IsLocalHomeomorphOn.mk _ _ fun z hz => by
    obtain ⟨e, h1, h2⟩ := hz
    exact ⟨e, h2, fun y _ => (h1 y).symm⟩
  have h3 : IsLocalHomeomorph (Subtype.val : Lh P → E) := (lh_open P).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ] at h3 ⊢
  exact hloc.comp h3 fun x _ => x.2

/-- two lifts on a connected set that agree at one point agree; one of them has regular values -/
theorem lift_uniq (P : E → F) {A : Type*} [TopologicalSpace A] {S : Set A} (hS : IsPreconnected S) {f g : A → E} (hf : ContinuousOn f S) (hg : ContinuousOn g S) (hr : ∀ x ∈ S, f x ∈ Lh P)
    (hfg : ∀ x ∈ S, P (f x) = P (g x)) {x₀ : A} (h0 : x₀ ∈ S) (h : f x₀ = g x₀) : ∀ x ∈ S, f x = g x := by
  haveI : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have hf' := continuousOn_iff_continuous_restrict.1 hf
  have hg' := continuousOn_iff_continuous_restrict.1 hg
  have hcl : IsClosed {x : S | f x = g x} := isClosed_eq hf' hg'
  have hop : IsOpen {x : S | f x = g x} := isOpen_iff_mem_nhds.2 fun x (hx : f x = g x) => by
    obtain ⟨U, hU, hi⟩ := lh_inj (hr x x.2)
    have h1 : ∀ᶠ y in 𝓝 x, S.restrict f y ∈ U := hf'.continuousAt.eventually hU
    have h2 : ∀ᶠ y in 𝓝 x, S.restrict g y ∈ U := hg'.continuousAt.eventually (by change U ∈ 𝓝 (g x); rw [← hx]; exact hU)
    filter_upwards [h1, h2] with y h1 h2 using hi h1 h2 (hfg y y.2)
  have := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨⟨x₀, h0⟩, h⟩
  intro x hx
  have h' : (⟨x, hx⟩ : S) ∈ {x : S | f x = g x} := by rw [this]; trivial
  exact h'

variable [FiniteDimensional ℂ E]

/-- the limit of a lift at the end of a segment -/
theorem lim_end {P : E → F} {d : ℕ} (hd : 1 ≤ d) {p q : F} {r₀ r₁ : ℝ} (H : TRAP.Hom P d (p + (r₁ : ℂ) • q)) (h01 : r₀ < r₁) {ψ : ℝ → E} (hc : ContinuousOn ψ (Ioo r₀ r₁)) (hl : ∀ r ∈ Ioo r₀ r₁, P (ψ r) = p + (r : ℂ) • q) :
    ∃ z, P z = p + (r₁ : ℂ) • q ∧ Tendsto ψ (𝓝[<] r₁) (𝓝 z) := by
  obtain ⟨x, ⟨h1, h2⟩, -⟩ := TRAP.position E F P d (-q) (p + (r₁ : ℂ) • q) hd H {0} (r₁ - r₀) (fun a _ => ψ (r₁ - a)) isPreconnected_singleton (singleton_nonempty _) (by linarith)
    (hc.comp (by fun_prop) fun z hz => ⟨by have := hz.1.2; change r₀ < r₁ - z.1; linarith, by have := hz.1.1; change r₁ - z.1 < r₁; linarith⟩)
    (fun a ha t ht => by
      rw [mem_singleton_iff.1 ht, hl _ ⟨by linarith [ha.2], by linarith [ha.1]⟩]
      simp only [ofReal_zero, zero_mul, Complex.exp_zero, one_smul]; push_cast; rw [sub_smul, smul_neg]; abel)
  have h3 := h2 0 rfl
  simp only [ofReal_zero, zero_div, zero_mul, Complex.exp_zero, one_smul] at h3
  refine ⟨x, h1, ?_⟩
  have h4 : Tendsto (fun r : ℝ => r₁ - r) (𝓝[<] r₁) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun r : ℝ => r₁ - r) (𝓝 r₁) (𝓝 (r₁ - r₁)) := (continuous_const.sub continuous_id).tendsto _
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr using sub_pos.2 (mem_Iio.1 hr)
  exact (h3.comp h4).congr fun r => by simp

/-- **extension of a lift along a ray** -/
theorem ext_ray {P : E → F} (hP : Continuous P) {d : ℕ} (hd : 1 ≤ d) {p q : F} (H : ∀ r : ℝ, 0 < r → TRAP.Hom P d (p + (r : ℂ) • q)) {a₀ : ℝ} (ha₀ : 0 < a₀) {φ : ℝ → E} (hc : ContinuousOn φ (Ioo 0 a₀))
    (hl : ∀ r ∈ Ioo 0 a₀, P (φ r) = p + (r : ℂ) • q) (hr : ∀ r ∈ Ioo 0 a₀, φ r ∈ Lh P)
    (hext : ∀ (r₁ : ℝ) (ψ : ℝ → E), 0 < r₁ → ContinuousOn ψ (Ioc 0 r₁) → (∀ r ∈ Ioc 0 r₁, P (ψ r) = p + (r : ℂ) • q) → (∀ r ∈ Ioo 0 r₁, ψ r ∈ Lh P) → (∀ r ∈ Ioo 0 a₀, r < r₁ → ψ r = φ r) → ψ r₁ ∈ Lh P) :
    ∃ ψ : ℝ → E, ContinuousOn ψ (Ioi 0) ∧ (∀ r, 0 < r → P (ψ r) = p + (r : ℂ) • q ∧ ψ r ∈ Lh P) ∧ ∀ r ∈ Ioo 0 a₀, ψ r = φ r := by
  let S : Set ℝ := {b | a₀ ≤ b ∧ ∃ ψ : ℝ → E, ContinuousOn ψ (Ioo 0 b) ∧ (∀ r ∈ Ioo 0 b, P (ψ r) = p + (r : ℂ) • q ∧ ψ r ∈ Lh P) ∧ ∀ r ∈ Ioo 0 a₀, ψ r = φ r}
  have hS0 : a₀ ∈ S := ⟨le_rfl, φ, hc, fun r h => ⟨hl r h, hr r h⟩, fun _ _ => rfl⟩
  have huniq : ∀ b b' : ℝ, ∀ ψ ψ' : ℝ → E, (ContinuousOn ψ (Ioo 0 b) ∧ (∀ r ∈ Ioo 0 b, P (ψ r) = p + (r : ℂ) • q ∧ ψ r ∈ Lh P) ∧ ∀ r ∈ Ioo 0 a₀, ψ r = φ r) →
      (ContinuousOn ψ' (Ioo 0 b') ∧ (∀ r ∈ Ioo 0 b', P (ψ' r) = p + (r : ℂ) • q ∧ ψ' r ∈ Lh P) ∧ ∀ r ∈ Ioo 0 a₀, ψ' r = φ r) → a₀ ≤ b → a₀ ≤ b' → ∀ r, 0 < r → r < b → r < b' → ψ r = ψ' r := by
    rintro b b' ψ ψ' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩ hb hb' r h0 hrb hrb'
    have hs : Ioo 0 (min b b') ⊆ Ioo 0 b := Ioo_subset_Ioo_right (min_le_left _ _)
    have hs' : Ioo 0 (min b b') ⊆ Ioo 0 b' := Ioo_subset_Ioo_right (min_le_right _ _)
    have hm : a₀ ≤ min b b' := le_min hb hb'
    refine lift_uniq P isPreconnected_Ioo (h1.mono hs) (h1'.mono hs') (fun x hx => (h2 x (hs hx)).2) (fun x hx => by rw [(h2 x (hs hx)).1, (h2' x (hs' hx)).1]) (x₀ := a₀ / 2) ⟨by linarith, by linarith⟩ ?_ r ⟨h0, lt_min hrb hrb'⟩
    rw [h3 _ ⟨by linarith, by linarith⟩, h3' _ ⟨by linarith, by linarith⟩]
  have hglue : ∀ T : Set ℝ, T ⊆ S → T.Nonempty → ∃ ψ : ℝ → E, ∀ b ∈ T, ContinuousOn ψ (Ioo 0 b) ∧ (∀ r ∈ Ioo 0 b, P (ψ r) = p + (r : ℂ) • q ∧ ψ r ∈ Lh P) ∧ ∀ r ∈ Ioo 0 a₀, ψ r = φ r := by
    intro T hT hne
    choose! g hg using fun b (hb : b ∈ T) => (hT hb).2
    have hge : ∀ b ∈ T, a₀ ≤ b := fun b hb => (hT hb).1
    classical
    let ψ : ℝ → E := fun r => if h : ∃ b ∈ T, r < b then g h.choose r else 0
    have key : ∀ b ∈ T, ∀ r ∈ Ioo 0 b, ψ r = g b r := by
      intro b hb r hrb
      have h : ∃ b ∈ T, r < b := ⟨b, hb, hrb.2⟩
      have h' := h.choose_spec
      simp only [ψ, dif_pos h]
      exact huniq _ _ _ _ (hg _ h'.1) (hg b hb) (hge _ h'.1) (hge b hb) r hrb.1 h'.2 hrb.2
    refine ⟨ψ, fun b hb => ⟨(hg b hb).1.congr (key b hb), fun r hr => by rw [key b hb r hr]; exact (hg b hb).2.1 r hr, fun r hr => ?_⟩⟩
    rw [key b hb r ⟨hr.1, hr.2.trans_le (hge b hb)⟩]; exact (hg b hb).2.2 r hr
  have hstep : ∀ b ∈ S, ∃ b' ∈ S, b < b' := by
    rintro b ⟨hb, ψ, h1, h2, h3⟩
    have hb0 : 0 < b := ha₀.trans_le hb
    obtain ⟨z, hz, hlim⟩ := lim_end hd (H b hb0) hb0 h1 fun r hr => (h2 r hr).1
    let ψ₁ : ℝ → E := fun r => if r < b then ψ r else z
    have e1 : ∀ r, r < b → ψ₁ r = ψ r := fun r hr => if_pos hr
    have e2 : ψ₁ b = z := if_neg (lt_irrefl _)
    have hc1 : ContinuousOn ψ₁ (Ioc 0 b) := by
      intro r hr
      rcases hr.2.lt_or_eq with h | h
      · refine ContinuousAt.continuousWithinAt ?_
        refine ((h1 r ⟨hr.1, h⟩).continuousAt (Ioo_mem_nhds hr.1 h)).congr ?_
        filter_upwards [Iio_mem_nhds h] with x hx using (e1 x hx).symm
      · subst h
        rw [← Ioo_insert_right hb0, continuousWithinAt_insert_self]
        unfold ContinuousWithinAt
        rw [e2, nhdsWithin_Ioo_eq_nhdsLT hb0]
        exact hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx using (e1 x hx).symm)
    have hz' : z ∈ Lh P := by
      rw [← e2]
      refine hext b ψ₁ hb0 hc1 (fun r hr => ?_) (fun r hr => by rw [e1 r hr.2]; exact (h2 r hr).2) fun r hr hrb => by rw [e1 r hrb]; exact h3 r hr
      rcases hr.2.lt_or_eq with h | h
      · rw [e1 r h]; exact (h2 r ⟨hr.1, h⟩).1
      · rw [h, e2]; exact hz
    obtain ⟨e, he, hze⟩ := hz'
    have hcl : Continuous fun r : ℝ => p + (r : ℂ) • q := by fun_prop
    have hpb : p + (b : ℂ) • q ∈ e.target := by rw [← hz, ← he]; exact e.map_source hze
    let g : ℝ → E := fun r => e.symm (p + (r : ℂ) • q)
    have hgb : g b = z := by simp only [g]; rw [← hz, ← he]; exact e.left_inv hze
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hcl.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hpb))
    have hgt : ∀ r, |r - b| < δ → p + (r : ℂ) • q ∈ e.target := fun r hr => hball (by rwa [Metric.mem_ball, Real.dist_eq])
    have hgc : ∀ r, |r - b| < δ → ContinuousAt g r := fun r hr => ContinuousAt.comp (f := fun r : ℝ => p + (r : ℂ) • q) (e.continuousAt_symm (hgt r hr)) hcl.continuousAt
    have hgl : ∀ r, |r - b| < δ → P (g r) = p + (r : ℂ) • q ∧ g r ∈ Lh P := fun r hr => ⟨by rw [← he]; exact e.right_inv (hgt r hr), e, he, e.map_target (hgt r hr)⟩
    have hδb : ∀ r ∈ Ioc (max (b - δ) 0) b, |r - b| < δ := fun r hr => by rw [abs_lt]; have := (le_max_left _ _).trans_lt hr.1; constructor <;> linarith [hr.2]
    have hagree : ∀ r ∈ Ioc (max (b - δ) 0) b, g r = ψ₁ r := by
      refine lift_uniq P isPreconnected_Ioc (fun r hr => (hgc r (hδb r hr)).continuousWithinAt) (hc1.mono (Ioc_subset_Ioc_left (le_max_right _ _))) (fun r hr => (hgl r (hδb r hr)).2) (fun r hr => ?_) (x₀ := b) ⟨max_lt (by linarith) hb0, le_rfl⟩ (by rw [hgb, e2])
      rw [(hgl r (hδb r hr)).1]
      rcases hr.2.lt_or_eq with h | h
      · rw [e1 r h, (h2 r ⟨(le_max_right _ _).trans_lt hr.1, h⟩).1]
      · rw [h, e2, hz]
    let ψ₂ : ℝ → E := fun r => if r < b then ψ r else g r
    have f1 : ∀ r, r < b → ψ₂ r = ψ r := fun r hr => if_pos hr
    have f2 : ∀ r, b ≤ r → ψ₂ r = g r := fun r hr => if_neg (not_lt.2 hr)
    refine ⟨b + δ, ⟨by linarith, ψ₂, ?_, ?_, fun r hr => by rw [f1 r (hr.2.trans_le hb)]; exact h3 r hr⟩, by linarith⟩
    · intro r hr
      refine ContinuousAt.continuousWithinAt ?_
      by_cases h : r < b
      · refine ((h1 r ⟨hr.1, h⟩).continuousAt (Ioo_mem_nhds hr.1 h)).congr ?_
        filter_upwards [Iio_mem_nhds h] with x hx using (f1 x hx).symm
      · refine (hgc r (by rw [abs_lt]; constructor <;> linarith [hr.2, not_lt.1 h])).congr ?_
        filter_upwards [Ioi_mem_nhds (show max (b - δ) 0 < r from (max_lt (by linarith) hb0).trans_le (not_lt.1 h))] with x hx
        by_cases h' : x < b
        · rw [f1 x h', ← e1 x h']; exact hagree x ⟨hx, h'.le⟩
        · rw [f2 x (not_lt.1 h')]
    · intro r hr
      by_cases h : r < b
      · rw [f1 r h]; exact h2 r ⟨hr.1, h⟩
      · rw [f2 r (not_lt.1 h)]; exact hgl r (by rw [abs_lt]; constructor <;> linarith [hr.2, not_lt.1 h])
  have hunb : ¬ BddAbove S := by
    intro hb
    obtain ⟨ψ, hψ⟩ := hglue S subset_rfl ⟨a₀, hS0⟩
    have hle : a₀ ≤ sSup S := le_csSup hb hS0
    have hmem : ∀ r, r < sSup S → ∃ b ∈ S, r < b := fun r hr => exists_lt_of_lt_csSup ⟨a₀, hS0⟩ hr
    have hin : sSup S ∈ S := by
      refine ⟨hle, ψ, fun r hr => ?_, fun r hr => ?_, (hψ a₀ hS0).2.2⟩
      · obtain ⟨b, hb', hrb⟩ := hmem r hr.2
        exact ((hψ b hb').1.continuousAt (Ioo_mem_nhds hr.1 hrb)).continuousWithinAt
      · obtain ⟨b, hb', hrb⟩ := hmem r hr.2
        exact (hψ b hb').2.1 r ⟨hr.1, hrb⟩
    obtain ⟨b', hb', hlt⟩ := hstep _ hin
    exact absurd (le_csSup hb hb') (not_le.2 hlt)
  obtain ⟨ψ, hψ⟩ := hglue S subset_rfl ⟨a₀, hS0⟩
  have hmem : ∀ r, ∃ b ∈ S, r < b := fun r => by
    by_contra h; push Not at h
    exact hunb ⟨r, fun b hb => h b hb⟩
  refine ⟨ψ, fun r hr => ?_, fun r hr => ?_, (hψ a₀ hS0).2.2⟩
  · obtain ⟨b, hb, hrb⟩ := hmem r
    exact ((hψ b hb).1.continuousAt (Ioo_mem_nhds hr hrb)).continuousWithinAt
  · obtain ⟨b, hb, hrb⟩ := hmem r
    exact (hψ b hb).2.1 r ⟨hr, hrb⟩

/-- **lifts on lines fit together** -/
theorem joint {P : E → F} {J : Set ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀) {Ψ : ℝ → ℝ → E} {c : ℝ × ℝ → F} (hcc : Continuous c) (hsm : ContinuousOn (fun z : ℝ × ℝ => Ψ z.1 z.2) (Ioo 0 a₀ ×ˢ J))
    (hln : ∀ t ∈ J, ContinuousOn (fun a => Ψ a t) (Ioi 0)) (hl : ∀ a, 0 < a → ∀ t ∈ J, P (Ψ a t) = c (a, t) ∧ Ψ a t ∈ Lh P) : ContinuousOn (fun z : ℝ × ℝ => Ψ z.1 z.2) (Ioi 0 ×ˢ J) := by
  have key : ∀ r₁ : ℝ, a₀ / 2 < r₁ → ContinuousOn (fun z : ℝ × ℝ => Ψ z.1 z.2) (Icc (a₀ / 2) r₁ ×ˢ J) := by
    intro r₁ hr₁
    have hT : 0 < r₁ - a₀ / 2 := by linarith
    let s : unitInterval → ℝ := fun t => a₀ / 2 + t.1 * (r₁ - a₀ / 2)
    have hs0 : ∀ t, 0 < s t := fun t => by have := mul_nonneg t.2.1 hT.le; simp only [s]; linarith
    have hsc : Continuous s := by fun_prop
    let f : C(unitInterval × J, F) := ⟨fun x => c (s x.1, x.2.1), by fun_prop⟩
    let g : unitInterval × J → Lh P := fun x => ⟨Ψ (s x.1) x.2.1, (hl _ (hs0 _) _ x.2.2).2⟩
    have hg : Continuous g := by
      refine (lhR P).continuous_lift (T2Space.isSeparatedMap _) f (g := g) (funext fun x => (hl _ (hs0 x.1) _ x.2.2).1) ?_ ?_
      · refine Continuous.subtype_mk ?_ _
        have h1 := continuousOn_iff_continuous_restrict.1 (hsm.comp (f := fun t : ℝ => (a₀ / 2, t)) (s := J) (by fun_prop) fun t ht => ⟨⟨by linarith, by simp only; linarith⟩, ht⟩)
        refine h1.congr fun t => ?_
        simp [s, Set.restrict]
      · intro t
        refine Continuous.subtype_mk ?_ _
        exact (hln t.1 t.2).comp_continuous hsc fun x => hs0 x
    have hg' : Continuous fun x : unitInterval × J => Ψ (s x.1) x.2.1 := continuous_subtype_val.comp hg
    rw [continuousOn_iff_continuous_restrict]
    have hin : ∀ z : ↥(Icc (a₀ / 2) r₁ ×ˢ J), (z.1.1 - a₀ / 2) / (r₁ - a₀ / 2) ∈ unitInterval := fun z =>
      ⟨div_nonneg (by linarith [z.2.1.1]) hT.le, (div_le_one hT).2 (by linarith [z.2.1.2])⟩
    have hu : Continuous fun z : ↥(Icc (a₀ / 2) r₁ ×ˢ J) => ((⟨(z.1.1 - a₀ / 2) / (r₁ - a₀ / 2), hin z⟩, ⟨z.1.2, z.2.2⟩) : unitInterval × J) := by fun_prop
    refine (hg'.comp hu).congr fun z => ?_
    simp only [Function.comp, s, Set.restrict]
    rw [div_mul_cancel₀ _ hT.ne']; congr 1; ring
  rintro ⟨a, t⟩ ⟨ha, ht⟩
  have ha' : (0 : ℝ) < a := ha
  by_cases h : a < a₀
  · refine ((hsm (a, t) ⟨⟨ha', h⟩, ht⟩).mono_of_mem_nhdsWithin ?_)
    exact mem_nhdsWithin.2 ⟨Ioo 0 a₀ ×ˢ univ, isOpen_Ioo.prod isOpen_univ, ⟨⟨ha', h⟩, trivial⟩, fun z hz => ⟨hz.1.1, hz.2.2⟩⟩
  · refine ((key (a + 1) (by linarith)) (a, t) ⟨⟨by linarith, by linarith⟩, ht⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Ioo (a₀ / 2) (a + 1) ×ˢ univ, isOpen_Ioo.prod isOpen_univ, ⟨⟨by simp only; linarith, by simp only; linarith⟩, trivial⟩, fun z hz => ⟨⟨hz.1.1.1.le, hz.1.1.2.le⟩, hz.2.2⟩⟩

end PLN

end

section

set_option linter.style.longLine false

set_option linter.unusedVariables false

set_option linter.deprecated false

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

namespace PLN

open Set Filter Topology Complex

/-- the coordinate `z₂ / z₁` of the line of `z` -/
noncomputable def v (z : ℂ × ℂ) : ℂ := z.2 / z.1

/-- **a plane map**: continuous, homogeneous of degree `d`, zero only at `0`, with finite fibres off `0`, it commutes with the conjugation and maps each of the two axes into itself; it is a local homeomorphism at each point whose coordinate `z₂ / z₁` is not real or is positive -/
structure PM (P : ℂ × ℂ → ℂ × ℂ) (d : ℕ) : Prop where
  cont : Continuous P
  hom : ∀ (c : ℂ) z, P (c • z) = c ^ d • P z
  zero : ∀ z, P z = 0 → z = 0
  fin : ∀ y, y ≠ 0 → {z | P z = y}.Finite
  conj : ∀ z : ℂ × ℂ, P ((starRingEnd ℂ) z.1, (starRingEnd ℂ) z.2) = ((starRingEnd ℂ) (P z).1, (starRingEnd ℂ) (P z).2)
  ax1 : ∀ z : ℂ × ℂ, z.1 = 0 → (P z).1 = 0
  ax2 : ∀ z : ℂ × ℂ, z.2 = 0 → (P z).2 = 0
  reg : ∀ z : ℂ × ℂ, z.1 ≠ 0 → ((v z).im ≠ 0 ∨ 0 < (v z).re) → z ∈ Lh P

variable {P : ℂ × ℂ → ℂ × ℂ} {d : ℕ}

theorem PM.toHom (hP : PM P d) {y : ℂ × ℂ} (hy : y ≠ 0) : TRAP.Hom P d y := ⟨hP.cont, hP.hom, hP.zero, hP.fin y hy⟩

theorem one_ne (ρ : ℂ) : ((1, ρ) : ℂ × ℂ) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)

theorem PM.ne1 (hP : PM P d) {z : ℂ × ℂ} {ρ : ℂ} (h : P z = (1, ρ)) : z.1 ≠ 0 := fun h0 => by
  have := hP.ax1 z h0; rw [h] at this; exact one_ne_zero this

theorem PM.vne (hP : PM P d) {z : ℂ × ℂ} {ρ : ℂ} (h : P z = (1, ρ)) (hρ : ρ ≠ 0) : v z ≠ 0 := fun h0 => by
  rcases div_eq_zero_iff.1 h0 with h1 | h1
  · have := hP.ax2 z h1; rw [h] at this; exact hρ this
  · exact hP.ne1 h h1

theorem v_smul {c : ℂ} (hc : c ≠ 0) (z : ℂ × ℂ) : v (c • z) = v z := by
  simp only [v, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  by_cases h : z.1 = 0
  · simp [h]
  · field_simp

theorem eq_smul {z w : ℂ × ℂ} (hz : z.1 ≠ 0) (hw : w.1 ≠ 0) (h : v z = v w) : w = (w.1 / z.1) • z := by
  refine Prod.ext ?_ ?_
  · simp [div_mul_cancel₀ _ hz]
  · have h' : z.2 / z.1 = w.2 / w.1 := h
    rw [div_eq_div_iff hz hw] at h'
    simp only [Prod.smul_snd, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hz, ← h', mul_comm]

/-- two points on one line with values `(1, ρ)`, `(1, ρ')` differ by a root of one -/
theorem PM.same_v (hP : PM P d) {z w : ℂ × ℂ} {ρ ρ' : ℂ} (hz : P z = (1, ρ)) (hw : P w = (1, ρ')) (h : v z = v w) : ∃ c : ℂ, c ≠ 0 ∧ c ^ d = 1 ∧ w = c • z ∧ ρ = ρ' := by
  have h1 := hP.ne1 hz
  have h2 := hP.ne1 hw
  have h3 := eq_smul h1 h2 h
  have h4 : P w = (w.1 / z.1) ^ d • P z := by rw [← hP.hom, ← h3]
  rw [hz, hw] at h4
  have h5 : (1 : ℂ) = (w.1 / z.1) ^ d * 1 := congrArg Prod.fst h4
  have h6 : ρ' = (w.1 / z.1) ^ d * ρ := congrArg Prod.snd h4
  rw [mul_one] at h5
  exact ⟨w.1 / z.1, div_ne_zero h2 h1, h5.symm, h3, by rw [h6, ← h5, one_mul]⟩

theorem v_conj (z : ℂ × ℂ) : v ((starRingEnd ℂ) z.1, (starRingEnd ℂ) z.2) = (starRingEnd ℂ) (v z) := by simp [v]

/-- a point on a real line has a real value -/
theorem PM.real (hP : PM P d) {z : ℂ × ℂ} {ρ : ℂ} (hz : P z = (1, ρ)) (h : (v z).im = 0) : ρ.im = 0 := by
  have h1 : P ((starRingEnd ℂ) z.1, (starRingEnd ℂ) z.2) = (1, (starRingEnd ℂ) ρ) := by rw [hP.conj, hz]; simp
  obtain ⟨c, -, -, -, h2⟩ := hP.same_v hz h1 (by rw [v_conj, conj_eq_iff_im.2 h])
  exact conj_eq_iff_im.1 h2.symm

/-- near a regular point on a real line, a lift of real values is on real lines -/
theorem PM.real_near (hP : PM P d) {X : Type*} {l : Filter X} {ψ : X → ℂ × ℂ} {ρ : X → ℂ} {z : ℂ × ℂ} {ρ₀ : ℂ} (hψ : ∀ᶠ x in l, P (ψ x) = (1, ρ x) ∧ (ρ x).im = 0) (hz : P z = (1, ρ₀)) (hlim : Tendsto ψ l (𝓝 z))
    (hr : z ∈ Lh P) (h : (v z).im = 0) : ∀ᶠ x in l, (v (ψ x)).im = 0 := by
  have h1 : P ((starRingEnd ℂ) z.1, (starRingEnd ℂ) z.2) = (1, (starRingEnd ℂ) ρ₀) := by rw [hP.conj, hz]; simp
  obtain ⟨c, hc0, hc, h2, -⟩ := hP.same_v h1 hz (by rw [v_conj, conj_eq_iff_im.2 h])
  obtain ⟨U, hU, hi⟩ := lh_inj hr
  have h3 : Tendsto (fun x => c • (((starRingEnd ℂ) (ψ x).1, (starRingEnd ℂ) (ψ x).2) : ℂ × ℂ)) l (𝓝 z) := by
    have h4 : Continuous fun w : ℂ × ℂ => c • (((starRingEnd ℂ) w.1, (starRingEnd ℂ) w.2) : ℂ × ℂ) := by
      have := Complex.continuous_conj
      fun_prop
    have := (h4.tendsto z).comp hlim
    rwa [← h2] at this
  filter_upwards [hψ, hlim.eventually hU, h3.eventually hU] with x h4 h5 h6
  have h7 : ψ x = c • (((starRingEnd ℂ) (ψ x).1, (starRingEnd ℂ) (ψ x).2) : ℂ × ℂ) := hi h5 h6 (by
    rw [hP.hom, hc, one_smul, hP.conj, h4.1, conj_eq_iff_im.2 h4.2]; simp)
  have h8 := congrArg v h7
  rw [v_smul hc0, v_conj] at h8
  exact conj_eq_iff_im.1 h8.symm

theorem v_cont {X : Type*} [TopologicalSpace X] {S : Set X} {ψ : X → ℂ × ℂ} (h : ContinuousOn ψ S) (h0 : ∀ x ∈ S, (ψ x).1 ≠ 0) : ContinuousOn (fun x => v (ψ x)) S :=
  (continuous_snd.comp_continuousOn h).div (continuous_fst.comp_continuousOn h) h0

/-- **SEPARATION** (Lemma 6.1 of PROOF-EVENM): a curve in the upper half plane from `0` to `∞` meets each curve from a negative to a positive number -/
theorem sepa {α : ℝ → ℂ} (hα : ContinuousOn α (Ioi 0)) (hαH : ∀ r, 0 < r → 0 < (α r).im) (hα0 : Tendsto α (𝓝[>] 0) (𝓝 0)) (hα1 : Tendsto (fun r => ‖α r‖) atTop atTop)
    {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) {x y : ℝ} (hx : x < 0) (hy : 0 < y) (h0 : γ 0 = x) (h1 : γ 1 = y) (hH : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (γ t).im) (hd : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ r, 0 < r → γ t ≠ α r) : False := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 - x := ⟨_, rfl⟩
  let τ : ℂ → ℂ := fun w => -(w + M)⁻¹
  have τim : ∀ w : ℂ, 0 < w.im → 0 < (τ w).im := fun w hw => by
    have h : w + M ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith
    simp only [τ, neg_im, inv_im, add_im, ofReal_im, add_zero, neg_div, neg_neg]
    exact div_pos hw (normSq_pos.2 h)
  have τc : ∀ w : ℂ, w + M ≠ 0 → ContinuousAt τ w := fun w hw => ((continuousAt_id.add continuousAt_const).inv₀ hw).neg
  have τi : Function.Injective τ := fun a b h => by simpa [τ] using h
  have τr : ∀ r : ℝ, τ r = ((-(r + M)⁻¹ : ℝ) : ℂ) := fun r => by simp [τ]
  let δ₀ : ℝ → ℂ := fun t => τ (α (t / (1 - t)))
  have hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < t / (1 - t) := fun t ht => div_pos ht.1 (by linarith [ht.2])
  have hne : ∀ w : ℂ, 0 < w.im → w + M ≠ 0 := fun w hw h => by have := congrArg Complex.im h; simp at this; linarith
  have c1 : ContinuousOn δ₀ (Ioo 0 1) := fun t ht => by
    have e1 : ContinuousAt (fun t : ℝ => t / (1 - t)) t := continuousAt_id.div (by fun_prop) (by linarith [ht.2])
    have e2 : ContinuousAt α (t / (1 - t)) := (hα _ (hpos t ht)).continuousAt (Ioi_mem_nhds (hpos t ht))
    exact (ContinuousAt.comp (f := fun t : ℝ => α (t / (1 - t))) (τc _ (hne _ (hαH _ (hpos t ht)))) (ContinuousAt.comp (f := fun t : ℝ => t / (1 - t)) e2 e1)).continuousWithinAt
  have hM0 : (M : ℂ) ≠ 0 := by rw [Ne, ofReal_eq_zero]; linarith
  have l0 : Tendsto δ₀ (𝓝[>] 0) (𝓝 ((-(M)⁻¹ : ℝ) : ℂ)) := by
    have e1 : Tendsto (fun t : ℝ => t / (1 - t)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : ContinuousAt (fun t : ℝ => t / (1 - t)) 0 := continuousAt_id.div (by fun_prop) (by norm_num)
        have := this.tendsto; simp only [zero_div] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using hpos t ht
    have e2 := (τc 0 (by rwa [zero_add])).tendsto.comp (hα0.comp e1)
    have e3 : τ 0 = ((-(M)⁻¹ : ℝ) : ℂ) := by simp [τ]
    rwa [e3] at e2
  have l1 : Tendsto δ₀ (𝓝[<] 1) (𝓝 ((0 : ℝ) : ℂ)) := by
    have e1 : Tendsto (fun t : ℝ => t / (1 - t)) (𝓝[<] 1) atTop := by
      have e2 : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : ContinuousAt (fun t : ℝ => 1 - t) 1 := by fun_prop
          have := this.tendsto; rw [sub_self] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.2 (mem_Iio.1 ht)
      have e3 : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
      exact (e3.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp e2)).congr fun t => by simp [div_eq_mul_inv]
    have e2 := hα1.comp e1
    have e3 : Tendsto (fun t : ℝ => ‖α (t / (1 - t)) + M‖) (𝓝[<] 1) atTop := by
      refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (-‖(M : ℂ)‖) e2)
      have := norm_sub_le (α (t / (1 - t)) + M) M
      rw [add_sub_cancel_right] at this
      simp only [Function.comp]; linarith
    have e4 : Tendsto (fun t : ℝ => (α (t / (1 - t)) + M)⁻¹) (𝓝[<] 1) (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 (by simp only [norm_inv]; exact e3.inv_tendsto_atTop)
    simpa [δ₀, τ] using e4.neg
  let δ := extendFrom (Ioo (0 : ℝ) 1) δ₀
  have hδ : ∀ t ∈ Ioo (0 : ℝ) 1, δ t = δ₀ t := fun t ht => extendFrom_extends c1 t ht
  have hδc : ContinuousOn δ (Icc 0 1) := continuousOn_Icc_extendFrom_Ioo c1 l0 l1
  have A1 : TRAP.Arc δ (-(M)⁻¹) 0 := ⟨hδc, eq_lim_at_left_extendFrom_Ioo zero_lt_one l0, eq_lim_at_right_extendFrom_Ioo zero_lt_one l1, fun t h0 h1 => by
    rw [hδ t ⟨h0, h1⟩]; exact τim _ (hαH _ (hpos t ⟨h0, h1⟩))⟩
  have hγ0 : ∀ t ∈ Icc (0 : ℝ) 1, γ t + M ≠ 0 := by
    intro t ht
    rcases ht.1.lt_or_eq with h | h
    · rcases ht.2.lt_or_eq with h' | h'
      · exact hne _ (hH t ⟨h, h'⟩)
      · rw [h', h1, ← ofReal_add, Ne, ofReal_eq_zero]; linarith
    · rw [← h, h0, ← ofReal_add, Ne, ofReal_eq_zero]; linarith
  have A2 : TRAP.Arc (fun t => τ (γ t)) (-(x + M)⁻¹) (-(y + M)⁻¹) := ⟨fun t ht => ContinuousAt.comp_continuousWithinAt (f := γ) (τc _ (hγ0 t ht)) (hγ t ht), by simp only [h0, τr], by simp only [h1, τr], fun t h0 h1 => τim _ (hH t ⟨h0, h1⟩)⟩
  refine TRAP.nocross _ _ _ _ _ _ A2 A1 (fun t ht u hu h => ?_) ⟨?_, ?_, ?_⟩
  · rw [hδ u hu] at h
    exact hd t ht _ (hpos u hu) (τi h)
  · have : x + M = 1 := by linarith
    rw [this, inv_one, neg_lt_neg_iff]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  · rw [neg_lt_neg_iff]
    exact inv_strictAnti₀ (by linarith) (by linarith)
  · rw [neg_lt_zero]; exact inv_pos.2 (by linarith)

end PLN

end

section

set_option linter.style.longLine false

set_option linter.unusedVariables false

set_option linter.deprecated false

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

namespace PLN

open Set Filter Topology Complex

variable {P : ℂ × ℂ → ℂ × ℂ} {d : ℕ}

/-- the data of the strip: a lift `Φ` of the points `(1, a e^(it))`, `0 < a < a₀`, `0 ≤ t ≤ j π`, whose two border lines extend to all `a > 0` -/
structure Strip (P : ℂ × ℂ → ℂ × ℂ) (j : ℕ) (a₀ : ℝ) (Φ : ℝ → ℝ → ℂ × ℂ) (α β : ℝ → ℂ × ℂ) : Prop where
  pos : 0 < a₀
  one : 1 ≤ j
  cont : ContinuousOn (fun z : ℝ × ℝ => Φ z.1 z.2) (Ioo 0 a₀ ×ˢ Icc 0 (j * Real.pi))
  lift : ∀ a ∈ Ioo 0 a₀, ∀ t ∈ Icc 0 (j * Real.pi), P (Φ a t) = (1, a * exp (t * I))
  up : ∀ a ∈ Ioo 0 a₀, ∀ t ∈ Ioc 0 (j * Real.pi), 0 < (v (Φ a t)).im
  ne : ∀ a ∈ Ioo 0 a₀, ∀ t ∈ Ico 0 (j * Real.pi), v (Φ a t) ≠ v (Φ a (j * Real.pi))
  βc : ContinuousOn β (Ioi 0)
  βl : ∀ a, 0 < a → P (β a) = ((1, (a : ℂ)) : ℂ × ℂ) ∧ (v (β a)).im = 0 ∧ 0 < (v (β a)).re
  βe : ∀ a ∈ Ioo 0 a₀, β a = Φ a 0
  αc : ContinuousOn α (Ioi 0)
  αl : ∀ a, 0 < a → P (α a) = (1, a * exp ((j * Real.pi : ℝ) * I)) ∧ 0 < (v (α a)).im
  αe : ∀ a ∈ Ioo 0 a₀, α a = Φ a (j * Real.pi)
  α0 : Tendsto (fun a => v (α a)) (𝓝[>] 0) (𝓝 0)
  α1 : Tendsto (fun a => ‖v (α a)‖) atTop atTop

theorem val_ne {a t : ℝ} (ha : 0 < a) : (a : ℂ) * exp (t * I) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 ha.ne') (exp_ne_zero _)

theorem val_norm {a t : ℝ} (ha : 0 < a) : ‖(a : ℂ) * exp (t * I)‖ = a := by rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg ha.le]

/-- a lift on a line `t` stays in the upper half plane -/
theorem stay (hP : PM P d) {j : ℕ} {a₀ : ℝ} {Φ : ℝ → ℝ → ℂ × ℂ} {α β : ℝ → ℂ × ℂ} (S : Strip P j a₀ Φ α β) {t : ℝ} (ht : t ∈ Ioo 0 (j * Real.pi)) {r₁ : ℝ} {ψ : ℝ → ℂ × ℂ} (h1 : 0 < r₁) (hc : ContinuousOn ψ (Ioc 0 r₁))
    (hl : ∀ r ∈ Ioc 0 r₁, P (ψ r) = (1, r * exp (t * I))) (he : ∀ r ∈ Ioo 0 a₀, r < r₁ → ψ r = Φ r t) : ∀ r ∈ Ioc 0 r₁, 0 < (v (ψ r)).im := by
  have hn1 : ∀ r ∈ Ioc 0 r₁, (ψ r).1 ≠ 0 := fun r hr => hP.ne1 (hl r hr)
  have hvc := v_cont hc hn1
  have hgc : ContinuousOn (fun r => (v (ψ r)).im) (Ioc 0 r₁) := continuous_im.comp_continuousOn hvc
  by_contra! hcon
  obtain ⟨r₂, hr₂, hneg⟩ := hcon
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ = min a₀ r₂ / 2 := ⟨_, rfl⟩
  have hm : 0 < min a₀ r₂ := lt_min S.pos hr₂.1
  have h0 : 0 < r₀ := by linarith
  have h0a : r₀ < a₀ := by linarith [min_le_left a₀ r₂]
  have h02 : r₀ < r₂ := by linarith [min_le_right a₀ r₂]
  have hsub : Icc r₀ r₂ ⊆ Ioc 0 r₁ := fun x hx => ⟨h0.trans_le hx.1, hx.2.trans hr₂.2⟩
  have hK : IsCompact {r ∈ Icc r₀ r₂ | (v (ψ r)).im ≤ 0} := by
    refine isCompact_Icc.of_isClosed_subset ?_ (sep_subset _ _)
    exact (hgc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  obtain ⟨s, ⟨hs, hs0⟩, hmin⟩ := hK.exists_isLeast ⟨r₂, ⟨h02.le, le_rfl⟩, hneg⟩
  have hpos0 : ∀ r ∈ Ioc 0 r₀, 0 < (v (ψ r)).im := fun r hr => by
    rw [he r ⟨hr.1, hr.2.trans_lt h0a⟩ (hr.2.trans_lt (h02.trans_le hr₂.2))]
    exact S.up r ⟨hr.1, hr.2.trans_lt h0a⟩ t ⟨ht.1, ht.2.le⟩
  have hs1 : r₀ < s := lt_of_le_of_ne hs.1 fun h => by have := hpos0 s ⟨h ▸ h0, h.symm.le⟩; linarith
  have hsp : 0 < s := h0.trans hs1
  have hpos : ∀ r ∈ Ioo 0 s, 0 < (v (ψ r)).im := fun r hr => by
    by_cases h : r ≤ r₀
    · exact hpos0 r ⟨hr.1, h⟩
    · by_contra h'
      exact absurd (hmin ⟨⟨(not_le.1 h).le, hr.2.le.trans hs.2⟩, not_lt.1 h'⟩) (not_le.2 hr.2)
  have hsm : s ∈ Ioc 0 r₁ := hsub hs
  have hls : Tendsto ψ (𝓝[<] s) (𝓝 (ψ s)) := by
    have : ContinuousWithinAt ψ (Ioo 0 s) s := (hc s hsm).mono fun x hx => ⟨hx.1, hx.2.le.trans hsm.2⟩
    rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT hsp] at this
  have hev : ∀ᶠ r in 𝓝[<] s, r ∈ Ioo 0 s := Ioo_mem_nhdsLT hsp
  have hsi : (v (ψ s)).im = 0 := by
    refine le_antisymm hs0 ?_
    have h2 : Tendsto (fun r => (v (ψ r)).im) (𝓝[<] s) (𝓝 (v (ψ s)).im) := by
      have : ContinuousWithinAt (fun r => (v (ψ r)).im) (Ioo 0 s) s := (hgc s hsm).mono fun x hx => ⟨hx.1, hx.2.le.trans hsm.2⟩
      rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT hsp] at this
    exact ge_of_tendsto h2 (hev.mono fun r hr => (hpos r hr).le)
  have hreal : ((s : ℂ) * exp (t * I)).im = 0 := hP.real (hl s hsm) hsi
  have hsin : Real.sin t = 0 := by
    rw [im_ofReal_mul, exp_ofReal_mul_I_im] at hreal
    exact (mul_eq_zero.1 hreal).resolve_left hsp.ne'
  have hreal' : ∀ r : ℝ, ((r : ℂ) * exp (t * I)).im = 0 := fun r => by
    rw [im_ofReal_mul, exp_ofReal_mul_I_im, hsin, mul_zero]
  have hv0 : v (ψ s) ≠ 0 := hP.vne (hl s hsm) (val_ne hsp)
  have hvr : v (ψ s) = ((v (ψ s)).re : ℂ) := (Complex.ext rfl (by simpa using hsi))
  have hre0 : (v (ψ s)).re ≠ 0 := fun h => hv0 (by rw [hvr, h, ofReal_zero])
  rcases lt_or_gt_of_ne hre0 with hx | hx
  ·
    have h0r : r₀ ∈ Ioo 0 a₀ := ⟨h0, h0a⟩
    have ht' : ∀ θ ∈ Icc 0 t, θ ∈ Icc 0 ((j : ℝ) * Real.pi) := fun θ h => ⟨h.1, h.2.trans ht.2.le⟩
    let g₁ : ℝ → ℝ := fun x => s - 2 * x * (s - r₀)
    let g₂ : ℝ → ℝ := fun x => t * (2 - 2 * x)
    have m1 : ∀ x ∈ Icc (0 : ℝ) (1 / 2), g₁ x ∈ Icc r₀ s := fun x hx => by
      simp only [g₁]; constructor <;> nlinarith [hx.1, hx.2]
    have m2 : ∀ x ∈ Icc (1 / 2 : ℝ) 1, g₂ x ∈ Icc 0 t := fun x hx => by
      simp only [g₂]; constructor <;> nlinarith [hx.1, hx.2, ht.1]
    let γ : ℝ → ℂ := fun x => if x ≤ 1 / 2 then v (ψ (g₁ x)) else v (Φ r₀ (g₂ x))
    have e1 : ∀ x, x ≤ 1 / 2 → γ x = v (ψ (g₁ x)) := fun x hx => if_pos hx
    have e2 : ∀ x, 1 / 2 ≤ x → γ x = v (Φ r₀ (g₂ x)) := fun x hx => by
      rcases hx.lt_or_eq with h | h
      · exact if_neg (not_le.2 h)
      · rw [e1 x h.symm.le, ← h]
        have a1 : g₁ (1 / 2) = r₀ := by simp only [g₁]; ring
        have a2 : g₂ (1 / 2) = t := by simp only [g₂]; ring
        rw [a1, a2, he r₀ h0r (h02.trans_le hr₂.2)]
    have hΦc : ContinuousOn (fun θ => v (Φ r₀ θ)) (Icc 0 ((j : ℝ) * Real.pi)) := by
      refine v_cont (S.cont.comp (f := fun θ : ℝ => (r₀, θ)) (by fun_prop) fun θ hθ => ⟨h0r, hθ⟩) fun θ hθ => hP.ne1 (S.lift r₀ h0r θ hθ)
    have hγc : ContinuousOn γ (Icc 0 1) := by
      rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num)]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · refine ContinuousOn.congr ?_ fun x hx => e1 x hx.2
        exact hvc.comp (f := g₁) (by fun_prop) fun x hx => hsub ⟨(m1 x hx).1, (m1 x hx).2.trans hs.2⟩
      · refine ContinuousOn.congr ?_ fun x hx => e2 x hx.1
        exact hΦc.comp (f := g₂) (by fun_prop) fun x hx => ht' _ (m2 x hx)
    have hβ := S.βe r₀ h0r
    refine sepa (v_cont S.αc fun a ha => hP.ne1 (S.αl a ha).1) (fun r hr => (S.αl r hr).2) S.α0 S.α1 hγc hx (S.βl r₀ h0).2.2 ?_ ?_ ?_ ?_
    · rw [e1 0 (by norm_num)]
      have : g₁ 0 = s := by simp only [g₁]; ring
      rw [this]; exact hvr
    · rw [e2 1 (by norm_num)]
      have : g₂ 1 = 0 := by simp only [g₂]; ring
      rw [this, ← hβ]; exact Complex.ext rfl (by simpa using (S.βl r₀ h0).2.1)
    · intro x hx
      by_cases h : x ≤ 1 / 2
      · rw [e1 x h]
        exact hpos _ ⟨h0.trans_le (m1 x ⟨hx.1.le, h⟩).1, by simp only [g₁]; nlinarith [hx.1]⟩
      · have h' := not_le.1 h
        rw [e2 x h'.le]
        exact S.up r₀ h0r _ ⟨mul_pos ht.1 (by linarith [hx.2]), (ht' _ (m2 x ⟨h'.le, hx.2.le⟩)).2⟩
    · intro x hx r hr heq
      by_cases h : x ≤ 1 / 2
      · rw [e1 x h] at heq
        have hgx : g₁ x ∈ Ioo 0 s := ⟨h0.trans_le (m1 x ⟨hx.1.le, h⟩).1, by simp only [g₁]; nlinarith [hx.1]⟩
        have hgx' : g₁ x ∈ Ioc 0 r₁ := ⟨hgx.1, hgx.2.le.trans hsm.2⟩
        obtain ⟨c, hc0, hcd, hc1, hc2⟩ := hP.same_v (hl _ hgx') (S.αl r hr).1 heq
        have hrr : g₁ x = r := by have := congrArg norm hc2; rwa [val_norm hgx.1, val_norm hr] at this
        rw [← hrr] at hc2 hc1
        have hexp : exp (t * I) = exp ((j * Real.pi : ℝ) * I) := mul_left_cancel₀ (ofReal_ne_zero.2 hgx.1.ne') hc2
        have hu := lift_uniq P (S := Ioc 0 (g₁ x)) isPreconnected_Ioc (f := fun y => c • ψ y) (g := α)
          (fun y hy => ((hc y ⟨hy.1, hy.2.trans hgx'.2⟩).mono (Ioc_subset_Ioc_right hgx'.2)).const_smul c) (S.αc.mono fun y hy => hy.1)
          (fun y hy => hP.reg _ (by simpa using ⟨hc0, hn1 y ⟨hy.1, hy.2.trans hgx'.2⟩⟩) (Or.inl (by rw [v_smul hc0]; exact (hpos y ⟨hy.1, hy.2.trans_lt hgx.2⟩).ne')))
          (fun y hy => by rw [hP.hom, hcd, one_smul, hl y ⟨hy.1, hy.2.trans hgx'.2⟩, (S.αl y hy.1).1, hexp]) (x₀ := g₁ x) ⟨hgx.1, le_rfl⟩ hc1.symm
        have hy0 : 0 < min r₀ (g₁ x) := lt_min h0 hgx.1
        have hya : min r₀ (g₁ x) ∈ Ioo 0 a₀ := ⟨hy0, (min_le_left _ _).trans_lt h0a⟩
        have h3 := hu (min r₀ (g₁ x)) ⟨hy0, min_le_right _ _⟩
        have h4 := congrArg v h3
        simp only [v_smul hc0] at h4
        rw [he _ hya ((min_le_left _ _).trans_lt (h02.trans_le hr₂.2)), S.αe _ hya] at h4
        exact S.ne _ hya t ⟨ht.1.le, ht.2⟩ h4
      · have h' := not_le.1 h
        rw [e2 x h'.le] at heq
        have hm2 := m2 x ⟨h'.le, hx.2.le⟩
        obtain ⟨c, hc0, hcd, hc1, hc2⟩ := hP.same_v (S.lift r₀ h0r _ (ht' _ hm2)) (S.αl r hr).1 heq
        have hrr : r₀ = r := by have := congrArg norm hc2; rwa [val_norm h0, val_norm hr] at this
        rw [← hrr, S.αe r₀ h0r] at heq
        exact S.ne r₀ h0r _ ⟨hm2.1, hm2.2.trans_lt ht.2⟩ heq
  ·
    have h5 := hP.real_near (l := 𝓝[<] s) (ψ := ψ) (ρ := fun r => r * exp (t * I)) (hev.mono fun r hr => ⟨hl r ⟨hr.1, hr.2.le.trans hsm.2⟩, hreal' r⟩) (hl s hsm) hls (hP.reg _ (hn1 s hsm) (Or.inr hx)) hsi
    obtain ⟨r, hr, hr'⟩ := (h5.and hev).exists
    exact absurd hr (hpos r hr').ne'

/-- **THE STRIP LEMMA** (Lemma 6.3 of PROOF-EVENM, steps [2] to [4]): the lift extends to all `a > 0` -/
theorem strip (hP : PM P d) (hd : 1 ≤ d) {j : ℕ} {a₀ : ℝ} {Φ : ℝ → ℝ → ℂ × ℂ} {α β : ℝ → ℂ × ℂ} (S : Strip P j a₀ Φ α β) :
    ∃ Ψ : ℝ → ℝ → ℂ × ℂ, ContinuousOn (fun z : ℝ × ℝ => Ψ z.1 z.2) (Ioi 0 ×ˢ Icc 0 (j * Real.pi)) ∧ (∀ a, 0 < a → ∀ t ∈ Icc 0 (j * Real.pi), P (Ψ a t) = (1, a * exp (t * I)) ∧ Ψ a t ∈ Lh P) ∧
      (∀ a ∈ Ioo 0 a₀, ∀ t ∈ Icc 0 (j * Real.pi), Ψ a t = Φ a t) ∧ (∀ a, 0 < a → Ψ a 0 = β a) ∧ ∀ a, 0 < a → Ψ a (j * Real.pi) = α a := by
  have hj : 0 < (j : ℝ) * Real.pi := mul_pos (by exact_mod_cast S.one) Real.pi_pos
  have key : ∀ t ∈ Icc 0 ((j : ℝ) * Real.pi), ∃ ψ : ℝ → ℂ × ℂ, ContinuousOn ψ (Ioi 0) ∧ (∀ a, 0 < a → P (ψ a) = (1, a * exp (t * I)) ∧ ψ a ∈ Lh P) ∧ (∀ a ∈ Ioo 0 a₀, ψ a = Φ a t) ∧ (t = 0 → ∀ a, 0 < a → ψ a = β a) ∧ (t = j * Real.pi → ∀ a, 0 < a → ψ a = α a) := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst h
      exact ⟨β, S.βc, fun a ha => ⟨by rw [(S.βl a ha).1]; simp, hP.reg _ (hP.ne1 (S.βl a ha).1) (Or.inr (S.βl a ha).2.2)⟩, S.βe, fun _ _ _ => rfl, fun h => absurd h hj.ne⟩
    rcases ht.2.eq_or_lt with h' | h'
    · subst h'
      exact ⟨α, S.αc, fun a ha => ⟨(S.αl a ha).1, hP.reg _ (hP.ne1 (S.αl a ha).1) (Or.inl (S.αl a ha).2.ne')⟩, S.αe, fun h => absurd h hj.ne', fun _ _ _ => rfl⟩
    have ev : ∀ r : ℝ, ((1, 0) : ℂ × ℂ) + (r : ℂ) • ((0, exp (t * I)) : ℂ × ℂ) = (1, r * exp (t * I)) := fun r => by simp
    obtain ⟨ψ, h1, h2, h3⟩ := ext_ray hP.cont hd (p := ((1, 0) : ℂ × ℂ)) (q := (0, exp (t * I))) (fun r hr => by rw [ev]; exact hP.toHom (one_ne _)) S.pos (φ := fun a => Φ a t)
      (S.cont.comp (f := fun a : ℝ => (a, t)) (by fun_prop) fun a ha => ⟨ha, ht⟩) (fun r hr => by rw [ev]; exact S.lift r hr t ht)
      (fun r hr => hP.reg _ (hP.ne1 (S.lift r hr t ht)) (Or.inl (S.up r hr t ⟨h, h'.le⟩).ne'))
      (fun r₁ ψ h1 h2 h3 h4 h5 => by
        have h6 := stay hP S ⟨h, h'⟩ h1 h2 (fun r hr => by rw [h3 r hr, ev]) h5 r₁ ⟨h1, le_rfl⟩
        exact hP.reg _ (hP.ne1 (by rw [h3 r₁ ⟨h1, le_rfl⟩, ev])) (Or.inl h6.ne'))
    exact ⟨ψ, h1, fun a ha => ⟨by rw [(h2 a ha).1, ev], (h2 a ha).2⟩, h3, fun h0 => absurd h0 h.ne', fun h0 => absurd h0 h'.ne⟩
  choose! f h1 h2 h3 h4 h5 using key
  have m0 : (0 : ℝ) ∈ Icc 0 ((j : ℝ) * Real.pi) := ⟨le_rfl, hj.le⟩
  have m1 : (j : ℝ) * Real.pi ∈ Icc 0 ((j : ℝ) * Real.pi) := ⟨hj.le, le_rfl⟩
  refine ⟨fun a t => f t a, ?_, fun a ha t ht => h2 t ht a ha, fun a ha t ht => h3 t ht a ha, fun a ha => h4 0 m0 rfl a ha, fun a ha => h5 _ m1 rfl a ha⟩
  exact joint S.pos (P := P) (c := fun z : ℝ × ℝ => ((1, z.1 * exp (z.2 * I)) : ℂ × ℂ)) (by fun_prop) (S.cont.congr fun z hz => h3 z.2 hz.2 z.1 hz.1) (fun t ht => h1 t ht) fun a ha t ht => h2 t ht a ha

/-- **the other end of the strip**: over the line of `e₂` the lift of the angle `t` ends at `e^(it/d) x`, with one point `x` -/
theorem strip_end (hP : PM P d) (hd : 1 ≤ d) {J : Set ℝ} (hJ : IsPreconnected J) (hJ' : J.Nonempty) {Ψ : ℝ → ℝ → ℂ × ℂ} (hc : ContinuousOn (fun z : ℝ × ℝ => Ψ z.1 z.2) (Ioi 0 ×ˢ J)) (hl : ∀ a, 0 < a → ∀ t ∈ J, P (Ψ a t) = (1, a * exp (t * I))) :
    ∃ x, P x = (0, 1) ∧ ∀ t ∈ J, Tendsto (fun a : ℝ => ((a ^ (1 / (d : ℝ)) : ℝ) : ℂ) • Ψ a⁻¹ t) (𝓝[>] 0) (𝓝 (exp (t / d * I) • x)) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  obtain ⟨x, h1, -⟩ := TRAP.position (ℂ × ℂ) (ℂ × ℂ) P d (1, 0) (0, 1) hd (hP.toHom fun h => one_ne_zero (congrArg Prod.snd h)) J 1 (fun a t => ((a ^ (1 / (d : ℝ)) : ℝ) : ℂ) • Ψ a⁻¹ t) hJ hJ' one_pos
    (by
      refine ContinuousOn.smul (f := fun z : ℝ × ℝ => ((z.1 ^ (1 / (d : ℝ)) : ℝ) : ℂ)) (g := fun z : ℝ × ℝ => Ψ z.1⁻¹ z.2) ?_ ?_
      · refine continuous_ofReal.comp_continuousOn fun z hz => ?_
        exact ((Real.continuousAt_rpow_const _ _ (Or.inl hz.1.1.ne')).comp continuousAt_fst).continuousWithinAt
      · refine hc.comp (f := fun z : ℝ × ℝ => (z.1⁻¹, z.2)) (fun z hz => ?_) fun z hz => ⟨inv_pos.2 hz.1.1, hz.2⟩
        exact ((continuousAt_fst.inv₀ hz.1.1.ne').prodMk continuousAt_snd).continuousWithinAt)
    (fun a ha t ht => by
      rw [hP.hom, hl _ (inv_pos.2 ha.1) t ht, ← ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul ha.1.le, one_div, inv_mul_cancel₀ hd', Real.rpow_one]
      have h0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.1.ne'
      simp [h0])
  exact ⟨x, h1⟩

end PLN

end

section

set_option linter.style.longLine false

set_option linter.unusedVariables false

set_option linter.deprecated false

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

namespace PLN

open Set Filter Topology Complex

/-- **the germ of a plane map at the line of `e₁`**: near `w = 0` the ratio of `P (1, w)` is `c k(w)^κ`, `c` real, `k(w) = w (1 + ...)`, real on real points -/
structure Germ (P : ℂ × ℂ → ℂ × ℂ) (κ : ℕ) (c : ℝ) (k : ℂ → ℂ) (δ : ℝ) : Prop where
  δ0 : 0 < δ
  one : 1 ≤ κ
  c0 : c ≠ 0
  k0 : k 0 = 0
  lip : ∀ w ∈ Metric.ball (0 : ℂ) δ, ∀ w' ∈ Metric.ball (0 : ℂ) δ, ‖k w - k w' - (w - w')‖ ≤ 1 / 2 * ‖w - w'‖
  eqn : ∀ w ∈ Metric.ball (0 : ℂ) δ, v (P (1, w)) = c * k w ^ κ
  conj : ∀ w ∈ Metric.ball (0 : ℂ) δ, k ((starRingEnd ℂ) w) = (starRingEnd ℂ) (k w)
  onto : ∃ (η : ℝ) (ℓ : ℂ → ℂ), 0 < η ∧ ContinuousOn ℓ (Metric.ball 0 η) ∧ ℓ 0 = 0 ∧ ∀ y ∈ Metric.ball (0 : ℂ) η, ℓ y ∈ Metric.ball (0 : ℂ) δ ∧ k (ℓ y) = y

/-- `P` is analytic on the line `(1, w)` -/
def An (P : ℂ × ℂ → ℂ × ℂ) : Prop := ∀ w : ℂ, AnalyticAt ℂ (fun w => (P (1, w)).1) w ∧ AnalyticAt ℂ (fun w => (P (1, w)).2) w

variable {P : ℂ × ℂ → ℂ × ℂ} {d : ℕ}

theorem PM.x0 (hP : PM P d) : (P (1, 0)).1 ≠ 0 := fun h => by
  have h1 : P (1, 0) = 0 := Prod.ext h (hP.ax2 _ rfl)
  exact one_ne_zero (congrArg Prod.fst (hP.zero _ h1))

theorem conj_ball {δ : ℝ} {w : ℂ} (h : w ∈ Metric.ball (0 : ℂ) δ) : (starRingEnd ℂ) w ∈ Metric.ball (0 : ℂ) δ := by
  rw [mem_ball_zero_iff] at h ⊢; rwa [Complex.norm_conj]

/-- the ratio is not constant near `0` -/
theorem PM.not_const (hP : PM P d) (hd : 1 ≤ d) (hA : An P) : ¬ ∀ᶠ w in 𝓝 (0 : ℂ), v (P (1, w)) = 0 := by
  intro h
  have hx : ∀ᶠ w in 𝓝 (0 : ℂ), (P (1, w)).1 ≠ 0 := (hA 0).1.continuousAt.eventually_ne hP.x0
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h.and hx)
  have hroot : ∀ x : ℂ, ∃ u : ℂ, u ^ d = x := fun x => IsAlgClosed.exists_pow_nat_eq x (by omega)
  choose r hr using hroot
  let g : ℂ → ℂ × ℂ := fun w => r ((P (1, w)).1)⁻¹ • ((1, w) : ℂ × ℂ)
  have hg : ∀ w ∈ Metric.ball (0 : ℂ) ε, P (g w) = (1, 0) := fun w hw => by
    obtain ⟨h1, h2⟩ := hb w hw
    have h3 : (P (1, w)).2 = 0 := (div_eq_zero_iff.1 h1).resolve_right h2
    simp only [g]; rw [hP.hom, hr]
    refine Prod.ext ?_ ?_
    · simp [inv_mul_cancel₀ h2]
    · simp [h3]
  have hinj : InjOn g (Metric.ball (0 : ℂ) ε) := fun w hw w' hw' h => by
    have h1 := hP.ne1 (hg w hw)
    have h2 : v (g w) = v (g w') := congrArg v h
    have e : ∀ w ∈ Metric.ball (0 : ℂ) ε, v (g w) = w := fun w hw => by
      have h1 := hP.ne1 (hg w hw)
      simp only [g, Prod.smul_fst, smul_eq_mul, mul_one] at h1
      simp only [g]; rw [v_smul h1]; simp [v]
    rwa [e w hw, e w' hw'] at h2
  have h4 := hP.fin (1, 0) (one_ne 0)
  have h5 : (Metric.ball (0 : ℂ) ε).Infinite := by
    have : (Metric.ball (0 : ℂ) ε) ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ hε
    exact infinite_of_mem_nhds 0 this
  exact h5 (h4.subset (fun z hz => by obtain ⟨w, hw, rfl⟩ := hz; exact hg w hw) |>.of_finite_image hinj)

theorem PM.ratio_conj (hP : PM P d) (w : ℂ) : v (P (1, (starRingEnd ℂ) w)) = (starRingEnd ℂ) (v (P (1, w))) := by
  have := hP.conj (1, w)
  simp only [map_one] at this
  rw [this, v_conj]

/-- the germ exists, and its order is at most the degree -/
theorem germ_exists (hP : PM P d) (hd : 1 ≤ d) (hA : An P) : ∃ κ c k δ, Germ P κ c k δ ∧ κ ≤ d := by
  have hf : AnalyticAt ℂ (fun w => v (P (1, w))) 0 := (hA 0).2.div (hA 0).1 hP.x0
  obtain ⟨κ, g, hg, hg0, hgf⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.2 (hP.not_const hd hA)
  simp only [sub_zero, smul_eq_mul] at hgf
  have hf0 : v (P (1, 0)) = 0 := by simp [v, hP.ax2 (1, 0) rfl]
  have hκ : 1 ≤ κ := by
    by_contra h
    have h1 := hgf.self_of_nhds
    rw [hf0, show κ = 0 by omega, pow_zero, one_mul] at h1
    exact hg0 h1.symm
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast (by omega : κ ≠ 0)
  have hcj : Tendsto (starRingEnd ℂ) (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_conj.tendsto 0
  have hgc : ∀ᶠ w in 𝓝[≠] (0 : ℂ), g ((starRingEnd ℂ) w) = (starRingEnd ℂ) (g w) := by
    filter_upwards [nhdsWithin_le_nhds hgf, nhdsWithin_le_nhds (hcj.eventually hgf), self_mem_nhdsWithin] with w h1 h2 h3
    have h3' : (starRingEnd ℂ) w ≠ 0 := by rwa [Ne, map_eq_zero]
    rw [hP.ratio_conj, h1, map_mul, map_pow] at h2
    exact (mul_left_cancel₀ (pow_ne_zero κ h3') h2).symm
  have hg0c : (starRingEnd ℂ) (g 0) = g 0 := by
    have h1 : Tendsto (fun w => g ((starRingEnd ℂ) w)) (𝓝[≠] (0 : ℂ)) (𝓝 (g 0)) := (hg.continuousAt.tendsto.comp hcj).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun w => (starRingEnd ℂ) (g w)) (𝓝[≠] (0 : ℂ)) (𝓝 ((starRingEnd ℂ) (g 0))) := ((Complex.continuous_conj.tendsto _).comp hg.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (h2.congr' (hgc.mono fun w h => h.symm)) h1
  have hgc' : ∀ᶠ w in 𝓝 (0 : ℂ), g ((starRingEnd ℂ) w) = (starRingEnd ℂ) (g w) := by
    have := eventually_nhdsWithin_iff.1 hgc
    filter_upwards [this] with w hw
    by_cases h : w = 0
    · rw [h, map_zero, hg0c]
    · exact hw h
  obtain ⟨c, hc⟩ : ∃ c : ℝ, g 0 = c := ⟨(g 0).re, (Complex.ext rfl (by simpa using conj_eq_iff_im.1 hg0c))⟩
  have hc0 : c ≠ 0 := fun h => hg0 (by rw [hc, h, ofReal_zero])
  have hc0' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc0
  let ρ : ℂ → ℂ := fun w => (g w / c) ^ ((κ : ℂ)⁻¹)
  let k : ℂ → ℂ := fun w => w * ρ w
  have hq : AnalyticAt ℂ (fun w => g w / c) 0 := hg.div analyticAt_const hc0'
  have hq0 : g 0 / c = 1 := by rw [hc, div_self hc0']
  have hsl : ∀ᶠ w in 𝓝 (0 : ℂ), g w / c ∈ slitPlane := hq.continuousAt.eventually (by simp only [hq0]; exact isOpen_slitPlane.mem_nhds one_mem_slitPlane)
  have hρ : AnalyticAt ℂ ρ 0 := hq.cpow analyticAt_const (by rw [hq0]; exact one_mem_slitPlane)
  have hρ0 : ρ 0 = 1 := by simp only [ρ]; rw [hq0, one_cpow]
  have hk : HasStrictDerivAt k 1 0 := by
    have := (hasStrictDerivAt_id (0 : ℂ)).mul hρ.hasStrictDerivAt
    have e : (1 : ℂ) * ρ 0 + id 0 * deriv ρ 0 = 1 := by simp [hρ0]
    rw [e] at this; exact this
  have hk0 : k 0 = 0 := zero_mul _
  have hpow : ∀ᶠ w in 𝓝 (0 : ℂ), v (P (1, w)) = c * k w ^ κ := by
    filter_upwards [hgf] with w hw
    simp only [k, ρ]
    rw [hw, mul_pow, cpow_nat_inv_pow _ (by omega)]; field_simp
  have hkc : ∀ᶠ w in 𝓝 (0 : ℂ), k ((starRingEnd ℂ) w) = (starRingEnd ℂ) (k w) := by
    filter_upwards [hgc', hsl] with w h1 h2
    simp only [k, ρ]
    rw [h1, map_mul]
    congr 1
    have h3 : (starRingEnd ℂ) (g w) / c = (starRingEnd ℂ) (g w / c) := by rw [map_div₀, conj_ofReal]
    rw [h3, conj_cpow _ _ (mem_slitPlane_iff_arg.1 h2).1, map_inv₀, conj_natCast]
  have hlip : ∃ δ₁ > 0, ∀ w ∈ Metric.ball (0 : ℂ) δ₁, ∀ w' ∈ Metric.ball (0 : ℂ) δ₁, ‖k w - k w' - (w - w')‖ ≤ 1 / 2 * ‖w - w'‖ := by
    have h1 := (hk.hasStrictFDerivAt.isLittleO.def (show (0 : ℝ) < 1 / 2 by norm_num))
    rw [nhds_prod_eq] at h1
    obtain ⟨s, hs, hs'⟩ := (eventually_prod_self_iff (r := fun x y : ℂ => ‖k x - k y - (ContinuousLinearMap.toSpanSingleton ℂ (1 : ℂ)) (x - y)‖ ≤ 1 / 2 * ‖x - y‖)).1 h1
    obtain ⟨δ₁, hδ₁, hb⟩ := Metric.mem_nhds_iff.1 hs
    refine ⟨δ₁, hδ₁, fun w hw w' hw' => ?_⟩
    simpa using hs' w (hb hw) w' (hb hw')
  obtain ⟨δ₁, hδ₁, h1⟩ := hlip
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff_ball.1 (hpow.and hkc)
  have hsub1 : Metric.ball (0 : ℂ) (min δ₁ δ₂) ⊆ Metric.ball 0 δ₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hsub2 : Metric.ball (0 : ℂ) (min δ₁ δ₂) ⊆ Metric.ball 0 δ₂ := Metric.ball_subset_ball (min_le_right _ _)
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  refine ⟨κ, c, k, min δ₁ δ₂, ⟨hδ, hκ, hc0, hk0, fun w hw w' hw' => h1 w (hsub1 hw) w' (hsub1 hw'), fun w hw => (h2 w (hsub2 hw)).1, fun w hw => (h2 w (hsub2 hw)).2, ?_⟩, ?_⟩
  ·
    have hk' : HasStrictFDerivAt k ((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (1 : ℂ) one_ne_zero) : ℂ ≃L[ℂ] ℂ) : ℂ →L[ℂ] ℂ) 0 := hk.hasStrictFDerivAt_equiv one_ne_zero
    let e := hk'.toOpenPartialHomeomorph k
    have he : ∀ w, e w = k w := fun w => rfl
    have h0s : (0 : ℂ) ∈ e.source := hk'.mem_toOpenPartialHomeomorph_source
    have h0t : (0 : ℂ) ∈ e.target := by have := e.map_source h0s; rwa [he, hk0] at this
    have hs0 : e.symm 0 = 0 := by have := e.left_inv h0s; rwa [he, hk0] at this
    have h3 : ∀ᶠ y in 𝓝 (0 : ℂ), e.symm y ∈ Metric.ball (0 : ℂ) (min δ₁ δ₂) := (e.continuousAt_symm h0t).eventually (by rw [hs0]; exact Metric.ball_mem_nhds _ hδ)
    obtain ⟨η, hη, h4⟩ := Metric.eventually_nhds_iff_ball.1 (h3.and (e.open_target.mem_nhds h0t))
    exact ⟨η, e.symm, hη, fun y hy => (e.continuousAt_symm (h4 y hy).2).continuousWithinAt, hs0, fun y hy => ⟨(h4 y hy).1, by rw [← he]; exact e.right_inv (h4 y hy).2⟩⟩
  ·
    by_contra hlt
    push Not at hlt
    let Y : ℂ → ℂ := fun w => (P (1, w)).2
    have hYg : ∀ᶠ w in 𝓝 (0 : ℂ), Y w = w ^ κ * (g w * (P (1, w)).1) := by
      filter_upwards [hgf, (hA 0).1.continuousAt.eventually_ne hP.x0] with w h1 h2
      have : Y w = v (P (1, w)) * (P (1, w)).1 := (div_mul_cancel₀ _ h2).symm
      rw [this, h1]; ring
    let H : ℂ → ℂ := Function.update (fun w => Y w / w ^ κ) 0 (g 0 * (P (1, 0)).1)
    have hH0 : H 0 = g 0 * (P (1, 0)).1 := Function.update_self _ _ _
    have hHne : ∀ w, w ≠ 0 → H w = Y w / w ^ κ := fun w hw => Function.update_of_ne hw _ _
    have hHd : Differentiable ℂ H := by
      intro w
      by_cases hw : w = 0
      · subst hw
        have h3 : (fun w => g w * (P (1, w)).1) =ᶠ[𝓝 0] H := by
          filter_upwards [hYg] with w h1
          by_cases hw : w = 0
          · rw [hw, hH0]
          · rw [hHne w hw, h1, mul_div_cancel_left₀ _ (pow_ne_zero _ hw)]
        exact ((hg.mul (hA 0).1).congr h3).differentiableAt
      · have h3 : (fun w => Y w / w ^ κ) =ᶠ[𝓝 w] H := by
          filter_upwards [isOpen_ne.mem_nhds hw] with x hx using (hHne x hx).symm
        exact ((((hA w).2.div (analyticAt_id.pow κ) (pow_ne_zero _ hw))).congr h3).differentiableAt
    obtain ⟨C, hC⟩ : ∃ C, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖(P (z, 1)).2‖ ≤ C := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn (f := fun z : ℂ => (P (z, 1)).2) (by have := hP.cont; fun_prop)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Metric.mem_closedBall_self zero_le_one))
    have hb : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖H w‖ ≤ C * ‖w‖⁻¹ := by
      intro w hw
      have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
      have h3 : Y w = w ^ d * (P (w⁻¹, 1)).2 := by
        have h4 := hP.hom w (w⁻¹, 1)
        have h5 : w • ((w⁻¹, 1) : ℂ × ℂ) = (1, w) := by simp [mul_inv_cancel₀ hw0]
        rw [h5] at h4
        exact congrArg Prod.snd h4
      rw [hHne w hw0, h3, norm_div, norm_mul, norm_pow, norm_pow]
      have h6 := hC w⁻¹ (by rw [mem_closedBall_zero_iff, norm_inv]; exact inv_le_one_of_one_le₀ hw)
      have hwp : 0 < ‖w‖ := by linarith
      have h7 : ‖w‖ ^ (d + 1) ≤ ‖w‖ ^ κ := pow_le_pow_right₀ hw hlt
      rw [div_le_iff₀ (pow_pos hwp _)]
      calc ‖w‖ ^ d * ‖(P (w⁻¹, 1)).2‖ ≤ ‖w‖ ^ d * C := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = C * ‖w‖⁻¹ * ‖w‖ ^ (d + 1) := by rw [pow_succ]; field_simp
        _ ≤ C * ‖w‖⁻¹ * ‖w‖ ^ κ := mul_le_mul_of_nonneg_left h7 (by positivity)
    have hlim : Tendsto H (cocompact ℂ) (𝓝 0) := by
      have h3 : Tendsto (fun w : ℂ => ‖w‖) (cocompact ℂ) atTop := tendsto_norm_cocompact_atTop
      refine squeeze_zero_norm' (h3.eventually_ge_atTop 1 |>.mono fun w hw => hb w hw) ?_
      simpa using (h3.inv_tendsto_atTop.const_mul C)
    have h8 := hHd.apply_eq_of_tendsto_cocompact 0 hlim
    rw [hH0] at h8
    exact mul_ne_zero hg0 hP.x0 h8

end PLN

end

section

set_option linter.style.longLine false

set_option linter.unusedVariables false

set_option linter.deprecated false

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

namespace PLN

open Set Filter Topology Complex

variable {P : ℂ × ℂ → ℂ × ℂ} {d : ℕ}

theorem PM.ratio (hP : PM P d) {z : ℂ × ℂ} {ρ : ℂ} (h : P z = (1, ρ)) : v (P (1, v z)) = ρ := by
  have h1 := hP.ne1 h
  have h2 : z = z.1 • ((1, v z) : ℂ × ℂ) := Prod.ext (by simp) (by simp [v, mul_div_cancel₀ _ h1])
  have h3 := hP.hom z.1 (1, v z)
  rw [← h2, h] at h3
  have h4 := congrArg v h3
  rw [v_smul (pow_ne_zero _ h1)] at h4
  rw [← h4]; simp [v]

variable {κ : ℕ} {c : ℝ} {k : ℂ → ℂ} {δ : ℝ}

theorem Germ.inj (g : Germ P κ c k δ) {w w' : ℂ} (h : w ∈ Metric.ball (0 : ℂ) δ) (h' : w' ∈ Metric.ball (0 : ℂ) δ) (hk : k w = k w') : w = w' := by
  have h1 := g.lip w h w' h'
  rw [hk, sub_self, zero_sub, norm_neg] at h1
  have := norm_nonneg (w - w')
  exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith))

theorem Germ.kim (g : Germ P κ c k δ) {w : ℂ} (h : w ∈ Metric.ball (0 : ℂ) δ) (h0 : w.im = 0) : (k w).im = 0 := by
  have := g.conj w h
  rw [conj_eq_iff_im.2 h0] at this
  exact conj_eq_iff_im.1 this.symm

theorem re_ball {w : ℂ} (h : w ∈ Metric.ball (0 : ℂ) δ) : (w.re : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
  rw [mem_ball_zero_iff] at h ⊢; rw [norm_real]; exact (Complex.abs_re_le_norm w).trans_lt h

theorem Germ.im_dist (g : Germ P κ c k δ) {w : ℂ} (h : w ∈ Metric.ball (0 : ℂ) δ) : |(k w).im - w.im| ≤ 1 / 2 * |w.im| := by
  have h1 := g.lip w h w.re (re_ball h)
  have h2 : w - w.re = w.im * I := by apply Complex.ext <;> simp
  rw [h2, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs] at h1
  have h3 := (Complex.abs_im_le_norm _).trans h1
  simpa [g.kim (re_ball h) (ofReal_im _)] using h3

theorem Germ.im_pos (g : Germ P κ c k δ) {w : ℂ} (h : w ∈ Metric.ball (0 : ℂ) δ) (h0 : 0 < (k w).im) : 0 < w.im := by
  have h1 := abs_le.1 (g.im_dist h)
  by_contra h2
  rw [abs_of_nonpos (not_lt.1 h2)] at h1
  linarith [h1.2, not_lt.1 h2]

theorem Germ.im_zero (g : Germ P κ c k δ) {w : ℂ} (h : w ∈ Metric.ball (0 : ℂ) δ) (h0 : (k w).im = 0) : w.im = 0 := by
  have h1 := g.im_dist h
  rw [h0, zero_sub, abs_neg] at h1
  have := abs_nonneg w.im
  exact abs_eq_zero.1 (by linarith)

theorem Germ.zero_mem (g : Germ P κ c k δ) : (0 : ℂ) ∈ Metric.ball (0 : ℂ) δ := Metric.mem_ball_self g.δ0

theorem Germ.re_pos (g : Germ P κ c k δ) {w : ℂ} (h : w ∈ Metric.ball (0 : ℂ) δ) (h0 : w.im = 0) (h1 : 0 < w.re) : 0 < (k w).re := by
  have h2 := g.lip w h 0 g.zero_mem
  rw [g.k0, sub_zero, sub_zero] at h2
  have hw : w = (w.re : ℂ) := Complex.ext rfl (by simpa using h0)
  have h3 : ‖w‖ = w.re := by rw [hw, norm_real, Real.norm_of_nonneg h1.le]; simp
  have h4 := abs_le.1 ((Complex.abs_re_le_norm _).trans h2)
  rw [h3] at h4; simp at h4; linarith

theorem Germ.kcont (g : Germ P κ c k δ) : ContinuousOn k (Metric.ball (0 : ℂ) δ) := by
  have : LipschitzOnWith 2 k (Metric.ball (0 : ℂ) δ) := LipschitzOnWith.of_dist_le_mul fun w h w' h' => by
    rw [dist_eq_norm, dist_eq_norm]
    have h1 := g.lip w h w' h'
    have h2 : ‖k w - k w'‖ ≤ ‖k w - k w' - (w - w')‖ + ‖w - w'‖ := by
      have := norm_add_le (k w - k w' - (w - w')) (w - w'); rwa [sub_add_cancel] at this
    push_cast; nlinarith [norm_nonneg (w - w')]
  exact this.continuousOn

/-- the positive root -/
noncomputable def rtp (κ : ℕ) (c a : ℝ) : ℝ := (a / c) ^ (1 / (κ : ℝ))

theorem rtp_pow {κ : ℕ} (hκ : 1 ≤ κ) {c a : ℝ} (hc : 0 < c) (ha : 0 < a) : 0 < rtp κ c a ∧ rtp κ c a ^ κ = a / c := by
  have h1 : 0 < a / c := div_pos ha hc
  have h2 : (κ : ℝ) ≠ 0 := by exact_mod_cast (by omega : κ ≠ 0)
  exact ⟨Real.rpow_pos_of_pos h1 _, by rw [rtp, ← Real.rpow_natCast, ← Real.rpow_mul h1.le, one_div, inv_mul_cancel₀ h2, Real.rpow_one]⟩

theorem rtp_cont {κ : ℕ} {c : ℝ} (hc : 0 < c) : ContinuousOn (rtp κ c) (Ioi 0) := fun a ha =>
  (ContinuousAt.comp (f := fun a : ℝ => a / c) (Real.continuousAt_rpow_const _ _ (Or.inl (div_pos ha hc).ne')) (continuousAt_id.div_const c)).continuousWithinAt

theorem exp_div_pow {κ : ℕ} (hκ : 1 ≤ κ) (t : ℝ) : exp ((t / κ : ℝ) * I) ^ κ = exp (t * I) := by
  have h2 : (κ : ℂ) ≠ 0 := by exact_mod_cast (by omega : κ ≠ 0)
  rw [← exp_nat_mul]; congr 1; push_cast; field_simp

theorem root_fin {κ : ℕ} (hκ : 1 ≤ κ) : {x : ℂ | x ^ κ = 1}.Finite := by
  have h1 : (Polynomial.X ^ κ - 1 : Polynomial ℂ) ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by omega) 1
  refine ((Polynomial.X ^ κ - 1 : Polynomial ℂ).rootSet_finite ℂ).subset fun x hx => ?_
  rw [Polynomial.mem_rootSet]
  exact ⟨h1, by simp [show x ^ κ = 1 from hx]⟩

/-- a continuous function on a connected set whose values are roots of one is constant -/
theorem root_const {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {q : X → ℂ} (hq : ContinuousOn q S) (hκ : 1 ≤ κ) (h : ∀ x ∈ S, q x ^ κ = 1) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : q x = q y := by
  have h1 := hS.image q hq
  have h2 : (q '' S).Finite := (root_fin hκ).subset (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
  exact h2.countable.isTotallyDisconnected _ subset_rfl h1 (mem_image_of_mem q hx) (mem_image_of_mem q hy)

/-- **the germ of a lift**: if the lift is real and positive at `t = 0`, then `k (v)` is `(a / c)^(1/κ) e^(it/κ)` -/
theorem germ_lift (hP : PM P d) (g : Germ P κ c k δ) {J : Set ℝ} (hJ : IsPreconnected J) (h0 : (0 : ℝ) ∈ J) {a₀ : ℝ} (ha₀ : 0 < a₀) {Φ : ℝ → ℝ → ℂ × ℂ} (hc : ContinuousOn (fun z : ℝ × ℝ => Φ z.1 z.2) (Ioo 0 a₀ ×ˢ J))
    (hl : ∀ a ∈ Ioo 0 a₀, ∀ t ∈ J, P (Φ a t) = (1, a * exp (t * I))) (hs : ∀ a ∈ Ioo 0 a₀, ∀ t ∈ J, v (Φ a t) ∈ Metric.ball (0 : ℂ) δ) (hr : ∀ a ∈ Ioo 0 a₀, (v (Φ a 0)).im = 0 ∧ 0 < (v (Φ a 0)).re) :
    0 < c ∧ ∀ a ∈ Ioo 0 a₀, ∀ t ∈ J, k (v (Φ a t)) = rtp κ c a * exp ((t / κ : ℝ) * I) := by
  have hκ := g.one
  have e1 : ∀ a ∈ Ioo 0 a₀, ∀ t ∈ J, c * k (v (Φ a t)) ^ κ = a * exp (t * I) := fun a ha t ht => by
    rw [← g.eqn _ (hs a ha t ht)]; exact hP.ratio (hl a ha t ht)
  have kr : ∀ a ∈ Ioo 0 a₀, k (v (Φ a 0)) = ((k (v (Φ a 0))).re : ℂ) ∧ 0 < (k (v (Φ a 0))).re := fun a ha =>
    ⟨Complex.ext rfl (by simpa using g.kim (hs a ha 0 h0) (hr a ha).1), g.re_pos (hs a ha 0 h0) (hr a ha).1 (hr a ha).2⟩
  have hmid : a₀ / 2 ∈ Ioo 0 a₀ := ⟨by linarith, by linarith⟩
  have e2 : ∀ a ∈ Ioo 0 a₀, c * (k (v (Φ a 0))).re ^ κ = a := fun a ha => by
    have h1 := e1 a ha 0 h0
    rw [(kr a ha).1] at h1
    simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h1
    exact_mod_cast h1
  have hcp : 0 < c := by
    have h1 := e2 _ hmid
    have h2 : 0 < (k (v (Φ (a₀ / 2) 0))).re ^ κ := pow_pos (kr _ hmid).2 _
    by_contra h3
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h3) h2.le
    linarith
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 g.c0
  have rne : ∀ a ∈ Ioo 0 a₀, ∀ t : ℝ, (rtp κ c a : ℂ) * exp ((t / κ : ℝ) * I) ≠ 0 := fun a ha t => mul_ne_zero (ofReal_ne_zero.2 (rtp_pow hκ hcp ha.1).1.ne') (exp_ne_zero _)
  refine ⟨hcp, fun a ha t ht => ?_⟩
  let q : ℝ × ℝ → ℂ := fun z => k (v (Φ z.1 z.2)) / (rtp κ c z.1 * exp ((z.2 / κ : ℝ) * I))
  have hq : ContinuousOn q (Ioo 0 a₀ ×ˢ J) := by
    refine ContinuousOn.div ?_ ?_ fun z hz => rne z.1 hz.1 z.2
    · exact g.kcont.comp (v_cont hc fun z hz => hP.ne1 (hl z.1 hz.1 z.2 hz.2)) fun z hz => hs z.1 hz.1 z.2 hz.2
    · refine ContinuousOn.mul (continuous_ofReal.comp_continuousOn ((rtp_cont hcp).comp continuousOn_fst fun z hz => hz.1.1)) (by fun_prop)
  have hq1 : ∀ z ∈ Ioo 0 a₀ ×ˢ J, q z ^ κ = 1 := fun z hz => by
    have h1 := e1 z.1 hz.1 z.2 hz.2
    have h2 := (rtp_pow hκ hcp hz.1.1).2
    simp only [q]
    rw [div_pow, mul_pow, exp_div_pow hκ, ← ofReal_pow, h2, div_eq_one_iff_eq (mul_ne_zero (ofReal_ne_zero.2 (div_pos hz.1.1 hcp).ne') (exp_ne_zero _))]
    push_cast; field_simp; linear_combination h1
  have h3 := root_const (isPreconnected_Ioo.prod hJ) hq hκ hq1 (x := (a, t)) (y := (a, 0)) ⟨ha, ht⟩ ⟨ha, h0⟩
  have h4 : q (a, 0) = 1 := by
    have h5 : (k (v (Φ a 0))).re = rtp κ c a := by
      refine (pow_left_inj₀ (kr a ha).2.le (rtp_pow hκ hcp ha.1).1.le (by omega : κ ≠ 0)).1 ?_
      rw [(rtp_pow hκ hcp ha.1).2, eq_div_iff g.c0, mul_comm]; exact e2 a ha
    simp only [q]
    rw [div_eq_one_iff_eq (rne a ha 0), (kr a ha).1, h5]; simp
  rw [h4] at h3
  exact (div_eq_one_iff_eq (rne a ha t)).1 h3

theorem ang_im {κ : ℕ} (hκ : 1 ≤ κ) {ρ t : ℝ} (hρ : 0 < ρ) (h0 : 0 < t) (h1 : t < κ * Real.pi) : 0 < ((ρ : ℂ) * exp ((t / κ : ℝ) * I)).im := by
  have h2 : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  rw [im_ofReal_mul, exp_ofReal_mul_I_im]
  exact mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi (div_pos h0 h2) (by rw [div_lt_iff₀ h2]; linarith))

theorem ang_eq {κ : ℕ} (hκ : 1 ≤ κ) {ρ t t' : ℝ} (hρ : 0 < ρ) (h : (ρ : ℂ) * exp ((t / κ : ℝ) * I) = ρ * exp ((t' / κ : ℝ) * I)) : ∃ n : ℤ, t = t' + n * (2 * κ * Real.pi) := by
  have h2 : (κ : ℝ) ≠ 0 := by exact_mod_cast (by omega : κ ≠ 0)
  have h3 := mul_left_cancel₀ (ofReal_ne_zero.2 hρ.ne') h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
  refine ⟨n, ?_⟩
  have h4 := congrArg Complex.im hn
  simp at h4
  field_simp at h4; linarith

/-- points over one value with one ratio and first coordinates near one number are equal -/
theorem root_near (hd : 1 ≤ d) : ∃ ε > 0, ∀ x : ℂ, x ^ d = 1 → ‖x - 1‖ < ε → x = 1 := by
  have h1 : ({x : ℂ | x ^ d = 1} \ {1}).Finite := (root_fin hd).subset diff_subset
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 (h1.isClosed.isOpen_compl.mem_nhds (show (1 : ℂ) ∈ ({x : ℂ | x ^ d = 1} \ {1})ᶜ by simp))
  refine ⟨ε, hε, fun x hx hx' => ?_⟩
  by_contra h
  exact h2 (mem_ball_iff_norm.2 hx') ⟨hx, h⟩

theorem same_lim (hP : PM P d) (hd : 1 ≤ d) {X : Type*} {l : Filter X} {f g : X → ℂ × ℂ} {ρ : X → ℂ} (hf : ∀ᶠ x in l, P (f x) = (1, ρ x)) (hg : ∀ᶠ x in l, P (g x) = (1, ρ x)) (hv : ∀ᶠ x in l, v (f x) = v (g x)) {u : ℂ} (hu : u ≠ 0)
    (lf : Tendsto (fun x => (f x).1) l (𝓝 u)) (lg : Tendsto (fun x => (g x).1) l (𝓝 u)) : ∀ᶠ x in l, f x = g x := by
  obtain ⟨ε, hε, h1⟩ := root_near hd
  have h2 : Tendsto (fun x => (g x).1 / (f x).1) l (𝓝 1) := by have := lg.div lf hu; rwa [div_self hu] at this
  have h3 := h2.eventually (Metric.ball_mem_nhds 1 hε)
  filter_upwards [hf, hg, hv, h3] with x a1 a2 a3 a4
  have b1 := hP.ne1 a1
  have b2 := hP.ne1 a2
  have b3 := eq_smul b1 b2 a3
  have b4 := hP.hom ((g x).1 / (f x).1) (f x)
  rw [← b3, a1, a2] at b4
  have b5 := congrArg Prod.fst b4
  simp only [Prod.smul_fst, smul_eq_mul, mul_one] at b5
  rw [b3, h1 _ b5.symm (mem_ball_iff_norm.1 a4), one_smul]

end PLN

end

section

set_option linter.style.longLine false

set_option linter.unusedVariables false

set_option linter.deprecated false

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

namespace PLN

open Set Filter Topology Complex

variable {P : ℂ × ℂ → ℂ × ℂ} {d : ℕ}

/-- the conjugate point -/
noncomputable def cj (z : ℂ × ℂ) : ℂ × ℂ := ((starRingEnd ℂ) z.1, (starRingEnd ℂ) z.2)

theorem cj_cont : Continuous cj := by have := Complex.continuous_conj; unfold cj; fun_prop

theorem v_cj (z : ℂ × ℂ) : v (cj z) = (starRingEnd ℂ) (v z) := v_conj z

theorem PM.cj_real (hP : PM P d) {z : ℂ × ℂ} {a : ℝ} (h : P z = (1, (a : ℂ))) : P (cj z) = (1, (a : ℂ)) := by
  have := hP.conj z; rw [h] at this; simpa [cj] using this

/-- the data of a path over the edge from the line of `e₁` to the line of `e₂` -/
structure Edg (P : ℂ × ℂ → ℂ × ℂ) (d : ℕ) (u₀ u₁ : ℂ) (g : ℝ → ℂ × ℂ) : Prop where
  cont : ContinuousOn g (Ioi 0)
  lift : ∀ a, 0 < a → P (g a) = (1, (a : ℂ)) ∧ g a ∈ Lh P
  l0 : Tendsto g (𝓝[>] 0) (𝓝 (u₀, 0))
  l1 : Tendsto (fun a : ℝ => ((a ^ (1 / (d : ℝ)) : ℝ) : ℂ) • g a⁻¹) (𝓝[>] 0) (𝓝 (0, u₁))

variable {u₀ u₁ : ℂ} {g β : ℝ → ℂ × ℂ}

theorem Edg.uniq (E : Edg P d u₀ u₁ g) {f : ℝ → ℂ × ℂ} (hf : ContinuousOn f (Ioi 0)) (hl : ∀ a, 0 < a → P (f a) = (1, (a : ℂ))) {a₁ : ℝ} (h1 : 0 < a₁) (h : g a₁ = f a₁) : ∀ a, 0 < a → g a = f a :=
  fun a ha => lift_uniq P (S := Ioi 0) isPreconnected_Ioi E.cont hf (fun x hx => (E.lift x hx).2) (fun x hx => by rw [(E.lift x hx).1, hl x hx]) h1 h a ha

theorem ev_pos {p : ℝ → Prop} (h : ∀ᶠ a in 𝓝[>] (0 : ℝ), p a) : ∃ a₁ > 0, ∀ a ∈ Ioo 0 a₁, p a := by
  obtain ⟨a₁, h1, h2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h
  exact ⟨a₁, h1, fun a ha => h2 ha⟩

theorem lim_v {g : ℝ → ℂ × ℂ} (hu : u₀ ≠ 0) (h : Tendsto g (𝓝[>] 0) (𝓝 (u₀, 0))) : Tendsto (fun a => v (g a)) (𝓝[>] 0) (𝓝 0) := by
  have h1 := (continuous_fst.tendsto _).comp h
  have h2 := (continuous_snd.tendsto _).comp h
  have : Tendsto (fun a => v (g a)) (𝓝[>] 0) (𝓝 ((0 : ℂ) / u₀)) := h2.div h1 hu
  rwa [zero_div] at this

theorem u0_val (hP : PM P d) (E : Edg P d u₀ u₁ g) : P (u₀, 0) = (1, 0) := by
  have h1 := (hP.cont.tendsto _).comp E.l0
  have h2 : Tendsto (fun a : ℝ => ((1, (a : ℂ)) : ℂ × ℂ)) (𝓝[>] 0) (𝓝 (1, 0)) := by
    have : Continuous fun a : ℝ => ((1, (a : ℂ)) : ℂ × ℂ) := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [self_mem_nhdsWithin] with a ha using (E.lift a ha).1

theorem u1_val (hP : PM P d) (hd : 1 ≤ d) (E : Edg P d u₀ u₁ g) : P (0, u₁) = (0, 1) := by
  have h1 := (hP.cont.tendsto _).comp E.l1
  have h2 : Tendsto (fun a : ℝ => (((a : ℂ), 1) : ℂ × ℂ)) (𝓝[>] 0) (𝓝 (0, 1)) := by
    have : Continuous fun a : ℝ => (((a : ℂ), 1) : ℂ × ℂ) := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : (0 : ℝ) < a := ha
  have h0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha'.ne'
  simp only [Function.comp]
  rw [hP.hom, (E.lift _ (inv_pos.2 ha')).1, ← ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul ha'.le, one_div, inv_mul_cancel₀ hd', Real.rpow_one]
  simp [h0]

theorem PM.zero0 (hP : PM P d) (hd : 1 ≤ d) : P 0 = 0 := by have := hP.hom 0 0; rwa [zero_smul, zero_pow (by omega), zero_smul] at this

theorem u0_ne (hP : PM P d) (hd : 1 ≤ d) (E : Edg P d u₀ u₁ g) : u₀ ≠ 0 := fun h => by
  have := u0_val hP E; rw [h, show ((0, 0) : ℂ × ℂ) = 0 from rfl, hP.zero0 hd] at this
  exact zero_ne_one (congrArg Prod.fst this)

theorem u1_ne (hP : PM P d) (hd : 1 ≤ d) (E : Edg P d u₀ u₁ g) : u₁ ≠ 0 := fun h => by
  have := u1_val hP hd E; rw [h, show ((0, 0) : ℂ × ℂ) = 0 from rfl, hP.zero0 hd] at this
  exact zero_ne_one (congrArg Prod.snd this)

theorem Edg.cjg (hP : PM P d) (E : Edg P d u₀ u₁ g) (hr : ∀ a, 0 < a → v (g a) ≠ 0) (h0 : u₀.im = 0) (h1 : u₁.im = 0) (hL : ∀ a, 0 < a → cj (g a) ∈ Lh P) : Edg P d u₀ u₁ fun a => cj (g a) where
  cont := cj_cont.comp_continuousOn E.cont
  lift := fun a ha => ⟨hP.cj_real (E.lift a ha).1, hL a ha⟩
  l0 := by
    have : Tendsto (fun a => cj (g a)) (𝓝[>] 0) (𝓝 (cj (u₀, 0))) := (cj_cont.tendsto _).comp E.l0
    rwa [show cj (u₀, 0) = (u₀, 0) by simp [cj, conj_eq_iff_im.2 h0]] at this
  l1 := by
    have := (cj_cont.tendsto _).comp E.l1
    rw [show cj (0, u₁) = (0, u₁) by simp [cj, conj_eq_iff_im.2 h1]] at this
    refine this.congr fun a => ?_
    simp [cj]

/-- the conjugate of a regular point is regular -/
theorem cj_lh (hP : PM P d) {z : ℂ × ℂ} (h : z ∈ Lh P) : cj z ∈ Lh P := by
  obtain ⟨e, he, hz⟩ := h
  let C : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) := ⟨⟨cj, cj, fun z => by simp [cj], fun z => by simp [cj]⟩, cj_cont, cj_cont⟩
  have hC : ∀ z, C z = cj z := fun z => rfl
  refine ⟨(C.toOpenPartialHomeomorph.trans e).trans C.toOpenPartialHomeomorph, fun y => ?_, ?_⟩
  · simp only [OpenPartialHomeomorph.coe_trans, Homeomorph.toOpenPartialHomeomorph_apply, Function.comp, hC, he]
    have := hP.conj y
    change P (cj y) = cj (P y) at this
    rw [this]; simp [cj]
  · simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source, mem_inter_iff, mem_preimage, mem_univ, true_and, Homeomorph.toOpenPartialHomeomorph_apply, hC, preimage_univ, and_true, univ_inter, inter_univ]
    have : cj (cj z) = z := by simp [cj]
    rw [this]; exact hz

/-- if the ratio is real near the start, the path is real -/
theorem Edg.realAll (hP : PM P d) (hd : 1 ≤ d) (E : Edg P d u₀ u₁ g) (h0 : u₀.im = 0) (h : ∀ᶠ a in 𝓝[>] (0 : ℝ), (v (g a)).im = 0) : ∀ a, 0 < a → g a = cj (g a) := by
  have hu := u0_ne hP hd E
  have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  have h1 := same_lim hP hd (l := 𝓝[>] (0 : ℝ)) (f := g) (g := fun a => cj (g a)) (ρ := fun a => (a : ℂ)) (hpos.mono fun a ha => (E.lift a ha).1) (hpos.mono fun a ha => hP.cj_real (E.lift a ha).1)
    (h.mono fun a ha => by rw [v_cj, conj_eq_iff_im.2 ha]) hu ((continuous_fst.tendsto _).comp E.l0) (by
      have := (Complex.continuous_conj.tendsto _).comp ((continuous_fst.tendsto _).comp E.l0)
      rwa [conj_eq_iff_im.2 h0] at this)
  obtain ⟨a₁, h2, h3⟩ := (h1.and hpos).exists
  exact E.uniq (cj_cont.comp_continuousOn E.cont) (fun a ha => hP.cj_real (E.lift a ha).1) h3 h2

theorem sgn_all {h : ℝ → ℝ} (hc : ContinuousOn h (Ioi 0)) (hn : ∀ a, 0 < a → h a ≠ 0) {a₁ : ℝ} (h1 : 0 < a₁) (h2 : 0 < h a₁) : ∀ a, 0 < a → 0 < h a := fun a ha => by
  by_contra h3
  obtain ⟨x, hx, hx'⟩ := isPreconnected_Ioi.intermediate_value (mem_Ioi.2 ha) (mem_Ioi.2 h1) hc ⟨not_lt.1 h3, h2.le⟩
  exact hn x hx hx'

/-- a path over the edge that starts above the real one does not end at its end -/
theorem edge_up (hP : PM P d) (hd : 1 ≤ d) {κ : ℕ} {c : ℝ} {k : ℂ → ℂ} {δ : ℝ} (G : Germ P κ c k δ) (hκd : κ ≤ d) (hA : An P) (h0 : u₀.im = 0) (E : Edg P d u₀ u₁ g) (Eβ : Edg P d u₀ u₁ β) (hβ : ∀ a, 0 < a → (v (β a)).im = 0 ∧ 0 < (v (β a)).re)
    (hc : 0 < c) {ω : ℂ} (hω : ω ^ κ = 1) (hωi : 0 < ω.im) (hg : ∀ᶠ a in 𝓝[>] (0 : ℝ), v (g a) ∈ Metric.ball (0 : ℂ) δ ∧ k (v (g a)) = rtp κ c a * ω) (hgβ : ∀ᶠ a in 𝓝[>] (0 : ℝ), v (β a) ∈ Metric.ball (0 : ℂ) δ ∧ k (v (β a)) = rtp κ c a) : False := by
  have hκ := G.one
  have hu := u0_ne hP hd E
  have hκR : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  obtain ⟨n, hn1, hn2, hn3⟩ : ∃ n : ℕ, 0 < n ∧ 2 * n < κ ∧ ω = exp ((((2 * n : ℕ) : ℝ) * Real.pi / κ : ℝ) * I) := by
    haveI : NeZero κ := ⟨by omega⟩
    obtain ⟨n, hn, hn'⟩ := (Complex.isPrimitiveRoot_exp κ (by omega)).eq_pow_of_pow_eq_one hω
    have e : ω = exp ((((2 * n : ℕ) : ℝ) * Real.pi / κ : ℝ) * I) := by
      rw [← hn', ← exp_nat_mul]; congr 1; push_cast; field_simp
    have hi : ω.im = Real.sin (((2 * n : ℕ) : ℝ) * Real.pi / κ) := by rw [e, exp_ofReal_mul_I_im]
    refine ⟨n, ?_, ?_, e⟩
    · rcases Nat.eq_zero_or_pos n with h | h
      · rw [hi, h] at hωi; simp at hωi
      · exact h
    · by_contra h
      push Not at h
      have h1 : (κ : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast h
      have h2 : ((2 * n : ℕ) : ℝ) < 2 * κ := by push_cast; have : (n : ℝ) < κ := by exact_mod_cast hn
                                                linarith
      have h3 : 0 ≤ Real.sin (((2 * n : ℕ) : ℝ) * Real.pi / κ - Real.pi) := by
        refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_
        · rw [sub_nonneg, le_div_iff₀ hκR]; nlinarith [Real.pi_pos]
        · rw [sub_le_iff_le_add, div_le_iff₀ hκR]; nlinarith [Real.pi_pos]
      rw [Real.sin_sub_pi, ← hi] at h3; linarith
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = 2 * n := ⟨_, rfl⟩
  rw [← hj] at hn2 hn3
  have hjκ : (j : ℝ) * Real.pi < κ * Real.pi := mul_lt_mul_of_pos_right (by exact_mod_cast hn2) Real.pi_pos
  obtain ⟨η, ℓ, hη, hℓc, hℓ0, hℓ⟩ := G.onto
  let X : ℂ → ℂ := fun w => (P (1, w)).1
  have hX0 : X 0 ≠ 0 := hP.x0
  have hXc : Continuous X := by have := hP.cont; fun_prop
  have hu0 : u₀ ^ d * X 0 = 1 := by
    have h1 := hP.hom u₀ (1, 0)
    rw [show u₀ • ((1, 0) : ℂ × ℂ) = (u₀, 0) by simp, u0_val hP E] at h1
    exact (congrArg Prod.fst h1).symm
  have hsl : ∀ᶠ w in 𝓝 (0 : ℂ), X 0 / X w ∈ slitPlane ∧ X w ≠ 0 := by
    have h1 : Tendsto (fun w => X 0 / X w) (𝓝 0) (𝓝 1) := by
      have := (tendsto_const_nhds (x := X 0)).div (hXc.tendsto 0) hX0
      rwa [div_self hX0] at this
    exact (h1.eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane)).and (hXc.continuousAt.eventually_ne hX0)
  have hℓ' : ContinuousAt ℓ 0 := (hℓc 0 (Metric.mem_ball_self hη)).continuousAt (Metric.ball_mem_nhds 0 hη)
  have hsl' : ∀ᶠ y in 𝓝 (0 : ℂ), y ∈ Metric.ball (0 : ℂ) η ∧ X 0 / X (ℓ y) ∈ slitPlane ∧ X (ℓ y) ≠ 0 := by
    have h1 := hℓ'.tendsto; rw [hℓ0] at h1
    exact (Filter.eventually_mem_set.2 (Metric.ball_mem_nhds 0 hη)).and (h1.eventually hsl)
  obtain ⟨η₁, hη₁, hb⟩ := Metric.eventually_nhds_iff_ball.1 hsl'
  have hρ0 : Tendsto (rtp κ c) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous (rtp κ c) := by
      unfold rtp; exact (continuous_id.div_const c).rpow_const fun x => Or.inr (by positivity)
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have h3 : rtp κ c 0 = 0 := by unfold rtp; rw [zero_div, Real.zero_rpow (by positivity)]
    rwa [h3] at h2
  have hρη : ∀ᶠ a in 𝓝[>] (0 : ℝ), rtp κ c a < η₁ := hρ0.eventually (Iio_mem_nhds hη₁)
  let y : ℝ → ℝ → ℂ := fun a t => rtp κ c a * exp ((t / κ : ℝ) * I)
  let Φ : ℝ → ℝ → ℂ × ℂ := fun a t => (u₀ * (X 0 / X (ℓ (y a t))) ^ ((d : ℂ)⁻¹)) • ((1, ℓ (y a t)) : ℂ × ℂ)
  have hyn : ∀ a, 0 < a → ∀ t, ‖y a t‖ = rtp κ c a := fun a ha t => by
    simp only [y]; rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg (rtp_pow hκ hc ha).1.le]
  have hyb : ∀ a, 0 < a → rtp κ c a < η₁ → ∀ t, y a t ∈ Metric.ball (0 : ℂ) η₁ := fun a ha h t => by rw [mem_ball_zero_iff, hyn a ha]; exact h
  have hfac : ∀ a, 0 < a → rtp κ c a < η₁ → ∀ t, u₀ * (X 0 / X (ℓ (y a t))) ^ ((d : ℂ)⁻¹) ≠ 0 := fun a ha h t => by
    obtain ⟨-, b1, b2⟩ := hb _ (hyb a ha h t)
    exact mul_ne_zero hu (by rw [Ne, cpow_eq_zero_iff]; exact fun h => div_ne_zero hX0 b2 h.1)
  have hvΦ : ∀ a, 0 < a → rtp κ c a < η₁ → ∀ t, v (Φ a t) = ℓ (y a t) := fun a ha h t => by
    simp only [Φ]; rw [v_smul (hfac a ha h t)]; simp [v]
  have hkΦ : ∀ a, 0 < a → rtp κ c a < η₁ → ∀ t, k (ℓ (y a t)) = y a t ∧ ℓ (y a t) ∈ Metric.ball (0 : ℂ) δ := fun a ha h t => by
    obtain ⟨b0, -, -⟩ := hb _ (hyb a ha h t); exact ⟨(hℓ _ b0).2, (hℓ _ b0).1⟩
  have hΦl : ∀ a, 0 < a → rtp κ c a < η₁ → ∀ t, P (Φ a t) = (1, a * exp (t * I)) := fun a ha h t => by
    obtain ⟨b0, b1, b2⟩ := hb _ (hyb a ha h t)
    have h1 : P (1, ℓ (y a t)) = X (ℓ (y a t)) • ((1, a * exp (t * I)) : ℂ × ℂ) := by
      refine Prod.ext (by simp [X]) ?_
      have h2 := G.eqn _ (hkΦ a ha h t).2
      rw [(hkΦ a ha h t).1] at h2
      have h3 : (P (1, ℓ (y a t))).2 = v (P (1, ℓ (y a t))) * X (ℓ (y a t)) := (div_mul_cancel₀ _ b2).symm
      rw [h3, h2]
      simp only [y]
      rw [mul_pow, exp_div_pow hκ, ← ofReal_pow, (rtp_pow hκ hc ha).2]
      have : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
      simp only [Prod.smul_snd, smul_eq_mul]; push_cast; field_simp
    have h2 : (u₀ * (X 0 / X (ℓ (y a t))) ^ ((d : ℂ)⁻¹)) ^ d * X (ℓ (y a t)) = 1 := by
      rw [mul_pow, cpow_nat_inv_pow _ (by omega), mul_assoc, div_mul_cancel₀ _ b2]; exact hu0
    simp only [Φ]
    rw [hP.hom, h1, smul_smul, h2, one_smul]
  have hyc : ContinuousOn (fun z : ℝ × ℝ => y z.1 z.2) (Ioi 0 ×ˢ univ) :=
    ContinuousOn.mul (continuous_ofReal.comp_continuousOn ((rtp_cont hc).comp continuousOn_fst fun z hz => hz.1)) (by fun_prop)
  have hΦc : ∀ a₀, (∀ a ∈ Ioo 0 a₀, rtp κ c a < η₁) → ContinuousOn (fun z : ℝ × ℝ => Φ z.1 z.2) (Ioo 0 a₀ ×ˢ Icc 0 (j * Real.pi)) := fun a₀ ha₀ => by
    have h1 : ContinuousOn (fun z : ℝ × ℝ => ℓ (y z.1 z.2)) (Ioo 0 a₀ ×ˢ Icc 0 (j * Real.pi)) := hℓc.comp (hyc.mono fun z hz => ⟨hz.1.1, trivial⟩) fun z hz => (hb _ (hyb z.1 hz.1.1 (ha₀ _ hz.1) z.2)).1
    refine ContinuousOn.smul (f := fun z : ℝ × ℝ => u₀ * (X 0 / X (ℓ (y z.1 z.2))) ^ ((d : ℂ)⁻¹)) (g := fun z : ℝ × ℝ => ((1, ℓ (y z.1 z.2)) : ℂ × ℂ)) (ContinuousOn.mul continuousOn_const ?_) (continuousOn_const.prodMk h1)
    refine ContinuousOn.cpow_const (continuousOn_const.div (hXc.comp_continuousOn h1) fun z hz => (hb _ (hyb z.1 hz.1.1 (ha₀ _ hz.1) z.2)).2.2) fun z hz => (hb _ (hyb z.1 hz.1.1 (ha₀ _ hz.1) z.2)).2.1
  have hΦ1 : ∀ t, Tendsto (fun a => (Φ a t).1) (𝓝[>] 0) (𝓝 u₀) := fun t => by
    have h1 : Tendsto (fun a => y a t) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun a => y a t) (𝓝[>] 0) (𝓝 (((0 : ℝ) : ℂ) * exp ((t / κ : ℝ) * I))) := ((continuous_ofReal.tendsto _).comp hρ0).mul_const (exp ((t / κ : ℝ) * I))
      rwa [ofReal_zero, zero_mul] at this
    have h2 := hℓ'.tendsto.comp h1
    rw [hℓ0] at h2
    have h3 := (tendsto_const_nhds (x := X 0)).div ((hXc.tendsto 0).comp h2) hX0
    rw [div_self hX0] at h3
    have h4 := (Filter.Tendsto.cpow h3 (tendsto_const_nhds (x := (d : ℂ)⁻¹)) one_mem_slitPlane).const_mul u₀
    rw [one_cpow, mul_one] at h4
    refine h4.congr fun a => ?_
    simp [Φ]
  have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  have m1 := same_lim hP hd (l := 𝓝[>] (0 : ℝ)) (f := β) (g := fun a => Φ a 0) (ρ := fun a => (a : ℂ)) (hpos.mono fun a ha => (Eβ.lift a ha).1)
    ((hpos.and hρη).mono fun a h => by rw [hΦl a h.1 h.2]; simp) (by
      filter_upwards [hpos, hρη, hgβ] with a h1 h2 h3
      rw [hvΦ a h1 h2]
      refine G.inj h3.1 (hkΦ a h1 h2 0).2 ?_
      rw [h3.2, (hkΦ a h1 h2 0).1]; simp [y]) hu ((continuous_fst.tendsto _).comp Eβ.l0) (hΦ1 0)
  have hexpj : exp (((j * Real.pi : ℝ) : ℂ) * I) = 1 := by
    rw [hj]; push_cast
    rw [show (2 * (n : ℂ) * Real.pi * I) = n * (2 * Real.pi * I) by ring, exp_nat_mul_two_pi_mul_I]
  have m2 := same_lim hP hd (l := 𝓝[>] (0 : ℝ)) (f := g) (g := fun a => Φ a (j * Real.pi)) (ρ := fun a => (a : ℂ)) (hpos.mono fun a ha => (E.lift a ha).1)
    ((hpos.and hρη).mono fun a h => by rw [hΦl a h.1 h.2, hexpj, mul_one]) (by
      filter_upwards [hpos, hρη, hg] with a h1 h2 h3
      rw [hvΦ a h1 h2]
      refine G.inj h3.1 (hkΦ a h1 h2 _).2 ?_
      rw [h3.2, (hkΦ a h1 h2 _).1, hn3]) hu ((continuous_fst.tendsto _).comp E.l0) (hΦ1 _)
  have hgi : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < (v (g a)).im := by
    filter_upwards [hpos, hg] with a h1 h2
    refine G.im_pos h2.1 ?_
    rw [h2.2, im_ofReal_mul]; exact mul_pos (rtp_pow hκ hc h1).1 hωi
  obtain ⟨a₀, ha₀, hall⟩ := ev_pos (hρη.and (m1.and (m2.and hgi)))
  have hgup : ∀ a, 0 < a → 0 < (v (g a)).im := by
    refine sgn_all (h := fun a => (v (g a)).im) (continuous_im.comp_continuousOn (v_cont E.cont fun a ha => hP.ne1 (E.lift a ha).1)) (fun a ha h => ?_) (a₁ := a₀ / 2) (by linarith) (hall _ ⟨by linarith, by linarith⟩).2.2.2
    obtain ⟨c', hc0, hc', h1, -⟩ := hP.same_v (hP.cj_real (E.lift a ha).1) (E.lift a ha).1 (by rw [v_cj, conj_eq_iff_im.2 h])
    have h2 := E.uniq (f := fun a => c' • cj (g a)) ((cj_cont.comp_continuousOn E.cont).const_smul c') (fun a ha => by rw [hP.hom, hc', one_smul, hP.cj_real (E.lift a ha).1]) ha h1 (a₀ / 2) (by linarith)
    have h3 := congrArg v h2
    rw [v_smul hc0, v_cj] at h3
    exact (hall (a₀ / 2) ⟨by linarith, by linarith⟩).2.2.2.ne' (conj_eq_iff_im.1 h3.symm)
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have S : Strip P j a₀ Φ g β :=
    { pos := ha₀
      one := by omega
      cont := hΦc a₀ fun a ha => (hall a ha).1
      lift := fun a ha t _ => hΦl a ha.1 (hall a ha).1 t
      up := fun a ha t ht => by
        rw [hvΦ a ha.1 (hall a ha).1]
        refine G.im_pos (hkΦ a ha.1 (hall a ha).1 t).2 ?_
        rw [(hkΦ a ha.1 (hall a ha).1 t).1]
        exact ang_im hκ (rtp_pow hκ hc ha.1).1 ht.1 (ht.2.trans_lt hjκ)
      ne := fun a ha t ht h => by
        rw [hvΦ a ha.1 (hall a ha).1, hvΦ a ha.1 (hall a ha).1] at h
        have h1 := congrArg k h
        rw [(hkΦ a ha.1 (hall a ha).1 t).1, (hkΦ a ha.1 (hall a ha).1 _).1] at h1
        obtain ⟨z, hz⟩ := ang_eq hκ (rtp_pow hκ hc ha.1).1 h1
        have h2 : (z : ℝ) * (2 * κ * Real.pi) < 0 := by linarith [ht.2]
        have hpk : 0 < 2 * κ * Real.pi := by positivity
        have h3 : (z : ℝ) < 0 := by by_contra h4; exact absurd (mul_nonneg (not_lt.1 h4) hpk.le) (not_le.2 h2)
        have h4 : (z : ℝ) ≤ -1 := by exact_mod_cast (by have : z < 0 := by exact_mod_cast h3
                                                        omega : z ≤ -1)
        nlinarith [ht.1, Real.pi_pos]
      βc := Eβ.cont
      βl := fun a ha => ⟨(Eβ.lift a ha).1, hβ a ha⟩
      βe := fun a ha => (hall a ha).2.1
      αc := E.cont
      αl := fun a ha => ⟨by rw [hexpj, mul_one]; exact (E.lift a ha).1, hgup a ha⟩
      αe := fun a ha => (hall a ha).2.2.1
      α0 := lim_v hu E.l0
      α1 := by
        have h1 := (continuous_fst.tendsto _).comp E.l1
        have h2 := (continuous_snd.tendsto _).comp E.l1
        have hu1 := u1_ne hP hd E
        have h3 : Tendsto (fun a : ℝ => (v (g a⁻¹))⁻¹) (𝓝[>] 0) (𝓝 0) := by
          have h4 := h1.div h2 hu1
          rw [zero_div] at h4
          refine h4.congr' ?_
          filter_upwards [hpos] with a ha
          have h5 : ((a ^ (1 / (d : ℝ)) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos ha _).ne'
          have h6 := v_smul h5 (g a⁻¹)
          rw [← h6]; simp only [Function.comp, v, inv_div]; rfl
        have h4 : Tendsto (fun a : ℝ => ‖v (g a⁻¹)‖) (𝓝[>] 0) atTop := by
          have h5 : Tendsto (fun a : ℝ => ‖(v (g a⁻¹))⁻¹‖) (𝓝[>] 0) (𝓝[>] 0) := by
            refine tendsto_nhdsWithin_iff.2 ⟨by simpa using h3.norm, ?_⟩
            filter_upwards [hpos] with a ha
            refine norm_pos_iff.2 (inv_ne_zero fun h => ?_)
            have := hgup a⁻¹ (inv_pos.2 ha); rw [h] at this; simp at this
          exact h5.inv_tendsto_nhdsGT_zero.congr fun a => by simp
        have h5 := h4.comp tendsto_inv_atTop_nhdsGT_zero
        exact h5.congr fun a => by simp }
  obtain ⟨Ψ, w1, w2, w3, w4, w5⟩ := strip hP hd S
  have hj0 : (0 : ℝ) ≤ j * Real.pi := by positivity
  obtain ⟨x, hx, hx'⟩ := strip_end hP hd isPreconnected_Icc ⟨0, le_rfl, hj0⟩ w1 fun a ha t ht => (w2 a ha t ht).1
  have e1 := tendsto_nhds_unique (hx' 0 ⟨le_rfl, hj0⟩) (Eβ.l1.congr' (by filter_upwards [hpos] with a ha; rw [w4 _ (inv_pos.2 ha)]))
  have e2 := tendsto_nhds_unique (hx' _ ⟨hj0, le_rfl⟩) (E.l1.congr' (by filter_upwards [hpos] with a ha; rw [w5 _ (inv_pos.2 ha)]))
  simp only [ofReal_zero, zero_div, zero_mul, Complex.exp_zero, one_smul] at e1
  rw [e1] at e2
  have e3 := congrArg Prod.snd e2
  simp only [Prod.smul_snd, smul_eq_mul] at e3
  have e4 : exp (((j * Real.pi : ℝ) : ℂ) / d * I) = 1 := mul_right_cancel₀ (u1_ne hP hd E) (by rw [e3, one_mul])
  obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.1 e4
  have e5 := congrArg Complex.im hz
  simp at e5
  have hdp : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have e6 : (j : ℝ) = 2 * d * z := by
    have : (j : ℝ) * Real.pi / d = z * (2 * Real.pi) := by
      exact e5
    field_simp at this; linarith
  have e7 : (j : ℤ) = 2 * d * z := by exact_mod_cast e6
  have e8 : 0 < z := by
    by_contra h; have : (2 * d * z : ℤ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h); omega
  have : (2 * d : ℤ) ≤ 2 * d * z := le_mul_of_one_le_right (by positivity) e8
  omega

/-- **THE EDGE LEMMA**: two paths over the edge with the same real start and the same end are equal, if one of them is the real positive one -/
theorem edge (hP : PM P d) (hd : 1 ≤ d) (hA : An P) (h0 : u₀.im = 0) (E : Edg P d u₀ u₁ g) (Eβ : Edg P d u₀ u₁ β) (hβ : ∀ a, 0 < a → (v (β a)).im = 0 ∧ 0 < (v (β a)).re) : ∀ a, 0 < a → g a = β a := by
  obtain ⟨κ, c, k, δ, G, hκd⟩ := germ_exists hP hd hA
  have hκ := G.one
  have hu := u0_ne hP hd E
  have hu1 := u1_ne hP hd E
  have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  have hbl : ∀ {f : ℝ → ℂ × ℂ}, Edg P d u₀ u₁ f → ∀ᶠ a in 𝓝[>] (0 : ℝ), v (f a) ∈ Metric.ball (0 : ℂ) δ := fun E => (lim_v hu E.l0).eventually (Metric.ball_mem_nhds 0 G.δ0)
  have rβ := Eβ.realAll hP hd h0 (hpos.mono fun a ha => (hβ a ha).1)
  have hu1r : u₁.im = 0 := by
    have h1 := (Complex.continuous_im.tendsto _).comp ((continuous_snd.tendsto _).comp Eβ.l1)
    refine tendsto_nhds_unique (h1.congr' ?_) tendsto_const_nhds
    filter_upwards [hpos] with a ha
    have h2 : (β a⁻¹).2.im = 0 := conj_eq_iff_im.1 (congrArg Prod.snd (rβ _ (inv_pos.2 ha))).symm
    simp only [Function.comp, Prod.smul_snd, smul_eq_mul, im_ofReal_mul, h2, mul_zero]
  obtain ⟨b₁, hb₁, hb1⟩ := ev_pos (hbl Eβ)
  obtain ⟨hc, hkβ⟩ := germ_lift hP G (J := {0}) isPreconnected_singleton rfl hb₁ (Φ := fun a _ => β a) (Eβ.cont.comp continuousOn_fst fun z hz => hz.1.1) (fun a ha t ht => by rw [(Eβ.lift a ha.1).1, mem_singleton_iff.1 ht]; simp)
    (fun a ha t _ => hb1 a ha) fun a ha => hβ a ha.1
  have hkβ' : ∀ᶠ a in 𝓝[>] (0 : ℝ), v (β a) ∈ Metric.ball (0 : ℂ) δ ∧ k (v (β a)) = rtp κ c a := by
    filter_upwards [Ioo_mem_nhdsGT hb₁] with a ha
    refine ⟨hb1 a ha, ?_⟩
    have := hkβ a ha 0 rfl; simpa using this
  have hgerm : ∀ {f : ℝ → ℂ × ℂ}, Edg P d u₀ u₁ f → ∃ ω : ℂ, ω ^ κ = 1 ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), v (f a) ∈ Metric.ball (0 : ℂ) δ ∧ k (v (f a)) = rtp κ c a * ω := by
    intro f F
    obtain ⟨a₁, ha₁, h1⟩ := ev_pos (hbl F)
    let q : ℝ → ℂ := fun a => k (v (f a)) / rtp κ c a
    have rne : ∀ a, 0 < a → (rtp κ c a : ℂ) ≠ 0 := fun a ha => ofReal_ne_zero.2 (rtp_pow hκ hc ha).1.ne'
    have hvc : ContinuousOn (fun a => v (f a)) (Ioi 0) := v_cont F.cont fun (a : ℝ) (ha : a ∈ Ioi (0 : ℝ)) => hP.ne1 (F.lift a ha).1
    have hv2 : ContinuousOn (fun a => v (f a)) (Ioo 0 a₁) := hvc.mono fun a ha => ha.1
    have hr2 : ContinuousOn (rtp κ c) (Ioo 0 a₁) := (rtp_cont hc).mono fun a ha => ha.1
    have hq : ContinuousOn q (Ioo 0 a₁) := (G.kcont.comp hv2 fun a ha => h1 a ha).div (continuous_ofReal.comp_continuousOn hr2) fun a ha => rne a ha.1
    have hq1 : ∀ a ∈ Ioo 0 a₁, q a ^ κ = 1 := fun a ha => by
      have h2 : (c : ℂ) * k (v (f a)) ^ κ = a := by rw [← G.eqn _ (h1 a ha)]; exact hP.ratio (F.lift a ha.1).1
      have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
      have h3 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.1.ne'
      simp only [q]
      rw [div_pow, ← ofReal_pow, (rtp_pow hκ hc ha.1).2, div_eq_one_iff_eq (ofReal_ne_zero.2 (div_pos ha.1 hc).ne')]
      push_cast; field_simp; linear_combination h2
    have hm : a₁ / 2 ∈ Ioo 0 a₁ := ⟨by linarith, by linarith⟩
    refine ⟨q (a₁ / 2), hq1 _ hm, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT ha₁] with a ha
    refine ⟨h1 a ha, ?_⟩
    rw [← root_const isPreconnected_Ioo hq hκ hq1 ha hm]; simp only [q]; rw [mul_div_cancel₀ _ (rne a ha.1)]
  obtain ⟨ω, hω, hgω⟩ := hgerm E
  rcases lt_trichotomy ω.im 0 with h | h | h
  ·
    exfalso
    have Ec : Edg P d u₀ u₁ fun a => cj (g a) := E.cjg hP (fun a ha => hP.vne (E.lift a ha).1 (ofReal_ne_zero.2 ha.ne')) h0 hu1r fun a ha => cj_lh hP (E.lift a ha).2
    refine edge_up hP hd G hκd hA h0 Ec Eβ hβ hc (ω := (starRingEnd ℂ) ω) (by rw [← map_pow, hω, map_one]) (by rw [conj_im]; linarith) ?_ hkβ'
    filter_upwards [hgω] with a ha
    rw [v_cj]
    exact ⟨conj_ball ha.1, by rw [G.conj _ ha.1, ha.2, map_mul, conj_ofReal]⟩
  ·
    have hre := E.realAll hP hd h0 (by
      filter_upwards [hgω] with a ha
      refine G.im_zero ha.1 ?_
      rw [ha.2, im_ofReal_mul, h, mul_zero])
    have r1 : ∀ {f : ℝ → ℂ × ℂ}, (∀ a, 0 < a → f a = cj (f a)) → ∀ a, 0 < a → f a = (((f a).1.re : ℂ), ((f a).2.re : ℂ)) := fun hf a ha =>
      Prod.ext (conj_eq_iff_re.1 (congrArg Prod.fst (hf a ha)).symm).symm (conj_eq_iff_re.1 (congrArg Prod.snd (hf a ha)).symm).symm
    have n1 : ∀ {f : ℝ → ℂ × ℂ}, Edg P d u₀ u₁ f → (∀ a, 0 < a → f a = cj (f a)) → ∀ a, 0 < a → (f a).1.re ≠ 0 ∧ (f a).2.re ≠ 0 := fun F hf a ha => by
      have h1 := hP.ne1 (F.lift a ha).1
      have h2 := hP.vne (F.lift a ha).1 (ofReal_ne_zero.2 ha.ne')
      have h3 := r1 hf a ha
      constructor
      · intro h; apply h1; rw [h3, h]; simp
      · intro h; apply h2; unfold v; rw [h3, h]; simp
    have p1 : ∀ a, 0 < a → 0 < (g a).1.re * (β a).1.re := by
      have hl : Tendsto (fun a => (g a).1.re * (β a).1.re) (𝓝[>] 0) (𝓝 (u₀.re * u₀.re)) :=
        ((continuous_re.tendsto _).comp ((continuous_fst.tendsto _).comp E.l0)).mul ((continuous_re.tendsto _).comp ((continuous_fst.tendsto _).comp Eβ.l0))
      have hur : u₀.re ≠ 0 := fun h => hu (Complex.ext h h0)
      obtain ⟨a₁, k1, k2⟩ := ((hl.eventually (Ioi_mem_nhds (mul_self_pos.2 hur))).and hpos).exists
      exact sgn_all ((continuous_re.comp_continuousOn (continuous_fst.comp_continuousOn E.cont)).mul (continuous_re.comp_continuousOn (continuous_fst.comp_continuousOn Eβ.cont))) (fun a ha => mul_ne_zero (n1 E hre a ha).1 (n1 Eβ rβ a ha).1) k2 k1
    have p2 : ∀ a, 0 < a → 0 < (g a).2.re * (β a).2.re := by
      have hl := ((continuous_re.tendsto _).comp ((continuous_snd.tendsto _).comp E.l1)).mul ((continuous_re.tendsto _).comp ((continuous_snd.tendsto _).comp Eβ.l1))
      have hur : u₁.re ≠ 0 := fun h => hu1 (Complex.ext h hu1r)
      obtain ⟨a₁, k1, k2⟩ := ((hl.eventually (Ioi_mem_nhds (mul_self_pos.2 hur))).and hpos).exists
      refine sgn_all ((continuous_re.comp_continuousOn (continuous_snd.comp_continuousOn E.cont)).mul (continuous_re.comp_continuousOn (continuous_snd.comp_continuousOn Eβ.cont))) (fun a ha => mul_ne_zero (n1 E hre a ha).2 (n1 Eβ rβ a ha).2) (inv_pos.2 k2) ?_
      have hq := Real.rpow_pos_of_pos k2 (1 / (d : ℝ))
      have k3 : 0 < (a₁ ^ (1 / (d : ℝ)) * (g a₁⁻¹).2.re) * (a₁ ^ (1 / (d : ℝ)) * (β a₁⁻¹).2.re) := by
        have := k1
        simpa only [Function.comp, Prod.smul_snd, smul_eq_mul, re_ofReal_mul] using this
      set r := a₁ ^ (1 / (d : ℝ))
      have k4 : 0 < (r * r) * ((g a₁⁻¹).2.re * (β a₁⁻¹).2.re) := by linarith
      exact (mul_pos_iff_of_pos_left (mul_pos hq hq)).1 k4
    have hvr : ∀ {f : ℝ → ℂ × ℂ}, (∀ a, 0 < a → f a = cj (f a)) → ∀ a, 0 < a → v (f a) = (((f a).2.re / (f a).1.re : ℝ) : ℂ) := fun hf a ha => by unfold v; rw [r1 hf a ha]; simp
    have hvp : ∀ a, 0 < a → (v (g a)).im = 0 ∧ 0 < (v (g a)).re := fun a ha => by
      have h1 := (hβ a ha).2
      rw [hvr rβ a ha, ofReal_re] at h1
      rw [hvr hre a ha, ofReal_im, ofReal_re]
      refine ⟨rfl, ?_⟩
      have h2 : 0 < (β a).2.re * (β a).1.re := by have := mul_pos h1 (mul_self_pos.2 (n1 Eβ rβ a ha).1); rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_assoc, div_self (n1 Eβ rβ a ha).1, mul_one] at this; exact this
      have h3 : 0 < ((g a).2.re * (g a).1.re) * (((β a).2.re * (β a).1.re)) := by nlinarith [mul_pos (p1 a ha) (p2 a ha)]
      have h4 := (mul_pos_iff_of_pos_right h2).1 h3
      rcases mul_pos_iff.1 h4 with h5 | h5
      · exact div_pos h5.1 h5.2
      · exact div_pos_of_neg_of_neg h5.1 h5.2
    obtain ⟨a₁, ha₁, h1⟩ := ev_pos (hbl E)
    obtain ⟨-, hkg⟩ := germ_lift hP G (J := {0}) isPreconnected_singleton rfl ha₁ (Φ := fun a _ => g a) (E.cont.comp continuousOn_fst fun z hz => hz.1.1) (fun a ha t ht => by rw [(E.lift a ha.1).1, mem_singleton_iff.1 ht]; simp)
      (fun a ha t _ => h1 a ha) fun a ha => hvp a ha.1
    have heq := same_lim hP hd (l := 𝓝[>] (0 : ℝ)) (f := g) (g := β) (ρ := fun a => (a : ℂ)) (hpos.mono fun a ha => (E.lift a ha).1) (hpos.mono fun a ha => (Eβ.lift a ha).1) (by
      filter_upwards [Ioo_mem_nhdsGT ha₁, hkβ'] with a k1 k2
      refine G.inj (h1 a k1) k2.1 ?_
      rw [k2.2]; have := hkg a k1 0 rfl; simpa using this) hu ((continuous_fst.tendsto _).comp E.l0) ((continuous_fst.tendsto _).comp Eβ.l0)
    obtain ⟨a₂, k1, k2⟩ := (heq.and hpos).exists
    exact E.uniq Eβ.cont (fun a ha => (Eβ.lift a ha).1) k2 k1
  · exact (edge_up hP hd G hκd hA h0 E Eβ hβ hc hω h hgω hkβ').elim

end PLN

end

section

set_option linter.style.longLine false

set_option linter.unusedVariables false

set_option linter.deprecated false

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

namespace PLN

open Set Filter Topology Complex

/-- a function that is continuous on each part of a finite closed cover is continuous -/
theorem cont_cover {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Finite ι] {S : Set X} {C : ι → Set X} (hC : ∀ i, IsClosed (C i)) (hS : S ⊆ ⋃ i, C i) {f : X → Y} (h : ∀ i, ContinuousOn f (S ∩ C i)) : ContinuousOn f S := by
  intro x hx
  have e : S = ⋃ i, S ∩ C i := by rw [← inter_iUnion]; exact (inter_eq_left.2 hS).symm
  unfold ContinuousWithinAt
  rw [e, nhdsWithin_iUnion, tendsto_iSup]
  intro i
  by_cases hi : x ∈ C i
  · exact h i x ⟨hx, hi⟩
  · have : 𝓝[S ∩ C i] x = ⊥ := by
      rw [← notMem_closure_iff_nhdsWithin_eq_bot]
      exact fun h' => hi ((hC i).closure_subset (closure_mono inter_subset_right h'))
    rw [this]; exact tendsto_bot

/-- the right half of a disc -/
def Hd (a : ℝ) : Set ℂ := {w | 0 ≤ w.re ∧ ‖w‖ < a}

theorem hd_exp {a a₀ t : ℝ} (ha : a ∈ Ioo 0 a₀) (ht : |t| ≤ Real.pi / 2) : (a : ℂ) * exp ((t : ℂ) * I) ∈ Hd a₀ := by
  refine ⟨?_, by rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg ha.1.le]; exact ha.2⟩
  rw [re_ofReal_mul, exp_ofReal_mul_I_re]
  exact mul_nonneg ha.1.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.1 ht).1], (abs_le.1 ht).2⟩)

/-- **sections on half discs, each glued to the next one along the lower imaginary axis** -/
theorem glue {E : Type*} [TopologicalSpace E] {n : ℕ} {a₀ : ℝ} {H : ℕ → ℂ → E} (hc : ∀ q ≤ n, ContinuousOn (H q) (Hd a₀)) (hg : ∀ q < n, ∀ b : ℝ, b ∈ Ico 0 a₀ → H q (-(b * I)) = H (q + 1) (b * I)) :
    ∃ Φ : ℝ → ℝ → E, ContinuousOn (fun z : ℝ × ℝ => Φ z.1 z.2) (Ioo 0 a₀ ×ˢ Icc 0 (n * Real.pi)) ∧ ∀ a ∈ Ioo 0 a₀, ∀ θ ∈ Icc 0 (n * Real.pi), ∀ q ≤ n, |q * Real.pi - θ| ≤ Real.pi / 2 → Φ a θ = H q (a * exp (((q * Real.pi - θ : ℝ) : ℂ) * I)) := by
  have hpi := Real.pi_pos
  let N : ℝ → ℕ := fun θ => ⌊θ / Real.pi + 1 / 2⌋₊
  let Φ : ℝ → ℝ → E := fun a θ => H (N θ) (a * exp (((N θ * Real.pi - θ : ℝ) : ℂ) * I))
  have hΦ : ∀ a ∈ Ioo 0 a₀, ∀ θ ∈ Icc 0 (n * Real.pi), ∀ q ≤ n, |q * Real.pi - θ| ≤ Real.pi / 2 → Φ a θ = H q (a * exp (((q * Real.pi - θ : ℝ) : ℂ) * I)) := by
    intro a ha θ hθ q hq h
    obtain ⟨h1, h2⟩ := abs_le.1 h
    have h3 : (0 : ℝ) ≤ θ / Real.pi + 1 / 2 := by have := div_nonneg hθ.1 hpi.le; linarith
    rcases h1.eq_or_lt with h4 | h4
    · have e : θ = ((q : ℝ) + 1 / 2) * Real.pi := by linarith
      have hqn : q < n := by
        refine lt_of_le_of_ne hq fun h5 => ?_
        have := hθ.2; rw [e, h5] at this; nlinarith
      have hN : N θ = q + 1 := by
        simp only [N]; rw [Nat.floor_eq_iff h3, e, mul_div_assoc, div_self hpi.ne']; push_cast; constructor <;> linarith
      simp only [Φ]
      rw [hN]
      have e1 : ((q + 1 : ℕ) * Real.pi - θ : ℝ) = Real.pi / 2 := by rw [e]; push_cast; ring
      have e2 : ((q : ℕ) * Real.pi - θ : ℝ) = -(Real.pi / 2) := by rw [e]; push_cast; ring
      have e3 : exp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by push_cast; exact exp_pi_div_two_mul_I
      have e4 : exp (((-(Real.pi / 2) : ℝ) : ℂ) * I) = -I := by push_cast; rw [← neg_div]; exact exp_neg_pi_div_two_mul_I
      rw [e1, e2, e3, e4, mul_neg]
      exact (hg q hqn a ⟨ha.1.le, ha.2⟩).symm
    · have hN : N θ = q := by
        simp only [N]; rw [Nat.floor_eq_iff h3]
        constructor
        · have : (q : ℝ) - 1 / 2 ≤ θ / Real.pi := by rw [le_div_iff₀ hpi]; linarith
          linarith
        · have : θ / Real.pi < q + 1 / 2 := by rw [div_lt_iff₀ hpi]; linarith
          linarith
      simp only [Φ]; rw [hN]
  refine ⟨Φ, ?_, hΦ⟩
  refine cont_cover (ι := Fin (n + 1)) (C := fun q => {z : ℝ × ℝ | |(q : ℕ) * Real.pi - z.2| ≤ Real.pi / 2}) (fun q => isClosed_le (by fun_prop) continuous_const) ?_ fun q => ?_
  · intro z hz
    have h3 : (0 : ℝ) ≤ z.2 / Real.pi + 1 / 2 := by have := div_nonneg hz.2.1 hpi.le; linarith
    have h4 := Nat.floor_le h3
    have h5 := Nat.lt_floor_add_one (z.2 / Real.pi + 1 / 2)
    have h6 : N z.2 < n + 1 := by
      have : z.2 / Real.pi ≤ n := by rw [div_le_iff₀ hpi]; exact hz.2.2
      have h7 : ((N z.2 : ℕ) : ℝ) < (n + 1 : ℕ) := by simp only [N]; push_cast; linarith
      exact_mod_cast h7
    refine mem_iUnion.2 ⟨⟨N z.2, h6⟩, ?_⟩
    show |((N z.2 : ℕ) : ℝ) * Real.pi - z.2| ≤ Real.pi / 2
    have e : z.2 = z.2 / Real.pi * Real.pi := (div_mul_cancel₀ _ hpi.ne').symm
    rw [abs_le]
    simp only [N]
    constructor <;> nlinarith
  · have hq : (q : ℕ) ≤ n := by omega
    have h1 : ContinuousOn (fun z : ℝ × ℝ => H q (z.1 * exp ((((q : ℕ) * Real.pi - z.2 : ℝ) : ℂ) * I))) ((Ioo 0 a₀ ×ˢ Icc 0 (n * Real.pi)) ∩ {z : ℝ × ℝ | |(q : ℕ) * Real.pi - z.2| ≤ Real.pi / 2}) :=
      (hc q hq).comp (Continuous.continuousOn (by fun_prop)) fun z hz => hd_exp hz.1.1 hz.2
    exact h1.congr fun z hz => hΦ z.1 hz.1.1 z.2 hz.1.2 q hq hz.2

variable {P : ℂ × ℂ → ℂ × ℂ} {d : ℕ}

/-- **the sections around one centre**: `2p` half turns with the chamber in the middle -/
structure Hub (P : ℂ × ℂ → ℂ × ℂ) (p : ℕ) (a₁ : ℝ) (H : ℕ → ℂ → ℂ × ℂ) : Prop where
  pos : 0 < a₁
  one : 1 ≤ p
  cont : ∀ q ≤ 2 * p, ContinuousOn (H q) (Hd a₁)
  val : ∀ q ≤ 2 * p, ∀ w ∈ Hd a₁, P (H q w) = (1, (-1) ^ (p + q) * w)
  mat : ∀ q < 2 * p, ∀ b : ℝ, b ∈ Ico 0 a₁ → H q (-(b * I)) = H (q + 1) (b * I)
  zer : (H 0 0).2 = 0
  chm : ∀ a ∈ Ioo 0 a₁, (v (H p (a : ℝ))).im = 0 ∧ 0 < (v (H p (a : ℝ))).re
  sep : ∀ q ≤ 2 * p, ∀ q' ≤ 2 * p, q < q' → (-1 : ℂ) ^ q = (-1) ^ q' → ¬ ∀ᶠ a : ℝ in 𝓝[>] 0, H q a = H q' a

theorem zero_hd {a : ℝ} (ha : 0 < a) : (0 : ℂ) ∈ Hd a := ⟨le_rfl, by simpa using ha⟩

theorem real_hd {a a₀ : ℝ} (ha : a ∈ Ioo 0 a₀) : (a : ℂ) ∈ Hd a₀ := ⟨by simpa using ha.1.le, by rw [norm_real, Real.norm_of_nonneg ha.1.le]; exact ha.2⟩

variable {p : ℕ} {a₁ : ℝ} {H : ℕ → ℂ → ℂ × ℂ}

theorem Hub.zero (h : Hub P p a₁ H) : ∀ q ≤ 2 * p, H q 0 = H 0 0 := by
  intro q
  induction q with
  | zero => intro _; rfl
  | succ q ih =>
    intro hq
    have := h.mat q (by omega) 0 ⟨le_rfl, h.pos⟩
    simp only [ofReal_zero, zero_mul, neg_zero] at this
    rw [← this, ih (by omega)]

theorem Hub.u0 (hP : PM P d) (h : Hub P p a₁ H) : (H 0 0).1 ≠ 0 := hP.ne1 (h.val 0 (by omega) 0 (zero_hd h.pos))

theorem Hub.v0 (h : Hub P p a₁ H) : v (H 0 0) = 0 := by unfold v; rw [h.zer, zero_div]

theorem real_lim {a₁ : ℝ} (h1 : 0 < a₁) {f : ℂ → ℂ × ℂ} (hf : ContinuousOn f (Hd a₁)) : Tendsto (fun a : ℝ => f a) (𝓝[>] 0) (𝓝 (f 0)) := by
  refine (hf 0 (zero_hd h1)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  · filter_upwards [Ioo_mem_nhdsGT h1] with a ha using real_hd ha

theorem Hub.ball (hP : PM P d) (h : Hub P p a₁ H) {δ : ℝ} (hδ : 0 < δ) : ∃ a₀ > 0, a₀ ≤ a₁ ∧ ∀ q ≤ 2 * p, ∀ w ∈ Hd a₀, v (H q w) ∈ Metric.ball (0 : ℂ) δ := by
  have h1 : ∀ q : ℕ, q ≤ 2 * p → ∃ r > 0, ∀ w ∈ Hd a₁, ‖w‖ < r → v (H q w) ∈ Metric.ball (0 : ℂ) δ := fun q hq => by
    have h2 : ContinuousWithinAt (fun w => v (H q w)) (Hd a₁) 0 := v_cont (h.cont q hq) (fun w hw => hP.ne1 (h.val q hq w hw)) 0 (zero_hd h.pos)
    have h0 : v (H q 0) = 0 := by rw [h.zero q hq, h.v0]
    have h3 : ∀ᶠ w in 𝓝[Hd a₁] 0, v (H q w) ∈ Metric.ball (0 : ℂ) δ := h2.eventually (by simp only [h0]; exact Metric.ball_mem_nhds _ hδ)
    obtain ⟨r, hr, h4⟩ := Metric.mem_nhdsWithin_iff.1 h3
    exact ⟨r, hr, fun w hw hw' => h4 ⟨mem_ball_zero_iff.2 hw', hw⟩⟩
  choose! r hr h2 using h1
  refine ⟨min a₁ ((Finset.range (2 * p + 1)).inf' ⟨0, by simp⟩ r), lt_min h.pos ((Finset.lt_inf'_iff _).2 fun q hq => hr q (by have := Finset.mem_range.1 hq; omega)), min_le_left _ _, fun q hq w hw => ?_⟩
  exact h2 q hq w ⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩ (hw.2.trans_le ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.2 (by omega)))))

theorem pi_exp (n : ℤ) : exp (((n * Real.pi : ℝ) : ℂ) * I) = (-1) ^ n := by
  push_cast; rw [show (n : ℂ) * Real.pi * I = n * (Real.pi * I) by ring, exp_int_mul, exp_pi_mul_I]

theorem sgn_exp (p q : ℕ) (a t : ℝ) : (-1 : ℂ) ^ (p + q) * (a * exp (((q * Real.pi - (p * Real.pi - t) : ℝ) : ℂ) * I)) = a * exp (t * I) := by
  have h1 : (((q * Real.pi - (p * Real.pi - t) : ℝ) : ℂ) * I) = ((((q : ℤ) - (p : ℤ) : ℤ) * Real.pi : ℝ) : ℂ) * I + t * I := by push_cast; ring
  rw [h1, Complex.exp_add, pi_exp]
  have h2 : (-1 : ℂ) ^ (p + q) * (-1) ^ ((q : ℤ) - (p : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    exact Even.neg_one_zpow ⟨q, by push_cast; ring⟩
  linear_combination (a * exp (t * I)) * h2

/-- **the lift around the centre and the number of half turns** -/
theorem Hub.turn (hP : PM P d) (hd : 1 ≤ d) (h : Hub P p a₁ H) {κ : ℕ} {c : ℝ} {k : ℂ → ℂ} {δ : ℝ} (G : Germ P κ c k δ) :
    p < κ ∧ 0 < c ∧ ∃ a₀ > 0, a₀ ≤ a₁ ∧ ∃ Φ : ℝ → ℝ → ℂ × ℂ, ContinuousOn (fun z : ℝ × ℝ => Φ z.1 z.2) (Ioo 0 a₀ ×ˢ Icc 0 (p * Real.pi)) ∧ (∀ a ∈ Ioo 0 a₀, ∀ t ∈ Icc 0 (p * Real.pi), P (Φ a t) = (1, a * exp (t * I))) ∧
      (∀ a ∈ Ioo 0 a₀, ∀ t ∈ Icc 0 (p * Real.pi), v (Φ a t) ∈ Metric.ball (0 : ℂ) δ ∧ k (v (Φ a t)) = rtp κ c a * exp ((t / κ : ℝ) * I)) ∧ ∀ a ∈ Ioo 0 a₀, Φ a 0 = H p (a : ℝ) ∧ Φ a (p * Real.pi) = H 0 (a : ℝ) := by
  have hpi := Real.pi_pos
  have hκ := G.one
  obtain ⟨a₀, ha₀, ha₁, hb⟩ := h.ball hP G.δ0
  have hsub : Hd a₀ ⊆ Hd a₁ := fun w hw => ⟨hw.1, hw.2.trans_le ha₁⟩
  obtain ⟨Θ, hΘc, hΘ⟩ := glue (n := 2 * p) (a₀ := a₀) (H := H) (fun q hq => (h.cont q hq).mono hsub) fun q hq b hb => h.mat q hq b ⟨hb.1, hb.2.trans_le ha₁⟩
  let J : Set ℝ := Icc (-(p * Real.pi)) (p * Real.pi)
  let Φ : ℝ → ℝ → ℂ × ℂ := fun a t => Θ a (p * Real.pi - t)
  have hpp : 0 < p * Real.pi := mul_pos (by exact_mod_cast h.one) hpi
  have hJ : ∀ t ∈ J, p * Real.pi - t ∈ Icc 0 ((2 * p : ℕ) * Real.pi) := fun t ht => by push_cast; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hΦc : ContinuousOn (fun z : ℝ × ℝ => Φ z.1 z.2) (Ioo 0 a₀ ×ˢ J) := hΘc.comp (f := fun z : ℝ × ℝ => (z.1, p * Real.pi - z.2)) (by fun_prop) fun z hz => ⟨hz.1, hJ _ hz.2⟩
  have hq : ∀ t ∈ J, ∃ q ≤ 2 * p, |q * Real.pi - (p * Real.pi - t)| ≤ Real.pi / 2 := fun t ht => by
    obtain ⟨h1, h2⟩ := hJ t ht
    set θ := p * Real.pi - t
    have h3 : (0 : ℝ) ≤ θ / Real.pi + 1 / 2 := by have := div_nonneg h1 hpi.le; linarith
    have h4 := Nat.floor_le h3
    have h5 := Nat.lt_floor_add_one (θ / Real.pi + 1 / 2)
    have e : θ = θ / Real.pi * Real.pi := (div_mul_cancel₀ _ hpi.ne').symm
    refine ⟨⌊θ / Real.pi + 1 / 2⌋₊, ?_, ?_⟩
    · have h6 : θ / Real.pi ≤ (2 * p : ℕ) := by rw [div_le_iff₀ hpi]; exact h2
      have h7 : ((⌊θ / Real.pi + 1 / 2⌋₊ : ℕ) : ℝ) < (2 * p + 1 : ℕ) := by push_cast at h6 ⊢; linarith
      have : ⌊θ / Real.pi + 1 / 2⌋₊ < 2 * p + 1 := by exact_mod_cast h7
      omega
    · rw [abs_le]; constructor <;> nlinarith
  have hval : ∀ a ∈ Ioo 0 a₀, ∀ t ∈ J, P (Φ a t) = (1, a * exp (t * I)) ∧ v (Φ a t) ∈ Metric.ball (0 : ℂ) δ := fun a ha t ht => by
    obtain ⟨q, hq1, hq2⟩ := hq t ht
    have h1 := hΘ a ha _ (hJ t ht) q hq1 hq2
    have h2 := hd_exp ha hq2
    simp only [Φ]
    rw [h1]
    exact ⟨by rw [h.val q hq1 _ (hsub h2), sgn_exp], hb q hq1 _ h2⟩
  have hat : ∀ a ∈ Ioo 0 a₀, ∀ t ∈ J, ∀ q ≤ 2 * p, (q : ℝ) * Real.pi = p * Real.pi - t → Φ a t = H q (a : ℝ) := fun a ha t ht q hq e => by
    have h1 := hΘ a ha _ (hJ t ht) q hq (by rw [← e, sub_self, abs_zero]; positivity)
    rw [← e, sub_self] at h1
    simp only [Φ]
    rw [← e, h1]; simp
  have h0J : (0 : ℝ) ∈ J := ⟨by linarith, hpp.le⟩
  have hreal : ∀ a ∈ Ioo 0 a₀, (v (Φ a 0)).im = 0 ∧ 0 < (v (Φ a 0)).re := fun a ha => by
    rw [hat a ha 0 h0J p (by omega) (by ring)]; exact h.chm a ⟨ha.1, ha.2.trans_le ha₁⟩
  obtain ⟨hc, hk⟩ := germ_lift hP G (J := J) isPreconnected_Icc h0J ha₀ hΦc (fun a ha t ht => (hval a ha t ht).1) (fun a ha t ht => (hval a ha t ht).2) hreal
  have hκR : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have hlt : p < κ := by
    by_contra hle
    push Not at hle
    have hle' : (κ : ℝ) * Real.pi ≤ p * Real.pi := mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hpi.le
    have hkp : 0 < (κ : ℝ) * Real.pi := by positivity
    have t1 : (κ : ℝ) * Real.pi ∈ J := ⟨by linarith, hle'⟩
    have t2 : -((κ : ℝ) * Real.pi) ∈ J := ⟨by linarith, by linarith⟩
    have hpow : (-1 : ℂ) ^ (p - κ) = (-1) ^ (p + κ) := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [show κ + n - κ = n by omega, show κ + n + κ = n + 2 * κ by ring, pow_add, pow_mul]; norm_num
    refine h.sep (p - κ) (by omega) (p + κ) (by omega) (by omega) hpow ?_
    have hsm : ∀ᶠ a : ℝ in 𝓝[>] 0, a ∈ Ioo 0 a₀ := Ioo_mem_nhdsGT ha₀
    refine same_lim hP hd (ρ := fun a : ℝ => (-1) ^ (p + (p - κ)) * (a : ℂ)) (hsm.mono fun a ha => h.val _ (by omega) _ (hsub (real_hd ha))) (hsm.mono fun a ha => by
      rw [h.val _ (by omega) _ (hsub (real_hd ha)), pow_add (-1 : ℂ) p (p + κ), pow_add (-1 : ℂ) p (p - κ), hpow]) (hsm.mono fun a ha => ?_) (h.u0 hP)
      (by have := (continuous_fst.tendsto _).comp (real_lim h.pos (h.cont (p - κ) (by omega))); rw [h.zero _ (by omega)] at this; exact this)
      (by have := (continuous_fst.tendsto _).comp (real_lim h.pos (h.cont (p + κ) (by omega))); rw [h.zero _ (by omega)] at this; exact this)
    have a1 := hat a ha _ t1 (p - κ) (by omega) (by rw [Nat.cast_sub hle]; ring)
    have a2 := hat a ha _ t2 (p + κ) (by omega) (by push_cast; ring)
    rw [← a1, ← a2]
    refine G.inj (hval a ha _ t1).2 (hval a ha _ t2).2 ?_
    rw [hk a ha _ t1, hk a ha _ t2]
    congr 1
    rw [neg_div, mul_comm (κ : ℝ), mul_div_assoc, div_self hκR.ne', mul_one, exp_pi_mul_I]
    push_cast; rw [neg_mul, Complex.exp_neg, exp_pi_mul_I]; norm_num
  have hJ' : Icc 0 (p * Real.pi) ⊆ J := Icc_subset_Icc (by linarith) le_rfl
  refine ⟨hlt, hc, a₀, ha₀, ha₁, Φ, hΦc.mono (prod_mono subset_rfl hJ'), fun a ha t ht => (hval a ha t (hJ' ht)).1, fun a ha t ht => ⟨(hval a ha t (hJ' ht)).2, hk a ha t (hJ' ht)⟩, fun a ha => ⟨?_, ?_⟩⟩
  · exact hat a ha 0 h0J p (by omega) (by ring)
  · exact hat a ha _ ⟨by linarith, le_rfl⟩ 0 (by omega) (by simp)

/-- **THE COMPARISON OF THE TWO CENTRES** -/
theorem compare (hP : PM P d) (hd : 1 ≤ d) (hA : An P) (h : Hub P p a₁ H) {α β : ℝ → ℂ × ℂ} {u₁ : ℂ} (hu₁ : u₁ ≠ 0)
    (αc : ContinuousOn α (Ioi 0)) (αl : ∀ a, 0 < a → P (α a) = (1, (-1) ^ p * (a : ℂ)) ∧ α a ∈ Lh P) (αe : ∀ a ∈ Ioo 0 a₁, α a = H 0 (a : ℝ)) (α1 : Tendsto (fun a : ℝ => ((a ^ (1 / (d : ℝ)) : ℝ) : ℂ) • α a⁻¹) (𝓝[>] 0) (𝓝 (0, u₁)))
    (βc : ContinuousOn β (Ioi 0)) (βl : ∀ a, 0 < a → P (β a) = (1, (a : ℂ)) ∧ (v (β a)).im = 0 ∧ 0 < (v (β a)).re) (βe : ∀ a ∈ Ioo 0 a₁, β a = H p (a : ℝ))
    {K : ℕ → ℂ → ℂ × ℂ} (Kc : ∀ q ≤ 2 * p, ContinuousOn (K q) (Hd a₁)) (Kv : ∀ q ≤ 2 * p, ∀ w ∈ Hd a₁, P (K q w) = ((-1) ^ q * w, (-1) ^ p)) (Km : ∀ q < 2 * p, ∀ b : ℝ, b ∈ Ico 0 a₁ → K q (-(b * I)) = K (q + 1) (b * I))
    (K0 : ∀ a ∈ Ioo 0 a₁, K p (a : ℝ) = (exp (((p * Real.pi / d : ℝ) : ℂ) * I) * ((a ^ (1 / (d : ℝ)) : ℝ) : ℂ)) • β a⁻¹) :
    ∀ a ∈ Ioo 0 a₁, K (2 * p) (a : ℝ) = ((a ^ (1 / (d : ℝ)) : ℝ) : ℂ) • α a⁻¹ := by
  have hpi := Real.pi_pos
  obtain ⟨κ, c, k, δ, G, hκd⟩ := germ_exists hP hd hA
  have hκ := G.one
  obtain ⟨hpκ, hc, a₀, ha₀, ha₁, Φ, Φc, Φl, Φk, Φe⟩ := h.turn hP hd G
  have hsm : ∀ a ∈ Ioo 0 a₀, a ∈ Ioo 0 a₁ := fun a ha => ⟨ha.1, ha.2.trans_le ha₁⟩
  have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  have hpp : 0 < p * Real.pi := mul_pos (by exact_mod_cast h.one) hpi
  have hpκ' : (p : ℝ) * Real.pi < κ * Real.pi := mul_lt_mul_of_pos_right (by exact_mod_cast hpκ) hpi
  have hexp : exp (((p * Real.pi : ℝ) : ℂ) * I) = (-1) ^ p := by have := pi_exp p; push_cast at this ⊢; rw [this, zpow_natCast]
  have hup : ∀ a ∈ Ioo 0 a₀, ∀ t ∈ Ioc 0 (p * Real.pi), 0 < (v (Φ a t)).im := fun a ha t ht => by
    obtain ⟨k1, k2⟩ := Φk a ha t ⟨ht.1.le, ht.2⟩
    refine G.im_pos k1 ?_
    rw [k2]; exact ang_im hκ (rtp_pow hκ hc ha.1).1 ht.1 (ht.2.trans_lt hpκ')
  have hαΦ : ∀ a ∈ Ioo 0 a₀, α a = Φ a (p * Real.pi) := fun a ha => by rw [αe a (hsm a ha), (Φe a ha).2]
  have hsg : ((-1 : ℂ) ^ p).im = 0 := by rcases neg_one_pow_eq_or ℂ p with h | h <;> rw [h] <;> simp
  have hreal : ∀ a : ℝ, (-1 : ℂ) ^ p * (a : ℂ) = (((-1 : ℝ) ^ p * a : ℝ) : ℂ) := fun a => by push_cast; rfl
  have hgup : ∀ a, 0 < a → 0 < (v (α a)).im := by
    refine sgn_all (h := fun a => (v (α a)).im) (continuous_im.comp_continuousOn (v_cont αc fun a ha => hP.ne1 (αl a ha).1)) (fun a ha h => ?_) (a₁ := a₀ / 2) (by linarith) (by
      rw [hαΦ _ ⟨by linarith, by linarith⟩]; exact hup _ ⟨by linarith, by linarith⟩ _ ⟨hpp, le_rfl⟩)
    have cr : ∀ a, 0 < a → P (cj (α a)) = (1, (-1) ^ p * (a : ℂ)) := fun a ha => by rw [hreal]; exact hP.cj_real (by rw [← hreal]; exact (αl a ha).1)
    obtain ⟨c', hc0, hc', h1, -⟩ := hP.same_v (cr a ha) (αl a ha).1 (by rw [v_cj, conj_eq_iff_im.2 h])
    have h2 := lift_uniq P (S := Ioi 0) isPreconnected_Ioi αc (g := fun a => c' • cj (α a)) ((cj_cont.comp_continuousOn αc).const_smul c') (fun x hx => (αl x hx).2)
      (fun x hx => by rw [hP.hom, hc', one_smul, cr x hx, (αl x hx).1]) (x₀ := a) ha h1 (a₀ / 2) (mem_Ioi.2 (by linarith))
    have h3 := congrArg v h2
    rw [v_smul hc0, v_cj] at h3
    have h4 := hup (a₀ / 2) ⟨by linarith, by linarith⟩ _ ⟨hpp, le_rfl⟩
    rw [← hαΦ _ ⟨by linarith, by linarith⟩] at h4
    exact h4.ne' (conj_eq_iff_im.1 h3.symm)
  have S : Strip P p a₀ Φ α β :=
    { pos := ha₀
      one := h.one
      cont := Φc
      lift := Φl
      up := hup
      ne := fun a ha t ht h => by
        obtain ⟨k1, k2⟩ := Φk a ha t ⟨ht.1, ht.2.le⟩
        obtain ⟨k3, k4⟩ := Φk a ha _ ⟨hpp.le, le_rfl⟩
        have h1 := congrArg k h
        rw [k2, k4] at h1
        obtain ⟨z, hz⟩ := ang_eq hκ (rtp_pow hκ hc ha.1).1 h1
        have h2 : (z : ℝ) * (2 * κ * Real.pi) < 0 := by linarith [ht.2]
        have hpk : 0 < 2 * κ * Real.pi := by have : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
                                             positivity
        have h3 : (z : ℝ) < 0 := by by_contra h4; exact absurd (mul_nonneg (not_lt.1 h4) hpk.le) (not_le.2 h2)
        have h4 : (z : ℝ) ≤ -1 := by exact_mod_cast (by have : z < 0 := by exact_mod_cast h3
                                                        omega : z ≤ -1)
        nlinarith [ht.1, Real.pi_pos]
      βc := βc
      βl := βl
      βe := fun a ha => by rw [βe a (hsm a ha), (Φe a ha).1]
      αc := αc
      αl := fun a ha => ⟨by rw [hexp, (αl a ha).1, mul_comm], hgup a ha⟩
      αe := hαΦ
      α0 := by
        have h1 := real_lim h.pos (h.cont 0 (by omega))
        have h2 : Tendsto (fun a : ℝ => v (H 0 a)) (𝓝[>] 0) (𝓝 (v (H 0 0))) := ((continuous_snd.tendsto _).comp h1).div ((continuous_fst.tendsto _).comp h1) (h.u0 hP)
        rw [h.v0] at h2
        refine h2.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT h.pos] with a ha
        rw [αe a ha]
      α1 := by
        have h1 := (continuous_fst.tendsto _).comp α1
        have h2 := (continuous_snd.tendsto _).comp α1
        have h3 : Tendsto (fun a : ℝ => (v (α a⁻¹))⁻¹) (𝓝[>] 0) (𝓝 0) := by
          have h4 := h1.div h2 hu₁
          rw [zero_div] at h4
          refine h4.congr' ?_
          filter_upwards [hpos] with a ha
          have h5 : ((a ^ (1 / (d : ℝ)) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos ha _).ne'
          have h6 := v_smul h5 (α a⁻¹)
          rw [← h6]; simp only [Function.comp, v, inv_div]; rfl
        have h4 : Tendsto (fun a : ℝ => ‖v (α a⁻¹)‖) (𝓝[>] 0) atTop := by
          have h5 : Tendsto (fun a : ℝ => ‖(v (α a⁻¹))⁻¹‖) (𝓝[>] 0) (𝓝[>] 0) := by
            refine tendsto_nhdsWithin_iff.2 ⟨by simpa using h3.norm, ?_⟩
            filter_upwards [hpos] with a ha
            refine norm_pos_iff.2 (inv_ne_zero fun h => ?_)
            have := hgup a⁻¹ (inv_pos.2 ha); rw [h] at this; simp at this
          exact h5.inv_tendsto_nhdsGT_zero.congr fun a => by simp
        have h5 := h4.comp tendsto_inv_atTop_nhdsGT_zero
        exact h5.congr fun a => by simp }
  obtain ⟨Ψ, w1, w2, w3, w4, w5⟩ := strip hP hd S
  obtain ⟨Θ, hΘc, hΘ⟩ := glue (n := 2 * p) (a₀ := a₁) (H := K) Kc Km
  intro a ha
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hai : 0 < a⁻¹ := inv_pos.2 ha.1
  have hr := Real.rpow_pos_of_pos ha.1 (1 / (d : ℝ))
  set r := a ^ (1 / (d : ℝ)) with hrd
  have hrp : r ^ d = a := by rw [hrd, ← Real.rpow_natCast, ← Real.rpow_mul ha.1.le, one_div, inv_mul_cancel₀ hdR, Real.rpow_one]
  let ε : ℝ → ℂ := fun t => r * exp ((((p * Real.pi - t) / d : ℝ) : ℂ) * I)
  have hε0 : ∀ t, ε t ≠ 0 := fun t => mul_ne_zero (ofReal_ne_zero.2 hr.ne') (exp_ne_zero _)
  have hεd : ∀ t : ℝ, ε t ^ d = a * ((-1) ^ p * exp (-(t * I))) := fun t => by
    simp only [ε]
    rw [mul_pow, ← ofReal_pow, hrp, ← exp_nat_mul, ← hexp, ← Complex.exp_add]
    congr 2; push_cast; field_simp; ring
  have ht : ∀ t ∈ Icc 0 (p * Real.pi), p * Real.pi + t ∈ Icc 0 ((2 * p : ℕ) * Real.pi) := fun t ht => by push_cast; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have key := lift_uniq P (S := Icc 0 (p * Real.pi)) isPreconnected_Icc (f := fun t => Ψ a⁻¹ t) (g := fun t => (ε t)⁻¹ • Θ a (p * Real.pi + t))
    (w1.comp (f := fun t : ℝ => (a⁻¹, t)) (by fun_prop) fun t ht => ⟨hai, ht⟩)
    (ContinuousOn.smul (Continuous.continuousOn (Continuous.inv₀ (by simp only [ε]; fun_prop) hε0)) (hΘc.comp (f := fun t : ℝ => (a, p * Real.pi + t)) (by fun_prop) fun t h => ⟨ha, ht t h⟩))
    (fun t ht => (w2 a⁻¹ hai t ht).2) (fun t h' => by
      obtain ⟨q, hq1, hq2⟩ : ∃ q ≤ 2 * p, |q * Real.pi - (p * Real.pi + t)| ≤ Real.pi / 2 := by
        obtain ⟨h1, h2⟩ := ht t h'
        set θ := p * Real.pi + t
        have h3 : (0 : ℝ) ≤ θ / Real.pi + 1 / 2 := by have := div_nonneg h1 hpi.le; linarith
        have h4 := Nat.floor_le h3
        have h5 := Nat.lt_floor_add_one (θ / Real.pi + 1 / 2)
        have e : θ = θ / Real.pi * Real.pi := (div_mul_cancel₀ _ hpi.ne').symm
        refine ⟨⌊θ / Real.pi + 1 / 2⌋₊, ?_, ?_⟩
        · have h6 : θ / Real.pi ≤ (2 * p : ℕ) := by rw [div_le_iff₀ hpi]; exact h2
          have h7 : ((⌊θ / Real.pi + 1 / 2⌋₊ : ℕ) : ℝ) < (2 * p + 1 : ℕ) := by push_cast at h6 ⊢; linarith
          have : ⌊θ / Real.pi + 1 / 2⌋₊ < 2 * p + 1 := by exact_mod_cast h7
          omega
        · rw [abs_le]; constructor <;> nlinarith
      have h1 := hΘ a ha _ (ht t h') q hq1 hq2
      have h2 := hd_exp ha hq2
      have e1 : (-1 : ℂ) ^ q * (a * exp (((q * Real.pi - (p * Real.pi + t) : ℝ) : ℂ) * I)) = (-1) ^ p * (a * exp (-(t * I))) := by
        have := sgn_exp p q a (-t)
        rw [sub_neg_eq_add] at this
        rw [show (-(t * I) : ℂ) = ((-t : ℝ) : ℂ) * I by push_cast; ring, ← this, pow_add]
        have h3 : ((-1 : ℂ) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; norm_num
        linear_combination (-((-1 : ℂ) ^ q * (a * exp (((q * Real.pi - (p * Real.pi + t) : ℝ) : ℂ) * I)))) * h3
      show P (Ψ a⁻¹ t) = P ((ε t)⁻¹ • Θ a (p * Real.pi + t))
      rw [(w2 a⁻¹ hai t h').1, hP.hom, h1, Kv q hq1 _ h2, e1, inv_pow, hεd]
      have h3 : ((-1 : ℂ) ^ p) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h4 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.1.ne'
      have h5 := exp_ne_zero (-((t : ℂ) * I))
      have h6 : exp ((t : ℂ) * I) * exp (-(t * I)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      refine Prod.ext ?_ ?_
      · simp only [Prod.smul_mk, smul_eq_mul]; field_simp
      · simp only [Prod.smul_mk, smul_eq_mul]; push_cast; field_simp; linear_combination h6)
    (x₀ := 0) ⟨le_rfl, hpp.le⟩ (by
      show Ψ a⁻¹ 0 = (ε 0)⁻¹ • Θ a (p * Real.pi + 0)
      have h1 := hΘ a ha (p * Real.pi) (by push_cast; exact ⟨hpp.le, by linarith⟩) p (by omega) (by rw [sub_self, abs_zero]; positivity)
      rw [sub_self] at h1
      simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h1
      rw [add_zero, h1, K0 a ha, w4 _ hai]
      have h2 : ε 0 = exp (((p * Real.pi / d : ℝ) : ℂ) * I) * r := by simp only [ε]; rw [sub_zero, mul_comm]
      rw [← h2, smul_smul, inv_mul_cancel₀ (hε0 0), one_smul]) (p * Real.pi) ⟨hpp.le, le_rfl⟩
  have h1 := hΘ a ha ((2 * p : ℕ) * Real.pi) ⟨by push_cast; linarith, le_rfl⟩ (2 * p) le_rfl (by rw [sub_self, abs_zero]; positivity)
  rw [sub_self] at h1
  simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h1
  rw [w5 _ hai, show p * Real.pi + p * Real.pi = (2 * p : ℕ) * Real.pi by push_cast; ring, h1] at key
  have h2 : ε (p * Real.pi) = r := by simp only [ε]; rw [sub_self]; simp
  rw [h2] at key
  rw [key, smul_smul, mul_inv_cancel₀ (ofReal_ne_zero.2 hr.ne'), one_smul]

theorem cj_smul (c : ℂ) (z : ℂ × ℂ) : cj (c • z) = (starRingEnd ℂ) c • cj z := by simp [cj]

theorem cj_cj (z : ℂ × ℂ) : cj (cj z) = z := by simp [cj]

theorem hd_conj {a : ℝ} {w : ℂ} (h : w ∈ Hd a) : (starRingEnd ℂ) w ∈ Hd a := ⟨by rw [conj_re]; exact h.1, by rw [RCLike.norm_conj]; exact h.2⟩

theorem PM.cjP (hP : PM P d) (z : ℂ × ℂ) : P (cj z) = cj (P z) := hP.conj z

theorem sg_rev {p q : ℕ} (hq : q ≤ 2 * p) (n : ℕ) : (-1 : ℂ) ^ (n + (2 * p - q)) = (-1) ^ (n + q) := by
  have h : (-1 : ℂ) ^ (n + (2 * p - q)) * (-1) ^ (n + q) = 1 := by rw [← pow_add, show n + (2 * p - q) + (n + q) = 2 * (n + p) by omega, pow_mul]; norm_num
  have h2 : (-1 : ℂ) ^ (n + q) * (-1) ^ (n + q) = 1 := by rw [← mul_pow]; norm_num
  exact mul_right_cancel₀ (pow_ne_zero (n + q) (by norm_num : (-1 : ℂ) ≠ 0)) (h.trans h2.symm)

theorem rev_cont {f : ℂ → ℂ × ℂ} {a : ℝ} (h : ContinuousOn f (Hd a)) : ContinuousOn (fun w => cj (f ((starRingEnd ℂ) w))) (Hd a) :=
  cj_cont.comp_continuousOn (h.comp Complex.continuous_conj.continuousOn fun w hw => hd_conj hw)

theorem conj_bi (b : ℝ) : (starRingEnd ℂ) ((b : ℂ) * I) = -(b * I) := by simp

theorem Hub.rev (hP : PM P d) (h : Hub P p a₁ H) : Hub P p a₁ fun q w => cj (H (2 * p - q) ((starRingEnd ℂ) w)) where
  pos := h.pos
  one := h.one
  cont := fun q hq => rev_cont (h.cont _ (by omega))
  val := fun q hq w hw => by
    rw [hP.cjP, h.val _ (by omega) _ (hd_conj hw), sg_rev hq]; simp [cj]
  mat := fun q hq b hb => by
    have := h.mat (2 * p - (q + 1)) (by omega) b hb
    rw [show 2 * p - (q + 1) + 1 = 2 * p - q by omega] at this
    show cj (H (2 * p - q) ((starRingEnd ℂ) (-(b * I)))) = cj (H (2 * p - (q + 1)) ((starRingEnd ℂ) (b * I)))
    rw [map_neg, conj_bi, neg_neg, this]
  zer := by
    show (cj (H (2 * p - 0) ((starRingEnd ℂ) 0))).2 = 0
    rw [map_zero, h.zero _ (by omega)]; simp [cj, h.zer]
  chm := fun a ha => by
    have := h.chm a ha
    show (v (cj (H (2 * p - p) ((starRingEnd ℂ) (a : ℂ))))).im = 0 ∧ 0 < (v (cj (H (2 * p - p) ((starRingEnd ℂ) (a : ℂ))))).re
    rw [conj_ofReal, show 2 * p - p = p by omega, v_cj, conj_im, conj_re, this.1]; exact ⟨neg_zero, this.2⟩
  sep := fun q hq q' hq' hlt hs hE => by
    refine h.sep (2 * p - q') (by omega) (2 * p - q) (by omega) (by omega) ?_ (hE.mono fun a ha => ?_)
    · have h1 := sg_rev hq 0; have h2 := sg_rev hq' 0
      simp only [zero_add] at h1 h2; rw [h1, h2, hs]
    · have := congrArg cj ha
      simp only [conj_ofReal, cj_cj] at this; exact this.symm

/-- the comparison with the other direction of the half turns -/
theorem compare' (hP : PM P d) (hd : 1 ≤ d) (hA : An P) (h : Hub P p a₁ H) {α β : ℝ → ℂ × ℂ} {u₁ : ℂ} (hu₁ : u₁ ≠ 0)
    (αc : ContinuousOn α (Ioi 0)) (αl : ∀ a, 0 < a → P (α a) = (1, (-1) ^ p * (a : ℂ)) ∧ α a ∈ Lh P) (αe : ∀ a ∈ Ioo 0 a₁, α a = H (2 * p) (a : ℝ)) (α1 : Tendsto (fun a : ℝ => ((a ^ (1 / (d : ℝ)) : ℝ) : ℂ) • α a⁻¹) (𝓝[>] 0) (𝓝 (0, u₁)))
    (βc : ContinuousOn β (Ioi 0)) (βl : ∀ a, 0 < a → P (β a) = (1, (a : ℂ)) ∧ (v (β a)).im = 0 ∧ 0 < (v (β a)).re) (βe : ∀ a ∈ Ioo 0 a₁, β a = H p (a : ℝ))
    {K : ℕ → ℂ → ℂ × ℂ} (Kc : ∀ q ≤ 2 * p, ContinuousOn (K q) (Hd a₁)) (Kv : ∀ q ≤ 2 * p, ∀ w ∈ Hd a₁, P (K q w) = ((-1) ^ q * w, (-1) ^ p)) (Km : ∀ q < 2 * p, ∀ b : ℝ, b ∈ Ico 0 a₁ → K q (-(b * I)) = K (q + 1) (b * I))
    (K0 : ∀ a ∈ Ioo 0 a₁, K p (a : ℝ) = (exp (((-(p * Real.pi / d) : ℝ) : ℂ) * I) * ((a ^ (1 / (d : ℝ)) : ℝ) : ℂ)) • β a⁻¹) :
    ∀ a ∈ Ioo 0 a₁, K 0 (a : ℝ) = ((a ^ (1 / (d : ℝ)) : ℝ) : ℂ) • α a⁻¹ := by
  have hreal : ∀ a : ℝ, (-1 : ℂ) ^ p * (a : ℂ) = (((-1 : ℝ) ^ p * a : ℝ) : ℂ) := fun a => by push_cast; rfl
  intro a ha
  have key := compare hP hd hA (h.rev hP) (α := fun a => cj (α a)) (β := fun a => cj (β a)) (u₁ := (starRingEnd ℂ) u₁) (by simpa using hu₁) (cj_cont.comp_continuousOn αc)
    (fun a ha => ⟨by rw [hreal]; exact hP.cj_real (by rw [← hreal]; exact (αl a ha).1), cj_lh hP (αl a ha).2⟩)
    (fun a ha => by show cj (α a) = cj (H (2 * p - 0) ((starRingEnd ℂ) (a : ℂ))); rw [conj_ofReal, αe a ha]; rfl)
    (by
      have := (cj_cont.tendsto _).comp α1
      rw [show cj (0, u₁) = (0, (starRingEnd ℂ) u₁) by simp [cj]] at this
      refine this.congr fun a => ?_
      simp only [Function.comp]; rw [cj_smul, conj_ofReal])
    (cj_cont.comp_continuousOn βc) (fun a ha => ⟨hP.cj_real (βl a ha).1, by rw [v_cj, conj_im, conj_re, (βl a ha).2.1]; exact ⟨neg_zero, (βl a ha).2.2⟩⟩)
    (fun a ha => by show cj (β a) = cj (H (2 * p - p) ((starRingEnd ℂ) (a : ℂ))); rw [conj_ofReal, βe a ha, show 2 * p - p = p by omega])
    (K := fun q w => cj (K (2 * p - q) ((starRingEnd ℂ) w))) (fun q hq => rev_cont (Kc _ (by omega)))
    (fun q hq w hw => by
      have h1 := sg_rev hq 0
      simp only [zero_add] at h1
      rw [hP.cjP, Kv _ (by omega) _ (hd_conj hw), h1]; simp [cj])
    (fun q hq b hb => by
      have := Km (2 * p - (q + 1)) (by omega) b hb
      rw [show 2 * p - (q + 1) + 1 = 2 * p - q by omega] at this
      show cj (K (2 * p - q) ((starRingEnd ℂ) (-(b * I)))) = cj (K (2 * p - (q + 1)) ((starRingEnd ℂ) (b * I)))
      rw [map_neg, conj_bi, neg_neg, this])
    (fun a ha => by
      show cj (K (2 * p - p) ((starRingEnd ℂ) (a : ℂ))) = _
      rw [conj_ofReal, show 2 * p - p = p by omega, K0 a ha, cj_smul, map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I]
      congr 3; push_cast; ring) a ha
  have h1 := congrArg cj key
  simp only [conj_ofReal, cj_cj, cj_smul, Nat.sub_self] at h1
  exact h1

end PLN

end

section

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

set_option linter.unusedSimpArgs false

namespace BLT

open Topology Filter Set

open F16 CLCHART CLHALF CLFOLDOPP EVEN PLN

section Tube

variable {B : Type} [Fintype B]

/-- the real part -/
def re (w : B → ℂ) : B → ℝ := fun j => (w j).re

/-- the imaginary part -/
def im (w : B → ℂ) : B → ℝ := fun j => (w j).im

theorem re_cont : Continuous (re : (B → ℂ) → B → ℝ) := continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j)

theorem rc_cont : Continuous (rc : (B → ℝ) → B → ℂ) := continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)

theorem re_im (w : B → ℂ) : w = rc (re w) + Complex.I • rc (im w) := funext fun j => by simp [rc, re, im, mul_comm Complex.I]

theorem re_rc (v : B → ℝ) : re (rc v) = v := rfl

theorem re_add (z w : B → ℂ) : re (z + w) = re z + re w := rfl

theorem re_smul (r : ℝ) (w : B → ℂ) : re ((r : ℂ) • w) = r • re w := funext fun j => by simp [re]

theorem re_smul_rc (z : ℂ) (v : B → ℝ) : re (z • rc v) = z.re • v := funext fun j => by simp [re, rc]

theorem rc_add (u v : B → ℝ) : rc (u + v) = rc u + rc v := funext fun j => by simp [rc]

theorem rc_sm (r : ℝ) (v : B → ℝ) : rc (r • v) = (r : ℂ) • rc v := funext fun j => by simp [rc]

theorem mem_tk {K : Set (B → ℝ)} {w : B → ℂ} : w ∈ TK K ↔ re w ∈ K := Iff.rfl

theorem tk_cl (K : Set (B → ℝ)) : closure (TK K) = TK (closure K) := by
  refine Subset.antisymm ?_ ?_
  · exact closure_minimal (fun w hw => subset_closure hw) (isClosed_closure.preimage re_cont)
  · intro w hw
    have h1 : Continuous fun v : B → ℝ => rc v + Complex.I • rc (im w) := rc_cont.add continuous_const
    have h2 := image_closure_subset_closure_image h1 (mem_image_of_mem _ (mem_tk.1 hw))
    rw [← re_im w] at h2
    refine closure_mono ?_ h2
    rintro _ ⟨v, hv, rfl⟩
    refine mem_tk.2 ?_
    have : re (rc v + Complex.I • rc (im w)) = v := funext fun j => by simp [re, rc]
    rw [this]; exact hv

/-- **holomorphic on the complex lines of the closed tube**: if the real parts of the line stay in the closure of `K`, a function that is continuous on the closed tube and holomorphic in the open tube is holomorphic along the line -/
theorem holo {K : Set (B → ℝ)} (hK : IsOpen K) (hc : Convex ℝ K) (hne : K.Nonempty) {φ : (B → ℂ) → ℂ} (h1 : ContinuousOn φ (closure (TK K))) (h2 : ∀ w ∈ TK K, DifferentiableAt ℂ φ w) {w₀ : B → ℂ} {ζ : B → ℝ} {D : Set ℝ} (hD : IsOpen D)
    (h : ∀ t ∈ D, re w₀ + t • ζ ∈ closure K) : DifferentiableOn ℂ (fun z : ℂ => φ (w₀ + z • rc ζ)) {z | z.re ∈ D} := by
  obtain ⟨κ, hκ⟩ := hne
  let g : ℝ × ℂ → B → ℂ := fun p => ((1 - p.1 : ℝ) : ℂ) • (w₀ + p.2 • rc ζ) + (p.1 : ℂ) • rc κ
  have hg : Continuous g := by simp only [g]; fun_prop
  have hgr : ∀ p, re (g p) = (1 - p.1) • (re w₀ + p.2.re • ζ) + p.1 • κ := fun p => by
    simp only [g]; rw [re_add, re_smul, re_smul, re_add, re_smul_rc, re_rc]
  have hU : IsOpen {z : ℂ | z.re ∈ D} := hD.preimage Complex.continuous_re
  have hin : ∀ p : ℝ × ℂ, p.1 ∈ Ioc (0 : ℝ) 1 → p.2.re ∈ D → g p ∈ TK K := fun p hp hz => by
    rw [mem_tk, hgr]
    have := hc.combo_closure_interior_mem_interior (h _ hz) (by rw [hK.interior_eq]; exact hκ) (by linarith [hp.2] : 0 ≤ 1 - p.1) hp.1 (by ring)
    rwa [hK.interior_eq] at this
  have hin' : ∀ p : ℝ × ℂ, p.1 ∈ Icc (0 : ℝ) 1 → p.2.re ∈ D → g p ∈ closure (TK K) := fun p hp hz => by
    rcases hp.1.eq_or_lt with h0 | h0
    · rw [tk_cl, mem_tk, hgr, ← h0]; simpa using h _ hz
    · exact subset_closure (hin p ⟨h0, hp.2⟩ hz)
  have key : TendstoLocallyUniformlyOn (fun (n : ℕ) z => φ (g (1 / ((n : ℝ) + 1), z))) (fun z => φ (w₀ + z • rc ζ)) atTop {z | z.re ∈ D} := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
    intro C hCD hC
    have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ C) := isCompact_Icc.prod hC
    have huc : UniformContinuousOn (fun p => φ (g p)) (Icc (0 : ℝ) 1 ×ˢ C) := hcomp.uniformContinuousOn_of_continuous (h1.comp hg.continuousOn fun p hp => hin' p hp.1 (hCD hp.2))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (Iio_mem_nhds hδ)] with n hn z hz
    have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have := hu (0, z) ⟨⟨le_rfl, zero_le_one⟩, hz⟩ (1 / ((n : ℝ) + 1), z) ⟨⟨hn0.le, hn1⟩, hz⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm, Real.dist_eq, sub_zero, abs_of_pos hn0]; exact hn)
    have e : g (0, z) = w₀ + z • rc ζ := by simp [g]
    rwa [e] at this
  refine key.differentiableOn (Eventually.of_forall fun n z hz => ?_) hU
  have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h3 : DifferentiableAt ℂ (fun z : ℂ => g (1 / ((n : ℝ) + 1), z)) z := by simp only [g]; fun_prop
  exact (DifferentiableAt.comp z (h2 _ (hin _ ⟨hn0, hn1⟩ hz)) h3).differentiableWithinAt

/-- a function that is holomorphic on a strip and `0` near a point is `0` -/
theorem strip_zero {ψ : ℂ → ℂ} {D : Set ℝ} (hD : IsOpen D) (hD' : Convex ℝ D) (h : DifferentiableOn ℂ ψ {z | z.re ∈ D}) {t₀ : ℝ} (ht : t₀ ∈ D) (h0 : ∀ᶠ t : ℝ in 𝓝 t₀, ψ t = 0) : ∀ z : ℂ, z.re ∈ D → ψ z = 0 := by
  have hU : IsOpen {z : ℂ | z.re ∈ D} := hD.preimage Complex.continuous_re
  have hc : IsPreconnected {z : ℂ | z.re ∈ D} := (hD'.linear_preimage Complex.reLm).isPreconnected
  have h1 : ∃ᶠ z in 𝓝[≠] (t₀ : ℂ), ψ z = 0 := by
    have h2 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] t₀) (𝓝[≠] (t₀ : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht h
      exact ht (Complex.ofReal_injective h)
    exact h2.frequently (h0.filter_mono nhdsWithin_le_nhds).frequently
  exact fun z hz => (h.analyticOnNhd hU).eqOn_zero_of_preconnected_of_frequently_eq_zero hc (by simpa using ht) h1 hz

end Tube

section Mir

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation

/-- the root `g α_j` -/
noncomputable def rt (i : W × B) : B →₀ ℝ := σ cs i.1 (simpleRoot i.2)

theorem rt_RR (i : W × B) : rt cs i ∈ CLSOL.RR cs := (CLSOL.mem_RR cs).2 ⟨i.1, i.2, rfl⟩

theorem apos_roots {u : B →₀ ℝ} (h : u ∈ aPos cs) : u ∈ roots cs := by
  rcases (F16.mem_aPos cs u).1 h with h | h
  · exact h.1
  · obtain ⟨i, rfl⟩ := h
    exact (CLSOL.mem_RR cs).1 (CLSOL.neg_RR cs (CLSOL.simple_RR cs i))

theorem rg_iff {z : B → ℂ} : z ∈ Rg cs ↔ ∀ i, pr M (rt cs i) z ≠ 0 := by
  constructor
  · exact fun h i => CLSOL.pr_ne_RR cs h (rt_RR cs i)
  · intro h u _
    obtain ⟨g, j, hg⟩ := apos_roots cs u.2
    have := h (g, j); unfold rt at this; dsimp only at this; rwa [hg] at this

/-- the real form of the functional of a vector -/
noncomputable def lr (M : CoxeterMatrix B) (b : B →₀ ℝ) : (B → ℝ) →ₗ[ℝ] ℝ := ∑ i, (F16.CoxeterMatrix.geometricForm M b (simpleRoot i)) • LinearMap.proj i

theorem lr_ap (b : B →₀ ℝ) (v : B → ℝ) : lr M b v = ∑ i, F16.CoxeterMatrix.geometricForm M b (simpleRoot i) * v i := by simp [lr]

theorem pr_re (b : B →₀ ℝ) (w : B → ℂ) : (pr M b w).re = lr M b (re w) := by rw [CLFOLDOPP.pr_apply, lr_ap, Complex.re_sum]; exact Finset.sum_congr rfl fun i _ => by simp [re]

theorem pr_im (b : B →₀ ℝ) (w : B → ℂ) : (pr M b w).im = lr M b (im w) := by rw [CLFOLDOPP.pr_apply, lr_ap, Complex.im_sum]; exact Finset.sum_congr rfl fun i _ => by simp [im]

theorem pr_rc (b : B →₀ ℝ) (v : B → ℝ) : pr M b (rc v) = (lr M b v : ℂ) := Complex.ext (by rw [pr_re, re_rc]; rfl) (by rw [pr_im]; simp [im, rc, lr_ap])

theorem lr_ne (i : W × B) : lr M (rt cs i) ≠ 0 := fun h => by
  have h1 : pr M (rt cs i) (cv (rt cs i)) = 0 := by
    have : cv (rt cs i) = rc fun j => rt cs i j := rfl
    rw [this, pr_rc, h]; simp
  rw [CLSOL.pr_cv, CLSOL.one_RR cs (rt_RR cs i)] at h1
  rw [Complex.ofReal_one] at h1; exact one_ne_zero h1

open CLHREAL (ptt ptt_surj)

theorem pr_ptt (u x y : B →₀ ℝ) : pr M u (ptt x y) = ((F16.CoxeterMatrix.geometricForm M u x : ℝ) : ℂ) + Complex.I * ((F16.CoxeterMatrix.geometricForm M u y : ℝ) : ℂ) := by
  rw [ptt, map_add, map_smul, CLSOL.pr_cv, CLSOL.pr_cv, smul_eq_mul]

theorem wC_add (g : W) (z w : B → ℂ) : wC cs g (z + w) = wC cs g z + wC cs g w := by
  unfold wC; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [Pi.add_apply, add_smul]

theorem wC_ptt (g : W) (x y : B →₀ ℝ) : wC cs g (ptt x y) = ptt (σ cs g x) (σ cs g y) := by
  rw [ptt, wC_add, wC_smul, EVEN.wC_cv, EVEN.wC_cv, ptt]

theorem gf_act (g : W) (u x : B →₀ ℝ) : F16.CoxeterMatrix.geometricForm M u (σ cs g x) = F16.CoxeterMatrix.geometricForm M (σ cs g⁻¹ u) x := by
  rw [← F16.Glue.geometricForm_geometricRepresentation cs g (σ cs g⁻¹ u) x, F16.Glue.geometricRepresentation_apply_inv_apply]

theorem pr_wC (g : W) (u : B →₀ ℝ) (z : B → ℂ) : pr M u (wC cs g z) = pr M (σ cs g⁻¹ u) z := by
  obtain ⟨x, y, rfl⟩ := ptt_surj z
  rw [wC_ptt, pr_ptt, pr_ptt, gf_act, gf_act]

theorem pr_sj_self (j : B) (z : B → ℂ) : pr M (simpleRoot j) (wC cs (cs.simple j) z) = -pr M (simpleRoot j) z := by
  rw [pr_wC, cs.inv_simple, F16.Glue.geometricRepresentation_simple_simpleRoot, CLSOL.pr_neg]

variable {cs}

variable {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ}

/-- a reflection fixes the points of its mirror -/
theorem refl_fix (j : B) {z : B → ℂ} (h : pr M (simpleRoot j) z = 0) : wC cs (cs.simple j) z = z := by
  obtain ⟨x, y, hxy⟩ := ptt_surj z
  rw [hxy] at h ⊢
  rw [pr_ptt] at h
  have e1 := congrArg Complex.re h
  have e2 := congrArg Complex.im h
  simp at e1 e2
  rw [wC_ptt, F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply, e1, e2]
  simp

/-- **`Q` maps each mirror into itself** -/
theorem mir (hQ : IsQ cs χ m Q) (i : W × B) {z : B → ℂ} (h : pr M (rt cs i) z = 0) : pr M (rt cs i) (Q z) = 0 := by
  have h1 : pr M (simpleRoot i.2) (wC cs i.1⁻¹ z) = 0 := by rw [pr_wC, inv_inv]; exact h
  have h2 := refl_fix (cs := cs) i.2 h1
  have h3 := hQ.equi (cs.simple i.2) (wC cs i.1⁻¹ z)
  rw [h2] at h3
  have h4 := pr_sj_self cs i.2 (Q (wC cs i.1⁻¹ z))
  rw [← h3] at h4
  have h5 : pr M (simpleRoot i.2) (Q (wC cs i.1⁻¹ z)) = 0 := by linear_combination h4 / 2
  have h6 := hQ.equi i.1⁻¹ z
  rw [h6, pr_wC, inv_inv] at h5
  exact h5

/-- a point is regular if its value is on no mirror -/
theorem reg_of (hQ : IsQ cs χ m Q) {z : B → ℂ} (h : ∀ i, pr M (rt cs i) (Q z) ≠ 0) : z ∈ Rg cs := (rg_iff cs).2 fun i hi => h i (mir hQ i hi)

theorem q_cont (hQ : IsQ cs χ m Q) : Continuous Q := continuous_iff_continuousAt.2 fun z => (hQ.ana z).continuousAt

/-- `Q` is a local homeomorphism at the regular points -/
theorem lh_rg (hQ : IsQ cs χ m Q) {z : B → ℂ} (h : z ∈ Rg cs) : z ∈ Lh Q := by
  obtain ⟨e, he⟩ := (hQ.inv z).2 h
  have h1 := (hQ.ana z).hasStrictFDerivAt
  rw [← he] at h1
  exact ⟨h1.toOpenPartialHomeomorph Q, fun y => rfl, h1.mem_toOpenPartialHomeomorph_source⟩

/-- finitely many real hyperplanes do not fill an open set -/
theorem avoid {ι : Type*} [Finite ι] (l : ι → (B → ℝ) →ₗ[ℝ] ℝ) (hl : ∀ i, l i ≠ 0) {U : Set (B → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) : ∃ v ∈ U, ∀ i, l i v ≠ 0 := by
  have h1 : Dense (⋂ i : ι, {v : B → ℝ | l i v ≠ 0}) := by
    refine dense_iInter_of_isOpen (fun i => isOpen_ne_fun (LinearMap.continuous_of_finiteDimensional (l i)) continuous_const) fun i => ?_
    have h2 : {v : B → ℝ | l i v ≠ 0} = ((LinearMap.ker (l i) : Submodule ℝ (B → ℝ)) : Set (B → ℝ))ᶜ := by ext v; simp
    rw [h2, ← interior_eq_empty_iff_dense_compl]
    by_contra h3
    haveI := Fintype.ofFinite ι
    have h4 := Submodule.eq_top_of_nonempty_interior' (LinearMap.ker (l i)) (nonempty_iff_ne_empty.2 h3)
    exact hl i (LinearMap.ker_eq_top.1 h4)
  obtain ⟨v, hv, hv'⟩ := h1.exists_mem_open hU hne
  exact ⟨v, hv', fun i => by simpa using mem_iInter.1 hv i⟩

end Mir

end BLT

end

section

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

set_option linter.unusedSimpArgs false

namespace BLT

open Topology Filter Set

open F16 CLCHART CLHALF CLFOLDOPP EVEN PLN

section Cover

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ}

/-- the section of a cell, as in `CELLS` -/
structure Sct (cs : CoxeterSystem M W) (Q : (B → ℂ) → B → ℂ) (Z : Set (B → ℂ)) (G : (B → ℂ) → B → ℂ) : Prop where
  cont : ContinuousOn G (closure (TK (Kc Q Z)))
  inn : ∀ w ∈ TK (Kc Q Z), AnalyticAt ℂ G w ∧ G w ∈ Rg cs ∧ Q (G w) = w
  sec : ∀ z ∈ Z, G (Q z) = z
  fr : ∀ v ∈ frontier (Kc Q Z), G (rc v) ∉ Rg cs

theorem sct_ex (hC : CELLS cs Q) {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) : ∃ G, Sct cs Q Z G := by
  obtain ⟨-, -, -, -, -, G, h1, h2, h3, h4⟩ := hC Z hZ
  exact ⟨G, h1, h2, h3, h4⟩

theorem deg_pos : 1 ≤ deg χ m := Nat.le_add_left _ _

variable {Z : Set (B → ℂ)} {G : (B → ℂ) → B → ℂ}

theorem Sct.val (hQ : IsQ cs χ m Q) (S : Sct cs Q Z G) : ∀ w ∈ closure (TK (Kc Q Z)), Q (G w) = w :=
  Set.EqOn.of_subset_closure (s := TK (Kc Q Z)) (fun w hw => (S.inn w hw).2.2) ((q_cont hQ).comp_continuousOn S.cont) continuousOn_id subset_closure subset_rfl

theorem Sct.memZ (S : Sct cs Q Z G) {v : B → ℝ} (hv : v ∈ Kc Q Z) : G (rc v) ∈ Z := by
  obtain ⟨z, hz, h⟩ := hv
  rw [← h, S.sec z hz]; exact hz

/-- the frontier of a cone is on the mirrors -/
theorem Sct.mirror (hQ : IsQ cs χ m Q) (S : Sct cs Q Z G) {v : B → ℝ} (hv : v ∈ frontier (Kc Q Z)) : ∃ i, pr M (rt cs i) (G (rc v)) = 0 ∧ lr M (rt cs i) v = 0 := by
  have h1 := S.fr v hv
  rw [rg_iff] at h1; push Not at h1
  obtain ⟨i, hi⟩ := h1
  have h2 := mir hQ i hi
  rw [S.val hQ _ (by rw [tk_cl]; exact mem_tk.2 (frontier_subset_closure hv)), pr_rc] at h2
  exact ⟨i, hi, by exact_mod_cast h2⟩

/-- a connected set off the mirrors that meets the cone is in the cone -/
theorem Sct.sub (hQ : IsQ cs χ m Q) (S : Sct cs Q Z G) (ho : IsOpen (Kc Q Z)) {T : Set (B → ℝ)} (hT : IsPreconnected T) (h : ∀ v ∈ T, ∀ i, lr M (rt cs i) v ≠ 0) (hne : (T ∩ Kc Q Z).Nonempty) : T ⊆ Kc Q Z := by
  by_contra hcon
  obtain ⟨v, hv, hv'⟩ := not_subset.1 hcon
  obtain ⟨u, hu, hu'⟩ : ∃ u ∈ T, u ∈ frontier (Kc Q Z) := by
    by_contra! hno
    have h1 : ∀ u ∈ T, u ∈ Kc Q Z ∨ u ∈ (closure (Kc Q Z))ᶜ := fun u hu => by
      by_contra! h2
      exact hno u hu (by rw [ho.frontier_eq]; exact ⟨not_not.1 h2.2, h2.1⟩)
    obtain ⟨u, -, h3, h4⟩ := hT _ _ ho isClosed_closure.isOpen_compl (fun u hu => h1 u hu) hne ⟨v, hv, (h1 v hv).resolve_left hv'⟩
    exact h4 (subset_closure h3)
  obtain ⟨i, -, hi⟩ := S.mirror hQ hu'
  exact h u hu i hi

theorem fib_cpt (hQ : IsQ cs χ m Q) (y : B → ℂ) : IsCompact {z | Q z = y} := by
  obtain ⟨δ, hδ, hg⟩ := hQ.grow
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (q_cont hQ) continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : B → ℂ)) (r := max 1 (‖y‖ / δ))).subset fun z (hz : Q z = y) => ?_
  rw [mem_closedBall_zero_iff]
  by_contra h
  push Not at h
  have h1 : 1 < ‖z‖ := (le_max_left _ _).trans_lt h
  have h2 : ‖y‖ / δ < ‖z‖ := (le_max_right _ _).trans_lt h
  have h3 := hg z
  rw [hz] at h3
  have h4 : ‖z‖ ≤ ‖z‖ ^ deg χ m := le_self_pow₀ h1.le (Nat.one_le_iff_ne_zero.1 deg_pos)
  rw [div_lt_iff₀ hδ] at h2
  nlinarith

theorem fib_reg (hQ : IsQ cs χ m Q) {y : B → ℂ} (hy : ∀ i, pr M (rt cs i) y ≠ 0) : {z | Q z = y}.Finite := by
  refine (fib_cpt hQ y).finite (IsDiscrete.of_openPartialHomeomorph Q subset_rfl fun z hz => ?_)
  obtain ⟨e, h1, h2⟩ := lh_rg hQ (reg_of hQ (z := z) (by rw [show Q z = y from hz]; exact hy))
  exact ⟨e, h2, funext h1⟩

theorem hom_reg (hQ : IsQ cs χ m Q) {y : B → ℂ} (hy : {z | Q z = y}.Finite) : TRAP.Hom Q (deg χ m) y where
  cont := q_cont hQ
  hom := hQ.hom
  zero := fun z hz => by
    obtain ⟨δ, hδ, hg⟩ := hQ.grow
    have h1 := hg z
    rw [hz, norm_zero] at h1
    by_contra h
    have := mul_pos hδ (pow_pos (norm_pos_iff.2 h) (deg χ m)); linarith
  fin := hy

theorem ne_re {w : B → ℂ} {i : W × B} (h : lr M (rt cs i) (re w) ≠ 0) : pr M (rt cs i) w ≠ 0 := fun h0 => h (by rw [← pr_re, h0]; rfl)

/-- a point whose value has a real part on no mirror is on the section of a cell -/
theorem cover_gen (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) {z₁ : B → ℂ} (h : ∀ i, lr M (rt cs i) (re (Q z₁)) ≠ 0) : ∃ Z, IsCell cs Q Z ∧ ∀ G, Sct cs Q Z G → Q z₁ ∈ TK (Kc Q Z) ∧ G (Q z₁) = z₁ := by
  set p := Q z₁ with hp
  set q : B → ℂ := -(Complex.I • rc (im p)) with hq
  have hre : ∀ r : ℝ, re (p + (r : ℂ) • q) = re p := fun r => funext fun j => by simp [re, hq, rc]
  have hreg : ∀ r : ℝ, ∀ i, pr M (rt cs i) (p + (r : ℂ) • q) ≠ 0 := fun r i => ne_re (by rw [hre]; exact h i)
  have hz₁ : z₁ ∈ Rg cs := reg_of hQ fun i => ne_re (h i)
  obtain ⟨e, he, hze⟩ := lh_rg hQ hz₁
  have hcl : Continuous fun r : ℝ => p + (r : ℂ) • q := by fun_prop
  have hpt : p + ((0 : ℝ) : ℂ) • q ∈ e.target := by simp only [Complex.ofReal_zero, zero_smul, add_zero]; rw [hp, ← he]; exact e.map_source hze
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hcl.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hpt))
  have hgt : ∀ r, |r| < δ → p + (r : ℂ) • q ∈ e.target := fun r hr => hball (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero])
  let g : ℝ → B → ℂ := fun r => e.symm (p + (r : ℂ) • q)
  have hgc : ∀ r, |r| < δ → ContinuousAt g r := fun r hr => ContinuousAt.comp (f := fun r : ℝ => p + (r : ℂ) • q) (e.continuousAt_symm (hgt r hr)) hcl.continuousAt
  have hab : ∀ r ∈ Ioo 0 δ, |r| < δ := fun r hr => by rw [abs_of_pos hr.1]; exact hr.2
  have hgv : ∀ r, |r| < δ → Q (g r) = p + (r : ℂ) • q := fun r hr => by rw [← he]; exact e.right_inv (hgt r hr)
  have hg0 : g 0 = z₁ := by simp only [g, Complex.ofReal_zero, zero_smul, add_zero]; rw [hp, ← he]; exact e.left_inv hze
  have hLh : ∀ r ψ, Q ψ = p + ((r : ℝ) : ℂ) • q → ψ ∈ Rg cs := fun r ψ h => reg_of hQ fun i => by rw [h]; exact hreg r i
  obtain ⟨ψ, h1, h2, h3⟩ := ext_ray (q_cont hQ) deg_pos (p := p) (q := q) (fun r _ => hom_reg hQ (fib_reg hQ (hreg r))) hδ (φ := g) (fun r hr => (hgc r (hab r hr)).continuousWithinAt) (fun r hr => hgv r (hab r hr))
    (fun r hr => lh_rg hQ (hLh r _ (hgv r (hab r hr)))) (fun r₁ ψ h1 _ h2 _ _ => lh_rg hQ (hLh r₁ _ (h2 r₁ ⟨h1, le_rfl⟩)))
  have hv1 : p + ((1 : ℝ) : ℂ) • q = rc (re p) := by
    exact funext fun j => Complex.ext (by simp [hq, rc, re]) (by simp [hq, rc, re, im])
  have hX : ψ 1 ∈ Xr cs Q := ⟨hLh 1 _ (h2 1 one_pos).1, fun i => by rw [(h2 1 one_pos).1, hv1]; exact Complex.ofReal_im _⟩
  refine ⟨connectedComponentIn (Xr cs Q) (ψ 1), ⟨_, hX, rfl⟩, fun G S => ?_⟩
  have hmZ : ψ 1 ∈ connectedComponentIn (Xr cs Q) (ψ 1) := mem_connectedComponentIn hX
  have hK : re p ∈ Kc Q (connectedComponentIn (Xr cs Q) (ψ 1)) := ⟨ψ 1, hmZ, by rw [(h2 1 one_pos).1, hv1]⟩
  have hT : ∀ r : ℝ, p + (r : ℂ) • q ∈ TK (Kc Q (connectedComponentIn (Xr cs Q) (ψ 1))) := fun r => by rw [mem_tk, hre]; exact hK
  have hGc : Continuous fun r : ℝ => G (p + (r : ℂ) • q) := continuous_iff_continuousAt.2 fun r => ContinuousAt.comp (f := fun r : ℝ => p + (r : ℂ) • q) (S.inn _ (hT r)).1.continuousAt hcl.continuousAt
  have h4 := lift_uniq Q (S := Ioc (0 : ℝ) 1) isPreconnected_Ioc (h1.mono fun r hr => hr.1) hGc.continuousOn (fun r hr => (h2 r hr.1).2) (fun r hr => by rw [(h2 r hr.1).1, (S.inn _ (hT r)).2.2]) (x₀ := 1) ⟨one_pos, le_rfl⟩
    (by rw [← (h2 1 one_pos).1, S.sec _ hmZ])
  have hT0 := hT 0
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at hT0
  refine ⟨hT0, ?_⟩
  have l1 : Tendsto (fun r : ℝ => G (p + (r : ℂ) • q)) (𝓝[>] 0) (𝓝 (G p)) := by
    have := (hGc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [Complex.ofReal_zero, zero_smul, add_zero] using this
  have l2 : Tendsto g (𝓝[>] 0) (𝓝 z₁) := by
    have := (hgc 0 (by simpa using hδ)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [hg0] at this
  refine tendsto_nhds_unique (l1.congr' ?_) l2
  filter_upwards [Ioo_mem_nhdsGT hδ, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r hr hr'
  rw [← h4 r ⟨hr'.1, hr'.2.le⟩, h3 r hr]

/-- the points with such a value are dense -/
theorem gen_dense (hQ : IsQ cs χ m Q) (z : B → ℂ) : z ∈ closure {z₁ | ∀ i, lr M (rt cs i) (re (Q z₁)) ≠ 0} := by
  have hav : ∀ (w : B → ℂ) (U : Set (B → ℂ)), IsOpen U → w ∈ U → ∃ w' ∈ U, ∀ i, lr M (rt cs i) (re w') ≠ 0 := by
    intro w U hU hw
    have h1 : Continuous fun v : B → ℝ => rc v + Complex.I • rc (im w) := rc_cont.add continuous_const
    obtain ⟨v, hv, hv'⟩ := avoid (fun i => lr M (rt cs i)) (lr_ne cs) (hU.preimage h1) ⟨re w, by show rc (re w) + Complex.I • rc (im w) ∈ U; rw [← re_im]; exact hw⟩
    refine ⟨_, hv, fun i => ?_⟩
    have : re (rc v + Complex.I • rc (im w)) = v := funext fun j => by simp [re, rc]
    rw [this]; exact hv' i
  rw [mem_closure_iff]
  intro U hU hz
  obtain ⟨z', hz', h1⟩ := hav z U hU hz
  have hzR : z' ∈ Rg cs := (rg_iff cs).2 fun i => ne_re (h1 i)
  obtain ⟨e, he, hze⟩ := lh_rg hQ hzR
  have hO : IsOpen (e.symm.source ∩ e.symm ⁻¹' U) := e.symm.isOpen_inter_preimage hU
  obtain ⟨w', ⟨hw1, hw2⟩, h2⟩ := hav (e z') _ hO ⟨e.map_source hze, by show e.symm (e z') ∈ U; rw [e.left_inv hze]; exact hz'⟩
  refine ⟨e.symm w', hw2, fun i => ?_⟩
  rw [← he, e.right_inv hw1]; exact h2 i

/-- **there are finitely many cells** -/
theorem cells_fin (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) : {Z | IsCell cs Q Z}.Finite := by
  let sg : (B → ℝ) → W × B → Prop := fun v i => 0 < lr M (rt cs i) v
  let gd : (W × B → Prop) → (B → ℝ) → Prop := fun s v => (∀ i, lr M (rt cs i) v ≠ 0) ∧ sg v = s
  let rp : (W × B → Prop) → B → ℝ := fun s => if h : ∃ v, gd s v then h.choose else 0
  have hrp : ∀ s, (∃ v, gd s v) → gd s (rp s) := fun s h => by simp only [rp, dif_pos h]; exact h.choose_spec
  let F : (W × B → Prop) → Set (Set (B → ℂ)) := fun s => if (∃ v, gd s v) then (fun z => connectedComponentIn (Xr cs Q) z) '' {z | Q z = rc (rp s)} else ∅
  have hF : ∀ s, (F s).Finite := fun s => by
    by_cases h : ∃ v, gd s v
    · simp only [F, if_pos h]
      exact (fib_reg hQ fun i => by rw [pr_rc]; exact_mod_cast (hrp s h).1 i).image _
    · simp only [F, if_neg h]; exact finite_empty
  refine (finite_iUnion hF).subset fun Z hZ => ?_
  obtain ⟨G, S⟩ := sct_ex hC hZ
  obtain ⟨ho, hc, hne, -⟩ := hC Z hZ
  obtain ⟨v, hv, hv'⟩ := avoid (fun i => lr M (rt cs i)) (lr_ne cs) ho hne
  have hs : ∃ v', gd (sg v) v' := ⟨v, hv', rfl⟩
  have h1 := hrp _ hs
  have h2 : rp (sg v) ∈ Kc Q Z := by
    refine S.sub hQ ho (convex_segment v (rp (sg v))).isPreconnected ?_ ⟨v, left_mem_segment ℝ _ _, hv⟩ (right_mem_segment ℝ _ _)
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩ i
    have h3 : (0 < lr M (rt cs i) v) = (0 < lr M (rt cs i) (rp (sg v))) := (congrFun h1.2 i).symm
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases lt_or_gt_of_ne (hv' i) with h4 | h4
    · have h5 : lr M (rt cs i) (rp (sg v)) < 0 := lt_of_le_of_ne (not_lt.1 (by rw [← h3]; exact not_lt.2 h4.le)) (h1.1 i)
      rcases ha.eq_or_lt with h6 | h6
      · have : b = 1 := by linarith
        rw [← h6, this]; linarith
      · nlinarith [mul_neg_of_pos_of_neg h6 h4, mul_nonpos_of_nonneg_of_nonpos hb h5.le]
    · have h5 : 0 < lr M (rt cs i) (rp (sg v)) := by rw [← h3]; exact h4
      rcases ha.eq_or_lt with h6 | h6
      · have : b = 1 := by linarith
        rw [← h6, this]; linarith
      · nlinarith [mul_pos h6 h4, mul_nonneg hb h5.le]
  refine mem_iUnion.2 ⟨sg v, ?_⟩
  simp only [F, if_pos hs]
  refine ⟨G (rc (rp (sg v))), S.val hQ _ (subset_closure h2), ?_⟩
  obtain ⟨z₀, hz₀, rfl⟩ := hZ
  exact connectedComponentIn_eq (S.memZ h2) |>.symm

/-- **every point is on the section of one of the cells** -/
theorem cover (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (z : B → ℂ) : ∃ Z, IsCell cs Q Z ∧ ∃ G, Sct cs Q Z G ∧ Q z ∈ closure (TK (Kc Q Z)) ∧ G (Q z) = z := by
  choose! g hg using fun Z (hZ : IsCell cs Q Z) => sct_ex hC hZ
  have h1 : z ∈ closure (⋃ Z ∈ {Z | IsCell cs Q Z}, {z₁ | Q z₁ ∈ TK (Kc Q Z) ∧ g Z (Q z₁) = z₁}) := by
    refine closure_mono (fun z₁ hz₁ => ?_) (gen_dense hQ z)
    obtain ⟨Z, hZ, h⟩ := cover_gen hQ hC hz₁
    exact mem_iUnion₂.2 ⟨Z, hZ, h _ (hg Z hZ)⟩
  rw [(cells_fin hQ hC).closure_biUnion] at h1
  obtain ⟨Z, hZ, h2⟩ := mem_iUnion₂.1 h1
  have S := hg Z hZ
  have h3 : closure {z₁ | Q z₁ ∈ TK (Kc Q Z) ∧ g Z (Q z₁) = z₁} ⊆ {z₁ | Q z₁ ∈ closure (TK (Kc Q Z))} := closure_minimal (fun z₁ h => subset_closure h.1) (isClosed_closure.preimage (q_cont hQ))
  have h4 : EqOn (fun z₁ => g Z (Q z₁)) id (closure {z₁ | Q z₁ ∈ TK (Kc Q Z) ∧ g Z (Q z₁) = z₁}) :=
    Set.EqOn.of_subset_closure (s := {z₁ | Q z₁ ∈ TK (Kc Q Z) ∧ g Z (Q z₁) = z₁}) (fun z₁ h => h.2) (S.cont.comp (q_cont hQ).continuousOn h3) continuousOn_id subset_closure subset_rfl
  exact ⟨Z, hZ, _, S, h3 h2, h4 h2⟩

/-- **all fibres are finite** -/
theorem fib_fin (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (y : B → ℂ) : {z | Q z = y}.Finite := by
  choose! g hg using fun Z (hZ : IsCell cs Q Z) => sct_ex hC hZ
  have h : {z | Q z = y} ⊆ ⋃ Z ∈ {Z | IsCell cs Q Z}, {z | ∃ G, Sct cs Q Z G ∧ y ∈ closure (TK (Kc Q Z)) ∧ z = G y} := fun z hz => by
    obtain ⟨Z, hZ, G, S, h1, h2⟩ := cover hQ hC z
    rw [show Q z = y from hz] at h1 h2
    exact mem_iUnion₂.2 ⟨Z, hZ, G, S, h1, h2.symm⟩
  refine ((cells_fin hQ hC).biUnion fun Z hZ => ?_).subset h
  refine (finite_singleton (g Z y)).subset ?_
  rintro z ⟨G, S, h1, rfl⟩
  have hin : ∀ w ∈ TK (Kc Q Z), G w = g Z w := by
    intro w hw
    have hseg : ∀ t : ℝ, rc (re w) + ((t : ℂ) * Complex.I) • rc (im w) ∈ TK (Kc Q Z) := fun t => by
      rw [mem_tk]
      have : re (rc (re w) + ((t : ℂ) * Complex.I) • rc (im w)) = re w := funext fun j => by simp [re, rc]
      rw [this]; exact hw
    have hcl : Continuous fun t : ℝ => rc (re w) + ((t : ℂ) * Complex.I) • rc (im w) := by fun_prop
    have h5 := lift_uniq Q (S := (univ : Set ℝ)) isPreconnected_univ (f := fun t => G (rc (re w) + ((t : ℂ) * Complex.I) • rc (im w))) (g := fun t => g Z (rc (re w) + ((t : ℂ) * Complex.I) • rc (im w)))
      (fun t _ => (ContinuousAt.comp (f := fun t : ℝ => rc (re w) + ((t : ℂ) * Complex.I) • rc (im w)) (S.inn _ (hseg t)).1.continuousAt hcl.continuousAt).continuousWithinAt)
      (fun t _ => (ContinuousAt.comp (f := fun t : ℝ => rc (re w) + ((t : ℂ) * Complex.I) • rc (im w)) ((hg Z hZ).inn _ (hseg t)).1.continuousAt hcl.continuousAt).continuousWithinAt)
      (fun t _ => lh_rg hQ (S.inn _ (hseg t)).2.1) (fun t _ => by rw [(S.inn _ (hseg t)).2.2, ((hg Z hZ).inn _ (hseg t)).2.2]) (x₀ := 0) trivial (by
        simp only [Complex.ofReal_zero, zero_mul, zero_smul, add_zero]
        obtain ⟨z', hz', h6⟩ := mem_tk.1 hw
        rw [← h6, S.sec _ hz', (hg Z hZ).sec _ hz']) 1 trivial
    simp only [Complex.ofReal_one, one_mul] at h5
    rwa [← re_im w] at h5
  exact Set.EqOn.of_subset_closure (s := TK (Kc Q Z)) hin S.cont (hg Z hZ).cont subset_closure subset_rfl h1

theorem homA (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (y : B → ℂ) : TRAP.Hom Q (deg χ m) y := hom_reg hQ (fib_fin hQ hC y)

end Cover

end BLT

end

section

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

set_option linter.unusedSimpArgs false

namespace BLT

open Topology Filter Set

open F16 CLCHART CLHALF CLFOLDOPP EVEN PLN

section Plane

open EV6 (wC_mul wC_one wC_inv wC_inv')

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ}

/-- the complex form of a real functional -/
noncomputable def cl (α : (B → ℝ) →ₗ[ℝ] ℝ) : (B → ℂ) →L[ℂ] ℂ := ∑ j, ((α (Pi.single j 1) : ℝ) : ℂ) • ContinuousLinearMap.proj j

theorem cl_ap (α : (B → ℝ) →ₗ[ℝ] ℝ) (w : B → ℂ) : cl α w = ∑ j, ((α (Pi.single j 1) : ℝ) : ℂ) * w j := by simp [cl, _root_.sum_apply]

theorem fun_sum (α : (B → ℝ) →ₗ[ℝ] ℝ) (v : B → ℝ) : α v = ∑ j, α (Pi.single j 1) * v j := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (Pi.single j (v j) : B → ℝ) = v j • Pi.single j 1 := by rw [← Pi.single_smul]; simp
  rw [this, map_smul, smul_eq_mul, mul_comm]

theorem cl_rc (α : (B → ℝ) →ₗ[ℝ] ℝ) (v : B → ℝ) : cl α (rc v) = (α v : ℂ) := by
  rw [cl_ap, fun_sum]; push_cast; rfl

/-- **a plane of `V` that is cut out by mirrors**, with a basis `a`, `b` of vectors of one closed chamber on two lines that are cut out by mirrors; `α`, `β` are the coordinates -/
structure Pl (cs : CoxeterSystem M W) (a b : B → ℝ) (α β : (B → ℝ) →ₗ[ℝ] ℝ) : Prop where
  aa : α a = 1
  ab : α b = 0
  ba : β a = 0
  bb : β b = 1
  flat : ∀ w : B → ℝ, (∀ i, lr M (rt cs i) a = 0 → lr M (rt cs i) b = 0 → lr M (rt cs i) w = 0) → w = α w • a + β w • b
  sgn : ∀ i, 0 ≤ lr M (rt cs i) a * lr M (rt cs i) b
  la : ∀ w : B → ℝ, (∀ i, lr M (rt cs i) a = 0 → lr M (rt cs i) w = 0) → β w = 0
  lb : ∀ w : B → ℝ, (∀ i, lr M (rt cs i) b = 0 → lr M (rt cs i) w = 0) → α w = 0

/-- the point with the coordinates `z` in the plane -/
noncomputable def io (a b : B → ℝ) (z : ℂ × ℂ) : B → ℂ := z.1 • rc a + z.2 • rc b

variable {a b : B → ℝ} {α β : (B → ℝ) →ₗ[ℝ] ℝ}

theorem io_smul (c : ℂ) (z : ℂ × ℂ) : io a b (c • z) = c • io a b z := by simp [io, smul_smul]

theorem Pl.al (hp : Pl cs a b α β) (z : ℂ × ℂ) : cl α (io a b z) = z.1 := by rw [io, map_add, map_smul, map_smul, cl_rc, cl_rc, hp.aa, hp.ab]; simp

theorem Pl.be (hp : Pl cs a b α β) (z : ℂ × ℂ) : cl β (io a b z) = z.2 := by rw [io, map_add, map_smul, map_smul, cl_rc, cl_rc, hp.ba, hp.bb]; simp

theorem Pl.inj (hp : Pl cs a b α β) : Function.Injective (io a b) := fun z w h => Prod.ext (by rw [← hp.al z, h, hp.al]) (by rw [← hp.be z, h, hp.be])

theorem cl_re (α : (B → ℝ) →ₗ[ℝ] ℝ) (w : B → ℂ) : cl α w = (α (re w) : ℂ) + Complex.I * (α (im w) : ℂ) := by
  conv_lhs => rw [re_im w]
  rw [map_add, map_smul, cl_rc, cl_rc, smul_eq_mul]

theorem pr_zero (b : B →₀ ℝ) (w : B → ℂ) : pr M b w = 0 ↔ lr M b (re w) = 0 ∧ lr M b (im w) = 0 := by
  rw [← pr_re, ← pr_im]
  exact ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => Complex.ext h.1 h.2⟩

/-- the points of the complex plane -/
theorem Pl.flatC (hp : Pl cs a b α β) {w : B → ℂ} (h : ∀ i, lr M (rt cs i) a = 0 → lr M (rt cs i) b = 0 → pr M (rt cs i) w = 0) : w = io a b (cl α w, cl β w) := by
  have h1 := hp.flat (re w) fun i h1 h2 => ((pr_zero _ _).1 (h i h1 h2)).1
  have h2 := hp.flat (im w) fun i h1 h2 => ((pr_zero _ _).1 (h i h1 h2)).2
  have h3 := re_im w
  rw [h1, h2, rc_add, rc_add, rc_sm, rc_sm, rc_sm, rc_sm] at h3
  rw [cl_re, cl_re, io]
  conv_lhs => rw [h3]
  module

theorem pr_io (i : W × B) (z : ℂ × ℂ) : pr M (rt cs i) (io a b z) = z.1 * (lr M (rt cs i) a : ℂ) + z.2 * (lr M (rt cs i) b : ℂ) := by
  rw [io, map_add, map_smul, map_smul, pr_rc, pr_rc]; rfl

theorem io_flat {i : W × B} (h1 : lr M (rt cs i) a = 0) (h2 : lr M (rt cs i) b = 0) (z : ℂ × ℂ) : pr M (rt cs i) (io a b z) = 0 := by rw [pr_io, h1, h2]; simp

/-- `Q` maps the plane into itself -/
theorem Pl.stab (hp : Pl cs a b α β) (hQ : IsQ cs χ m Q) (z : ℂ × ℂ) : Q (io a b z) = io a b (cl α (Q (io a b z)), cl β (Q (io a b z))) :=
  hp.flatC fun i h1 h2 => mir hQ i (io_flat h1 h2 z)

/-- the plane map, in the bases `a`, `b` and `s a`, `t b` -/
noncomputable def pmap (Q : (B → ℂ) → B → ℂ) (a b : B → ℝ) (α β : (B → ℝ) →ₗ[ℝ] ℝ) (s t : ℝ) (z : ℂ × ℂ) : ℂ × ℂ := ((s : ℂ)⁻¹ * cl α (Q (io a b z)), (t : ℂ)⁻¹ * cl β (Q (io a b z)))

variable {s t : ℝ}

theorem Pl.pmap_eq (hp : Pl cs a b α β) (hQ : IsQ cs χ m Q) (hs : s ≠ 0) (ht : t ≠ 0) (z y : ℂ × ℂ) : pmap Q a b α β s t z = y ↔ Q (io a b z) = io a b ((s : ℂ) * y.1, (t : ℂ) * y.2) := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
  constructor
  · rintro rfl
    rw [hp.stab hQ z]
    simp only [pmap]
    rw [mul_inv_cancel_left₀ hs', mul_inv_cancel_left₀ ht', ← hp.stab hQ z]
  · intro h
    simp only [pmap]
    rw [h, hp.al, hp.be]
    exact Prod.ext (inv_mul_cancel_left₀ hs' _) (inv_mul_cancel_left₀ ht' _)

/-- a point of the plane that is on no other mirror -/
def Gn (cs : CoxeterSystem M W) (a b : B → ℝ) (z : ℂ × ℂ) : Prop := ∀ i, pr M (rt cs i) (io a b z) = 0 → lr M (rt cs i) a = 0 ∧ lr M (rt cs i) b = 0

theorem Pl.gn (hp : Pl cs a b α β) {z : ℂ × ℂ} (hz : z.1 ≠ 0) (h : (v z).im ≠ 0 ∨ 0 < (v z).re) : Gn cs a b z := by
  intro i hi
  rw [pr_io] at hi
  set x := lr M (rt cs i) a with hx
  set y := lr M (rt cs i) b with hy
  have h1 : (x : ℂ) + v z * y = 0 := by
    have : z.1 * ((x : ℂ) + v z * y) = 0 := by
      rw [mul_add, ← mul_assoc, show z.1 * v z = z.2 from mul_div_cancel₀ _ hz]; exact hi
    exact (mul_eq_zero.1 this).resolve_left hz
  have h2 := congrArg Complex.im h1
  have h3 := congrArg Complex.re h1
  simp at h2 h3
  rcases h with h | h
  · have hy0 := h2.resolve_left h
    exact ⟨by rw [hy0] at h3; simpa using h3, hy0⟩
  · have h4 := hp.sgn i
    rw [← hx, ← hy] at h4
    have hy0 : y = 0 := by
      by_contra hne
      have h5 : 0 < y * y := mul_self_pos.2 hne
      have h6 : x = -((v z).re * y) := by linarith
      rw [h6] at h4; nlinarith [mul_pos h h5]
    exact ⟨by rw [hy0] at h3; simpa using h3, hy0⟩

variable {Z : Set (B → ℂ)} {G : (B → ℂ) → B → ℂ}

/-- if near `η` the frontier of the cone is on mirrors that contain the plane, the closed cone contains the points `η + ξ`, `ξ` small in the plane -/
theorem near_flat {K : Set (B → ℝ)} (ho : IsOpen K) (hc : Convex ℝ K) {η : B → ℝ} (hη : η ∈ closure K) {δ : ℝ} (hδ : 0 < δ) (hf : ∀ v ∈ frontier K, ‖v - η‖ < δ → ∃ i, lr M (rt cs i) a = 0 ∧ lr M (rt cs i) b = 0 ∧ lr M (rt cs i) v = 0)
    {ξ : B → ℝ} (hξ : ∀ i, lr M (rt cs i) a = 0 → lr M (rt cs i) b = 0 → lr M (rt cs i) ξ = 0) (hξ' : ‖ξ‖ < δ / 2) : η + ξ ∈ closure K := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨κ₀, hκ₀, h1⟩ := Metric.mem_closure_iff.1 hη (min ε (δ / 2)) (lt_min hε (by linarith))
  obtain ⟨κ, ⟨hκ, h2⟩, h3⟩ := avoid (fun i => lr M (rt cs i)) (lr_ne cs) (ho.inter (Metric.isOpen_ball (x := η) (ε := min ε (δ / 2)))) ⟨κ₀, hκ₀, by rw [Metric.mem_ball, dist_comm]; exact h1⟩
  rw [mem_ball_iff_norm] at h2
  have h4 : segment ℝ κ (κ + ξ) ⊆ K := by
    by_contra hcon
    obtain ⟨v, hv, hv'⟩ := not_subset.1 hcon
    obtain ⟨u, hu, hu'⟩ : ∃ u ∈ segment ℝ κ (κ + ξ), u ∈ frontier K := by
      by_contra! hno
      have h1 : ∀ u ∈ segment ℝ κ (κ + ξ), u ∈ K ∨ u ∈ (closure K)ᶜ := fun u hu => by
        by_contra! h2
        exact hno u hu (by rw [ho.frontier_eq]; exact ⟨not_not.1 h2.2, h2.1⟩)
      obtain ⟨u, -, h3, h4⟩ := (convex_segment κ (κ + ξ)).isPreconnected _ _ ho isClosed_closure.isOpen_compl (fun u hu => h1 u hu) ⟨κ, left_mem_segment ℝ _ _, hκ⟩ ⟨v, hv, (h1 v hv).resolve_left hv'⟩
      exact h4 (subset_closure h3)
    rw [segment_eq_image'] at hu
    obtain ⟨θ, hθ, rfl⟩ := hu
    simp only [add_sub_cancel_left] at hu'
    obtain ⟨i, i1, i2, i3⟩ := hf _ hu' (by
      calc ‖κ + θ • ξ - η‖ = ‖(κ - η) + θ • ξ‖ := by congr 1; abel
        _ ≤ ‖κ - η‖ + ‖θ • ξ‖ := norm_add_le _ _
        _ < δ / 2 + δ / 2 := by
          refine add_lt_add_of_lt_of_le (h2.trans_le (min_le_right _ _)) ?_
          rw [norm_smul, Real.norm_of_nonneg hθ.1]; nlinarith [norm_nonneg ξ, hθ.2]
        _ = δ := by ring)
    rw [map_add, map_smul, hξ i i1 i2, smul_zero, add_zero] at i3
    exact h3 i i3
  refine ⟨κ + ξ, h4 (right_mem_segment ℝ _ _), ?_⟩
  rw [dist_add_right, dist_comm, dist_eq_norm]; exact h2.trans_le (min_le_left _ _)

/-- the reflections in the mirrors that contain the plane, averaged -/
theorem average (hQ : IsQ cs χ m Q) {z : ℂ × ℂ} {ζ : B → ℝ} (hζ : ∀ i, lr M (rt cs i) a = 0 → lr M (rt cs i) b = 0 → lr M (rt cs i) ζ = 0)
    (hspan : ∃ x y : ℝ, ζ = x • a + y • b) {u : B → ℂ} (hu : fderiv ℂ Q (io a b z) u = rc ζ) : ∃ u', (∀ i, lr M (rt cs i) a = 0 → lr M (rt cs i) b = 0 → pr M (rt cs i) u' = 0) ∧ fderiv ℂ Q (io a b z) u' = rc ζ := by
  haveI := Fintype.ofFinite W
  let S : Finset W := Finset.univ.filter fun g => wC cs g (rc a) = rc a ∧ wC cs g (rc b) = rc b
  have hS : ∀ g, g ∈ S ↔ wC cs g (rc a) = rc a ∧ wC cs g (rc b) = rc b := fun g => by simp [S]
  let L : W → (B → ℂ) →ₗ[ℂ] (B → ℂ) := fun g => ⟨⟨wC cs g, wC_add (cs := cs) g⟩, fun c z => EVEN.wC_smul g c z⟩
  have hL : ∀ g z, L g z = wC cs g z := fun g z => rfl
  have hone : (1 : W) ∈ S := (hS 1).2 ⟨wC_one cs _, wC_one cs _⟩
  have hcard : (S.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨1, hone⟩).ne'
  have hcomm : ∀ g ∈ S, fderiv ℂ Q (io a b z) (wC cs g u) = wC cs g (fderiv ℂ Q (io a b z) u) := by
    intro g hg
    obtain ⟨g1, g2⟩ := (hS g).1 hg
    have hfix : wC cs g (io a b z) = io a b z := by unfold io; rw [wC_add, EVEN.wC_smul, EVEN.wC_smul, g1, g2]
    let Lc : (B → ℂ) →L[ℂ] (B → ℂ) := LinearMap.toContinuousLinearMap (L g)
    have hLc : ∀ z, Lc z = wC cs g z := fun z => rfl
    have h1 : (fun x => Q (Lc x)) = fun x => Lc (Q x) := funext fun x => hQ.equi g x
    have d1 : HasFDerivAt (fun x => Q (Lc x)) ((fderiv ℂ Q (io a b z)).comp Lc) (io a b z) := by
      have h2 : HasFDerivAt Q (fderiv ℂ Q (io a b z)) (Lc (io a b z)) := by rw [hLc, hfix]; exact (hQ.ana _).differentiableAt.hasFDerivAt
      exact h2.comp _ Lc.hasFDerivAt
    have d2 : HasFDerivAt (fun x => Lc (Q x)) (Lc.comp (fderiv ℂ Q (io a b z))) (io a b z) := Lc.hasFDerivAt.comp _ (hQ.ana _).differentiableAt.hasFDerivAt
    rw [h1] at d1
    have := congrArg (fun T : (B → ℂ) →L[ℂ] (B → ℂ) => T u) (d1.unique d2)
    simpa [hLc] using this
  have hfζ : ∀ g ∈ S, wC cs g (rc ζ) = rc ζ := fun g hg => by
    obtain ⟨x, y, hxy⟩ := hspan
    obtain ⟨g1, g2⟩ := (hS g).1 hg
    rw [hxy, rc_add, rc_sm, rc_sm, wC_add, EVEN.wC_smul, EVEN.wC_smul, g1, g2]
  let u₀ : B → ℂ := ∑ g ∈ S, wC cs g u
  have hinv : ∀ h ∈ S, wC cs h u₀ = u₀ := fun h hh => by
    have e1 : wC cs h u₀ = ∑ g ∈ S, wC cs (h * g) u := by
      rw [← hL, map_sum]; exact Finset.sum_congr rfl fun g _ => by rw [hL, wC_mul]
    rw [e1]
    refine Finset.sum_nbij' (fun g => h * g) (fun g => h⁻¹ * g) ?_ ?_ ?_ ?_ ?_
    · intro g hg
      obtain ⟨g1, g2⟩ := (hS g).1 hg; obtain ⟨h1, h2⟩ := (hS h).1 hh
      exact (hS _).2 ⟨by rw [wC_mul, g1, h1], by rw [wC_mul, g2, h2]⟩
    · intro g hg
      obtain ⟨g1, g2⟩ := (hS g).1 hg; obtain ⟨h1, h2⟩ := (hS h).1 hh
      have h1' : wC cs h⁻¹ (rc a) = rc a := by
        have := wC_inv (cs := cs) h (rc a); rwa [h1] at this
      have h2' : wC cs h⁻¹ (rc b) = rc b := by
        have := wC_inv (cs := cs) h (rc b); rwa [h2] at this
      exact (hS _).2 ⟨by rw [wC_mul, g1, h1'], by rw [wC_mul, g2, h2']⟩
    · intro g _; simp
    · intro g _; simp
    · intro g _; rfl
  refine ⟨(S.card : ℂ)⁻¹ • u₀, fun i i1 i2 => ?_, ?_⟩
  ·
    have hf : ∀ {x : B → ℝ}, lr M (rt cs i) x = 0 → wC cs (i.1 * cs.simple i.2 * i.1⁻¹) (rc x) = rc x := fun {x} hx => by
      have h1 : pr M (simpleRoot i.2) (wC cs i.1⁻¹ (rc x)) = 0 := by
        rw [pr_wC, inv_inv]
        have := pr_rc (M := M) (rt cs i) x
        rw [hx, Complex.ofReal_zero] at this; exact this
      rw [wC_mul, wC_mul, refl_fix (cs := cs) i.2 h1, wC_inv']
    have h1 := hinv _ ((hS _).2 ⟨hf i1, hf i2⟩)
    have h2 : wC cs (cs.simple i.2) (wC cs i.1⁻¹ u₀) = wC cs i.1⁻¹ u₀ := by
      conv_rhs => rw [← h1]
      rw [wC_mul, wC_mul, wC_inv]
    have h3 := pr_sj_self (cs := cs) i.2 (wC cs i.1⁻¹ u₀)
    rw [h2] at h3
    have h4 : pr M (simpleRoot i.2) (wC cs i.1⁻¹ u₀) = 0 := by linear_combination h3 / 2
    rw [pr_wC, inv_inv] at h4
    rw [map_smul]
    have h5 : pr M (rt cs i) u₀ = 0 := h4
    rw [h5, smul_zero]
  · rw [map_smul, map_sum, Finset.sum_congr rfl fun g hg => by rw [hcomm g hg, hu, hfζ g hg], Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard, one_smul]

end Plane

end BLT

end

section

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

set_option linter.unusedSimpArgs false

namespace BLT

open Topology Filter Set

open F16 CLCHART CLHALF CLFOLDOPP EVEN PLN

section Plane2

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ}

variable {a b : B → ℝ} {α β : (B → ℝ) →ₗ[ℝ] ℝ} {s t : ℝ}

/-- the derivative of `Q` at `z₀` meets the real vectors `ζ` of the plane, if the value has a good position -/
theorem dsurj₀ (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) {z : ℂ × ℂ} (hg : Gn cs a b z)
    (hpos : (∃ η : B → ℝ, Q (io a b z) = rc η) ∨ ∀ i, ¬ (lr M (rt cs i) a = 0 ∧ lr M (rt cs i) b = 0) → lr M (rt cs i) (re (Q (io a b z))) ≠ 0)
    {ζ : B → ℝ} (hζ : ∀ i, lr M (rt cs i) a = 0 → lr M (rt cs i) b = 0 → lr M (rt cs i) ζ = 0) : ∃ u, fderiv ℂ Q (io a b z) u = rc ζ := by
  haveI : Finite (W × B) := inferInstance
  obtain ⟨Z, hZ, G, S, hcl, hG⟩ := cover hQ hC (io a b z)
  obtain ⟨ho, hc, hne, -⟩ := hC Z hZ
  set z₀ := io a b z with hz₀
  set w₀ := Q z₀ with hw₀
  have hη : re w₀ ∈ closure (Kc Q Z) := by rw [tk_cl] at hcl; exact hcl
  obtain ⟨δ, hδ, hf⟩ : ∃ δ > 0, ∀ v ∈ frontier (Kc Q Z), ‖v - re w₀‖ < δ → ∃ i, lr M (rt cs i) a = 0 ∧ lr M (rt cs i) b = 0 ∧ lr M (rt cs i) v = 0 := by
    rcases hpos with ⟨η, hη'⟩ | hpos
    · have e : rc (re w₀) = w₀ := by rw [hη', re_rc]
      have h1 : ContinuousWithinAt (fun v => G (rc v)) (closure (Kc Q Z)) (re w₀) := by
        have h2 : ContinuousWithinAt G (closure (TK (Kc Q Z))) (rc (re w₀)) := by rw [e]; exact S.cont w₀ hcl
        exact h2.comp (f := rc) rc_cont.continuousWithinAt fun v hv => by rw [tk_cl]; exact hv
      have h3 : ∀ᶠ v in 𝓝[closure (Kc Q Z)] (re w₀), ∀ i, pr M (rt cs i) (G (rc v)) = 0 → lr M (rt cs i) a = 0 ∧ lr M (rt cs i) b = 0 := by
        rw [eventually_all]
        intro i
        by_cases hi : pr M (rt cs i) z₀ = 0
        · exact Eventually.of_forall fun v _ => hg i hi
        · have h4 : Tendsto (fun v => pr M (rt cs i) (G (rc v))) (𝓝[closure (Kc Q Z)] (re w₀)) (𝓝 (pr M (rt cs i) z₀)) := by
            have := ((pr M (rt cs i)).continuous.tendsto _).comp h1.tendsto
            rw [e, hG] at this; exact this
          exact (h4.eventually_ne hi).mono fun v h h' => absurd h' h
      obtain ⟨δ, hδ, h5⟩ := Metric.mem_nhdsWithin_iff.1 h3
      refine ⟨δ, hδ, fun v hv hv' => ?_⟩
      obtain ⟨i, i1, i2⟩ := S.mirror hQ hv
      have := h5 ⟨mem_ball_iff_norm.2 hv', frontier_subset_closure hv⟩ i i1
      exact ⟨i, this.1, this.2, i2⟩
    · have h3 : ∀ᶠ v in 𝓝 (re w₀), ∀ i, lr M (rt cs i) v = 0 → lr M (rt cs i) a = 0 ∧ lr M (rt cs i) b = 0 := by
        rw [eventually_all]
        intro i
        by_cases hi : lr M (rt cs i) a = 0 ∧ lr M (rt cs i) b = 0
        · exact Eventually.of_forall fun v _ => hi
        · have h4 : Continuous (lr M (rt cs i)) := LinearMap.continuous_of_finiteDimensional _
          exact (h4.continuousAt.eventually_ne (hpos i hi)).mono fun v h h' => absurd h' h
      obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff.1 h3
      refine ⟨δ, hδ, fun v hv hv' => ?_⟩
      obtain ⟨i, i1, i2⟩ := S.mirror hQ hv
      have := h5 (by rw [dist_eq_norm]; exact hv') i i2
      exact ⟨i, this.1, this.2, i2⟩
  set r := δ / 2 / (‖ζ‖ + 1) with hr
  have hr0 : 0 < r := by positivity
  have hline : ∀ x ∈ Ioo (-r) r, re w₀ + x • ζ ∈ closure (Kc Q Z) := fun x hx => by
    refine near_flat (cs := cs) (a := a) (b := b) ho hc hη hδ hf (fun i i1 i2 => by rw [map_smul, hζ i i1 i2, smul_zero]) ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |x| < r := abs_lt.2 hx
    have h2 : r * (‖ζ‖ + 1) = δ / 2 := by rw [hr]; field_simp
    nlinarith [norm_nonneg ζ, abs_nonneg x]
  have hD : ∀ j, DifferentiableAt ℂ (fun x : ℂ => G (w₀ + x • rc ζ) j) 0 := fun j => by
    have h1 := holo ho hc hne (φ := fun w => G w j) ((continuous_apply j).comp_continuousOn S.cont) (fun w hw => by
      exact differentiableAt_pi.1 (S.inn w hw).1.differentiableAt j) (w₀ := w₀) (ζ := ζ) isOpen_Ioo hline
    exact (h1 0 (by simpa using hr0)).differentiableAt ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds (by simpa using hr0))
  have hγ : DifferentiableAt ℂ (fun x : ℂ => G (w₀ + x • rc ζ)) 0 := differentiableAt_pi.2 hD
  have h0 : G (w₀ + (0 : ℂ) • rc ζ) = z₀ := by rw [zero_smul, add_zero, hG]
  have h1 : HasFDerivAt Q (fderiv ℂ Q z₀) (G (w₀ + (0 : ℂ) • rc ζ)) := by rw [h0]; exact (hQ.ana z₀).differentiableAt.hasFDerivAt
  have h2 := h1.comp_hasDerivAt (0 : ℂ) hγ.hasDerivAt
  have h3 : (Q ∘ fun x : ℂ => G (w₀ + x • rc ζ)) =ᶠ[𝓝 0] fun x => w₀ + x • rc ζ := by
    have : {x : ℂ | x.re ∈ Ioo (-r) r} ∈ 𝓝 (0 : ℂ) := (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds (by simpa using hr0)
    filter_upwards [this] with x hx
    refine S.val hQ _ ?_
    rw [tk_cl, mem_tk, re_add, re_smul_rc]; exact hline _ hx
  have h4 : HasDerivAt (fun x : ℂ => w₀ + x • rc ζ) (rc ζ) 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (rc ζ)).const_add w₀
  exact ⟨_, (h2.congr_of_eventuallyEq h3.symm).unique h4⟩

/-- the derivative of a homogeneous map -/
theorem d_hom (hQ : IsQ cs χ m Q) (c : ℂ) (x u : B → ℂ) : fderiv ℂ Q (c • x) (c • u) = c ^ deg χ m • fderiv ℂ Q x u := by
  have h1 : (fun x => Q (c • x)) = fun x => c ^ deg χ m • Q x := funext fun x => hQ.hom c x
  have d1 : HasFDerivAt (fun x => Q (c • x)) ((fderiv ℂ Q (c • x)).comp (c • ContinuousLinearMap.id ℂ (B → ℂ))) x := by
    have h2 : HasFDerivAt Q (fderiv ℂ Q (c • x)) (c • x) := (hQ.ana _).differentiableAt.hasFDerivAt
    exact h2.comp x ((hasFDerivAt_id x).const_smul c)
  have d2 : HasFDerivAt (fun x => c ^ deg χ m • Q x) (c ^ deg χ m • fderiv ℂ Q x) x := ((hQ.ana x).differentiableAt.hasFDerivAt (x := x)).const_smul (c ^ deg χ m)
  rw [h1] at d1
  simpa using congrArg (fun T : (B → ℂ) →L[ℂ] (B → ℂ) => T u) (d1.unique d2)

/-- **the derivative on the plane**: at a point of the plane that is on no other mirror, `dQ` maps the plane onto itself -/
theorem Pl.dsurj (hp : Pl cs a b α β) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) {z : ℂ × ℂ} (hz : z ≠ 0) (hg : Gn cs a b z) {ζ : B → ℝ} (hspan : ∃ x y : ℝ, ζ = x • a + y • b) :
    ∃ ξ : ℂ × ℂ, fderiv ℂ Q (io a b z) (io a b ξ) = rc ζ := by
  haveI : Finite (W × B) := inferInstance
  have hζ : ∀ i, lr M (rt cs i) a = 0 → lr M (rt cs i) b = 0 → lr M (rt cs i) ζ = 0 := fun i i1 i2 => by
    obtain ⟨x, y, rfl⟩ := hspan; rw [map_add, map_smul, map_smul, i1, i2]; simp
  set w := Q (io a b z) with hw
  have hw0 : w ≠ 0 := fun h => hz (hp.inj (by rw [(homA hQ hC 0).zero _ h]; simp [io]))
  have hwp := hp.stab hQ z
  rw [← hw] at hwp
  set p := cl α w with hpd
  set q := cl β w with hqd
  obtain ⟨μ, hμ, hpos⟩ : ∃ μ : ℂ, μ ≠ 0 ∧ ((∃ η : B → ℝ, μ • w = rc η) ∨ ∀ i, ¬ (lr M (rt cs i) a = 0 ∧ lr M (rt cs i) b = 0) → lr M (rt cs i) (re (μ • w)) ≠ 0) := by
    by_cases hA : ∃ i, ¬ (lr M (rt cs i) a = 0 ∧ lr M (rt cs i) b = 0) ∧ pr M (rt cs i) w = 0
    · obtain ⟨i, hi, h0⟩ := hA
      rw [hwp, pr_io] at h0
      dsimp only at h0
      set x := lr M (rt cs i) a
      set y := lr M (rt cs i) b
      by_cases hy : y = 0
      · have hx : x ≠ 0 := fun h => hi ⟨h, hy⟩
        have hp0 : p = 0 := by rw [hy] at h0; simpa [hx] using h0
        have hq0 : q ≠ 0 := fun h => hw0 (by rw [hwp, hp0, h]; simp [io])
        refine ⟨q⁻¹, inv_ne_zero hq0, Or.inl ⟨b, ?_⟩⟩
        rw [hwp, hp0, io]; simp [smul_smul, inv_mul_cancel₀ hq0]
      · have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy
        have hq0 : q = ((-(x / y) : ℝ) : ℂ) * p := by push_cast; field_simp; linear_combination h0
        have hp0 : p ≠ 0 := fun h => hw0 (by rw [hwp, hq0, h]; simp [io])
        refine ⟨p⁻¹, inv_ne_zero hp0, Or.inl ⟨a + (-(x / y)) • b, ?_⟩⟩
        rw [hwp, hq0, io, rc_add, rc_sm, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hp0, one_smul]
        congr 2; field_simp
    · push Not at hA
      have hfin : (⋃ i : W × B, {x : ℝ | pr M (rt cs i) w ≠ 0 ∧ (pr M (rt cs i) w).re = x * (pr M (rt cs i) w).im}).Finite := by
        refine finite_iUnion fun i => Set.Subsingleton.finite fun x hx y hy => ?_
        by_contra hne
        have h1 : (x - y) * (pr M (rt cs i) w).im = 0 := by linear_combination hy.2 - hx.2
        have h2 := (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hne)
        exact hx.1 (Complex.ext (by rw [hx.2, h2, mul_zero]; rfl) h2)
      obtain ⟨x, hx⟩ := hfin.infinite_compl.nonempty
      refine ⟨1 + x * Complex.I, fun h => by have := congrArg Complex.re h; simp at this, Or.inr fun i hi h => hx (mem_iUnion.2 ⟨i, hA i (fun h1 h2 => hi ⟨h1, h2⟩), ?_⟩)⟩
      rw [← pr_re, map_smul, smul_eq_mul] at h
      simp at h; linarith
  have hd0 : deg χ m ≠ 0 := Nat.one_le_iff_ne_zero.1 deg_pos
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq μ (Nat.pos_of_ne_zero hd0)
  have hl0 : l ≠ 0 := fun h => hμ (by rw [← hl, h, zero_pow hd0])
  have hlw : Q (io a b (l • z)) = μ • w := by rw [io_smul, hQ.hom, hl]
  have hg' : Gn cs a b (l • z) := fun i hi => hg i (by
    rw [io_smul, map_smul, smul_eq_mul] at hi; exact (mul_eq_zero.1 hi).resolve_left hl0)
  obtain ⟨u, hu⟩ := dsurj₀ hQ hC hg' (by rw [hlw]; exact hpos) hζ
  obtain ⟨u', hu1, hu2⟩ := average hQ hζ hspan hu
  have hu3 := hp.flatC hu1
  refine ⟨(μ * l⁻¹) • (cl α u', cl β u'), ?_⟩
  rw [io_smul, ← hu3, map_smul]
  have h5 := d_hom hQ l (io a b z) (l⁻¹ • u')
  rw [smul_smul, mul_inv_cancel₀ hl0, one_smul, ← io_smul, hu2, hl, map_smul, smul_smul] at h5
  exact h5.symm

theorem io_conj (z : ℂ × ℂ) : io a b ((starRingEnd ℂ) z.1, (starRingEnd ℂ) z.2) = fun i => (starRingEnd ℂ) (io a b z i) := funext fun j => by simp [io, rc]

theorem cl_conj (α : (B → ℝ) →ₗ[ℝ] ℝ) (w : B → ℂ) : cl α (fun i => (starRingEnd ℂ) (w i)) = (starRingEnd ℂ) (cl α w) := by simp [cl_ap, map_sum]

theorem Pl.pmap_ana (hQ : IsQ cs χ m Q) (z : ℂ × ℂ) : AnalyticAt ℂ (pmap Q a b α β s t) z := by
  have h1 : AnalyticAt ℂ (io a b) z := by unfold io; exact (analyticAt_fst.smul analyticAt_const).add (analyticAt_snd.smul analyticAt_const)
  have h2 : AnalyticAt ℂ (fun z => Q (io a b z)) z := (hQ.ana _).comp h1
  exact (analyticAt_const.mul (((cl α).analyticAt _).comp h2)).prod (analyticAt_const.mul (((cl β).analyticAt _).comp h2))

/-- **the regular points of the plane map**: each point not zero and on no other mirror -/
theorem Pl.lh (hp : Pl cs a b α β) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hs : s ≠ 0) (ht : t ≠ 0) {z : ℂ × ℂ} (hz0 : z ≠ 0) (hg : Gn cs a b z) : z ∈ Lh (pmap Q a b α β s t) := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
  have hda := (Pl.pmap_ana (a := a) (b := b) (α := α) (β := β) (s := s) (t := t) hQ z).hasStrictFDerivAt
  set D := fderiv ℂ (pmap Q a b α β s t) z with hD
  have hDv : ∀ ξ, D ξ = ((s : ℂ)⁻¹ * cl α (fderiv ℂ Q (io a b z) (io a b ξ)), (t : ℂ)⁻¹ * cl β (fderiv ℂ Q (io a b z) (io a b ξ))) := by
    intro ξ
    let J : (ℂ × ℂ) →L[ℂ] (B → ℂ) := (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (rc a) + (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight (rc b)
    have hJ : ∀ z, J z = io a b z := fun z => rfl
    have d1 : HasFDerivAt (fun z => Q (J z)) ((fderiv ℂ Q (J z)).comp J) z := ((hQ.ana _).differentiableAt.hasFDerivAt (x := J z)).comp z J.hasFDerivAt
    have d2 := (((cl α).hasFDerivAt.comp z d1).const_mul (s : ℂ)⁻¹).prodMk (((cl β).hasFDerivAt.comp z d1).const_mul (t : ℂ)⁻¹)
    have d3 := hda.hasFDerivAt.unique d2
    rw [d3]; rfl
  obtain ⟨ξ₁, k1⟩ := hp.dsurj hQ hC hz0 hg (ζ := a) ⟨1, 0, by simp⟩
  obtain ⟨ξ₂, k2⟩ := hp.dsurj hQ hC hz0 hg (ζ := b) ⟨0, 1, by simp⟩
  have hsur : Function.Surjective (D : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)) := fun y => by
    refine ⟨((s : ℂ) * y.1) • ξ₁ + ((t : ℂ) * y.2) • ξ₂, ?_⟩
    show D _ = _
    rw [map_add, map_smul, map_smul, hDv, hDv, k1, k2, cl_rc, cl_rc, cl_rc, cl_rc, hp.aa, hp.ab, hp.ba, hp.bb]
    refine Prod.ext ?_ ?_
    · simp; field_simp
    · simp; field_simp
  have hbij : Function.Bijective (D : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)) := ⟨LinearMap.injective_iff_surjective.2 hsur, hsur⟩
  let e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) := (LinearEquiv.ofBijective (D : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)) hbij).toContinuousLinearEquiv
  have he : (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) = D := by ext x <;> rfl
  rw [← he] at hda
  exact ⟨hda.toOpenPartialHomeomorph _, fun y => rfl, hda.mem_toOpenPartialHomeomorph_source⟩

/-- **the plane map of `Q`** -/
theorem Pl.pm (hp : Pl cs a b α β) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hs : s ≠ 0) (ht : t ≠ 0) : PM (pmap Q a b α β s t) (deg χ m) := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
  have hd0 : deg χ m ≠ 0 := Nat.one_le_iff_ne_zero.1 deg_pos
  refine ⟨continuous_iff_continuousAt.2 fun z => (Pl.pmap_ana hQ z).continuousAt, fun c z => ?_, fun z hz => ?_, fun y _ => ?_, fun z => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz hv => ?_⟩
  · simp only [pmap]; rw [io_smul, hQ.hom, map_smul, map_smul]
    exact Prod.ext (by simp; ring) (by simp; ring)
  · rw [hp.pmap_eq hQ hs ht] at hz
    refine hp.inj ?_
    have h0 := (homA hQ hC 0).zero (io a b z) (by rw [hz]; simp [io])
    rw [h0]; simp [io]
  · refine ((fib_fin hQ hC (io a b ((s : ℂ) * y.1, (t : ℂ) * y.2))).preimage hp.inj.injOn).subset fun z hz => ?_
    exact (hp.pmap_eq hQ hs ht z y).1 hz
  · simp only [pmap]
    rw [io_conj, hQ.real, cl_conj, cl_conj]
    simp
  · simp only [pmap]
    have h : ∀ i, lr M (rt cs i) b = 0 → pr M (rt cs i) (Q (io a b z)) = 0 := fun i hi => mir hQ i (by rw [pr_io, hz, hi]; simp)
    rw [cl_re, hp.lb _ fun i hi => ((pr_zero _ _).1 (h i hi)).1, hp.lb _ fun i hi => ((pr_zero _ _).1 (h i hi)).2]; simp
  · simp only [pmap]
    have h : ∀ i, lr M (rt cs i) a = 0 → pr M (rt cs i) (Q (io a b z)) = 0 := fun i hi => mir hQ i (by rw [pr_io, hz, hi]; simp)
    rw [cl_re, hp.la _ fun i hi => ((pr_zero _ _).1 (h i hi)).1, hp.la _ fun i hi => ((pr_zero _ _).1 (h i hi)).2]; simp
  · exact hp.lh hQ hC hs ht (fun h => hz (by rw [h]; rfl)) (hp.gn hz hv)

theorem Pl.an (hQ : IsQ cs χ m Q) : An (pmap Q a b α β s t) := fun w => by
  have h1 : AnalyticAt ℂ (fun w : ℂ => pmap Q a b α β s t (1, w)) w := (Pl.pmap_ana hQ (1, w)).comp (analyticAt_const.prod analyticAt_id)
  exact ⟨analyticAt_fst.comp h1, analyticAt_snd.comp h1⟩

end Plane2

end BLT

end

section

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

set_option linter.unusedSimpArgs false

namespace BLT

open Topology Filter Set

open F16 CLCHART CLHALF CLFOLDOPP EVEN PLN

section Near

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ}

/-- the complex coordinate number `l` in a real basis -/
noncomputable def cc (e : Module.Basis B ℝ (B → ℝ)) (l : B) : (B → ℂ) →L[ℂ] ℂ := cl (e.coord l)

variable {e e' : Module.Basis B ℝ (B → ℝ)}

theorem cc_rc (l : B) (v : B → ℝ) : cc e l (rc v) = (e.coord l v : ℂ) := cl_rc _ _

theorem cc_sum (w : B → ℂ) : w = ∑ l, cc e l w • rc (e l) := by
  have h1 : ∀ v : B → ℝ, rc v = ∑ l, (e.coord l v : ℂ) • rc (e l) := fun v => by
    conv_lhs => rw [← e.sum_repr v]
    funext j
    simp [rc, Finset.sum_apply]
  have h2 : ∀ l, cc e l w = (e.coord l (re w) : ℂ) + Complex.I * (e.coord l (im w) : ℂ) := fun l => cl_re _ _
  conv_lhs => rw [re_im w, h1 (re w), h1 (im w), Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h2, add_smul, smul_smul]

theorem co_self (i j : B) : e.coord j (e i) = if i = j then 1 else 0 := by rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

theorem co_cont (l : B) : Continuous (e.coord l) := LinearMap.continuous_of_finiteDimensional _

/-- the cell `Z` with the section `G` is near the vector `e i` the cone on the basis `e` -/
structure Nr (cs : CoxeterSystem M W) (Q : (B → ℂ) → B → ℂ) (e : Module.Basis B ℝ (B → ℝ)) (i : B) (Z : Set (B → ℂ)) (G : (B → ℂ) → B → ℂ) : Prop where
  S : Sct cs Q Z G
  ho : IsOpen (Kc Q Z)
  hc : Convex ℝ (Kc Q Z)
  hne : (Kc Q Z).Nonempty
  near : ∃ ε > 0, ∀ u, ‖u - e i‖ < ε → (u ∈ Kc Q Z ↔ ∀ k, 0 < e.coord k u)

variable {i k l : B} {Z Z' : Set (B → ℂ)} {G G' : (B → ℂ) → B → ℂ}

theorem Nr.cls (N : Nr cs Q e i Z G) : ∃ ε > 0, (∀ u, ‖u - e i‖ < ε → (u ∈ Kc Q Z ↔ ∀ k, 0 < e.coord k u)) ∧ ∀ η, ‖η - e i‖ < ε → (∀ j, 0 ≤ e.coord j η) → η ∈ closure (Kc Q Z) ∧ ∀ l, e.coord l η = 0 → η ∈ frontier (Kc Q Z) := by
  obtain ⟨ε, hε, h⟩ := N.near
  refine ⟨ε, hε, h, fun η h1 h2 => ?_⟩
  have h3 : η ∈ closure (Kc Q Z) := by
    let σ : B → ℝ := ∑ j, e j
    have hσ : ∀ j, e.coord j σ = 1 := fun j => by simp only [σ, map_sum, co_self]; simp
    have h4 : Tendsto (fun t : ℝ => η + t • σ) (𝓝[>] 0) (𝓝 η) := by
      have : Continuous fun t : ℝ => η + t • σ := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    refine mem_closure_of_tendsto h4 ?_
    have h5 : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖η + t • σ - e i‖ < ε := ((h4.sub_const (e i)).norm).eventually (Iio_mem_nhds h1)
    filter_upwards [h5, self_mem_nhdsWithin] with t a1 a2
    refine (h _ a1).2 fun j => ?_
    rw [map_add, map_smul, hσ, smul_eq_mul, mul_one]
    have : (0 : ℝ) < t := a2
    linarith [h2 j]
  refine ⟨h3, fun l hl => ?_⟩
  rw [N.ho.frontier_eq]
  exact ⟨h3, fun h4 => ((h _ h1).1 h4 l).ne' hl⟩

/-- the projection along `e l` -/
theorem prj (e : Module.Basis B ℝ (B → ℝ)) (l : B) : ∃ p : (B → ℝ) →ₗ[ℝ] (B → ℝ), ∀ v, p v = v - e.coord l v • e l :=
  ⟨LinearMap.id - (e.coord l).smulRight (e l), fun v => by simp⟩

/-- **THE WALLS ARE MIRRORS**: the wall `l ≠ i` of the cell near `e i` is a mirror, and the section maps it into the complex mirror -/
theorem Nr.mirr (hQ : IsQ cs χ m Q) (N : Nr cs Q e i Z G) (hl : l ≠ i) : (∃ (μ : W × B) (ρ : ℝ), ρ ≠ 0 ∧ ∀ v, lr M (rt cs μ) v = ρ * e.coord l v) ∧
    ∃ ε > 0, ∀ η, ‖η - e i‖ < ε → (∀ j, 0 ≤ e.coord j η) → e.coord l η = 0 → cc e l (G (rc η)) = 0 := by
  classical
  obtain ⟨ε, hε, -, h⟩ := N.cls
  obtain ⟨p, hp⟩ := prj e l
  have hpl : ∀ v, e.coord l (p v) = 0 := fun v => by rw [hp, map_sub, map_smul, co_self]; simp
  have hpj : ∀ v j, j ≠ l → e.coord j (p v) = e.coord j v := fun v j hj => by rw [hp, map_sub, map_smul, co_self]; simp [hj.symm]
  haveI : Finite (W × B) := inferInstance
  obtain ⟨ξ₀, hξ0, hξ1⟩ := avoid (ι := {μ : W × B // (lr M (rt cs μ)).comp p ≠ 0}) (fun μ => (lr M (rt cs μ.1)).comp p) (fun μ => μ.2) (U := {v | ∀ j, 0 < e.coord j v})
    (by simp only [setOf_forall]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (co_cont j)) ⟨∑ j, e j, fun j => by simp only [map_sum, co_self]; simp⟩
  set ξ := p ξ₀ with hξ
  have key : ∀ η, ‖η - e i‖ < ε → (∀ j, 0 ≤ e.coord j η) → e.coord l η = 0 → (∃ (μ : W × B) (ρ : ℝ), ρ ≠ 0 ∧ ∀ v, lr M (rt cs μ) v = ρ * e.coord l v) ∧ cc e l (G (rc η)) = 0 := by
    intro η h1 h2 h3
    have t1 : Tendsto (fun t : ℝ => η + t • ξ) (𝓝[>] 0) (𝓝 η) := by
      have : Continuous fun t : ℝ => η + t • ξ := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have t2 : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖η + t • ξ - e i‖ < ε := ((t1.sub_const (e i)).norm).eventually (Iio_mem_nhds h1)
    have t3 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ μ : W × B, (lr M (rt cs μ)).comp p ≠ 0 → lr M (rt cs μ) (η + t • ξ) ≠ 0 := by
      rw [eventually_all]
      intro μ
      by_cases hμ : (lr M (rt cs μ)).comp p = 0
      · exact Eventually.of_forall fun t h => absurd hμ h
      have h4 : lr M (rt cs μ) ξ ≠ 0 := hξ1 ⟨μ, hμ⟩
      by_cases h5 : lr M (rt cs μ) η = 0
      · filter_upwards [self_mem_nhdsWithin] with t ht _
        rw [map_add, h5, zero_add, map_smul]
        exact mul_ne_zero (ne_of_gt ht) h4
      · have h6 : Continuous (lr M (rt cs μ)) := LinearMap.continuous_of_finiteDimensional _
        exact (((h6.tendsto η).comp t1).eventually_ne h5).mono fun t h _ => h
    have hcl : ∀ᶠ t : ℝ in 𝓝[>] 0, η + t • ξ ∈ closure (Kc Q Z) ∧ ∃ (μ : W × B) (ρ : ℝ), ρ ≠ 0 ∧ (∀ v, lr M (rt cs μ) v = ρ * e.coord l v) ∧ cc e l (G (rc (η + t • ξ))) = 0 := by
      filter_upwards [t2, t3, self_mem_nhdsWithin] with t a1 a2 a3
      have a3' : (0 : ℝ) < t := a3
      have a5 : e.coord l (η + t • ξ) = 0 := by rw [map_add, h3, map_smul, hpl]; simp
      have a4 : ∀ j, 0 ≤ e.coord j (η + t • ξ) := fun j => by
        by_cases hj : j = l
        · rw [hj, a5]
        · rw [map_add, map_smul, hpj _ _ hj, smul_eq_mul]
          have := hξ0 j
          have := h2 j
          positivity
      obtain ⟨b1, b2⟩ := h _ a1 a4
      obtain ⟨μ, c1, c2⟩ := N.S.mirror hQ (b2 l a5)
      have c3 : (lr M (rt cs μ)).comp p = 0 := by by_contra h; exact a2 μ h c2
      have c4 : ∀ v, lr M (rt cs μ) v = lr M (rt cs μ) (e l) * e.coord l v := fun v => by
        have := LinearMap.congr_fun c3 v
        rw [LinearMap.comp_apply, hp, map_sub, map_smul, smul_eq_mul] at this
        simp only [LinearMap.zero_apply] at this; linarith
      have c5 : lr M (rt cs μ) (e l) ≠ 0 := fun h => lr_ne (cs := cs) μ (LinearMap.ext fun v => by rw [c4, h]; simp)
      refine ⟨b1, μ, _, c5, c4, ?_⟩
      set w := G (rc (η + t • ξ)) with hw
      have c6 : cc e l w = (e.coord l (re w) : ℂ) + Complex.I * (e.coord l (im w) : ℂ) := cl_re _ _
      obtain ⟨d1, d2⟩ := (pr_zero _ _).1 c1
      rw [c4] at d1 d2
      rw [c6, (mul_eq_zero.1 d1).resolve_left c5, (mul_eq_zero.1 d2).resolve_left c5]; simp
    refine ⟨?_, ?_⟩
    · obtain ⟨t, -, μ, ρ, h4, h5, -⟩ := hcl.exists
      exact ⟨μ, ρ, h4, h5⟩
    · have c1 : ContinuousWithinAt G (closure (TK (Kc Q Z))) (rc η) := N.S.cont _ (by rw [tk_cl]; exact (h η h1 h2).1)
      have c2 : Tendsto (fun t : ℝ => rc (η + t • ξ)) (𝓝[>] 0) (𝓝[closure (TK (Kc Q Z))] rc η) :=
        tendsto_nhdsWithin_iff.2 ⟨(rc_cont.tendsto _).comp t1, hcl.mono fun t h => by rw [tk_cl]; exact h.1⟩
      have c3 := ((cc e l).continuous.tendsto _).comp (c1.tendsto.comp c2)
      refine tendsto_nhds_unique (c3.congr' ?_) tendsto_const_nhds
      exact hcl.mono fun t h => by obtain ⟨-, μ, ρ, -, -, h⟩ := h; exact h
  refine ⟨(key (e i) (by simpa using hε) (fun j => by rw [co_self]; split_ifs <;> norm_num) (by rw [co_self]; simp [hl.symm])).1, ε, hε, fun η h1 h2 h3 => (key η h1 h2 h3).2⟩

/-- a point near `e i` in the plane of `e i` and `e k` -/
noncomputable def pt (e : Module.Basis B ℝ (B → ℝ)) (i k : B) (w : ℂ) : B → ℂ := rc (e i) + w • rc (e k)

theorem re_pt (w : ℂ) : re (pt e i k w) = e i + w.re • e k := by unfold pt; rw [re_add, re_smul_rc, re_rc]

theorem pt_cont : Continuous (pt e i k) := by unfold pt; fun_prop

theorem pt_real (a : ℝ) : pt e i k a = rc (e i + a • e k) := by unfold pt; rw [rc_add, rc_sm]

theorem small (e : Module.Basis B ℝ (B → ℝ)) (i k : B) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ x : ℝ, |x| < δ → ‖e i + x • e k - e i‖ < ε := by
  refine ⟨ε / (‖e k‖ + 1), by positivity, fun x hx => ?_⟩
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  rw [lt_div_iff₀ (by positivity)] at hx
  nlinarith [abs_nonneg x]

theorem co_pt (hik : k ≠ i) {x : ℝ} (hx : 0 ≤ x) (j : B) : 0 ≤ e.coord j (e i + x • e k) := by
  rw [map_add, map_smul, co_self, co_self, smul_eq_mul]; split_ifs <;> simp [hx]; linarith

/-- **THE SECTION STAYS IN THE PLANE** -/
theorem Nr.plane (hQ : IsQ cs χ m Q) (N : Nr cs Q e i Z G) (hk : k ≠ i) : ∃ δ > 0, ∀ w : ℂ, 0 ≤ w.re → w.re < δ → pt e i k w ∈ closure (TK (Kc Q Z)) ∧ ∀ l, l ≠ i → l ≠ k → cc e l (G (pt e i k w)) = 0 := by
  classical
  obtain ⟨ε, hε, -, h⟩ := N.cls
  have h1 : ∀ l : B, ∃ ε > 0, l ≠ i → ∀ η, ‖η - e i‖ < ε → (∀ j, 0 ≤ e.coord j η) → e.coord l η = 0 → cc e l (G (rc η)) = 0 := fun l => by
    by_cases hl : l = i
    · exact ⟨1, one_pos, fun h => absurd hl h⟩
    · obtain ⟨-, ε', h1, h2⟩ := N.mirr hQ hl
      exact ⟨ε', h1, fun _ => h2⟩
  choose εf hεf h2 using h1
  obtain ⟨ε₀, h3, h4, h5⟩ : ∃ ε₀ > 0, ε₀ ≤ ε ∧ ∀ l, ε₀ ≤ εf l := by
    refine ⟨min ε (Finset.univ.inf' ⟨i, Finset.mem_univ _⟩ εf), lt_min hε ((Finset.lt_inf'_iff _).2 fun l _ => hεf l), min_le_left _ _, fun l => (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ l))⟩
  obtain ⟨δ, hδ, h6⟩ := small e i k h3
  have h7 : ∀ x : ℝ, 0 ≤ x → x < δ → e i + x • e k ∈ closure (Kc Q Z) := fun x hx hx' => (h _ ((h6 x (by rwa [abs_of_nonneg hx])).trans_le h4) (co_pt hk hx)).1
  have h8 : ∀ w : ℂ, 0 ≤ w.re → w.re < δ → pt e i k w ∈ closure (TK (Kc Q Z)) := fun w a1 a2 => by rw [tk_cl, mem_tk, re_pt]; exact h7 _ a1 a2
  refine ⟨δ, hδ, fun w a1 a2 => ⟨h8 w a1 a2, fun l l1 l2 => ?_⟩⟩
  have hin : ∀ w : ℂ, w.re ∈ Ioo 0 δ → cc e l (G (pt e i k w)) = 0 := by
    have d1 := holo N.ho N.hc N.hne (φ := fun w => cc e l (G w)) ((cc e l).continuous.comp_continuousOn N.S.cont) (fun w hw => ((cc e l).differentiableAt).comp w (N.S.inn w hw).1.differentiableAt)
      (w₀ := rc (e i)) (ζ := e k) (D := Ioo 0 δ) isOpen_Ioo (fun t ht => by rw [re_rc]; exact h7 t ht.1.le ht.2)
    refine strip_zero isOpen_Ioo (convex_Ioo _ _) d1 (t₀ := δ / 2) ⟨by linarith, by linarith⟩ ?_
    filter_upwards [Ioo_mem_nhds (show 0 < δ / 2 by linarith) (show δ / 2 < δ by linarith)] with t ht
    change cc e l (G (pt e i k t)) = 0
    rw [pt_real]
    refine h2 l l1 _ ((h6 t (by rw [abs_of_pos ht.1]; exact ht.2)).trans_le (h5 l)) (co_pt hk ht.1.le) ?_
    rw [map_add, map_smul, co_self, co_self]; simp [l1.symm, l2.symm]
  have c1 : ContinuousWithinAt G (closure (TK (Kc Q Z))) (pt e i k w) := N.S.cont _ (h8 w a1 a2)
  have t1 : Tendsto (fun t : ℝ => w + t) (𝓝[>] 0) (𝓝 w) := by
    have : Continuous fun t : ℝ => w + (t : ℂ) := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have t2 : ∀ᶠ t : ℝ in 𝓝[>] 0, (w + (t : ℂ)).re ∈ Ioo 0 δ := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < δ - w.re by linarith)] with t ht
    simp only [Complex.add_re, Complex.ofReal_re]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have c2 : Tendsto (fun t : ℝ => pt e i k (w + t)) (𝓝[>] 0) (𝓝[closure (TK (Kc Q Z))] pt e i k w) :=
    tendsto_nhdsWithin_iff.2 ⟨(pt_cont.tendsto _).comp t1, t2.mono fun t h => h8 _ h.1.le h.2⟩
  have c3 := ((cc e l).continuous.tendsto _).comp (c1.tendsto.comp c2)
  exact tendsto_nhds_unique (c3.congr' (t2.mono fun t h => hin _ h)) tendsto_const_nhds

/-- the coordinates after a change of one sign -/
theorem co_flip (h1 : ∀ j, j ≠ l → e' j = e j) (h2 : e' l = -e l) (v : B → ℝ) : e'.coord l v = -e.coord l v ∧ ∀ j, j ≠ l → e'.coord j v = e.coord j v := by
  have h3 : ∀ j, e'.coord j = if j = l then -e.coord j else e.coord j := fun j => by
    refine e.ext fun n => ?_
    by_cases hn : n = l
    · have : e n = -e' l := by rw [hn, h2, neg_neg]
      by_cases hj : j = l
      · subst hj; subst hn; rw [this, map_neg, co_self]; simp [co_self, ← this]
      · have e1 : e'.coord j (e n) = 0 := by rw [this, map_neg, co_self, ite_eq_right (Ne.symm hj), neg_zero]
        rw [e1, ite_eq_right hj, co_self]; exact Eq.symm <| ite_eq_right fun h : n = j => hj (h.symm.trans hn)
    · rw [← h1 n hn, co_self]
      by_cases hj : j = l
      · subst hj; simp [h1 n hn, co_self, hn]
      · rw [ite_eq_right hj, h1 n hn, co_self]
  exact ⟨by rw [h3 l, ite_eq_left rfl]; rfl, fun j hj => by rw [h3 j, ite_eq_right hj]⟩

theorem segc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) {η₀ η q : B → ℝ} {ε : ℝ} (a : ‖η₀ - q‖ < ε) (b : ‖η - q‖ < ε) : ‖η₀ + x • (η - η₀) - q‖ < ε := by
  have e1 : η₀ + x • (η - η₀) - q = (1 - x) • (η₀ - q) + x • (η - q) := by module
  rw [e1]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - x)]
  rcases h0.eq_or_lt with h | h
  · rw [← h]; simpa using a
  · nlinarith

/-- **THE HALF TURN KEEPS THE WALL**: `Z'` is the half turn of `Z` over the wall `l` at points near `e i`; then the two sections are equal at all points of the wall near `e i`, and at these points minus `i b (e l)` -/
theorem flip_keep (hQ : IsQ cs χ m Q) (N : Nr cs Q e i Z G) (N' : Nr cs Q e' i Z' G') (hl : l ≠ i) (h1 : ∀ j, j ≠ l → e' j = e j) (h2 : e' l = -e l)
    (hH : ∀ ε > 0, ∃ η, (∀ j, j ≠ l → 0 < e.coord j η) ∧ e.coord l η = 0 ∧ ‖η - e i‖ < ε ∧ Half cs Q Z Z' η (e l)) :
    ∃ ε > 0, ∀ η, ‖η - e i‖ < ε → (∀ j, 0 ≤ e.coord j η) → e.coord l η = 0 → ∀ b : ℝ, 0 ≤ b → b < ε → G (rc η + (-(b * Complex.I)) • rc (e l)) = G' (rc η + (-(b * Complex.I)) • rc (e l)) := by
  have cf := co_flip h1 h2
  obtain ⟨ε₁, p1, p2, p3⟩ := N.cls
  obtain ⟨ε₂, q1, q2, q3⟩ := N'.cls
  rw [h1 i hl.symm] at q2 q3
  obtain ⟨ε, hε, he1, he2⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ ε ≤ ε₂ := ⟨min ε₁ ε₂, lt_min p1 q1, min_le_left _ _, min_le_right _ _⟩
  have mem : ∀ η, ‖η - e i‖ < ε → (∀ j, 0 ≤ e.coord j η) → e.coord l η = 0 → ∀ w : ℂ, w.re = 0 → rc η + w • rc (e l) ∈ closure (TK (Kc Q Z)) ∧ rc η + w • rc (e l) ∈ closure (TK (Kc Q Z')) := by
    intro η a1 a2 a3 w hw
    have hr : re (rc η + w • rc (e l)) = η := by rw [re_add, re_smul_rc, re_rc, hw]; simp
    rw [tk_cl, tk_cl, mem_tk, mem_tk, hr]
    refine ⟨(p3 η (a1.trans_le he1) a2).1, (q3 η (a1.trans_le he2) fun j => ?_).1⟩
    by_cases hj : j = l
    · rw [hj, (cf η).1, a3, neg_zero]
    · rw [(cf η).2 j hj]; exact a2 j
  obtain ⟨η₀, b1, b2, b3, a₀, L, ha₀, hLc, hL⟩ := hH ε hε
  have b1' : ∀ j, 0 ≤ e.coord j η₀ := fun j => by
    by_cases hj : j = l
    · rw [hj, b2]
    · exact (b1 j hj).le
  obtain ⟨r, hr, hr'⟩ : ∃ r > 0, ∀ x : ℝ, |x| < r → ‖η₀ + x • e l - e i‖ < ε := by
    have hc : ContinuousAt (fun x : ℝ => ‖η₀ + x • e l - e i‖) 0 := by fun_prop
    have := hc.eventually (Iio_mem_nhds (by simpa using b3))
    obtain ⟨r, h1, h2⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨r, h1, fun x hx => h2 (by simpa using hx)⟩
  let s := min a₀ r
  have hs : 0 < s := lt_min ha₀ hr
  have mid : ∀ a : ℝ, 0 < a → a < s → G (rc η₀ + (-(a * Complex.I)) • rc (e l)) = L a (Real.pi / 2) ∧ G' (rc η₀ + (-(a * Complex.I)) • rc (e l)) = L a (Real.pi / 2) := by
    intro a ha has
    have ha1 : a ∈ Ioo 0 a₀ := ⟨ha, has.trans_le (min_le_left _ _)⟩
    obtain ⟨l0, l1, l2⟩ := hL a ha1
    have hpi := Real.pi_pos
    let q : ℝ → B → ℂ := fun θ => rc η₀ + ((a : ℂ) * Complex.exp (-(θ * Complex.I))) • rc (e l)
    have hqc : Continuous q := by simp only [q]; fun_prop
    have hqr : ∀ θ, re (q θ) = η₀ + (a * Real.cos θ) • e l := fun θ => by
      simp only [q]; rw [re_add, re_smul_rc, re_rc]; congr 2
      rw [Complex.re_ofReal_mul, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hq2 : q (Real.pi / 2) = rc η₀ + (-(a * Complex.I)) • rc (e l) := by
      simp only [q]; congr 2
      rw [show -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; push_cast; ring
    have hnr : ∀ θ : ℝ, ‖η₀ + (a * Real.cos θ) • e l - e i‖ < ε := fun θ => hr' _ (by
      rw [abs_mul, abs_of_pos ha]
      calc a * |Real.cos θ| ≤ a * 1 := by gcongr; exact Real.abs_cos_le_one θ
        _ < r := by rw [mul_one]; exact has.trans_le (min_le_right _ _))
    have hLa : ContinuousOn (L a) (Icc 0 Real.pi) := hLc.comp (f := fun θ : ℝ => (a, θ)) (by fun_prop) fun θ hθ => ⟨ha1, hθ⟩
    have hcm : ∀ θ : ℝ, 0 ≤ Real.cos θ → q θ ∈ closure (TK (Kc Q Z)) := fun θ hθ => by
      rw [tk_cl, mem_tk, hqr]
      refine (p3 _ ((hnr θ).trans_le he1) fun j => ?_).1
      rw [map_add, map_smul, co_self, smul_eq_mul]
      have := b1' j
      split_ifs <;> positivity
    have hcm' : ∀ θ : ℝ, Real.cos θ ≤ 0 → q θ ∈ closure (TK (Kc Q Z')) := fun θ hθ => by
      rw [tk_cl, mem_tk, hqr]
      refine (q3 _ ((hnr θ).trans_le he2) fun j => ?_).1
      by_cases hj : j = l
      · rw [hj, (cf _).1, map_add, map_smul, co_self, b2]; simp; exact mul_nonpos_of_nonneg_of_nonpos ha.le hθ
      · rw [(cf _).2 j hj, map_add, map_smul, co_self]; simp [Ne.symm hj]; exact b1' j
    constructor
    · have h3 := lift_uniq Q (S := Icc 0 (Real.pi / 2)) isPreconnected_Icc (f := L a) (g := fun θ => G (q θ)) (hLa.mono (Icc_subset_Icc le_rfl (by linarith)))
        (N.S.cont.comp hqc.continuousOn fun θ hθ => hcm θ (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩)) (fun θ hθ => lh_rg hQ (l2 θ ⟨hθ.1, by linarith [hθ.2]⟩).1)
        (fun θ hθ => by rw [(l2 θ ⟨hθ.1, by linarith [hθ.2]⟩).2, N.S.val hQ _ (hcm θ (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩))])
        (x₀ := 0) ⟨le_rfl, by linarith⟩ (by
          have h4 := N.S.sec _ l0
          rw [(l2 0 ⟨le_rfl, hpi.le⟩).2] at h4; exact h4.symm) (Real.pi / 2) ⟨by linarith, le_rfl⟩
      rw [h3, hq2]
    · have hcn : ∀ θ ∈ Icc (Real.pi / 2) Real.pi, Real.cos θ ≤ 0 := fun θ hθ => Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2])
      have h3 := lift_uniq Q (S := Icc (Real.pi / 2) Real.pi) isPreconnected_Icc (f := L a) (g := fun θ => G' (q θ)) (hLa.mono (Icc_subset_Icc (by linarith) le_rfl))
        (N'.S.cont.comp hqc.continuousOn fun θ hθ => hcm' θ (hcn θ hθ)) (fun θ hθ => lh_rg hQ (l2 θ ⟨by linarith [hθ.1], hθ.2⟩).1)
        (fun θ hθ => by rw [(l2 θ ⟨by linarith [hθ.1], hθ.2⟩).2, N'.S.val hQ _ (hcm' θ (hcn θ hθ))])
        (x₀ := Real.pi) ⟨by linarith, le_rfl⟩ (by
          have h4 := N'.S.sec _ l1
          rw [(l2 Real.pi ⟨hpi.le, le_rfl⟩).2] at h4; exact h4.symm) (Real.pi / 2) ⟨le_rfl, by linarith⟩
      rw [h3, hq2]
  have pos : ∀ η, ‖η - e i‖ < ε → (∀ j, 0 ≤ e.coord j η) → e.coord l η = 0 → ∀ b : ℝ, 0 < b → b < s → G (rc η + (-(b * Complex.I)) • rc (e l)) = G' (rc η + (-(b * Complex.I)) • rc (e l)) := by
    intro η a1 a2 a3 b hb hbs
    set β : ℂ := -(b * Complex.I) with hβ
    have hβr : β.re = 0 := by simp [hβ]
    set ζ := η - η₀ with hζ
    have seg : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ‖η₀ + x • ζ - e i‖ < ε ∧ (∀ j, 0 ≤ e.coord j (η₀ + x • ζ)) ∧ e.coord l (η₀ + x • ζ) = 0 := fun x x0 x1 => by
      refine ⟨segc x0 x1 b3 a1, fun j => ?_, by rw [map_add, map_smul, hζ, map_sub, a3, b2]; simp⟩
      rw [map_add, map_smul, hζ, map_sub, smul_eq_mul]
      nlinarith [mul_nonneg x0 (a2 j), mul_nonneg (sub_nonneg.2 x1) (b1' j)]
    let w₀ : B → ℂ := rc η₀ + β • rc (e l)
    have hwx : ∀ x : ℝ, w₀ + (x : ℂ) • rc ζ = rc (η₀ + x • ζ) + β • rc (e l) := fun x => by simp only [w₀]; rw [rc_add, rc_sm]; abel
    have mx : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → w₀ + (x : ℂ) • rc ζ ∈ closure (TK (Kc Q Z)) ∧ w₀ + (x : ℂ) • rc ζ ∈ closure (TK (Kc Q Z')) := fun x x0 x1 => by
      obtain ⟨s1, s2, s3⟩ := seg x x0 x1
      rw [hwx]; exact mem _ s1 s2 s3 β hβr
    obtain ⟨m1, m2⟩ := mid b hb hbs
    have cn : Continuous fun x : ℝ => w₀ + (x : ℂ) • rc ζ := by fun_prop
    have loc : ∀ᶠ x : ℝ in 𝓝[Icc 0 1] 0, G (w₀ + (x : ℂ) • rc ζ) = G' (w₀ + (x : ℂ) • rc ζ) := by
      have hrg : L b (Real.pi / 2) ∈ Lh Q := lh_rg hQ ((hL b ⟨hb, hbs.trans_le (min_le_left _ _)⟩).2.2 _ ⟨by positivity, by linarith [Real.pi_pos]⟩).1
      obtain ⟨U, hU, hUi⟩ := lh_inj hrg
      have e0 : w₀ + ((0 : ℝ) : ℂ) • rc ζ = w₀ := by simp
      have t : ∀ {Z₁ : Set (B → ℂ)} {G₁ : (B → ℂ) → B → ℂ}, ContinuousOn G₁ (closure (TK (Kc Q Z₁))) → (∀ x : ℝ, 0 ≤ x → x ≤ 1 → w₀ + (x : ℂ) • rc ζ ∈ closure (TK (Kc Q Z₁))) → G₁ w₀ = L b (Real.pi / 2) →
          ∀ᶠ x : ℝ in 𝓝[Icc 0 1] 0, G₁ (w₀ + (x : ℂ) • rc ζ) ∈ U := fun hG hm h0 => by
        have h3 : ContinuousWithinAt (fun x : ℝ => _) (Icc 0 1) 0 := (hG.comp cn.continuousOn fun x (hx : x ∈ Icc (0 : ℝ) 1) => hm x hx.1 hx.2) 0 ⟨le_rfl, zero_le_one⟩
        refine h3.eventually ?_
        simp only [Function.comp]
        rw [e0, h0]; exact hU
      filter_upwards [t N.S.cont (fun x a b => (mx x a b).1) m1, t N'.S.cont (fun x a b => (mx x a b).2) m2, self_mem_nhdsWithin] with x x1 x2 x3
      exact hUi x1 x2 (by rw [N.S.val hQ _ (mx x x3.1 x3.2).1, N'.S.val hQ _ (mx x x3.1 x3.2).2])
    obtain ⟨r₁, hr₁, hloc⟩ := Metric.mem_nhdsWithin_iff.1 loc
    have idt : ∀ x : ℝ, x ∈ Ioo (0 : ℝ) 1 → G (w₀ + (x : ℂ) • rc ζ) = G' (w₀ + (x : ℂ) • rc ζ) := fun x hx => funext fun j => by
      have hre : re w₀ = η₀ := by simp only [w₀]; rw [re_add, re_smul_rc, re_rc, hβr]; simp
      have hd := holo N.ho N.hc N.hne (φ := fun w => G w j) ((continuous_apply j).comp_continuousOn N.S.cont) (fun w hw => differentiableAt_pi.1 (N.S.inn w hw).1.differentiableAt j) (w₀ := w₀) (ζ := ζ) (D := Ioo 0 1) isOpen_Ioo
        (fun t ht => by rw [hre]; obtain ⟨s1, s2, s3⟩ := seg t ht.1.le ht.2.le; exact (p3 _ (s1.trans_le he1) s2).1)
      have hd' := holo N'.ho N'.hc N'.hne (φ := fun w => G' w j) ((continuous_apply j).comp_continuousOn N'.S.cont) (fun w hw => differentiableAt_pi.1 (N'.S.inn w hw).1.differentiableAt j) (w₀ := w₀) (ζ := ζ) (D := Ioo 0 1) isOpen_Ioo
        (fun t ht => by
          have := (mx t ht.1.le ht.2.le).2
          rw [tk_cl, mem_tk, re_add, re_smul_rc] at this; simpa using this)
      let t₀ := min (r₁ / 2) (1 / 2)
      have ht0 : 0 < t₀ := lt_min (by linarith) (by norm_num)
      have ht1 : t₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
      have ht2 : t₀ < r₁ := (min_le_left _ _).trans_lt (by linarith)
      have := strip_zero isOpen_Ioo (convex_Ioo _ _) (hd.sub hd') (t₀ := t₀) ⟨ht0, ht1⟩ (by
        filter_upwards [Ioo_mem_nhds ht0 (lt_min ht1 ht2)] with t ht
        have h3 := hloc ⟨by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1.le]; exact ht.2.trans_le (min_le_right _ _), ht.1.le, (ht.2.trans_le (min_le_left _ _)).le⟩
        exact sub_eq_zero.2 (congrFun h3 j)) (x : ℂ) (by simpa using hx)
      exact sub_eq_zero.1 this
    have fin : G (w₀ + ((1 : ℝ) : ℂ) • rc ζ) = G' (w₀ + ((1 : ℝ) : ℂ) • rc ζ) := by
      have t : ∀ {Z₁ : Set (B → ℂ)} {G₁ : (B → ℂ) → B → ℂ}, ContinuousOn G₁ (closure (TK (Kc Q Z₁))) → (∀ x : ℝ, 0 ≤ x → x ≤ 1 → w₀ + (x : ℂ) • rc ζ ∈ closure (TK (Kc Q Z₁))) →
          Tendsto (fun x : ℝ => G₁ (w₀ + (x : ℂ) • rc ζ)) (𝓝[Ioo 0 1] 1) (𝓝 (G₁ (w₀ + ((1 : ℝ) : ℂ) • rc ζ))) := fun hG hm =>
        ((hG.comp cn.continuousOn fun x (hx : x ∈ Icc (0 : ℝ) 1) => hm x hx.1 hx.2) 1 ⟨zero_le_one, le_rfl⟩).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
      haveI : (𝓝[Ioo (0 : ℝ) 1] 1).NeBot := by rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩
      refine tendsto_nhds_unique ((t N.S.cont fun x a b => (mx x a b).1).congr' ?_) (t N'.S.cont fun x a b => (mx x a b).2)
      filter_upwards [self_mem_nhdsWithin] with x hx using idt x hx
    rw [hwx, show η₀ + (1 : ℝ) • ζ = η by rw [hζ, one_smul]; abel] at fin
    exact fin
  refine ⟨min ε s, lt_min hε hs, fun η a1 a2 a3 b hb hbs => ?_⟩
  have a1' := a1.trans_le (min_le_left _ _)
  rcases hb.eq_or_lt with h | h
  · rw [← h]
    have cn : Continuous fun x : ℝ => rc η + (-((x : ℂ) * Complex.I)) • rc (e l) := by fun_prop
    have t : ∀ {Z₁ : Set (B → ℂ)} {G₁ : (B → ℂ) → B → ℂ}, ContinuousOn G₁ (closure (TK (Kc Q Z₁))) → (∀ x : ℝ, rc η + (-((x : ℂ) * Complex.I)) • rc (e l) ∈ closure (TK (Kc Q Z₁))) →
        Tendsto (fun x : ℝ => G₁ (rc η + (-((x : ℂ) * Complex.I)) • rc (e l))) (𝓝[>] 0) (𝓝 (G₁ (rc η + (-(((0 : ℝ) : ℂ) * Complex.I)) • rc (e l)))) := fun hG hm =>
      (((hG.comp_continuous cn hm).tendsto 0).mono_left nhdsWithin_le_nhds)
    refine tendsto_nhds_unique ((t N.S.cont fun x => (mem η a1' a2 a3 _ (by simp)).1).congr' ?_) (t N'.S.cont fun x => (mem η a1' a2 a3 _ (by simp)).2)
    filter_upwards [Ioo_mem_nhdsGT hs] with x hx using pos η a1' a2 a3 x hx.1 hx.2
  · exact pos η a1' a2 a3 b h (hbs.trans_le (min_le_right _ _))

end Near

end BLT

end

section

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

set_option linter.unusedSimpArgs false

namespace BLT

open Topology Filter Set

open F16 CLCHART CLHALF CLFOLDOPP EVEN PLN

section Cells

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ}

variable {e e' : Module.Basis B ℝ (B → ℝ)} {i k l : B} {Z Z' : Set (B → ℂ)} {G G' : (B → ℂ) → B → ℂ}

theorem cell_xr (hZ : IsCell cs Q Z) : Z ⊆ Xr cs Q := by obtain ⟨z, -, rfl⟩ := hZ; exact connectedComponentIn_subset _ _

theorem cell_cone (hQ : IsQ cs χ m Q) (hZ : IsCell cs Q Z) {r : ℝ} (hr : 0 < r) {z : B → ℂ} (hz : z ∈ Z) : (r : ℂ) • z ∈ Z := by
  have hx := cell_xr hZ hz
  obtain ⟨z₁, -, rfl⟩ := hZ
  rw [connectedComponentIn_eq hz]
  have h1 : IsPreconnected ((fun x : ℝ => (x : ℂ) • z) '' Ioi 0) := isPreconnected_Ioi.image _ (by fun_prop)
  refine h1.subset_connectedComponentIn ⟨1, mem_Ioi.2 one_pos, by simp⟩ ?_ ⟨r, hr, rfl⟩
  rintro _ ⟨x, hx0, rfl⟩
  have hx0' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hx0)
  refine ⟨fun u hu => by dsimp only; rw [map_smul]; exact smul_ne_zero hx0' (hx.1 u hu), fun j => ?_⟩
  dsimp only
  rw [hQ.hom, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_pow, Complex.im_ofReal_mul, hx.2 j, mul_zero]

theorem cl_cone (hQ : IsQ cs χ m Q) (hZ : IsCell cs Q Z) {r : ℝ} (hr : 0 < r) {z : B → ℂ} (hz : z ∈ closure Z) : (r : ℂ) • z ∈ closure Z :=
  map_mem_closure (f := fun z : B → ℂ => (r : ℂ) • z) (by fun_prop) hz fun z hz => cell_cone hQ hZ hr hz

theorem q_real {z : B → ℂ} (hz : z ∈ Xr cs Q) : Q z = rc (re (Q z)) := funext fun j => Complex.ext rfl (by simpa [rc, re] using hz.2 j)

theorem Sct.clZ (hQ : IsQ cs χ m Q) (hZ : IsCell cs Q Z) (S : Sct cs Q Z G) {z : B → ℂ} (hz : z ∈ closure Z) : Q z ∈ closure (TK (Kc Q Z)) ∧ G (Q z) = z := by
  have h1 : ∀ z ∈ Z, Q z ∈ TK (Kc Q Z) := fun z hz => by rw [mem_tk]; exact ⟨z, hz, q_real (cell_xr hZ hz)⟩
  have h2 := map_mem_closure (q_cont hQ) hz h1
  refine ⟨h2, ?_⟩
  haveI := mem_closure_iff_nhdsWithin_neBot.1 hz
  have h3 : Tendsto (fun z => G (Q z)) (𝓝[Z] z) (𝓝 (G (Q z))) := (S.cont _ h2).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨((q_cont hQ).tendsto z).mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with z hz using subset_closure (h1 z hz)⟩)
  exact tendsto_nhds_unique (h3.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using S.sec z hz)) (tendsto_id.mono_left nhdsWithin_le_nhds)

theorem rc_mem {K : Set (B → ℝ)} {v : B → ℝ} (h : v ∈ closure K) : rc v ∈ closure (TK K) := by rw [tk_cl]; exact h

theorem Sct.toCl (S : Sct cs Q Z G) {v : B → ℝ} (hv : v ∈ closure (Kc Q Z)) : G (rc v) ∈ closure Z := by
  have h1 : ContinuousWithinAt (fun v => G (rc v)) (Kc Q Z) v := ((S.cont.comp rc_cont.continuousOn fun v hv => rc_mem hv) v hv).mono subset_closure
  refine closure_mono ?_ (h1.mem_closure_image hv)
  rintro _ ⟨v, hv, rfl⟩; exact S.memZ hv

theorem gcont (S : Sct cs Q Z G) : ContinuousOn (fun v : B → ℝ => G (rc v)) (closure (Kc Q Z)) := S.cont.comp rc_cont.continuousOn fun v hv => rc_mem hv

/-- the section is homogeneous -/
theorem Sct.hom (hQ : IsQ cs χ m Q) (hZ : IsCell cs Q Z) (S : Sct cs Q Z G) {v : B → ℝ} (hv : v ∈ closure (Kc Q Z)) {x : ℝ} (hx : 0 < x) : G (rc (x • v)) = ((x ^ (1 / (deg χ m : ℝ)) : ℝ) : ℂ) • G (rc v) := by
  have hr := Real.rpow_pos_of_pos hx (1 / (deg χ m : ℝ))
  have hd : (deg χ m : ℝ) ≠ 0 := by have := deg_pos (χ := χ) (m := m); exact_mod_cast (by omega : deg χ m ≠ 0)
  have h1 := cl_cone hQ hZ hr (S.toCl hv)
  have h2 := (S.clZ hQ hZ h1).2
  rw [hQ.hom, S.val hQ _ (rc_mem hv), ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, one_div, inv_mul_cancel₀ hd, Real.rpow_one, ← rc_sm] at h2
  rw [h2, one_div]

/-- the section of a cell, chosen once -/
noncomputable def Gs (cs : CoxeterSystem M W) (Q : (B → ℂ) → B → ℂ) (Z : Set (B → ℂ)) : (B → ℂ) → B → ℂ := Classical.epsilon fun G => Sct cs Q Z G

theorem gs_sct (hC : CELLS cs Q) (hZ : IsCell cs Q Z) : Sct cs Q Z (Gs cs Q Z) := Classical.epsilon_spec (sct_ex hC hZ)

/-- the open cone on a basis -/
def Oc (e : Module.Basis B ℝ (B → ℝ)) : Set (B → ℝ) := {u | ∀ k, 0 < e.coord k u}

theorem oc_conv : Convex ℝ (Oc e) := by
  intro u hu v hv a b ha hb hab k
  have h1 := hu k; have h2 := hv k
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rcases ha.eq_or_lt with h | h
  · have : b = 1 := by linarith
    rw [← h, this]; linarith
  · have := mul_pos h h1; have := mul_nonneg hb h2.le; linarith

theorem sig (e : Module.Basis B ℝ (B → ℝ)) : ∀ j, e.coord j (∑ j, e j) = 1 := fun j => by simp only [map_sum, co_self]; simp

theorem oc_cl {η : B → ℝ} (h : ∀ k, 0 ≤ e.coord k η) : η ∈ closure (Oc e) := by
  have h4 : Tendsto (fun t : ℝ => η + t • ∑ j, e j) (𝓝[>] 0) (𝓝 η) := by
    have : Continuous fun t : ℝ => η + t • ∑ j, e j := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine mem_closure_of_tendsto h4 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht k
  rw [map_add, map_smul, sig, smul_eq_mul, mul_one]
  have : (0 : ℝ) < t := ht
  linarith [h k]

/-- near the vector `e i` the set `K` is the open cone -/
def Ne (K : Set (B → ℝ)) (e : Module.Basis B ℝ (B → ℝ)) (i : B) : Prop := ∃ ε > 0, ∀ u, ‖u - e i‖ < ε → (u ∈ K ↔ u ∈ Oc e)

theorem mk_nr (hC : CELLS cs Q) (hZ : IsCell cs Q Z) (h : Ne (Kc Q Z) e i) : Nr cs Q e i Z (Gs cs Q Z) :=
  ⟨gs_sct hC hZ, (hC Z hZ).1, (hC Z hZ).2.1, (hC Z hZ).2.2.1, h⟩

theorem sub_oc {K : Set (B → ℝ)} (ho : IsOpen K) (hc : Convex ℝ K) {i i' : B} (hi : i ≠ i') (h : Ne K e i) (h' : Ne K e i') : K ⊆ Oc e := by
  have a : ∀ {i : B}, Ne K e i → ∃ ε > 0, ∀ u, ‖u - e i‖ < ε → (u ∈ K ↔ u ∈ Co fun i => e i) := fun ⟨ε, h1, h2⟩ => ⟨ε, h1, fun u hu => by rw [mem_co]; exact h2 u hu⟩
  intro u hu k
  by_cases hk : i = k
  · exact side ho hc (fun h => hi (hk.trans h.symm)) (a h') u hu
  · exact side ho hc hk (a h) u hu

theorem near_pt {K : Set (B → ℝ)} (h : Ne K e i) : ∀ᶠ t : ℝ in 𝓝[>] 0, e i + t • ∑ j, e j ∈ K ∩ Oc e := by
  obtain ⟨ε, hε, h1⟩ := h
  have h4 : Tendsto (fun t : ℝ => ‖e i + t • ∑ j, e j - e i‖) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => ‖e i + t • ∑ j, e j - e i‖ := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [h4.eventually (Iio_mem_nhds hε), self_mem_nhdsWithin] with t h2 h3
  have h5 : e i + t • ∑ j, e j ∈ Oc e := fun k => by
    rw [map_add, map_smul, sig, co_self, smul_eq_mul, mul_one]
    have : (0 : ℝ) < t := h3
    split_ifs <;> linarith
  exact ⟨(h1 _ h2).2 h5, h5⟩

/-- **the cone of a cell that is near each vector the cone** -/
theorem full [Nontrivial B] {K : Set (B → ℝ)} (ho : IsOpen K) (hc : Convex ℝ K) (hr : ∀ r : ℝ, 0 < r → ∀ v ∈ K, r • v ∈ K) (h : ∀ i, Ne K e i) : K = Oc e := by
  obtain ⟨i₀, i₁, hi⟩ := exists_pair_ne B
  refine subset_antisymm (sub_oc ho hc hi (h _) (h _)) fun u hu => ?_
  set U := ∑ j, e.coord j u with hU
  have hUp : 0 < U := Finset.sum_pos (fun j _ => hu j) ⟨i₀, Finset.mem_univ _⟩
  have e1 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j, e j + t • ∑ j, e j ∈ K := by rw [eventually_all]; exact fun j => (near_pt (h j)).mono fun t ht => ht.1
  have e2 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j, t * U < e.coord j u := by
    rw [eventually_all]; intro j
    have : Tendsto (fun t : ℝ => t * U) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => t * U := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact this.eventually (Iio_mem_nhds (hu j))
  obtain ⟨t, h1, h2, h3⟩ := (e1.and (e2.and self_mem_nhdsWithin)).exists
  have h3' : (0 : ℝ) < t := h3
  set n : ℝ := ((Fintype.card B : ℕ) : ℝ) with hn
  have hn0 : 0 ≤ n := by positivity
  set s := U / (1 + n * t) with hs
  have hs1 : 0 < 1 + n * t := by positivity
  have hs0 : 0 < s := div_pos hUp hs1
  have hsU : s ≤ U := div_le_self hUp.le (by nlinarith)
  let c : B → ℝ := fun j => e.coord j u - t * s
  have hc0 : ∀ j, 0 < c j := fun j => by have := h2 j; have := mul_le_mul_of_nonneg_left hsU h3'.le; simp only [c]; linarith
  have hcs : ∑ j, c j = s := by
    simp only [c]; rw [Finset.sum_sub_distrib, ← hU, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]
    rw [hs]; field_simp; ring
  have h5 : u = s • ∑ j, (c j / s) • (e j + t • ∑ j, e j) := by
    rw [Finset.smul_sum]
    simp only [smul_smul, mul_div_cancel₀ _ hs0.ne']
    simp only [smul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_smul, hcs]
    conv_lhs => rw [← e.sum_repr u]
    rw [smul_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_smul]; congr 1
    simp only [c, Module.Basis.coord_apply]; ring
  rw [h5]
  exact hr s hs0 _ (hc.sum_mem (fun j _ => (div_pos (hc0 j) hs0).le) (by rw [← Finset.sum_div, hcs, div_self hs0.ne']) fun j _ => h1 j)

/-- **the walls of a cell**: if the cone of the cell is the cone on `e`, and the cell is near `e i`, then the section maps the wall `l ≠ i` into the complex mirror -/
theorem Nr.wall (hQ : IsQ cs χ m Q) (hZ : IsCell cs Q Z) (N : Nr cs Q e i Z G) (hK : Kc Q Z = Oc e) (hl : l ≠ i) {η : B → ℝ} (h1 : ∀ j, 0 ≤ e.coord j η) (h2 : e.coord l η = 0) : cc e l (G (rc η)) = 0 := by
  obtain ⟨-, ε, hε, h3⟩ := N.mirr hQ hl
  have mem : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x • e i + y • η ∈ closure (Kc Q Z) := fun x y hx hy => by
    rw [hK]; refine oc_cl fun j => ?_
    rw [map_add, map_smul, map_smul, co_self, smul_eq_mul, smul_eq_mul]
    have := h1 j; split_ifs <;> positivity
  have d1 := holo N.ho N.hc N.hne (φ := fun w => cc e l (G w)) ((cc e l).continuous.comp_continuousOn N.S.cont) (fun w hw => ((cc e l).differentiableAt).comp w (N.S.inn w hw).1.differentiableAt)
    (w₀ := rc (e i)) (ζ := η) (D := Ioi 0) isOpen_Ioi (fun t ht => by rw [re_rc]; have := mem 1 t zero_le_one (le_of_lt ht); rwa [one_smul] at this)
  obtain ⟨δ, hδ, h4⟩ : ∃ δ > 0, ∀ x : ℝ, |x| < δ → ‖e i + x • η - e i‖ < ε := by
    refine ⟨ε / (‖η‖ + 1), by positivity, fun x hx => ?_⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    rw [lt_div_iff₀ (by positivity)] at hx
    nlinarith [abs_nonneg x]
  have cp : ∀ x : ℝ, 0 ≤ x → ∀ j, 0 ≤ e.coord j (e i + x • η) := fun x hx j => by
    rw [map_add, map_smul, co_self, smul_eq_mul]; have := h1 j; split_ifs <;> positivity
  have h5 := strip_zero isOpen_Ioi (convex_Ioi _) d1 (t₀ := δ / 2) (mem_Ioi.2 (by linarith)) (by
    filter_upwards [Ioo_mem_nhds (show 0 < δ / 2 by linarith) (show δ / 2 < δ by linarith)] with t ht
    rw [← rc_sm, ← rc_add]
    exact h3 _ (h4 t (by rw [abs_of_pos ht.1]; exact ht.2)) (cp t ht.1.le) (by rw [map_add, map_smul, co_self, h2, ite_eq_right hl.symm]; simp))
  have h6 : ∀ y : ℝ, 0 < y → cc e l (G (rc (y • e i + (1 : ℝ) • η))) = 0 := fun y hy => by
    have h7 := h5 ((y⁻¹ : ℝ) : ℂ) (by simpa using hy)
    rw [← rc_sm, ← rc_add] at h7
    have h8 : y • e i + (1 : ℝ) • η = y • (e i + y⁻¹ • η) := by rw [smul_add, smul_smul, mul_inv_cancel₀ hy.ne']
    have h9 : e i + y⁻¹ • η ∈ closure (Kc Q Z) := by have := mem 1 y⁻¹ zero_le_one (inv_pos.2 hy).le; rwa [one_smul] at this
    rw [h8, N.S.hom hQ hZ h9 hy, map_smul, h7, smul_zero]
  have h10 : ContinuousWithinAt (fun v : B → ℝ => G (rc v)) (closure (Kc Q Z)) ((0 : ℝ) • e i + (1 : ℝ) • η) := gcont N.S _ (mem 0 1 le_rfl zero_le_one)
  have h11 : Tendsto (fun y : ℝ => y • e i + (1 : ℝ) • η) (𝓝[>] 0) (𝓝[closure (Kc Q Z)] ((0 : ℝ) • e i + (1 : ℝ) • η)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with y hy using mem y 1 (le_of_lt hy) zero_le_one⟩
    have : Continuous fun y : ℝ => y • e i + (1 : ℝ) • η := by fun_prop
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h12 := ((cc e l).continuous.tendsto _).comp (h10.tendsto.comp h11)
  have h13 := tendsto_nhds_unique (h12.congr' (by filter_upwards [self_mem_nhdsWithin] with y hy using h6 y hy)) tendsto_const_nhds
  simpa using h13

/-- each mirror has one sign on the vectors of the basis, and each wall is a mirror -/
structure Cb (cs : CoxeterSystem M W) (e : Module.Basis B ℝ (B → ℝ)) : Prop where
  reg : ∀ μ, (∀ l, 0 ≤ lr M (rt cs μ) (e l)) ∨ ∀ l, lr M (rt cs μ) (e l) ≤ 0
  wal : ∀ l, ∃ μ, lr M (rt cs μ) (e l) ≠ 0 ∧ ∀ l', l' ≠ l → lr M (rt cs μ) (e l') = 0

theorem lin_sum (f : (B → ℝ) →ₗ[ℝ] ℝ) (v : B → ℝ) : f v = ∑ l, e.coord l v * f (e l) := by
  conv_lhs => rw [← e.sum_repr v, map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul]; rfl

theorem Cb.w1 (h : Cb cs e) (l : B) : ∃ μ, lr M (rt cs μ) (e l) ≠ 0 ∧ (∀ l', l' ≠ l → lr M (rt cs μ) (e l') = 0) ∧ ∀ v, lr M (rt cs μ) v = e.coord l v * lr M (rt cs μ) (e l) := by
  obtain ⟨μ, h1, h2⟩ := h.wal l
  refine ⟨μ, h1, h2, fun v => ?_⟩
  rw [lin_sum (e := e) (lr M (rt cs μ)) v]
  exact Finset.sum_eq_single l (fun l' _ hl' => by rw [h2 l' hl', mul_zero]) fun h => absurd (Finset.mem_univ _) h

theorem Cb.rg (h : Cb cs e) {v : B → ℝ} (hv : v ∈ Oc e) (μ : W × B) : lr M (rt cs μ) v ≠ 0 := by
  intro h0
  rw [lin_sum (e := e)] at h0
  have h1 : ∀ l, lr M (rt cs μ) (e l) = 0 := by
    rcases h.reg μ with hs | hs
    · have := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_nonneg (hv l).le (hs l)).1 h0
      exact fun l => (mul_eq_zero.1 (this l (Finset.mem_univ _))).resolve_left (hv l).ne'
    · have := (Finset.sum_eq_zero_iff_of_nonpos fun l _ => mul_nonpos_of_nonneg_of_nonpos (hv l).le (hs l)).1 h0
      exact fun l => (mul_eq_zero.1 (this l (Finset.mem_univ _))).resolve_left (hv l).ne'
  exact lr_ne (cs := cs) μ (e.ext fun l => by rw [h1 l]; rfl)

/-- **the cone of the belt cell** -/
theorem Cb.full2 (h : Cb cs e) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hZ : IsCell cs Q Z) {i i' : B} (hi : i ≠ i') (n1 : Ne (Kc Q Z) e i) (n2 : Ne (Kc Q Z) e i') : Kc Q Z = Oc e := by
  obtain ⟨ho, hc, -⟩ := hC Z hZ
  refine subset_antisymm (sub_oc ho hc hi n1 n2) ?_
  obtain ⟨t, ht⟩ := (near_pt n1).exists
  exact (gs_sct hC hZ).sub hQ ho oc_conv.isPreconnected (fun v hv μ => h.rg hv μ) ⟨_, ht.2, ht.1⟩

theorem Cb.pl (h : Cb cs e) (hik : i ≠ k) : Pl cs (e i) (e k) (e.coord i) (e.coord k) where
  aa := by rw [co_self, ite_eq_left rfl]
  ab := by rw [co_self, ite_eq_right hik.symm]
  ba := by rw [co_self, ite_eq_right hik]
  bb := by rw [co_self, ite_eq_left rfl]
  flat := fun w hw => by
    have h1 : ∀ l, l ≠ i → l ≠ k → e.coord l w = 0 := fun l l1 l2 => by
      obtain ⟨μ, h2, h3, h4⟩ := h.w1 l
      have := hw μ (h3 i l1.symm) (h3 k l2.symm)
      rw [h4] at this; exact (mul_eq_zero.1 this).resolve_right h2
    conv_lhs => rw [← e.sum_repr w]
    rw [← Finset.sum_subset (Finset.subset_univ {i, k}) fun l _ hl => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      have := h1 l hl.1 hl.2; rw [Module.Basis.coord_apply] at this; rw [this, zero_smul], Finset.sum_pair hik]
    rfl
  sgn := fun μ => by
    rcases h.reg μ with hs | hs
    · exact mul_nonneg (hs i) (hs k)
    · exact mul_nonneg_of_nonpos_of_nonpos (hs i) (hs k)
  la := fun w hw => by
    obtain ⟨μ, h2, h3, h4⟩ := h.w1 k
    have := hw μ (h3 i hik)
    rw [h4] at this; exact (mul_eq_zero.1 this).resolve_right h2
  lb := fun w hw => by
    obtain ⟨μ, h2, h3, h4⟩ := h.w1 i
    have := hw μ (h3 k hik.symm)
    rw [h4] at this; exact (mul_eq_zero.1 this).resolve_right h2

/-- `w` is in the plane of `e i` and `e k` -/
def Ip (e : Module.Basis B ℝ (B → ℝ)) (i k : B) (w : B → ℂ) : Prop := ∀ l, l ≠ i → l ≠ k → cc e l w = 0

/-- the two coordinates -/
noncomputable def cdn (e : Module.Basis B ℝ (B → ℝ)) (i k : B) (w : B → ℂ) : ℂ × ℂ := (cc e i w, cc e k w)

theorem cdn_cont : Continuous (cdn e i k) := (cc e i).continuous.prodMk (cc e k).continuous

theorem cdn_smul (c : ℂ) (w : B → ℂ) : cdn e i k (c • w) = c • cdn e i k w := by simp [cdn, map_smul]

theorem Ip.smul {w : B → ℂ} (h : Ip e i k w) (c : ℂ) : Ip e i k (c • w) := fun l h1 h2 => by rw [map_smul, h l h1 h2, smul_zero]

theorem Ip.sym {w : B → ℂ} (h : Ip e i k w) : Ip e k i w := fun l h1 h2 => h l h2 h1

theorem io_cdn (hik : i ≠ k) {w : B → ℂ} (h : Ip e i k w) : io (e i) (e k) (cdn e i k w) = w := by
  conv_rhs => rw [cc_sum (e := e) w]
  rw [← Finset.sum_subset (Finset.subset_univ {i, k}) fun l _ hl => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    rw [h l hl.1 hl.2, zero_smul], Finset.sum_pair hik]
  rfl

theorem cdn_inj (hik : i ≠ k) {w w' : B → ℂ} (h : Ip e i k w) (h' : Ip e i k w') (he : cdn e i k w = cdn e i k w') : w = w' := by rw [← io_cdn hik h, ← io_cdn hik h', he]

/-- the plane map -/
noncomputable abbrev PP (Q : (B → ℂ) → B → ℂ) (e : Module.Basis B ℝ (B → ℝ)) (i k : B) (s t : ℝ) : ℂ × ℂ → ℂ × ℂ := pmap Q (e i) (e k) (e.coord i) (e.coord k) s t

theorem pp_iff (hcb : Cb cs e) (hQ : IsQ cs χ m Q) (hik : i ≠ k) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) {w : B → ℂ} (h : Ip e i k w) (y : ℂ × ℂ) :
    PP Q e i k s t (cdn e i k w) = y ↔ Q w = ((s : ℂ) * y.1) • rc (e i) + ((t : ℂ) * y.2) • rc (e k) := by
  rw [(hcb.pl hik).pmap_eq hQ hs ht, io_cdn hik h]; rfl

theorem pp_lh (hcb : Cb cs e) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hik : i ≠ k) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) {w : B → ℂ} (h : Ip e i k w) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hw : Q w = (x : ℂ) • rc (e i) + (y : ℂ) • rc (e k)) :
    cdn e i k w ∈ Lh (PP Q e i k s t) := by
  have hv : Q w = rc (x • e i + y • e k) := by rw [hw, rc_add, rc_sm, rc_sm]
  have hne : x • e i + y • e k ≠ 0 := fun h0 => by
    have := congrArg (e.coord i) h0
    rw [map_add, map_smul, map_smul, co_self, co_self, ite_eq_left rfl, ite_eq_right hik.symm] at this; simp at this; exact hx.ne' this
  refine (hcb.pl hik).lh hQ hC hs ht (fun h0 => ?_) fun μ hμ => ?_
  · have h1 : w = 0 := by rw [← io_cdn hik h, h0]; simp [io]
    have h2 : Q w = 0 := by rw [h1]; have := hQ.hom 0 0; rwa [zero_smul, zero_pow (Nat.one_le_iff_ne_zero.1 deg_pos), zero_smul] at this
    rw [hv] at h2
    exact hne (funext fun j => by have := congrFun h2 j; simp [rc] at this; exact_mod_cast this)
  · rw [io_cdn hik h] at hμ
    have h1 := mir hQ μ hμ
    rw [hv, pr_rc] at h1
    have h2 : lr M (rt cs μ) (x • e i + y • e k) = 0 := by exact_mod_cast h1
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
    rcases hcb.reg μ with hs | hs
    · have a1 := mul_nonneg hx.le (hs i); have a2 := mul_nonneg hy.le (hs k)
      exact ⟨(mul_eq_zero.1 (by linarith : x * lr M (rt cs μ) (e i) = 0)).resolve_left hx.ne', (mul_eq_zero.1 (by linarith : y * lr M (rt cs μ) (e k) = 0)).resolve_left hy.ne'⟩
    · have a1 := mul_nonpos_of_nonneg_of_nonpos hx.le (hs i); have a2 := mul_nonpos_of_nonneg_of_nonpos hy.le (hs k)
      exact ⟨(mul_eq_zero.1 (by linarith : x * lr M (rt cs μ) (e i) = 0)).resolve_left hx.ne', (mul_eq_zero.1 (by linarith : y * lr M (rt cs μ) (e k) = 0)).resolve_left hy.ne'⟩

end Cells

end BLT

end

section

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

set_option linter.unusedSimpArgs false

namespace BLT

open Topology Filter Set

open F16 CLCHART CLHALF CLFOLDOPP EVEN PLN

/-- a function that is continuous on a closed half strip, holomorphic inside and zero at small real points is zero -/
theorem half_zero {F : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ) (hc : ContinuousOn F {w | 0 ≤ w.re ∧ w.re < δ}) (hd : DifferentiableOn ℂ F {z | z.re ∈ Ioo 0 δ}) (h0 : ∀ᶠ t : ℝ in 𝓝[>] 0, F t = 0) : ∀ w : ℂ, 0 ≤ w.re → w.re < δ → F w = 0 := by
  obtain ⟨ε, hε, h1⟩ := ev_pos h0
  have hin : ∀ w : ℂ, w.re ∈ Ioo 0 δ → F w = 0 := by
    have hm : 0 < min ε δ := lt_min hε hδ
    refine strip_zero isOpen_Ioo (convex_Ioo _ _) hd (t₀ := min ε δ / 2) ⟨by linarith, by linarith [min_le_right ε δ]⟩ ?_
    filter_upwards [Ioo_mem_nhds (show 0 < min ε δ / 2 by linarith) (show min ε δ / 2 < min ε δ by linarith)] with t ht
    exact h1 t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  intro w a1 a2
  have t1 : Tendsto (fun t : ℝ => w + t) (𝓝[>] 0) (𝓝 w) := by
    have : Continuous fun t : ℝ => w + (t : ℂ) := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have t2 : ∀ᶠ t : ℝ in 𝓝[>] 0, (w + (t : ℂ)).re ∈ Ioo 0 δ := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < δ - w.re by linarith)] with t ht
    simp only [Complex.add_re, Complex.ofReal_re]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have c3 := (hc w ⟨a1, a2⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t1, t2.mono fun t h => ⟨h.1.le, h.2⟩⟩)
  exact tendsto_nhds_unique (c3.congr' (t2.mono fun t h => hin _ h)) tendsto_const_nhds

/-- one radius for finitely many conditions -/
theorem unif {n : ℕ} {R : ℕ → ℝ → Prop} (mono : ∀ q r r', 0 < r' → r' ≤ r → R q r → R q r') (h : ∀ q ≤ n, ∃ r > 0, R q r) : ∃ r > 0, ∀ q ≤ n, R q r := by
  choose! f h1 h2 using h
  refine ⟨(Finset.range (n + 1)).inf' ⟨0, by simp⟩ f, (Finset.lt_inf'_iff _).2 fun q hq => h1 q (by have := Finset.mem_range.1 hq; omega), fun q hq => ?_⟩
  exact mono q _ _ ((Finset.lt_inf'_iff _).2 fun q hq => h1 q (by have := Finset.mem_range.1 hq; omega)) (Finset.inf'_le _ (Finset.mem_range.2 (by omega))) (h2 q hq)

section Stars

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ}

variable {e : Module.Basis B ℝ (B → ℝ)} {i j k l : B} {S : Set B} {r r' : B → ℕ} {p : ℕ}

open Classical in
/-- the basis `e` with the sign `(-1)^(r l)` at each `l` not in `S` -/
noncomputable def sb (e : Module.Basis B ℝ (B → ℝ)) (S : Set B) (r : B → ℕ) : Module.Basis B ℝ (B → ℝ) := e.unitsSMul fun l => if l ∈ S then 1 else (-1) ^ r l

theorem sb_in (hl : l ∈ S) : sb e S r l = e l := by simp [sb, Module.Basis.unitsSMul_apply, hl]

theorem sb_out (hl : l ∉ S) : sb e S r l = ((-1 : ℝ) ^ r l) • e l := by simp [sb, Module.Basis.unitsSMul_apply, hl, Units.smul_def]

theorem sb_eq (h : l ∈ S ∨ r l = r' l) : sb e S r l = sb e S r' l := by
  by_cases hl : l ∈ S
  · rw [sb_in hl, sb_in hl]
  · rw [sb_out hl, sb_out hl, h.resolve_left hl]

theorem sb_sg : ∃ u : ℝ, (u = 1 ∨ u = -1) ∧ sb e S r l = u • e l ∧ ∀ v, (sb e S r).coord l v = u * e.coord l v := by
  obtain ⟨u, h1, h2⟩ : ∃ u : ℝ, (u = 1 ∨ u = -1) ∧ sb e S r l = u • e l := by
    by_cases hl : l ∈ S
    · exact ⟨1, Or.inl rfl, by rw [sb_in hl, one_smul]⟩
    · exact ⟨_, neg_one_pow_eq_or ℝ (r l), sb_out hl⟩
  refine ⟨u, h1, h2, fun v => ?_⟩
  have h3 : (sb e S r).coord l = u • e.coord l := by
    refine (sb e S r).ext fun n => ?_
    rw [co_self]
    by_cases hn : n = l
    · subst hn; rw [ite_eq_left rfl, h2, LinearMap.smul_apply, map_smul, co_self, ite_eq_left rfl]
      rcases h1 with h | h <;> rw [h] <;> simp
    · rw [ite_eq_right hn, LinearMap.smul_apply]
      by_cases hl : n ∈ S
      · rw [sb_in hl, co_self, ite_eq_right hn, smul_zero]
      · rw [sb_out hl, map_smul, co_self, ite_eq_right hn, smul_zero, smul_zero]
  rw [h3]; rfl

theorem cc_sb (w : B → ℂ) : cc (sb e S r) l w = 0 ↔ cc e l w = 0 := by
  obtain ⟨u, h1, -, h2⟩ := sb_sg (e := e) (S := S) (r := r) (l := l)
  have h3 : cc (sb e S r) l w = (u : ℂ) * cc e l w := by
    unfold cc; rw [cl_re, cl_re, h2, h2]; push_cast; ring
  rw [h3, mul_eq_zero]
  refine or_iff_right ?_
  rcases h1 with h | h <;> rw [h] <;> simp

theorem ip_sb {w : B → ℂ} : Ip (sb e S r) i k w ↔ Ip e i k w := by unfold Ip; simp only [cc_sb]

theorem sb_dec (hl : l ∉ S) (h1 : 1 ≤ r l) : sb e S (Function.update r l (r l - 1)) l = -sb e S r l ∧ ∀ j, j ≠ l → sb e S (Function.update r l (r l - 1)) j = sb e S r j := by
  refine ⟨?_, fun j hj => sb_eq (Or.inr (Function.update_of_ne hj ..))⟩
  rw [sb_out hl, sb_out hl, Function.update_self, ← neg_smul]
  congr 1
  obtain ⟨n, hn⟩ : ∃ n, r l = n + 1 := ⟨r l - 1, by omega⟩
  rw [hn, Nat.add_sub_cancel, pow_succ]; ring

/-- **the cells at the vertices of one time**: `S` = the places of this time (fixed), `r l` = the number of half turns of the place `l ∉ S`; `Z r i` = the cell at the vertex `i ∈ S` of the facet number `r`; `r = p` (constant) = the chamber facet with the cell `D` -/
structure Star (cs : CoxeterSystem M W) (Q : (B → ℂ) → B → ℂ) (e : Module.Basis B ℝ (B → ℝ)) (S : Set B) (p : ℕ) (Z : (B → ℕ) → B → Set (B → ℂ)) (φ : ℂ) (D : Set (B → ℂ)) : Prop where
  cell : ∀ r, (∀ l, r l ≤ 2 * p) → ∀ i ∈ S, IsCell cs Q (Z r i)
  near : ∀ r, (∀ l, r l ≤ 2 * p) → ∀ i ∈ S, Ne (Kc Q (Z r i)) (sb e S r) i
  same : ∀ r r', (∀ l, l ∉ S → r l = r' l) → ∀ i ∈ S, Z r i = Z r' i
  flip : ∀ r, (∀ l, r l ≤ 2 * p) → ∀ l, l ∉ S → 1 ≤ r l → ∀ i ∈ S, ∀ ε > 0, ∃ η, (∀ j, j ≠ l → 0 < (sb e S r).coord j η) ∧ (sb e S r).coord l η = 0 ∧ ‖η - e i‖ < ε ∧ Half cs Q (Z r i) (Z (Function.update r l (r l - 1)) i) η (sb e S r l)
  sep : ∀ r r', (∀ l, r l ≤ 2 * p) → (∀ l, r' l ≤ 2 * p) → ∀ i ∈ S, ∀ k, k ∉ S → r k ≠ r' k → ∃ ε > (0 : ℝ), ∀ a ∈ Ioo (0 : ℝ) ε, ∀ z ∈ closure (Z r i), z ∈ closure (Z r' i) → Q z ≠ rc (e i + a • sb e S r k)
  φ0 : φ ≠ 0
  chm : ∀ i ∈ S, Z (fun _ => p) i = D
  cellD : IsCell cs Q D
  nearD : ∀ i, Ne (Kc Q D) (sb e S fun _ => p) i
  clD : ∀ z, z ∈ closure D ↔ ∃ u : B → ℝ, z = φ • rc u ∧ ∀ l, 0 ≤ e.coord l u

variable {Z : (B → ℕ) → B → Set (B → ℂ)} {φ : ℂ} {D : Set (B → ℂ)}

theorem Star.nr (St : Star cs Q e S p Z φ D) (hC : CELLS cs Q) (hr : ∀ l, r l ≤ 2 * p) (hi : i ∈ S) : Nr cs Q (sb e S r) i (Z r i) (Gs cs Q (Z r i)) := mk_nr hC (St.cell r hr i hi) (St.near r hr i hi)

theorem dec_le (hr : ∀ l, r l ≤ 2 * p) (l : B) : ∀ l', Function.update r l (r l - 1) l' ≤ 2 * p := fun l' => by
  by_cases h : l' = l
  · rw [h, Function.update_self]; have := hr l; omega
  · rw [Function.update_of_ne h]; exact hr l'

/-- one half turn over the place `l` keeps the wall -/
theorem Star.fl (St : Star cs Q e S p Z φ D) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hr : ∀ l, r l ≤ 2 * p) (hl : l ∉ S) (h1 : 1 ≤ r l) (hi : i ∈ S) :
    ∃ ε > 0, ∀ η, ‖η - e i‖ < ε → (∀ j, 0 ≤ (sb e S r).coord j η) → (sb e S r).coord l η = 0 → ∀ b : ℝ, 0 ≤ b → b < ε → Gs cs Q (Z r i) (rc η + (-(b * Complex.I)) • rc (sb e S r l)) = Gs cs Q (Z (Function.update r l (r l - 1)) i) (rc η + (-(b * Complex.I)) • rc (sb e S r l)) := by
  have hli : l ≠ i := fun h => hl (h ▸ hi)
  obtain ⟨d1, d2⟩ := sb_dec (e := e) hl h1
  have := flip_keep hQ (St.nr hC hr hi) (St.nr hC (dec_le hr l) hi) hli d2 d1 (by rw [sb_in hi]; exact St.flip r hr l hl h1 i hi)
  rwa [sb_in hi] at this

/-- one half turn over the place `l` keeps the section in the direction `j ≠ l` -/
theorem Star.keep1 (St : Star cs Q e S p Z φ D) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hr : ∀ l, r l ≤ 2 * p) (hl : l ∉ S) (h1 : 1 ≤ r l) (hi : i ∈ S) (hji : j ≠ i) (hjl : j ≠ l) :
    ∃ ε > 0, ∀ w : ℂ, 0 ≤ w.re → w.re < ε → Gs cs Q (Z r i) (pt (sb e S r) i j w) = Gs cs Q (Z (Function.update r l (r l - 1)) i) (pt (sb e S r) i j w) := by
  have hli : l ≠ i := fun h => hl (h ▸ hi)
  obtain ⟨d1, d2⟩ := sb_dec (e := e) hl h1
  have N := St.nr hC hr hi
  have N' := St.nr hC (dec_le hr l) hi
  obtain ⟨δ₁, p1, p2⟩ := N.plane hQ hji
  obtain ⟨δ₂, q1, q2⟩ := N'.plane hQ hji
  obtain ⟨ε, s1, s2⟩ := St.fl hQ hC hr hl h1 hi
  obtain ⟨δ₃, t1, t2⟩ := small (sb e S r) i j s1
  have e0 : ∀ w, pt (sb e S (Function.update r l (r l - 1))) i j w = pt (sb e S r) i j w := fun w => by unfold pt; rw [d2 i hli.symm, d2 j hjl]
  have hm : 0 < min δ₁ δ₂ := lt_min p1 q1
  have m1 : ∀ w : ℂ, 0 ≤ w.re → w.re < min δ₁ δ₂ → pt (sb e S r) i j w ∈ closure (TK (Kc Q (Z r i))) ∧ pt (sb e S r) i j w ∈ closure (TK (Kc Q (Z (Function.update r l (r l - 1)) i))) := fun w a b =>
    ⟨(p2 w a (b.trans_le (min_le_left _ _))).1, by have := (q2 w a (b.trans_le (min_le_right _ _))).1; rwa [e0] at this⟩
  refine ⟨min δ₁ δ₂, hm, fun w a b => funext fun n => sub_eq_zero.1 ?_⟩
  refine half_zero (F := fun w => Gs cs Q (Z r i) (pt (sb e S r) i j w) n - Gs cs Q (Z (Function.update r l (r l - 1)) i) (pt (sb e S r) i j w) n) hm ?_ ?_ ?_ w a b
  · refine ContinuousOn.sub ((continuous_apply n).comp_continuousOn (N.S.cont.comp pt_cont.continuousOn fun w h => (m1 w h.1 h.2).1)) ((continuous_apply n).comp_continuousOn (N'.S.cont.comp pt_cont.continuousOn fun w h => (m1 w h.1 h.2).2))
  · refine (holo N.ho N.hc N.hne (φ := fun w => Gs cs Q (Z r i) w n) ((continuous_apply n).comp_continuousOn N.S.cont) (fun w hw => differentiableAt_pi.1 (N.S.inn w hw).1.differentiableAt n) isOpen_Ioo fun t ht => ?_).sub
      (holo N'.ho N'.hc N'.hne (φ := fun w => Gs cs Q (Z (Function.update r l (r l - 1)) i) w n) ((continuous_apply n).comp_continuousOn N'.S.cont) (fun w hw => differentiableAt_pi.1 (N'.S.inn w hw).1.differentiableAt n) isOpen_Ioo fun t ht => ?_)
    · have := (m1 (t : ℂ) (by simpa using ht.1.le) (by simpa using ht.2)).1
      rw [tk_cl, mem_tk, re_pt] at this; rw [re_rc]; simpa using this
    · have := (m1 (t : ℂ) (by simpa using ht.1.le) (by simpa using ht.2)).2
      rw [tk_cl, mem_tk, re_pt] at this; rw [re_rc]; simpa using this
  · filter_upwards [Ioo_mem_nhdsGT t1] with t ht
    have h3 := s2 (sb e S r i + t • sb e S r j) (by have := t2 t (by rw [abs_of_pos ht.1]; exact ht.2); rwa [sb_in hi] at this ⊢) (co_pt hji ht.1.le)
      (by rw [map_add, map_smul, co_self, co_self, ite_eq_right hli.symm, ite_eq_right hjl]; simp) 0 le_rfl s1
    simp only [Complex.ofReal_zero, zero_mul, neg_zero, zero_smul, add_zero] at h3
    rw [pt_real, h3, sub_self]

/-- **the section in one direction depends only on the number of half turns in this direction** -/
theorem Star.keep (St : Star cs Q e S p Z φ D) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hr : ∀ l, r l ≤ 2 * p) (hr' : ∀ l, r' l ≤ 2 * p) (hi : i ∈ S) (hji : j ≠ i) (hj : j ∈ S ∨ r j = r' j) :
    ∃ ε > 0, ∀ w : ℂ, 0 ≤ w.re → w.re < ε → Gs cs Q (Z r i) (pt (sb e S r) i j w) = Gs cs Q (Z r' i) (pt (sb e S r') i j w) := by
  classical
  have key : ∀ (n : ℕ) (r : B → ℕ), (∀ l, r l ≤ 2 * p) → (∑ l, if l ∈ S ∨ l = j then 0 else r l) = n →
      ∃ ε > 0, ∀ w : ℂ, 0 ≤ w.re → w.re < ε → Gs cs Q (Z r i) (pt (sb e S r) i j w) = Gs cs Q (Z (fun l => if l = j then r j else 0) i) (pt (sb e S r) i j w) := by
    intro n
    induction n with
    | zero =>
      intro r hr hn
      refine ⟨1, one_pos, fun w _ _ => ?_⟩
      rw [St.same r (fun l => if l = j then r j else 0) (fun l hl => ?_) i hi]
      by_cases h : l = j
      · simp [h]
      · have := Finset.sum_eq_zero_iff.1 hn l (Finset.mem_univ _)
        rw [ite_eq_right (not_or.2 ⟨hl, h⟩)] at this
        rw [ite_eq_right h, this]
    | succ n ih =>
      intro r hr hn
      obtain ⟨l, hl⟩ : ∃ l, (if l ∈ S ∨ l = j then 0 else r l) ≠ 0 := by
        by_contra h
        push Not at h
        rw [Finset.sum_eq_zero fun l _ => h l] at hn; omega
      have hl1 : ¬ (l ∈ S ∨ l = j) := fun h => hl (ite_eq_left h)
      rw [ite_eq_right hl1] at hl
      push Not at hl1
      obtain ⟨ε₁, a1, a2⟩ := St.keep1 hQ hC hr hl1.1 (by omega) hi hji (Ne.symm hl1.2)
      have hsum : (∑ l', if l' ∈ S ∨ l' = j then 0 else Function.update r l (r l - 1) l') = n := by
        have e1 := Finset.add_sum_erase Finset.univ (fun l' => if l' ∈ S ∨ l' = j then 0 else Function.update r l (r l - 1) l') (Finset.mem_univ l)
        have e2 := Finset.add_sum_erase Finset.univ (fun l' => if l' ∈ S ∨ l' = j then 0 else r l') (Finset.mem_univ l)
        have e3 : ∑ l' ∈ Finset.univ.erase l, (if l' ∈ S ∨ l' = j then 0 else Function.update r l (r l - 1) l') = ∑ l' ∈ Finset.univ.erase l, if l' ∈ S ∨ l' = j then 0 else r l' :=
          Finset.sum_congr rfl fun l' hl' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl')]
        have hl2 : ¬ (l ∈ S ∨ l = j) := not_or.2 hl1
        simp only [ite_eq_right hl2, Function.update_self] at e1 e2
        omega
      obtain ⟨ε₂, b1, b2⟩ := ih _ (dec_le hr l) hsum
      refine ⟨min ε₁ ε₂, lt_min a1 b1, fun w h1 h2 => ?_⟩
      rw [a2 w h1 (h2.trans_le (min_le_left _ _))]
      have h3 := b2 w h1 (h2.trans_le (min_le_right _ _))
      have h4 : pt (sb e S (Function.update r l (r l - 1))) i j w = pt (sb e S r) i j w := by
        unfold pt; rw [(sb_dec (e := e) hl1.1 (by omega : 1 ≤ r l)).2 i (fun h => hl1.1 (h ▸ hi)), (sb_dec (e := e) hl1.1 (by omega : 1 ≤ r l)).2 j (Ne.symm hl1.2)]
      rw [h4, Function.update_of_ne (Ne.symm hl1.2)] at h3
      exact h3
  obtain ⟨ε₁, a1, a2⟩ := key _ r hr rfl
  obtain ⟨ε₂, b1, b2⟩ := key _ r' hr' rfl
  refine ⟨min ε₁ ε₂, lt_min a1 b1, fun w h1 h2 => ?_⟩
  rw [a2 w h1 (h2.trans_le (min_le_left _ _)), b2 w h1 (h2.trans_le (min_le_right _ _))]
  have h4 : pt (sb e S r) i j w = pt (sb e S r') i j w := by unfold pt; rw [sb_eq (Or.inl hi), sb_eq hj]
  rw [h4, St.same _ (fun l => if l = j then r' j else 0) (fun l hl => ?_) i hi]
  split_ifs with h
  · exact hj.resolve_left (h ▸ hl)
  · rfl

/-- the numbers of the facet number `q` of the chain in the direction `k` -/
def rq (p : ℕ) (k : B) (q : ℕ) : B → ℕ := Function.update (fun _ => p) k (2 * p - q)

theorem rq_le (q : ℕ) (l : B) : rq p k q l ≤ 2 * p := by
  unfold rq
  by_cases h : l = k
  · rw [h, Function.update_self]; omega
  · rw [Function.update_of_ne h]; omega

theorem rq_k (q : ℕ) : rq p k q k = 2 * p - q := Function.update_self ..

theorem rq_p : rq p k p = fun _ : B => p := by unfold rq; rw [show 2 * p - p = p by omega]; exact Function.update_eq_self k _

theorem rq_succ {q : ℕ} (hq : q < 2 * p) : Function.update (rq p k q) k (rq p k q k - 1) = rq p k (q + 1) := by
  rw [rq_k]; unfold rq; rw [Function.update_idem]; congr 1

/-- the point over `w` of the section number `q` -/
noncomputable def ch (cs : CoxeterSystem M W) (Q : (B → ℂ) → B → ℂ) (e : Module.Basis B ℝ (B → ℝ)) (S : Set B) (p : ℕ) (Z : (B → ℕ) → B → Set (B → ℂ)) (i k : B) (q : ℕ) (w : ℂ) : B → ℂ := Gs cs Q (Z (rq p k q) i) (pt (sb e S (rq p k q)) i k w)

theorem pt_sb (hi : i ∈ S) (hk : k ∉ S) {q : ℕ} (hq : q ≤ 2 * p) (w : ℂ) : pt (sb e S (rq p k q)) i k w = rc (e i) + ((-1) ^ q * w) • rc (e k) := by
  unfold pt
  rw [sb_in hi, sb_out hk, rq_k, rc_sm, smul_smul]
  have := sg_rev hq 0
  simp only [zero_add] at this
  push_cast; rw [this, mul_comm]

theorem Star.chain (St : Star cs Q e S p Z φ D) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hi : i ∈ S) (hk : k ∉ S) :
    ∃ a₁ > 0, (∀ q ≤ 2 * p, ContinuousOn (ch cs Q e S p Z i k q) (Hd a₁) ∧ ∀ w ∈ Hd a₁, Ip e i k (ch cs Q e S p Z i k q w) ∧ Q (ch cs Q e S p Z i k q w) = rc (e i) + ((-1) ^ q * w) • rc (e k)) ∧
      ∀ q < 2 * p, ∀ b : ℝ, b ∈ Ico 0 a₁ → ch cs Q e S p Z i k q (-(b * Complex.I)) = ch cs Q e S p Z i k (q + 1) (b * Complex.I) := by
  have hki : k ≠ i := fun h => hk (h ▸ hi)
  obtain ⟨r₁, h1, h2⟩ := unif (n := 2 * p) (R := fun q r => ∀ w ∈ Hd r, pt (sb e S (rq p k q)) i k w ∈ closure (TK (Kc Q (Z (rq p k q) i))) ∧ Ip e i k (ch cs Q e S p Z i k q w))
    (fun q r r' _ h h' w hw => h' w ⟨hw.1, hw.2.trans_le h⟩) fun q hq => by
      obtain ⟨δ, d1, d2⟩ := (St.nr hC (rq_le q) hi).plane hQ hki
      refine ⟨δ, d1, fun w hw => ?_⟩
      obtain ⟨d3, d4⟩ := d2 w hw.1 ((le_abs_self _).trans_lt ((Complex.abs_re_le_norm w).trans_lt hw.2))
      exact ⟨d3, ip_sb.1 d4⟩
  obtain ⟨r₂, h3, h4⟩ := unif (n := 2 * p) (R := fun q r => q < 2 * p → ∀ b : ℝ, b ∈ Ico 0 r → ch cs Q e S p Z i k q (-(b * Complex.I)) = ch cs Q e S p Z i k (q + 1) (b * Complex.I))
    (fun q r r' _ h h' hq b hb => h' hq b ⟨hb.1, hb.2.trans_le h⟩) fun q hq => by
      by_cases hq' : q < 2 * p
      · obtain ⟨ε, d1, d2⟩ := St.fl hQ hC (rq_le q) hk (by rw [rq_k]; omega) hi
        refine ⟨ε, d1, fun _ b hb => ?_⟩
        have d3 := d2 (e i) (by simpa using d1) (fun j => by rw [← sb_in (e := e) (r := rq p k q) hi, co_self]; split_ifs <;> norm_num) (by rw [← sb_in (e := e) (r := rq p k q) hi, co_self, ite_eq_right hki.symm]) b hb.1 hb.2
        rw [rq_succ hq'] at d3
        unfold ch
        have e1 : pt (sb e S (rq p k q)) i k (-(b * Complex.I)) = rc (e i) + (-(b * Complex.I)) • rc (sb e S (rq p k q) k) := by unfold pt; rw [sb_in hi]
        have e2 : pt (sb e S (rq p k (q + 1))) i k (b * Complex.I) = pt (sb e S (rq p k q)) i k (-(b * Complex.I)) := by
          rw [pt_sb hi hk (by omega), pt_sb hi hk (by omega), pow_succ]; congr 2; ring
        rw [e2, e1, d3]
      · exact ⟨1, one_pos, fun h => absurd h hq'⟩
  refine ⟨min r₁ r₂, lt_min h1 h3, fun q hq => ⟨?_, fun w hw => ?_⟩, fun q hq b hb => h4 q hq.le hq b ⟨hb.1, hb.2.trans_le (min_le_right _ _)⟩⟩
  · exact (St.nr hC (rq_le q) hi).S.cont.comp pt_cont.continuousOn fun w hw => (h2 q hq w ⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩).1
  · obtain ⟨g1, g2⟩ := h2 q hq w ⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩
    exact ⟨g2, by unfold ch; rw [(St.nr hC (rq_le q) hi).S.val hQ _ g1, pt_sb hi hk hq]⟩

theorem Star.nrD (St : Star cs Q e S p Z φ D) (hC : CELLS cs Q) (i : B) : Nr cs Q (sb e S fun _ => p) i D (Gs cs Q D) := mk_nr hC St.cellD (St.nearD i)

theorem Star.kD [Nontrivial B] (St : Star cs Q e S p Z φ D) (hC : CELLS cs Q) : Kc Q D = Oc (sb e S fun _ => p) := full (hC D St.cellD).1 (hC D St.cellD).2.1 (hC D St.cellD).2.2.2.1 St.nearD

/-- the section of the chamber cell in the plane of `e i` and `e k` -/
theorem Star.secD [Nontrivial B] (St : Star cs Q e S p Z φ D) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) {η : B → ℝ} (hη : ∀ l, 0 ≤ (sb e S fun _ => p).coord l η) :
    η ∈ closure (Kc Q D) ∧ Q (Gs cs Q D (rc η)) = rc η ∧ (∃ u : B → ℝ, Gs cs Q D (rc η) = φ • rc u ∧ ∀ l, 0 ≤ e.coord l u) ∧ ∀ l, e.coord l η = 0 → cc e l (Gs cs Q D (rc η)) = 0 := by
  have h1 : η ∈ closure (Kc Q D) := by rw [St.kD hC]; exact oc_cl hη
  have Sc := gs_sct hC St.cellD
  refine ⟨h1, Sc.val hQ _ (rc_mem h1), (St.clD _).1 (Sc.toCl h1), fun l hl => ?_⟩
  obtain ⟨i', hi'⟩ := exists_ne l
  obtain ⟨u, -, -, h2⟩ := sb_sg (e := e) (S := S) (r := fun _ => p) (l := l)
  exact cc_sb _ |>.1 ((St.nrD hC i').wall hQ St.cellD (St.kD hC) hi'.symm hη (by rw [h2, hl, mul_zero]))

end Stars

end BLT

end

section

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

set_option linter.unusedSimpArgs false

namespace BLT

open Topology Filter Set

open F16 CLCHART CLHALF CLFOLDOPP EVEN PLN

theorem Hub.mono {P : ℂ × ℂ → ℂ × ℂ} {p : ℕ} {a₁ a₂ : ℝ} {H : ℕ → ℂ → ℂ × ℂ} (h : Hub P p a₁ H) (h0 : 0 < a₂) (h1 : a₂ ≤ a₁) : Hub P p a₂ H where
  pos := h0
  one := h.one
  cont := fun q hq => (h.cont q hq).mono fun w hw => ⟨hw.1, hw.2.trans_le h1⟩
  val := fun q hq w hw => h.val q hq w ⟨hw.1, hw.2.trans_le h1⟩
  mat := fun q hq b hb => h.mat q hq b ⟨hb.1, hb.2.trans_le h1⟩
  zer := h.zer
  chm := fun a ha => h.chm a ⟨ha.1, ha.2.trans_le h1⟩
  sep := h.sep

theorem sgsq (p : ℕ) : (-1 : ℂ) ^ p * (-1) ^ p = 1 := by rw [← mul_pow]; norm_num

section Bridge

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ}

variable {e : Module.Basis B ℝ (B → ℝ)} {i j k l : B} {S T : Set B} {p : ℕ}

variable {Z Z' : (B → ℕ) → B → Set (B → ℂ)} {φ φ' : ℂ} {D D' Zb : Set (B → ℂ)}

theorem sg0 (p : ℕ) : ((-1 : ℝ) ^ p) ≠ 0 := pow_ne_zero _ (by norm_num)

theorem vpos {u : B → ℝ} (hφ : φ ≠ 0) (hu : ∀ l, 0 ≤ e.coord l u) (h1 : (cdn e i k (φ • rc u)).1 ≠ 0) (h2 : (cdn e i k (φ • rc u)).2 ≠ 0) : (v (cdn e i k (φ • rc u))).im = 0 ∧ 0 < (v (cdn e i k (φ • rc u))).re := by
  rw [cdn_smul] at h1 h2 ⊢
  rw [v_smul hφ]
  have e1 : cdn e i k (rc u) = ((e.coord i u : ℂ), (e.coord k u : ℂ)) := by unfold cdn; rw [cc_rc, cc_rc]
  rw [e1] at h1 h2 ⊢
  have h3 : e.coord i u ≠ 0 := fun h => h1 (by simp [h])
  have h4 : e.coord k u ≠ 0 := fun h => h2 (by simp [h])
  have h5 : v ((e.coord i u : ℂ), (e.coord k u : ℂ)) = ((e.coord k u / e.coord i u : ℝ) : ℂ) := by simp [v]
  rw [h5, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, div_pos (lt_of_le_of_ne (hu k) h4.symm) (lt_of_le_of_ne (hu i) h3.symm)⟩

theorem co2 (hik : i ≠ k) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (l : B) : 0 ≤ e.coord l (x • e i + y • e k) ∧ (l ≠ i → l ≠ k → e.coord l (x • e i + y • e k) = 0) := by
  rw [map_add, map_smul, map_smul, co_self, co_self, smul_eq_mul, smul_eq_mul]
  refine ⟨by split_ifs <;> positivity, fun h1 h2 => by rw [ite_eq_right h1.symm, ite_eq_right h2.symm]; simp⟩

theorem q0 (hQ : IsQ cs χ m Q) : Q 0 = 0 := by have := hQ.hom 0 0; rwa [zero_smul, zero_pow (Nat.one_le_iff_ne_zero.1 deg_pos), zero_smul] at this

/-- a sign vector of the plane, in the chamber basis -/
theorem coD (hi : i ∈ S) (hik : i ≠ k) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (l : B) : 0 ≤ (sb e S fun _ => p).coord l (x • e i + y • sb e S (fun _ => p) k) ∧ (l ≠ i → l ≠ k → e.coord l (x • e i + y • sb e S (fun _ => p) k) = 0) := by
  have h1 := co2 (e := sb e S fun _ => p) hik hx hy l
  rw [sb_in hi] at h1
  refine ⟨h1.1, fun a b => ?_⟩
  obtain ⟨u, h2, -, h3⟩ := sb_sg (e := e) (S := S) (r := fun _ => p) (l := l)
  have h4 := h1.2 a b
  rw [h3] at h4
  exact (mul_eq_zero.1 h4).resolve_left (by rcases h2 with h | h <;> rw [h] <;> norm_num)

theorem secD2 [Nontrivial B] (St : Star cs Q e S p Z φ D) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hi : i ∈ S) (hik : i ≠ k) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x • e i + y • sb e S (fun _ => p) k ∈ closure (Kc Q D) ∧ Q (Gs cs Q D (rc (x • e i + y • sb e S (fun _ => p) k))) = rc (x • e i + y • sb e S (fun _ => p) k) ∧
      (∃ u : B → ℝ, Gs cs Q D (rc (x • e i + y • sb e S (fun _ => p) k)) = φ • rc u ∧ ∀ l, 0 ≤ e.coord l u) ∧ Ip e i k (Gs cs Q D (rc (x • e i + y • sb e S (fun _ => p) k))) := by
  obtain ⟨h1, h2, h3, h4⟩ := St.secD hQ hC (η := x • e i + y • sb e S (fun _ => p) k) fun l => (coD hi hik hx hy l).1
  exact ⟨h1, h2, h3, fun l a b => h4 l ((coD (p := p) hi hik hx hy l).2 a b)⟩

/-- **the hub of a star** -/
theorem Star.hub [Nontrivial B] (St : Star cs Q e S p Z φ D) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hcb : Cb cs e) (hp : 1 ≤ p) (hi : i ∈ S) (hk : k ∉ S) :
    ∃ a₁ > 0, Hub (PP Q e i k 1 ((-1) ^ p)) p a₁ fun q w => cdn e i k (ch cs Q e S p Z i k q w) := by
  have hki : k ≠ i := fun h => hk (h ▸ hi)
  have hik := hki.symm
  have hP : PM (PP Q e i k 1 ((-1) ^ p)) (deg χ m) := (hcb.pl hik).pm hQ hC one_ne_zero (sg0 p)
  obtain ⟨a₁, ha₁, h1, h2⟩ := St.chain hQ hC hi hk
  have hval : ∀ q ≤ 2 * p, ∀ w ∈ Hd a₁, PP Q e i k 1 ((-1) ^ p) (cdn e i k (ch cs Q e S p Z i k q w)) = (1, (-1) ^ (p + q) * w) := fun q hq w hw => by
    obtain ⟨g1, g2⟩ := (h1 q hq).2 w hw
    rw [pp_iff hcb hQ hik one_ne_zero (sg0 p) g1, g2]
    congr 1
    · simp
    · congr 1; push_cast; rw [pow_add]; linear_combination (-((-1) ^ q * w)) * sgsq p
  refine ⟨a₁, ha₁, ⟨ha₁, hp, fun q hq => cdn_cont.comp_continuousOn (h1 q hq).1, hval, fun q hq b hb => congrArg _ (h2 q hq b hb), ?_, fun a ha => ?_, fun q hq q' hq' hlt _ hE => ?_⟩⟩
  · obtain ⟨-, ε, h3, h4⟩ := (St.nr hC (rq_le (p := p) (k := k) 0) hi).mirr hQ hki
    have h5 := h4 (e i) (by rw [sb_in hi]; simpa using h3) (fun j => by rw [← sb_in (e := e) (r := rq p k 0) hi, co_self]; split_ifs <;> norm_num) (by rw [← sb_in (e := e) (r := rq p k 0) hi, co_self, ite_eq_right hik])
    rw [cc_sb] at h5
    show cc e k (ch cs Q e S p Z i k 0 0) = 0
    unfold ch; rw [pt_sb hi hk (by omega)]; simpa using h5
  · have h3 : ch cs Q e S p Z i k p a = Gs cs Q D (rc ((1 : ℝ) • e i + a • sb e S (fun _ => p) k)) := by unfold ch; rw [rq_p, St.chm i hi, pt_real, sb_in hi, one_smul]
    obtain ⟨-, -, ⟨u, h4, h5⟩, -⟩ := secD2 (p := p) St hQ hC hi hik zero_le_one ha.1.le
    have h6 := hval p (by omega) a (real_hd ha)
    have n1 := hP.ne1 h6
    have n2 : (cdn e i k (ch cs Q e S p Z i k p a)).2 ≠ 0 := fun h => hP.vne h6 (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Complex.ofReal_ne_zero.2 ha.1.ne')) (by unfold v; rw [h, zero_div])
    rw [h3, h4] at n1 n2 ⊢
    exact vpos St.φ0 h5 n1 n2
  · obtain ⟨ε, h3, h4⟩ := St.sep (rq p k q) (rq p k q') (rq_le q) (rq_le q') i hi k hk (by rw [rq_k, rq_k]; omega)
    have cl : ∀ q ≤ 2 * p, ∀ᶠ a : ℝ in 𝓝[>] 0, ch cs Q e S p Z i k q a ∈ closure (Z (rq p k q) i) := fun q hq => by
      obtain ⟨δ, d1, d2⟩ := (St.nr hC (rq_le q) hi).plane hQ hki
      filter_upwards [Ioo_mem_nhdsGT d1] with a ha
      have := (d2 a (by simpa using ha.1.le) (by simpa using ha.2)).1
      unfold ch; rw [pt_real] at this ⊢
      exact (St.nr hC (rq_le q) hi).S.toCl (by rwa [tk_cl, mem_tk, re_rc] at this)
    have ev1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioo 0 ε := Ioo_mem_nhdsGT h3
    have ev2 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioo 0 a₁ := Ioo_mem_nhdsGT ha₁
    obtain ⟨a, g1, g2, g3, g4, g5⟩ := (hE.and ((cl q hq).and ((cl q' hq').and (ev1.and ev2)))).exists
    have e1 := cdn_inj hik ((h1 q hq).2 a (real_hd g5)).1 ((h1 q' hq').2 a (real_hd g5)).1 g1
    refine h4 a g4 _ g2 (by rw [e1]; exact g3) ?_
    rw [((h1 q hq).2 a (real_hd g5)).2, ← pt_sb hi hk hq, pt_real, sb_in hi]

/-- the end of the chain at a belt facet -/
theorem Star.fin (St : Star cs Q e S p Z φ D) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hi : i ∈ S) (hk : k ∉ S) {c q : ℕ} (hc : (-1 : ℝ) ^ c = 1) (hc' : c ≤ 2 * p) (hq : 2 * p - q = c) :
    ∃ ε > (0 : ℝ), ∀ a ∈ Ioo (0 : ℝ) ε, ch cs Q e S p Z i k q (a : ℝ) = Gs cs Q (Z (fun _ => c) i) (rc (e i + a • e k)) := by
  obtain ⟨ε, h1, h2⟩ := St.keep hQ hC (r := rq p k q) (r' := fun _ => c) (rq_le q) (fun _ => hc') hi (fun h : k = i => hk (h ▸ hi)) (Or.inr (by rw [rq_k, hq]))
  refine ⟨ε, h1, fun a ha => ?_⟩
  unfold ch
  rw [h2 a (by simpa using ha.1.le) (by simpa using ha.2), pt_real, sb_in hi, sb_out hk, hc, one_smul]

/-- the belt cell: its cone is the cone on `e`, and for each wall it is near a vector of the wall -/
structure Bc (cs : CoxeterSystem M W) (Q : (B → ℂ) → B → ℂ) (e : Module.Basis B ℝ (B → ℝ)) (Zb : Set (B → ℂ)) : Prop where
  cell : IsCell cs Q Zb
  cone : Kc Q Zb = Oc e
  near : ∀ l, ∃ i, l ≠ i ∧ Ne (Kc Q Zb) e i

theorem Bc.sec (h : Bc cs Q e Zb) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) {η : B → ℝ} (hη : ∀ l, 0 ≤ e.coord l η) :
    η ∈ closure (Kc Q Zb) ∧ Q (Gs cs Q Zb (rc η)) = rc η ∧ ∀ l, e.coord l η = 0 → cc e l (Gs cs Q Zb (rc η)) = 0 := by
  have h1 : η ∈ closure (Kc Q Zb) := by rw [h.cone]; exact oc_cl hη
  refine ⟨h1, (gs_sct hC h.cell).val hQ _ (rc_mem h1), fun l hl => ?_⟩
  obtain ⟨i, h2, h3⟩ := h.near l
  exact (mk_nr hC h.cell h3).wall hQ h.cell h.cone h2 hη hl

theorem Bc.sec2 (h : Bc cs Q e Zb) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hik : i ≠ k) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x • e i + y • e k ∈ closure (Kc Q Zb) ∧ Q (Gs cs Q Zb (rc (x • e i + y • e k))) = rc (x • e i + y • e k) ∧ Ip e i k (Gs cs Q Zb (rc (x • e i + y • e k))) := by
  obtain ⟨h1, h2, h3⟩ := h.sec hQ hC (η := x • e i + y • e k) fun l => (co2 hik hx hy l).1
  exact ⟨h1, h2, fun l a b => h3 l ((co2 hik hx hy l).2 a b)⟩

theorem vert (e : Module.Basis B ℝ (B → ℝ)) (i l : B) : 0 ≤ e.coord l (e i) ∧ (l ≠ i → e.coord l (e i) = 0) := by
  rw [co_self]; exact ⟨by split_ifs <;> norm_num, fun h => ite_eq_right h.symm⟩

/-- the point over a vertex is on the ray of the vertex, not zero -/
theorem ray_ne (hQ : IsQ cs χ m Q) {w : B → ℂ} (h : ∀ l, l ≠ k → cc e l w = 0) (hw : Q w = rc (e k)) : cc e k w ≠ 0 := fun h0 => by
  have h1 : w = 0 := by
    rw [cc_sum (e := e) w]
    exact Finset.sum_eq_zero fun l _ => by
      by_cases hl : l = k
      · rw [hl, h0, zero_smul]
      · rw [h l hl, zero_smul]
  rw [h1, q0 hQ] at hw
  exact e.ne_zero k (funext fun j => by have := congrFun hw j; simp [rc] at this; simpa using this.symm)

theorem Bc.cont (h : Bc cs Q e Zb) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hik : i ≠ k) {f g : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) (hg : ContinuousOn g s) (h1 : ∀ x ∈ s, 0 ≤ f x) (h2 : ∀ x ∈ s, 0 ≤ g x) :
    ContinuousOn (fun x => Gs cs Q Zb (rc (f x • e i + g x • e k))) s :=
  (gcont (gs_sct hC h.cell)).comp ((hf.smul continuousOn_const).add (hg.smul continuousOn_const)) fun x hx => (h.sec2 hQ hC hik (h1 x hx) (h2 x hx)).1

theorem Star.contD [Nontrivial B] (St : Star cs Q e S p Z φ D) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hi : i ∈ S) (hik : i ≠ k) {f g : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) (hg : ContinuousOn g s) (h1 : ∀ x ∈ s, 0 ≤ f x) (h2 : ∀ x ∈ s, 0 ≤ g x) :
    ContinuousOn (fun x => Gs cs Q D (rc (f x • e i + g x • sb e S (fun _ => p) k))) s :=
  (gcont (gs_sct hC St.cellD)).comp ((hf.smul continuousOn_const).add (hg.smul continuousOn_const)) fun x hx => (secD2 St hQ hC hi hik (h1 x hx) (h2 x hx)).1

/-- the scaled points of the belt cell tend to the vertex -/
theorem Bc.lim1 (h : Bc cs Q e Zb) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hik : i ≠ k) :
    Tendsto (fun a : ℝ => ((a ^ (1 / (deg χ m : ℝ)) : ℝ) : ℂ) • cdn e i k (Gs cs Q Zb (rc ((1 : ℝ) • e i + a⁻¹ • e k)))) (𝓝[>] 0) (𝓝 (0, cc e k (Gs cs Q Zb (rc (e k))))) := by
  have h1 : ContinuousOn (fun x : ℝ => Gs cs Q Zb (rc (x • e i + (1 : ℝ) • e k))) (Ici 0) := h.cont hQ hC hik (f := fun x => x) (g := fun _ => 1) continuousOn_id continuousOn_const (fun x hx => hx) fun _ _ => zero_le_one
  have h2 := ((cdn_cont (e := e) (i := i) (k := k)).tendsto _).comp ((h1 0 (mem_Ici.2 le_rfl)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
  have h3 : cdn e i k (Gs cs Q Zb (rc ((0 : ℝ) • e i + (1 : ℝ) • e k))) = (0, cc e k (Gs cs Q Zb (rc (e k)))) := by
    rw [zero_smul, one_smul, zero_add]; unfold cdn
    rw [(h.sec hQ hC (η := e k) fun l => (vert e k l).1).2.2 i ((vert e k i).2 hik)]
  simp only at h2
  rw [h3] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : (0 : ℝ) < a := ha
  simp only [Function.comp]
  rw [← cdn_smul, ← (gs_sct hC h.cell).hom hQ h.cell (h.sec2 hQ hC hik zero_le_one (inv_pos.2 ha').le).1 ha', smul_add, smul_smul, smul_smul, mul_inv_cancel₀ ha'.ne', mul_one]

/-- **THE BRIDGE**: the belt cell and the cell at the other centre agree over the edge -/
theorem bridge [Nontrivial B] (St : Star cs Q e S p Z φ D) (St' : Star cs Q e Sᶜ p Z' φ' D') (hb : Bc cs Q e Zb) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hcb : Cb cs e) (hp : 1 ≤ p) {c c' : ℕ} (hZ : ∀ i ∈ S, Z (fun _ => c) i = Zb)
    (hcc : (c = 2 * p ∧ c' = 0 ∧ φ' = Complex.exp (((p * Real.pi / (deg χ m : ℝ) : ℝ) : ℂ) * Complex.I) * φ) ∨ (c = 0 ∧ c' = 2 * p ∧ φ' = Complex.exp (((-(p * Real.pi / (deg χ m : ℝ)) : ℝ) : ℂ) * Complex.I) * φ)) (hi : i ∈ S) (hk : k ∉ S) :
    ∃ ε > (0 : ℝ), ∀ a ∈ Ioo (0 : ℝ) ε, Gs cs Q (Z' (fun _ => c') k) (rc (e k + a • e i)) = Gs cs Q Zb (rc (e k + a • e i)) := by
  have hki : k ≠ i := fun h => hk (h ▸ hi)
  have hik := hki.symm
  have hk' : k ∈ Sᶜ := hk
  have hi' : i ∉ Sᶜ := fun h => h hi
  have hd1 : 1 ≤ deg χ m := deg_pos
  have hdC : (deg χ m : ℂ) ≠ 0 := by exact_mod_cast (by omega : deg χ m ≠ 0)
  have hdR : (deg χ m : ℝ) ≠ 0 := by exact_mod_cast (by omega : deg χ m ≠ 0)
  have hP : PM (PP Q e i k 1 ((-1) ^ p)) (deg χ m) := (hcb.pl hik).pm hQ hC one_ne_zero (sg0 p)
  have hA : An (PP Q e i k 1 ((-1) ^ p)) := Pl.an hQ
  have h2p : (-1 : ℝ) ^ (2 * p) = 1 := by rw [pow_mul]; norm_num
  have hcs : (-1 : ℝ) ^ c = 1 ∧ (-1 : ℝ) ^ c' = 1 ∧ c ≤ 2 * p ∧ c' ≤ 2 * p ∧ c + c' = 2 * p := by rcases hcc with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> exact ⟨by simp [h2p], by simp [h2p], by omega, by omega, by omega⟩
  obtain ⟨n1, n2, n3, n4, n5⟩ := hcs
  obtain ⟨r₁, a1, hub⟩ := St.hub hQ hC hcb hp hi hk
  obtain ⟨r₂, b1, b2, b3⟩ := St'.chain hQ hC hk' hi'
  obtain ⟨r₃, c1, c2⟩ := St.fin hQ hC hi hk n1 n3 (q := 2 * p - c) (by omega)
  obtain ⟨r₄, d1, d2⟩ := St'.fin hQ hC hk' hi' n2 n4 (q := 2 * p - c') (by omega)
  let a₁ := min (min r₁ r₂) (min r₃ r₄)
  have ha₁ : 0 < a₁ := lt_min (lt_min a1 b1) (lt_min c1 d1)
  have k1 : a₁ ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : a₁ ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : a₁ ≤ r₃ := (min_le_right _ _).trans (min_le_left _ _)
  have k4 : a₁ ≤ r₄ := (min_le_right _ _).trans (min_le_right _ _)
  have hub' := Hub.mono hub ha₁ k1
  have sub2 : Hd a₁ ⊆ Hd r₂ := fun w hw => ⟨hw.1, hw.2.trans_le k2⟩
  let α : ℝ → ℂ × ℂ := fun a => cdn e i k (Gs cs Q Zb (rc ((1 : ℝ) • e i + a • e k)))
  let β : ℝ → ℂ × ℂ := fun a => cdn e i k (Gs cs Q D (rc ((1 : ℝ) • e i + a • sb e S (fun _ => p) k)))
  let K : ℕ → ℂ → ℂ × ℂ := fun q w => cdn e i k (ch cs Q e Sᶜ p Z' k i q w)
  have αc : ContinuousOn α (Ioi 0) := cdn_cont.comp_continuousOn (hb.cont hQ hC hik (f := fun _ => 1) (g := fun x => x) continuousOn_const continuousOn_id (fun _ _ => zero_le_one) fun x hx => le_of_lt hx)
  have αl : ∀ a, 0 < a → PP Q e i k 1 ((-1) ^ p) (α a) = (1, (-1) ^ p * (a : ℂ)) ∧ α a ∈ Lh (PP Q e i k 1 ((-1) ^ p)) := fun a ha => by
    obtain ⟨-, g1, g2⟩ := hb.sec2 hQ hC hik zero_le_one ha.le
    have g3 : Q (Gs cs Q Zb (rc ((1 : ℝ) • e i + a • e k))) = ((1 : ℝ) : ℂ) • rc (e i) + (a : ℂ) • rc (e k) := by rw [g1, rc_add, rc_sm, rc_sm]
    refine ⟨(pp_iff hcb hQ hik one_ne_zero (sg0 p) g2 _).2 ?_, pp_lh hcb hQ hC hik one_ne_zero (sg0 p) g2 one_pos ha g3⟩
    rw [g3]; congr 1
    · simp
    · congr 1; push_cast; linear_combination (-(a : ℂ)) * sgsq p
  have αe : ∀ a ∈ Ioo 0 a₁, α a = cdn e i k (ch cs Q e S p Z i k (2 * p - c) (a : ℝ)) := fun a ha => by
    simp only [α]; rw [c2 a ⟨ha.1, ha.2.trans_le k3⟩, hZ i hi, one_smul]
  have βc : ContinuousOn β (Ioi 0) := cdn_cont.comp_continuousOn (St.contD hQ hC hi hik (f := fun _ => 1) (g := fun x => x) continuousOn_const continuousOn_id (fun _ _ => zero_le_one) fun x hx => le_of_lt hx)
  have βl : ∀ a, 0 < a → PP Q e i k 1 ((-1) ^ p) (β a) = (1, (a : ℂ)) ∧ (v (β a)).im = 0 ∧ 0 < (v (β a)).re := fun a ha => by
    obtain ⟨-, g1, ⟨u, g3, g4⟩, g2⟩ := secD2 St hQ hC hi hik zero_le_one ha.le
    have h1 : PP Q e i k 1 ((-1) ^ p) (β a) = (1, (a : ℂ)) := (pp_iff hcb hQ hik one_ne_zero (sg0 p) g2 _).2 (by
      rw [g1, rc_add, rc_sm, rc_sm, sb_out hk, rc_sm, smul_smul]; congr 1
      · simp
      · congr 1; push_cast; ring)
    refine ⟨h1, ?_⟩
    have n1 := hP.ne1 h1
    have n2 : (β a).2 ≠ 0 := fun h => hP.vne h1 (Complex.ofReal_ne_zero.2 ha.ne') (by unfold v; rw [h, zero_div])
    simp only [β] at n1 n2 ⊢
    rw [g3] at n1 n2 ⊢
    exact vpos St.φ0 g4 n1 n2
  have βe : ∀ a ∈ Ioo 0 a₁, β a = cdn e i k (ch cs Q e S p Z i k p (a : ℝ)) := fun a ha => by
    simp only [β]; unfold ch; rw [rq_p, St.chm i hi, pt_real, sb_in hi, one_smul]
  have Kc : ∀ q ≤ 2 * p, ContinuousOn (K q) (Hd a₁) := fun q hq => cdn_cont.comp_continuousOn ((b2 q hq).1.mono sub2)
  have Kv : ∀ q ≤ 2 * p, ∀ w ∈ Hd a₁, PP Q e i k 1 ((-1) ^ p) (K q w) = ((-1) ^ q * w, (-1) ^ p) := fun q hq w hw => by
    obtain ⟨g1, g2⟩ := (b2 q hq).2 w (sub2 hw)
    refine (pp_iff hcb hQ hik one_ne_zero (sg0 p) g1.sym _).2 ?_
    rw [g2, add_comm]; congr 1
    · simp
    · push_cast; rw [sgsq, one_smul]
  have Km : ∀ q < 2 * p, ∀ b : ℝ, b ∈ Ico 0 a₁ → K q (-(b * Complex.I)) = K (q + 1) (b * Complex.I) := fun q hq b hb => congrArg (cdn e i k) (b3 q hq b ⟨hb.1, hb.2.trans_le k2⟩)
  have K0 : ∀ x : ℝ, (x = p * Real.pi / (deg χ m : ℝ) ∨ x = -(p * Real.pi / (deg χ m : ℝ))) → φ' = Complex.exp ((x : ℂ) * Complex.I) * φ → ∀ a ∈ Ioo 0 a₁, K p (a : ℝ) = (Complex.exp ((x : ℂ) * Complex.I) * ((a ^ (1 / (deg χ m : ℝ)) : ℝ) : ℂ)) • β a⁻¹ := by
    intro x hx hφ a ha
    have hai := inv_pos.2 ha.1
    have hr := Real.rpow_pos_of_pos ha.1 (1 / (deg χ m : ℝ))
    set r := a ^ (1 / (deg χ m : ℝ)) with hrd
    have hrp : r ^ deg χ m = a := by rw [hrd, ← Real.rpow_natCast, ← Real.rpow_mul ha.1.le, one_div, inv_mul_cancel₀ hdR, Real.rpow_one]
    obtain ⟨-, g1, ⟨u, g3, g4⟩, g2⟩ := secD2 St hQ hC hi hik zero_le_one hai.le
    set w := Gs cs Q D (rc ((1 : ℝ) • e i + a⁻¹ • sb e S (fun _ => p) k)) with hw
    have hεd : Complex.exp ((x : ℂ) * Complex.I) ^ deg χ m = (-1) ^ p := by
      rw [← Complex.exp_nat_mul]
      have h1 : ∀ n : ℤ, ((-1 : ℂ) ^ n) = Complex.exp (((n * Real.pi : ℝ) : ℂ) * Complex.I) := fun n => (pi_exp n).symm
      rcases hx with rfl | rfl
      · have := h1 p; rw [zpow_natCast] at this; rw [this]; congr 1; push_cast; field_simp
      · have := h1 (-p); rw [zpow_neg, zpow_natCast, ← inv_pow, show (-1 : ℂ)⁻¹ = -1 by norm_num] at this; rw [this]; congr 1; push_cast; field_simp
    have h1 : (Complex.exp ((x : ℂ) * Complex.I) * (r : ℂ)) • w ∈ closure D' := by
      refine (St'.clD _).2 ⟨r • u, ?_, fun l => by rw [map_smul, smul_eq_mul]; exact mul_nonneg hr.le (g4 l)⟩
      rw [g3, hφ, rc_sm, smul_smul, smul_smul]; congr 1; ring
    have h2 := ((gs_sct hC St'.cellD).clZ hQ St'.cellD h1).2
    have h3 : Q ((Complex.exp ((x : ℂ) * Complex.I) * (r : ℂ)) • w) = rc (e k + a • sb e Sᶜ (fun _ => p) i) := by
      rw [hQ.hom, g1, mul_pow, hεd, ← Complex.ofReal_pow, hrp, sb_out hk, sb_out hi', rc_add, rc_add, rc_sm, rc_sm, rc_sm, rc_sm, rc_sm, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, add_comm]
      have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.1.ne'
      congr 1
      · push_cast
        rw [show (-1 : ℂ) ^ p * a * (a : ℂ)⁻¹ * (-1) ^ p = ((-1) ^ p * (-1) ^ p) * (a * (a : ℂ)⁻¹) by ring, sgsq, mul_inv_cancel₀ ha0, one_mul, one_smul]
      · congr 1; push_cast; ring
    rw [h3] at h2
    simp only [K, β]
    unfold ch
    rw [rq_p, St'.chm k hk', pt_real, sb_in hk', h2, cdn_smul]
  have hu₁ : cc e k (Gs cs Q Zb (rc (e k))) ≠ 0 := by
    obtain ⟨-, g1, g2⟩ := hb.sec hQ hC (η := e k) fun l => (vert e k l).1
    exact ray_ne hQ (fun l hl => g2 l ((vert e k l).2 hl)) g1
  have α1 := hb.lim1 hQ hC hik (k := k)
  have key : ∀ a ∈ Ioo 0 a₁, K (2 * p - c') (a : ℝ) = ((a ^ (1 / (deg χ m : ℝ)) : ℝ) : ℂ) • α a⁻¹ := by
    rcases hcc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · subst h1 h2
      simp only [Nat.sub_self] at αe
      exact compare hP hd1 hA hub' hu₁ αc αl αe α1 βc βl βe Kc Kv Km (K0 _ (Or.inl rfl) h3)
    · subst h1 h2
      simp only [Nat.sub_self, Nat.sub_zero] at αe ⊢
      exact compare' hP hd1 hA hub' hu₁ αc αl αe α1 βc βl βe Kc Kv Km (K0 _ (Or.inr rfl) h3)
  refine ⟨a₁, ha₁, fun a ha => ?_⟩
  have h1 := key a ha
  simp only [K, α] at h1
  have hai := inv_pos.2 ha.1
  have e1 : a • ((1 : ℝ) • e i + a⁻¹ • e k) = (1 : ℝ) • e k + a • e i := by rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ ha.1.ne', mul_one, add_comm]
  rw [← cdn_smul, ← (gs_sct hC hb.cell).hom hQ hb.cell (hb.sec2 hQ hC hik zero_le_one hai.le).1 ha.1, e1, d2 a ⟨ha.1, ha.2.trans_le k4⟩] at h1
  have g1 := ((b2 (2 * p - c') (by omega)).2 a (real_hd ⟨ha.1, ha.2.trans_le k2⟩)).1
  rw [d2 a ⟨ha.1, ha.2.trans_le k4⟩] at g1
  have g2 := (hb.sec2 hQ hC hki zero_le_one ha.1.le).2.2
  have := cdn_inj hik g1.sym g2.sym h1
  rwa [one_smul] at this

/-- **THE EDGE**: the belt cell and the chamber cell at the other centre agree over the edge between two vertices of one time -/
theorem edgeB [Nontrivial B] (St : Star cs Q e T p Z φ D) (hb : Bc cs Q e Zb) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hcb : Cb cs e) (hik : i ≠ k) (hi : i ∈ T) (hk : k ∈ T) {s : ℝ} (hs : s = 1 ∨ s = -1) (hφ : φ ^ deg χ m = s)
    (e1 : Gs cs Q Zb (rc (e i)) = Gs cs Q D (rc (e i))) (e2 : Gs cs Q Zb (rc (e k)) = Gs cs Q D (rc (e k))) : ∀ a : ℝ, 0 < a → Gs cs Q Zb (rc (e i + a • e k)) = Gs cs Q D (rc (e i + a • e k)) := by
  have hd1 : 1 ≤ deg χ m := deg_pos
  have hs0 : s ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hss : (s : ℂ) * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hP : PM (PP Q e i k s s) (deg χ m) := (hcb.pl hik).pm hQ hC hs0 hs0
  have hA : An (PP Q e i k s s) := Pl.an hQ
  have ebk : sb e T (fun _ => p) k = e k := sb_in hk
  have bd : Bc cs Q (sb e T fun _ => p) D := ⟨St.cellD, St.kD hC, fun l => by obtain ⟨i', h⟩ := exists_ne l; exact ⟨i', h.symm, St.nearD i'⟩⟩
  have ebi : sb e T (fun _ => p) i = e i := sb_in hi
  have mk : ∀ {G : (B → ℂ) → B → ℂ}, ContinuousOn (fun a : ℝ => G (rc ((1 : ℝ) • e i + a • e k))) (Ici 0) → (∀ a : ℝ, 0 ≤ a → Q (G (rc ((1 : ℝ) • e i + a • e k))) = rc ((1 : ℝ) • e i + a • e k) ∧ Ip e i k (G (rc ((1 : ℝ) • e i + a • e k)))) →
      cc e k (G (rc (e i))) = 0 → Tendsto (fun a : ℝ => ((a ^ (1 / (deg χ m : ℝ)) : ℝ) : ℂ) • cdn e i k (G (rc ((1 : ℝ) • e i + a⁻¹ • e k)))) (𝓝[>] 0) (𝓝 (0, cc e k (G (rc (e k))))) →
      Edg (PP Q e i k s s) (deg χ m) (φ⁻¹ * cc e i (G (rc (e i)))) (φ⁻¹ * cc e k (G (rc (e k)))) fun a => φ⁻¹ • cdn e i k (G (rc ((1 : ℝ) • e i + a • e k))) := by
    intro G g1 g2 g3 g4
    have hφi : φ⁻¹ ^ deg χ m * s = 1 := by rw [inv_pow, hφ]; exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hs0)
    refine ⟨((cdn_cont.comp_continuousOn g1).const_smul φ⁻¹).mono Ioi_subset_Ici_self, fun a ha => ?_, ?_, ?_⟩
    · obtain ⟨g5, g6⟩ := g2 a ha.le
      rw [← cdn_smul]
      have g7 : Q (φ⁻¹ • G (rc ((1 : ℝ) • e i + a • e k))) = (s : ℂ) • rc ((1 : ℝ) • e i + a • e k) := by
        rw [hQ.hom, g5]; congr 1; linear_combination (s : ℂ) * hφi - φ⁻¹ ^ deg χ m * hss
      have hreg : cdn e i k (φ⁻¹ • G (rc ((1 : ℝ) • e i + a • e k))) ∈ Lh (PP Q e i k s s) := by
        rw [cdn_smul]
        refine (hcb.pl hik).lh hQ hC hs0 hs0 ?_ ?_
        · refine smul_ne_zero (inv_ne_zero St.φ0) fun h => ?_
          have h8 : G (rc ((1 : ℝ) • e i + a • e k)) = 0 := by rw [← io_cdn hik g6, h]; simp [io]
          rw [h8, q0 hQ] at g5
          have h9 : (1 : ℝ) • e i + a • e k = 0 := funext fun j => by have := congrFun g5 j; simp [rc] at this; simp; exact_mod_cast this.symm
          have := congrArg (e.coord i) h9
          rw [map_add, map_smul, map_smul, co_self, co_self, ite_eq_left rfl, ite_eq_right hik.symm] at this; simp at this
        · intro μ hμ
          rw [io_smul, map_smul, smul_eq_mul] at hμ
          have h1 := (mul_eq_zero.1 hμ).resolve_left (inv_ne_zero St.φ0)
          rw [io_cdn hik g6] at h1
          have h2 := mir hQ μ h1
          rw [g5, pr_rc] at h2
          have h3 : lr M (rt cs μ) ((1 : ℝ) • e i + a • e k) = 0 := by exact_mod_cast h2
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul] at h3
          rcases hcb.reg μ with hs | hs
          · have a1 := hs i; have a2 := mul_nonneg ha.le (hs k)
            exact ⟨by linarith, (mul_eq_zero.1 (by linarith : a * lr M (rt cs μ) (e k) = 0)).resolve_left ha.ne'⟩
          · have a1 := hs i; have a2 := mul_nonpos_of_nonneg_of_nonpos ha.le (hs k)
            exact ⟨by linarith, (mul_eq_zero.1 (by linarith : a * lr M (rt cs μ) (e k) = 0)).resolve_left ha.ne'⟩
      refine ⟨(pp_iff hcb hQ hik hs0 hs0 (g6.smul _) _).2 ?_, hreg⟩
      rw [g7, rc_add, rc_sm, rc_sm, smul_add, smul_smul, smul_smul]; simp
    · have h1 := (((cdn_cont (e := e) (i := i) (k := k)).tendsto _).comp ((g1 0 (mem_Ici.2 le_rfl)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))).const_smul φ⁻¹
      have h2 : φ⁻¹ • cdn e i k (G (rc ((1 : ℝ) • e i + (0 : ℝ) • e k))) = (φ⁻¹ * cc e i (G (rc (e i))), 0) := by
        rw [one_smul, zero_smul, add_zero]; unfold cdn; rw [g3]; simp
      simp only at h1
      rw [h2] at h1; exact h1
    · have h1 := g4.const_smul φ⁻¹
      rw [show φ⁻¹ • ((0 : ℂ), cc e k (G (rc (e k)))) = (0, φ⁻¹ * cc e k (G (rc (e k)))) by simp] at h1
      exact h1.congr fun a => smul_comm _ _ _
  have E1 := mk (G := Gs cs Q Zb) (hb.cont hQ hC hik (f := fun _ => 1) (g := fun x => x) continuousOn_const continuousOn_id (fun _ _ => zero_le_one) fun x hx => hx) (fun a ha => (hb.sec2 hQ hC hik zero_le_one ha).2)
    ((hb.sec hQ hC (η := e i) fun l => (vert e i l).1).2.2 k ((vert e i k).2 hik.symm)) (hb.lim1 hQ hC hik)
  have b2 : ∀ a : ℝ, 0 ≤ a → (1 : ℝ) • e i + a • e k ∈ closure (Kc Q D) ∧ Q (Gs cs Q D (rc ((1 : ℝ) • e i + a • e k))) = rc ((1 : ℝ) • e i + a • e k) ∧ (∃ u : B → ℝ, Gs cs Q D (rc ((1 : ℝ) • e i + a • e k)) = φ • rc u ∧ ∀ l, 0 ≤ e.coord l u) ∧ Ip e i k (Gs cs Q D (rc ((1 : ℝ) • e i + a • e k))) :=
    fun a ha => by have := secD2 (x := 1) (y := a) St hQ hC hi hik zero_le_one ha; rwa [ebk] at this
  have b3 : cc e k (Gs cs Q D (rc (e i))) = 0 := by
    have := (bd.sec hQ hC (η := sb e T (fun _ => p) i) fun l => (vert _ i l).1).2.2 k ((vert _ i k).2 hik.symm)
    rw [ebi] at this; exact (cc_sb _).1 this
  have b4 : cc e i (Gs cs Q D (rc (e k))) = 0 := by
    have := (bd.sec hQ hC (η := sb e T (fun _ => p) k) fun l => (vert _ k l).1).2.2 i ((vert _ k i).2 hik)
    rw [ebk] at this; exact (cc_sb _).1 this
  have E2 := mk (G := Gs cs Q D) (by have := St.contD hQ hC hi hik (f := fun _ => 1) (g := fun x => x) (s := Ici 0) continuousOn_const continuousOn_id (fun _ _ => zero_le_one) fun x hx => hx; simp only [ebk] at this; exact this)
    (fun a ha => ⟨(b2 a ha).2.1, (b2 a ha).2.2.2⟩) b3 (by
      have h1 : ContinuousOn (fun x : ℝ => Gs cs Q D (rc (x • e i + (1 : ℝ) • e k))) (Ici 0) := by
        have := St.contD hQ hC hi hik (f := fun x => x) (g := fun _ => 1) (s := Ici 0) continuousOn_id continuousOn_const (fun x hx => hx) fun _ _ => zero_le_one
        simp only [ebk] at this; exact this
      have h2 := ((cdn_cont (e := e) (i := i) (k := k)).tendsto _).comp ((h1 0 (mem_Ici.2 le_rfl)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
      have h3 : cdn e i k (Gs cs Q D (rc ((0 : ℝ) • e i + (1 : ℝ) • e k))) = (0, cc e k (Gs cs Q D (rc (e k)))) := by
        rw [zero_smul, one_smul, zero_add]; unfold cdn; rw [b4]
      simp only at h2
      rw [h3] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with a ha
      have ha' : (0 : ℝ) < a := ha
      simp only [Function.comp]
      rw [← cdn_smul, ← (gs_sct hC St.cellD).hom hQ St.cellD (b2 a⁻¹ (inv_pos.2 ha').le).1 ha', smul_add, smul_smul, smul_smul, mul_inv_cancel₀ ha'.ne', mul_one])
  rw [e1, e2] at E1
  have h0 : (φ⁻¹ * cc e i (Gs cs Q D (rc (e i)))).im = 0 := by
    obtain ⟨-, -, ⟨u, h1, -⟩, -⟩ := b2 0 le_rfl
    rw [one_smul, zero_smul, add_zero] at h1
    rw [h1, map_smul, cc_rc, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ St.φ0, one_mul, Complex.ofReal_im]
  have key := edge hP hd1 hA h0 E1 E2 fun a ha => by
    obtain ⟨-, -, ⟨u, h1, h2⟩, -⟩ := b2 a ha.le
    have h3 := (E2.lift a ha).1
    have n1 := hP.ne1 h3
    have n2 := hP.vne h3 (Complex.ofReal_ne_zero.2 ha.ne')
    rw [v_smul (inv_ne_zero St.φ0)] at n2 ⊢
    have n1' : (cdn e i k (Gs cs Q D (rc ((1 : ℝ) • e i + a • e k)))).1 ≠ 0 := fun h => n1 (by simp only [Prod.smul_fst, h, smul_zero])
    have n2' : (cdn e i k (Gs cs Q D (rc ((1 : ℝ) • e i + a • e k)))).2 ≠ 0 := fun h => n2 (by unfold v; rw [h, zero_div])
    rw [h1] at n1' n2' ⊢
    exact vpos St.φ0 h2 n1' n2'
  intro a ha
  have h1 := key a ha
  have h2 := smul_right_injective _ (inv_ne_zero St.φ0) h1
  have := cdn_inj hik (hb.sec2 hQ hC hik zero_le_one ha.le).2.2 (b2 a ha.le).2.2.2 h2
  rwa [one_smul] at this

/-- **the belt cell is the cell at each vertex of the other time**, over the edges -/
theorem coreB [Nontrivial B] (St : Star cs Q e S p Z φ D) (St' : Star cs Q e Sᶜ p Z' φ' D') (hb : Bc cs Q e Zb) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hcb : Cb cs e) (hp : 1 ≤ p) {c c' : ℕ} (hZ : ∀ i ∈ S, Z (fun _ => c) i = Zb) (hS : S.Nonempty)
    (hcc : (c = 2 * p ∧ c' = 0 ∧ φ' = Complex.exp (((p * Real.pi / (deg χ m : ℝ) : ℝ) : ℂ) * Complex.I) * φ) ∨ (c = 0 ∧ c' = 2 * p ∧ φ' = Complex.exp (((-(p * Real.pi / (deg χ m : ℝ)) : ℝ) : ℂ) * Complex.I) * φ))
    {s : ℝ} (hs : s = 1 ∨ s = -1) (hφ : φ' ^ deg χ m = s) (hk : k ∉ S) :
    Gs cs Q (Z' (fun _ => c') k) (rc (e k)) = Gs cs Q Zb (rc (e k)) ∧ ∀ j, j ≠ k → ∃ ε > (0 : ℝ), ∀ a ∈ Ioo (0 : ℝ) ε, Gs cs Q (Z' (fun _ => c') k) (rc (e k + a • e j)) = Gs cs Q Zb (rc (e k + a • e j)) := by
  have hc' : c' ≤ 2 * p := by rcases hcc with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> omega
  have hc1 : (-1 : ℝ) ^ c' = 1 := by rcases hcc with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> simp [pow_mul]
  have v0 : ∀ k, k ∉ S → Gs cs Q (Z' (fun _ => c') k) (rc (e k)) = Gs cs Q Zb (rc (e k)) := fun k hk => by
    obtain ⟨i, hi⟩ := hS
    have hki : k ≠ i := fun h => hk (h ▸ hi)
    obtain ⟨ε, h1, h2⟩ := bridge St St' hb hQ hC hcb hp hZ hcc hi hk
    have hk' : k ∈ Sᶜ := hk
    have hi' : i ∉ Sᶜ := fun h => h hi
    have N := St'.nr hC (r := fun _ => c') (fun _ => hc') hk'
    obtain ⟨δ, d1, d2⟩ := N.plane hQ hki.symm
    have e0 : ∀ a : ℝ, pt (sb e Sᶜ fun _ => c') k i a = rc (e k + a • e i) := fun a => by rw [pt_real, sb_in hk', sb_out hi', hc1, one_smul]
    have t0 : Tendsto (fun a : ℝ => rc (e k + a • e i)) (𝓝[>] 0) (𝓝 (rc (e k))) := by
      have : Continuous fun a : ℝ => rc (e k + a • e i) := rc_cont.comp (by fun_prop)
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have m1 : ∀ a : ℝ, 0 ≤ a → a < δ → rc (e k + a • e i) ∈ closure (TK (Kc Q (Z' (fun _ => c') k))) := fun a h h' => by rw [← e0]; exact (d2 a (by simpa using h) (by simpa using h')).1
    have m2 : ∀ a : ℝ, 0 ≤ a → rc (e k + a • e i) ∈ closure (TK (Kc Q Zb)) := fun a h => by have := (hb.sec2 hQ hC hki zero_le_one h).1; rw [one_smul] at this; exact rc_mem this
    have t1 : Tendsto (fun a : ℝ => Gs cs Q (Z' (fun _ => c') k) (rc (e k + a • e i))) (𝓝[>] 0) (𝓝 (Gs cs Q (Z' (fun _ => c') k) (rc (e k)))) :=
      (N.S.cont _ (by have := m1 0 le_rfl d1; simpa using this)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t0, by filter_upwards [Ioo_mem_nhdsGT d1] with a ha using m1 a ha.1.le ha.2⟩)
    have t2 : Tendsto (fun a : ℝ => Gs cs Q Zb (rc (e k + a • e i))) (𝓝[>] 0) (𝓝 (Gs cs Q Zb (rc (e k)))) :=
      ((gs_sct hC hb.cell).cont _ (by have := m2 0 le_rfl; simpa using this)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t0, by filter_upwards [self_mem_nhdsWithin] with a ha using m2 a (le_of_lt ha)⟩)
    exact tendsto_nhds_unique (t1.congr' (by filter_upwards [Ioo_mem_nhdsGT h1] with a ha using h2 a ha)) t2
  refine ⟨v0 k hk, fun j hj => ?_⟩
  by_cases hjS : j ∈ S
  · exact bridge St St' hb hQ hC hcb hp hZ hcc hjS hk
  · have hk' : k ∈ Sᶜ := hk
    have hj' : j ∈ Sᶜ := hjS
    have kp : ∀ k j, k ∉ S → j ∉ S → j ≠ k → ∃ ε > 0, ∀ a : ℝ, 0 ≤ a → a < ε → Gs cs Q (Z' (fun _ => c') k) (rc (e k + a • e j)) = Gs cs Q D' (rc (e k + a • e j)) := fun k j hk hj hjk => by
      have hk' : k ∈ Sᶜ := hk
      have hj' : j ∈ Sᶜ := hj
      obtain ⟨ε, h1, h2⟩ := St'.keep hQ hC (r := fun _ => c') (r' := fun _ => p) (fun _ => hc') (fun _ => by omega) hk' hjk (Or.inl hj')
      refine ⟨ε, h1, fun a h h' => ?_⟩
      have := h2 a (by simpa using h) (by simpa using h')
      rwa [pt_real, pt_real, sb_in hk', sb_in hj', sb_in hk', sb_in hj', St'.chm k hk'] at this
    have w0 : ∀ k j, k ∉ S → j ∉ S → j ≠ k → Gs cs Q Zb (rc (e k)) = Gs cs Q D' (rc (e k)) := fun k j hk hj hjk => by
      obtain ⟨ε, h1, h2⟩ := kp k j hk hj hjk
      have := h2 0 le_rfl h1
      rw [zero_smul, add_zero] at this
      rw [← v0 k hk, this]
    have E := edgeB St' hb hQ hC hcb hj.symm hk' hj' hs hφ (w0 k j hk hjS hj) (w0 j k hjS hk hj.symm)
    obtain ⟨ε, h1, h2⟩ := kp k j hk hjS hj
    exact ⟨ε, h1, fun a ha => by rw [h2 a ha.1.le ha.2, E a ha.1]⟩

end Bridge

end BLT

end

section

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

set_option linter.unusedSimpArgs false

namespace BLT

open Topology Filter Set

open F16 CLCHART CLHALF CLFOLDOPP EVEN PLN

section Cham

open EV6 (wC_inv wC_inv')

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable {e : Module.Basis B ℝ (B → ℝ)}

/-- the coefficients of a root have one sign -/
theorem root_sg (cs : CoxeterSystem M W) (μ : W × B) : (∀ l, 0 ≤ rt cs μ l) ∨ ∀ l, rt cs μ l ≤ 0 := by
  have h0 : rt cs μ ∈ roots cs := ⟨μ.1, μ.2, rfl⟩
  rcases (F24.Glue.root_nonneg_or_nonpos cs _ h0).1 with h | h
  · exact Or.inl fun l => h l
  · exact Or.inr fun l => h l

theorem lr_fs (b u : B →₀ ℝ) : lr M b (fun j => u j) = F16.CoxeterMatrix.geometricForm M b u := by
  have h1 := pr_rc (M := M) b fun j => u j
  rw [rc_cv, CLSOL.pr_cv] at h1
  exact_mod_cast h1.symm

theorem gf_w (cs : CoxeterSystem M W) (b : B →₀ ℝ) (l : B) : F16.CoxeterMatrix.geometricForm M b (TWM.fundW M l) = b l / 2 := by
  have h := ip_om (cs := cs) b l
  rw [VIII11M.ip_gf] at h; linarith

theorem rt_mul (w : W) (μ : W × B) : F16.CoxeterSystem.geometricRepresentation cs w (rt cs μ) = rt cs (w * μ.1, μ.2) := (F16.Glue.geometricRepresentation_mul_apply cs w μ.1 _).symm

/-- the vectors of one element of `W` at the weights are a chamber basis -/
theorem cb_of (w : W) (he : ∀ l, e l = fun j => F16.CoxeterSystem.geometricRepresentation cs w (TWM.fundW M l) j) : Cb cs e := by
  have h1 : ∀ μ l, lr M (rt cs μ) (e l) = rt cs (w⁻¹ * μ.1, μ.2) l / 2 := fun μ l => by
    rw [he, lr_fs, gf_act, rt_mul, gf_w cs]
  refine ⟨fun μ => ?_, fun l => ⟨(w, l), ?_, fun l' hl' => ?_⟩⟩
  · rcases root_sg cs (w⁻¹ * μ.1, μ.2) with h | h
    · exact Or.inl fun l => by rw [h1]; have := h l; positivity
    · exact Or.inr fun l => by rw [h1]; have := h l; linarith
  · rw [h1]; dsimp only; rw [inv_mul_cancel]; simp [rt, F16.Glue.geometricRepresentation_one_apply, simpleRoot]
  · rw [h1]; dsimp only; rw [inv_mul_cancel]; simp [rt, F16.Glue.geometricRepresentation_one_apply, simpleRoot, hl'.symm]

/-- the closed chamber, real vectors -/
def chN (M : CoxeterMatrix B) : Set (B → ℝ) := {v | ∀ j, 0 ≤ lr M (simpleRoot j) v}

theorem clC (cs : CoxeterSystem M W) (z : B → ℂ) : z ∈ closure (Cham M) ↔ ∃ v ∈ chN M, z = rc v := by
  constructor
  · intro hz
    have h1 : IsClosed {z : B → ℂ | (∀ i, (z i).im = 0) ∧ ∀ j, 0 ≤ (pr M (simpleRoot j) z).re} := by
      refine IsClosed.and ?_ ?_
      · simp only [setOf_forall]; exact isClosed_iInter fun i => isClosed_eq (Complex.continuous_im.comp (continuous_apply i)) continuous_const
      · simp only [setOf_forall]; exact isClosed_iInter fun j => isClosed_le continuous_const (Complex.continuous_re.comp (pr M (simpleRoot j)).continuous)
    have h2 : Cham M ⊆ {z : B → ℂ | (∀ i, (z i).im = 0) ∧ ∀ j, 0 ≤ (pr M (simpleRoot j) z).re} := by
      rintro _ ⟨v, rfl, hv⟩; exact ⟨fun i => by simp [rc], fun j => (hv j).le⟩
    obtain ⟨h3, h4⟩ := closure_minimal h2 h1 hz
    exact ⟨re z, fun j => by rw [← pr_re]; exact h4 j, funext fun i => Complex.ext rfl (by simpa [rc, re] using h3 i)⟩
  · rintro ⟨v, hv, rfl⟩
    let s : B →₀ ℝ := ∑ i, TWM.fundW M i
    have hs : ∀ j, lr M (simpleRoot j) (fun i => s i) = 1 / 2 := fun j => by
      rw [lr_fs]; simp only [s, map_sum, gf_om (cs := cs)]; simp
    have h4 : Tendsto (fun t : ℝ => rc (v + t • fun i => s i)) (𝓝[>] 0) (𝓝 (rc v)) := by
      have : Continuous fun t : ℝ => rc (v + t • fun i => s i) := rc_cont.comp (by fun_prop)
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    refine mem_closure_of_tendsto h4 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine ⟨_, rfl, fun j => ?_⟩
    rw [pr_rc, Complex.ofReal_re, map_add, map_smul, hs, smul_eq_mul]
    have := hv j
    have : (0 : ℝ) < t := ht
    linarith

theorem rc_sumB (u : B → ℝ) : rc u = ∑ l, (e.coord l u : ℂ) • rc (e l) := by
  conv_lhs => rw [← e.sum_repr u]
  funext j
  simp [rc, Finset.sum_apply]

/-- a root as a functional on real vectors -/
theorem lr_lin (b : B →₀ ℝ) (v : B → ℝ) : lr M b v = ∑ j, b j * lr M (simpleRoot j) v := by
  have h0 : b = ∑ i, b i • (simpleRoot i : B →₀ ℝ) := by ext j; rw [Finset.sum_apply']; simp [simpleRoot, Finsupp.single_apply]
  rw [lr_ap]
  conv_lhs => rw [h0]
  simp only [lr_ap, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem wC_cont (g : W) : Continuous (wC cs g) := by unfold wC; fun_prop

/-- **the closure of a rotated chamber cell** that has the points `φ e_i` in its closure is the closed cone on these points -/
theorem cl_cham (hcb : Cb cs e) {φ c : ℂ} (hφ : φ ≠ 0) (hc : c ≠ 0) (g : W) (hv : ∀ i, φ • rc (e i) ∈ closure ((fun z => c • wC cs g z) '' Cham M)) (z : B → ℂ) :
    z ∈ closure ((fun z => c • wC cs g z) '' Cham M) ↔ ∃ u : B → ℝ, z = φ • rc u ∧ ∀ l, 0 ≤ e.coord l u := by
  let T : (B → ℂ) →ₗ[ℂ] (B → ℂ) := ⟨⟨fun z => wC cs g⁻¹ (c⁻¹ • z), fun x y => by rw [smul_add, wC_add]⟩, fun a x => by simp only [RingHom.id_apply]; rw [smul_comm, EVEN.wC_smul]⟩
  have hT : ∀ z, T z = wC cs g⁻¹ (c⁻¹ • z) := fun z => rfl
  have FT : ∀ z, c • wC cs g (T z) = z := fun z => by rw [hT, wC_inv', smul_smul, mul_inv_cancel₀ hc, one_smul]
  have TF : ∀ z, T (c • wC cs g z) = z := fun z => by rw [hT, smul_smul, inv_mul_cancel₀ hc, one_smul, wC_inv]
  have hTc : Continuous T := by show Continuous fun z => wC cs g⁻¹ (c⁻¹ • z); exact (wC_cont _).comp (by fun_prop)
  have key : ∀ z, z ∈ closure ((fun z => c • wC cs g z) '' Cham M) ↔ ∃ v ∈ chN M, T z = rc v := fun z => by
    rw [← clC cs]
    constructor
    · intro h
      exact map_mem_closure hTc h (by rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [TF]; exact hx)
    · intro h
      have := map_mem_closure (f := fun z => c • wC cs g z) (by exact (wC_cont g).const_smul c) h (t := (fun z => c • wC cs g z) '' Cham M) fun x hx => ⟨x, hx, rfl⟩
      rwa [FT] at this
  choose V hV hV' using fun i => (key _).1 (hv i)
  let R : (B → ℝ) →ₗ[ℝ] (B → ℝ) := e.constr ℝ V
  have hR : ∀ u, R u = ∑ l, e.coord l u • V l := fun u => Module.Basis.constr_apply_fintype ..
  have rcs : ∀ a : B → ℝ, rc (∑ l, a l • V l) = ∑ l, (a l : ℂ) • rc (V l) := fun a => by funext j; simp [rc, Finset.sum_apply]
  have hTR : ∀ u, T (φ • rc u) = rc (R u) := fun u => by
    rw [hR, rcs, rc_sumB (e := e) u, Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_comm, map_smul, hV']
  have Tinj : ∀ x y, T x = T y → x = y := fun x y h => by rw [← FT x, h, FT]
  have rcinj : ∀ u v : B → ℝ, rc u = rc v → u = v := fun u v h => funext fun j => by have := congrFun h j; simpa [rc] using this
  rw [key]
  constructor
  · rintro ⟨v, hv1, hv2⟩
    have hsur : Function.Surjective R := by
      refine LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero R).2 fun u hu => ?_)
      have h1 := hTR u
      rw [hu, show rc (0 : B → ℝ) = 0 from funext fun j => by simp [rc], ← map_zero T] at h1
      have h2 := (smul_eq_zero.1 (Tinj _ _ h1)).resolve_left hφ
      exact rcinj _ _ (h2.trans (funext fun j => by simp [rc]))
    obtain ⟨u, rfl⟩ := hsur v
    refine ⟨u, Tinj _ _ (by rw [hv2, hTR]), fun l => ?_⟩
    obtain ⟨μ, m1, m2⟩ := hcb.wal l
    set ν := rt cs (g⁻¹ * μ.1, μ.2) with hν
    have f1 : ∀ l', ((lr M ν (V l') : ℝ) : ℂ) = c⁻¹ * φ * (lr M (rt cs μ) (e l') : ℂ) := fun l' => by
      rw [← pr_rc, ← hV', hT, hν, pr_wC, inv_inv, rt_mul]; dsimp only; rw [mul_inv_cancel_left, map_smul, map_smul, pr_rc]
      simp only [smul_eq_mul]; ring
    have f2 : ∀ l', l' ≠ l → lr M ν (V l') = 0 := fun l' hl' => by have := f1 l'; rw [m2 l' hl'] at this; simpa using this
    have f3 : lr M ν (V l) ≠ 0 := fun h => by
      have := f1 l; rw [h] at this
      exact mul_ne_zero (mul_ne_zero (inv_ne_zero hc) hφ) (Complex.ofReal_ne_zero.2 m1) (by simpa using this.symm)
    have f4 : lr M ν (R u) = e.coord l u * lr M ν (V l) := by
      rw [hR, map_sum]
      rw [Finset.sum_eq_single l (fun l' _ h => by rw [map_smul, f2 l' h, smul_zero]) fun h => absurd (Finset.mem_univ _) h, map_smul, smul_eq_mul]
    rcases root_sg cs (g⁻¹ * μ.1, μ.2) with h | h
    · have g1 : ∀ v ∈ chN M, 0 ≤ lr M ν v := fun v hv => by rw [lr_lin]; exact Finset.sum_nonneg fun j _ => mul_nonneg (h j) (hv j)
      have g2 := g1 _ hv1
      rw [f4] at g2
      exact (mul_nonneg_iff_of_pos_right (lt_of_le_of_ne (g1 _ (hV l)) f3.symm)).1 g2
    · have g1 : ∀ v ∈ chN M, lr M ν v ≤ 0 := fun v hv => by rw [lr_lin]; exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (h j) (hv j)
      have g2 := g1 _ hv1
      rw [f4] at g2
      have g3 := lt_of_le_of_ne (g1 _ (hV l)) f3
      by_contra h5
      have := mul_pos_of_neg_of_neg (not_le.1 h5) g3; linarith
  · rintro ⟨u, rfl, hu⟩
    refine ⟨R u, fun j => ?_, hTR u⟩
    rw [hR, map_sum]
    exact Finset.sum_nonneg fun l _ => by rw [map_smul, smul_eq_mul]; exact mul_nonneg (hu l) (hV l j)

end Cham

end BLT

end

section

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

set_option linter.unusedSimpArgs false

namespace BLT

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC EVEN

open TUBE (Vx Over WallF)

section Fam

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i))

variable {e : Module.Basis B ℝ (B → ℝ)} {s : ℤ} {r r' : B → ℕ} {i l : B}

/-- the places of the time `s` -/
def Pls {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (s : ℤ) : Set B := {i | IsPl χ (s, i)}

/-- the facet number `r`: over the cluster `Mx s r`, with the vectors `± e i` -/
structure Fm (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (s : ℤ) (e : Module.Basis B ℝ (B → ℝ)) (r : B → ℕ) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W) (A : Set (Vx B)) : Prop where
  fct : Fct χ st m (Mx χ st m s r) y f A
  vec : ∀ i, (fun j => y (mx χ st s r i) j) = sb e (Pls χ s) r i

variable {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A A' : Set (Vx B)}

theorem mx_in (hi : i ∈ Pls χ s) : mx χ st s r i = (s, i) := by unfold mx; exact ite_eq_left hi

theorem mx_out (hi : i ∉ Pls χ s) : mx χ st s r i = (dn χ st)^[r i] (s - 1, i) := by unfold mx; exact ite_eq_right hi

theorem mx_congr (h : ∀ l, l ∉ Pls χ s → r l = r' l) : mx χ st s r = mx χ st s r' := funext fun i => by
  by_cases hi : i ∈ Pls χ s
  · rw [mx_in χ hi, mx_in χ hi]
  · rw [mx_out χ hi, mx_out χ hi, h i hi]

theorem sb_congr (h : ∀ l, l ∉ Pls χ s → r l = r' l) (i : B) : sb e (Pls χ s) r i = sb e (Pls χ s) r' i := sb_eq (by by_cases hi : i ∈ Pls χ s; exacts [Or.inl hi, Or.inr (h i hi)])

theorem mx_mem (i : B) : mx χ st s r i ∈ Mx χ st m s r := img_mem χ (mx χ st s r) i

theorem mx_sl {a : ℤ × B} (ha : a ∈ Mx χ st m s r) : ∃ i, SL χ st m (mx χ st s r i) a := by
  obtain ⟨z, hz, h⟩ := ha
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
  exact ⟨i, h⟩

theorem fs_inj {u v : B →₀ ℝ} (h : (fun j => u j) = fun j => v j) : u = v := DFunLike.coe_injective h

include hM hst in
/-- a facet is given by its cluster and its vectors -/
theorem fm_uniq (he : Even m) (h : Fm χ st m s e r y f A) (h' : Fm χ st m s e r' y' f' A') (hr : ∀ l, l ∉ Pls χ s → r l = r' l) : A = A' := by
  have e1 : mx χ st s r = mx χ st s r' := mx_congr χ hr
  have e2 : Mx χ st m s r = Mx χ st m s r' := by unfold Mx; rw [e1]
  have e3 : ∀ a ∈ Mx χ st m s r, y a = y' a := fun a ha => by
    obtain ⟨i, hi⟩ := mx_sl χ ha
    rw [y_lab hM χ hst he h.fct (mx_mem χ i) hi, y_lab hM χ hst he h'.fct (mx_mem χ i) (by rw [← e1]; exact hi)]
    refine fs_inj ?_
    rw [h.vec, h'.vec]; exact sb_congr χ hr i
  ext v
  rw [h.fct.vec, h'.fct.vec, ← e2]
  exact exists_congr fun a => and_congr_right fun ha => by rw [e3 a ha]

include hM hst hm in
theorem enu (hr : ∀ i, r i ≤ m) : Enu χ st m (Mx χ st m s r) (mx χ st s r) := by
  refine ⟨fun i => mx_mem χ i, fun a ha => ?_⟩
  obtain ⟨i, hi⟩ := mx_sl χ ha
  refine ⟨i, hi, fun j hj => ?_⟩
  have w := ((Cmp_def χ).1 (mx_cmp hM χ hm hst s hr)).1
  exact mx_inj hM χ hst s r (win_ne hM χ (w _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))).2 (w _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).2 (SL_trans hM χ hst hj (SL_symm hM χ hst hi)))

include hM hst hm in
/-- **the flip over the place `l`** -/
theorem mx_flip (hr : ∀ i, r i ≤ m) (hl : l ∉ Pls χ s) (h1 : 1 ≤ r l) :
    Add χ st m (Rem χ st m (Mx χ st m s r) (mx χ st s r l)) (mx χ st s (Function.update r l (r l - 1)) l) = Mx χ st m s (Function.update r l (r l - 1)) ∧
      Nxt χ st m (Rem χ st m (Mx χ st m s r) (mx χ st s r l)) (mx χ st s r l) (mx χ st s (Function.update r l (r l - 1)) l) ∧ mx χ st s r l = dn χ st (mx χ st s (Function.update r l (r l - 1)) l) ∧
      ∀ i, i ≠ l → mx χ st s (Function.update r l (r l - 1)) i = mx χ st s r i ∧ mx χ st s r i ∈ Rem χ st m (Mx χ st m s r) (mx χ st s r l) := by
  have hh := PERC.two_h hM χ
  set r' := Function.update r l (r l - 1) with hr'd
  have hr' : ∀ i, r' i ≤ m := fun i => by
    by_cases hi : i = l
    · subst hi; simp only [r', Function.update_self]; have := hr i; omega
    · simp only [r', Function.update_of_ne hi]; exact hr i
  have he : ∀ i, i ≠ l → mx χ st s r' i = mx χ st s r i := fun i hi => by unfold mx; simp only [r', Function.update_of_ne hi]
  have k3 : mx χ st s r l = dn χ st (mx χ st s r' l) := by
    rw [mx_out χ hl, mx_out χ hl, ← Function.iterate_succ_apply' (dn χ st)]; congr 2; simp only [r', Function.update_self]; omega
  have k4 : (mx χ st s r l).1 = (mx χ st s r' l).1 - χ.order := by rw [k3]; rfl
  have k5 : bk χ (mx χ st s r l) (mx χ st s r' l) < 0 := by
    have h8 := e1 hM χ (x := mx χ st s r' l) (y := mx χ st s r' l) rfl
    rw [ite_eq_left rfl] at h8
    rw [k3]; unfold bk at h8 ⊢
    rw [dv_dn hM χ hst, map_neg, LinearMap.neg_apply, h8]; norm_num
  obtain ⟨f1, f2⟩ := img_flip hM χ hm hst (mx_inj hM χ hst s r) (mx_inj hM χ hst s r') (mx_cmp hM χ hm hst s hr) (mx_cmp hM χ hm hst s hr') he (by omega) (by omega) k5
  refine ⟨f1, f2, k3, fun i hi => ⟨he i hi, mx_mem χ i, fun h => hi ?_⟩⟩
  have w := ((Cmp_def χ).1 (mx_cmp hM χ hm hst s hr)).1
  exact (mx_inj hM χ hst s r (win_ne hM χ (w _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))).2 (w _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).2 h)).symm

include hM hst hm in
/-- the vectors after the flip -/
theorem fm_pair (hr : ∀ i, r i ≤ m) (hl : l ∉ Pls χ s) (h1 : 1 ≤ r l) (hA : Fct χ st m (Mx χ st m s r) y f A) (hA' : Fct χ st m (Mx χ st m s (Function.update r l (r l - 1))) y' f' A') (hf : f' (mx χ st s r l).1 = f (mx χ st s r l).1) :
    (∃ v' c, WallF χ st m A A' (VIII11M.cl χ st m (mx χ st s r l) (y (mx χ st s r l))) v' c) ∧ y' (mx χ st s (Function.update r l (r l - 1)) l) = -y (mx χ st s r l) ∧ ∀ i, i ≠ l → y' (mx χ st s (Function.update r l (r l - 1)) i) = y (mx χ st s r i) := by
  obtain ⟨g1, g2, g3, g4⟩ := mx_flip hM χ hm hst hr hl h1
  have hLL : Lp χ m = (m : ℤ) * χ.order + 2 := rfl
  have hh := PERC.two_h hM χ
  have hmh : (χ.order : ℤ) ≤ (m : ℤ) * χ.order := by nlinarith [(by exact_mod_cast hm : (1 : ℤ) ≤ m)]
  obtain ⟨c₀, hw⟩ := TUBE.wallC_ex hM χ hm hst hA.clu (mx_mem χ l) g2
  rw [g1] at hw
  obtain ⟨c, w1, w2⟩ := TUBE.wd_core hM χ hm hst hw hA hA' hf
  refine ⟨⟨_, c, w1⟩, ?_, fun i hi => by rw [(g4 i hi).1]; exact TUBE.wd_y hM χ hm hst w2 (g4 i hi).2⟩
  have t1 : (mx χ st s r l).1 = (mx χ st s (Function.update r l (r l - 1)) l).1 - χ.order := by rw [g3]; rfl
  rw [hA'.el (mx χ st s r l).1 _ ((mem_Wn χ).2 ⟨mx_mem χ l, by omega, by omega⟩), hA.el (mx χ st s r l).1 _ ((mem_Wn χ).2 ⟨mx_mem χ l, le_rfl, by omega⟩), hf, g3, lv_dn hM χ hst, map_neg, neg_neg]

theorem upd_le (hr : ∀ i, r i ≤ m) (l : B) : ∀ i, Function.update r l (r l - 1) i ≤ m := fun i => by
  by_cases hi : i = l
  · subst hi; rw [Function.update_self]; have := hr i; omega
  · rw [Function.update_of_ne hi]; exact hr i

include hM hst hm in
theorem fm_vec (hr : ∀ i, r i ≤ m) (hl : l ∉ Pls χ s) (h1 : 1 ≤ r l) (hA : Fct χ st m (Mx χ st m s r) y f A) (hA' : Fct χ st m (Mx χ st m s (Function.update r l (r l - 1))) y' f' A') (hf : f' (mx χ st s r l).1 = f (mx χ st s r l).1) :
    (∀ i, (fun j => y (mx χ st s r i) j) = sb e (Pls χ s) r i) ↔ ∀ i, (fun j => y' (mx χ st s (Function.update r l (r l - 1)) i) j) = sb e (Pls χ s) (Function.update r l (r l - 1)) i := by
  obtain ⟨-, g1, g2⟩ := fm_pair hM χ hm hst hr hl h1 hA hA' hf
  obtain ⟨d1, d2⟩ := sb_dec (e := e) hl h1
  refine forall_congr' fun i => ?_
  by_cases hi : i = l
  · subst hi
    rw [g1, d1]
    have : (fun j => (-y (mx χ st s r i)) j) = -fun j => y (mx χ st s r i) j := funext fun j => rfl
    rw [this, neg_inj]
  · rw [g2 i hi, d2 i hi]

include hM hst hm in
theorem fm_dn (hr : ∀ i, r i ≤ m) (hl : l ∉ Pls χ s) (h1 : 1 ≤ r l) (h : Fm χ st m s e r y f A) :
    ∃ y' f' A', Fm χ st m s e (Function.update r l (r l - 1)) y' f' A' ∧ ∃ v' c, WallF χ st m A A' (VIII11M.cl χ st m (mx χ st s r l) (y (mx χ st s r l))) v' c := by
  obtain ⟨y', f', hA', hf⟩ := fct_ex hM χ hm hst (mx_cl hM χ hm hst s (upd_le hr l)) (f (mx χ st s r l).1) (mx χ st s r l).1
  exact ⟨y', f', _, ⟨hA', (fm_vec hM χ hm hst hr hl h1 h.fct hA' hf).1 h.vec⟩, (fm_pair hM χ hm hst hr hl h1 h.fct hA' hf).1⟩

include hM hst hm in
theorem fm_up (hr : ∀ i, r i ≤ m) (hl : l ∉ Pls χ s) (h1 : 1 ≤ r l) (h : Fm χ st m s e (Function.update r l (r l - 1)) y f A) : ∃ y' f' A', Fm χ st m s e r y' f' A' := by
  obtain ⟨y', f', hA', hf⟩ := fct_ex hM χ hm hst (mx_cl hM χ hm hst s hr) (f (mx χ st s r l).1) (mx χ st s r l).1
  exact ⟨y', f', _, ⟨hA', (fm_vec hM χ hm hst hr hl h1 hA' h.fct hf.symm).2 h.vec⟩⟩

theorem fm_same (hr : ∀ l, l ∉ Pls χ s → r l = r' l) (h : Fm χ st m s e r y f A) : Fm χ st m s e r' y f A := by
  have e1 : mx χ st s r = mx χ st s r' := mx_congr χ hr
  refine ⟨by have := h.fct; unfold Mx at this ⊢; rwa [← e1], fun i => ?_⟩
  rw [← e1, h.vec, sb_congr χ hr i]

include hM hst hm in
/-- **all facets of the family exist if one exists** -/
theorem fm_all {r₀ : B → ℕ} (hr₀ : ∀ i, r₀ i ≤ m) (h : ∃ y f A, Fm χ st m s e r₀ y f A) (hr : ∀ i, r i ≤ m) : ∃ y f A, Fm χ st m s e r y f A := by
  have key : ∀ (n : ℕ) (r : B → ℕ), (∀ i, r i ≤ m) → ∑ i, r i = n → ((∃ y f A, Fm χ st m s e r y f A) ↔ ∃ y f A, Fm χ st m s e (fun _ => 0) y f A) := by
    intro n
    induction n with
    | zero =>
      intro r hr hs
      have : r = fun _ => 0 := funext fun i => by simpa using Finset.sum_eq_zero_iff.1 hs i (Finset.mem_univ i)
      rw [this]
    | succ n ih =>
      intro r hr hs
      obtain ⟨j, hj⟩ : ∃ j, r j ≠ 0 := by
        by_contra h
        push Not at h
        rw [Finset.sum_eq_zero fun i _ => h i] at hs; omega
      have hs' : ∑ i, Function.update r j (r j - 1) i = n := by
        have e1 := Finset.add_sum_erase Finset.univ (Function.update r j (r j - 1)) (Finset.mem_univ j)
        have e2 := Finset.add_sum_erase Finset.univ r (Finset.mem_univ j)
        have e3 : ∑ i ∈ Finset.univ.erase j, Function.update r j (r j - 1) i = ∑ i ∈ Finset.univ.erase j, r i := Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) ..
        rw [Function.update_self] at e1
        omega
      rw [← ih _ (upd_le hr j) hs']
      by_cases hp : j ∈ Pls χ s
      · have h1 : ∀ l, l ∉ Pls χ s → r l = Function.update r j (r j - 1) l := fun l hl => (Function.update_of_ne (fun h => hl (by rw [h]; exact hp)) ..).symm
        exact ⟨fun ⟨y, f, A, h⟩ => ⟨y, f, A, fm_same χ h1 h⟩, fun ⟨y, f, A, h⟩ => ⟨y, f, A, fm_same χ (fun l hl => (h1 l hl).symm) h⟩⟩
      · exact ⟨fun ⟨y, f, A, h⟩ => by obtain ⟨y', f', A', h', -⟩ := fm_dn hM χ hm hst hr hp (by omega) h; exact ⟨y', f', A', h'⟩, fun ⟨y, f, A, h⟩ => fm_up hM χ hm hst hr hp (by omega) h⟩
  exact (key _ r hr rfl).2 ((key _ r₀ hr₀ rfl).1 h)

theorem Fw_succ (t : ℤ) : Fw χ (t + 1) = Fw χ t * χ.prod (decide (t % 2 = 1)) := by
  unfold Fw
  rcases Int.emod_two_eq_zero_or_one t with h | h
  · rw [show (t + 1) / 2 = t / 2 by omega, ite_eq_right (by omega : ¬ (t + 1) % 2 = 0), ite_eq_left h, mul_one, h]; rfl
  · rw [show (t + 1) / 2 = t / 2 + 1 by omega, ite_eq_left (by omega : (t + 1) % 2 = 0), ite_eq_right (by omega : ¬ t % 2 = 0), mul_one, h, zpow_add_one, mul_assoc]; rfl

theorem lv_succ {t : ℤ} {i : B} (hi : IsPl χ (t + 1, i)) : lv χ (t + 1, i) = F16.CoxeterSystem.geometricRepresentation cs (Fw χ t) (TWM.fundW M i) := by
  unfold lv
  dsimp only
  rw [Fw_succ, F16.Glue.geometricRepresentation_mul_apply]
  congr 1
  have h1 : χ.colour i ≠ decide (t % 2 = 1) := by
    unfold IsPl at hi; dsimp only at hi; rw [hi]
    rcases Int.emod_two_eq_zero_or_one t with h | h
    · rw [h, show (t + 1) % 2 = 1 by omega]; decide
    · rw [h, show (t + 1) % 2 = 0 by omega]; decide
  have h2 := F44.Orth.prod_weight_ne cs χ (ω := fun i => (2 : ℝ) • TWM.fundW M i) (fun i j => by rw [map_smul, gf_om (cs := cs)]; split_ifs <;> simp) h1
  rw [map_smul] at h2
  exact smul_right_injective _ (two_ne_zero : (2 : ℝ) ≠ 0) h2

include hM hst in
theorem dn_even (he : Even m) (t : ℤ) (i : B) : (dn χ st)^[m] (t, i) = (t - (m : ℤ) * χ.order, i) := by
  have ss : ∀ i, st (st i) = i := fun i => congrArg Prod.snd (up_dn hM χ hst (0, i))
  have h1 : ∀ (n : ℕ) (t : ℤ), (dn χ st)^[n + n] (t, i) = (t - ((n + n : ℕ) : ℤ) * χ.order, i) := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [show n + 1 + (n + 1) = (n + n) + 1 + 1 by ring, Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      refine Prod.ext ?_ (ss i)
      simp only [dn]; push_cast; ring
  obtain ⟨n, rfl⟩ := he
  exact h1 n t

include hM hst hm in
/-- **the basis of a belt facet**: a chamber basis; the belt facet is the facet number `0` for the time `s + 1` and the facet number `m` for the time `s` -/
theorem belt_bas (he : Even m) (hA : Fct χ st m (Joint χ st m s ∅) y f A) : ∃ e, Cb cs e ∧ Fm χ st m (s + 1) e (fun _ => 0) y f A ∧ Fm χ st m s e (fun _ => m) y f A := by
  have hLL : Lp χ m = (m : ℤ) * χ.order + 2 := rfl
  have hh := PERC.two_h hM χ
  have c1 : Joint χ st m s ∅ = Mx χ st m (s + 1) fun _ => 0 := by rw [← far_eq hM χ hst, far_zero χ]
  have c2 : Joint χ st m s ∅ = Mx χ st m s fun _ => m := by rw [← far_eq hM χ hst, far_top hM χ hst]
  have hA1 := hA; rw [c1] at hA1
  have hA2 := hA; rw [c2] at hA2
  obtain ⟨e, hbe⟩ := bas_ex' hM χ hm hst he hA1 (enu hM χ hm hst fun _ => Nat.zero_le _)
  have pq : ∀ i, (i ∈ Pls χ s ∧ i ∉ Pls χ (s + 1)) ∨ (i ∉ Pls χ s ∧ i ∈ Pls χ (s + 1)) := fun i => by
    rcases pls_or χ (s + 1) i with h | h
    · exact Or.inr ⟨pls_not χ h s (by omega), h⟩
    · rw [add_sub_cancel_right] at h; exact Or.inl ⟨h, pls_not χ h (s + 1) (by omega)⟩
  have hx : ∀ i, (i ∈ Pls χ s → mx χ st (s + 1) (fun _ => 0) i = (s, i)) ∧ (i ∈ Pls χ (s + 1) → mx χ st (s + 1) (fun _ => 0) i = (s + 1, i)) := fun i => by
    refine ⟨fun h => ?_, fun h => mx_in χ h⟩
    rcases pq i with h' | h'
    · rw [mx_out χ h'.2]; simp
    · exact absurd h h'.1
  refine ⟨e, cb_of (f s * Fw χ s) fun l => ?_, ⟨hA1, fun i => ?_⟩, ⟨hA2, fun i => ?_⟩⟩
  · rw [hbe, F16.Glue.geometricRepresentation_mul_apply]
    have hmn : (0 : ℤ) ≤ (m : ℤ) * χ.order := by positivity
    have h1 : y (mx χ st (s + 1) (fun _ => 0) l) = F16.CoxeterSystem.geometricRepresentation cs (f s) (lv χ (mx χ st (s + 1) (fun _ => 0) l)) := by
      refine hA1.el s _ ((mem_Wn χ).2 ⟨mx_mem χ l, ?_⟩)
      rcases pq l with h | h
      · rw [(hx l).1 h.1]; dsimp only; constructor <;> omega
      · rw [(hx l).2 h.2]; dsimp only; constructor <;> omega
    rw [h1]
    rcases pq l with h | h
    · rw [(hx l).1 h.1]; rfl
    · rw [(hx l).2 h.2, lv_succ χ h.2]
  · rw [← hbe]
    by_cases hi : i ∈ Pls χ (s + 1)
    · rw [sb_in hi]
    · rw [sb_out hi, pow_zero, one_smul]
  · have h1 : sb e (Pls χ s) (fun _ => m) i = e i := by
      by_cases hi : i ∈ Pls χ s
      · rw [sb_in hi]
      · rw [sb_out hi, he.neg_one_pow, one_smul]
    rw [h1, hbe, y_lab hM χ hst he hA1 (mx_mem χ i) ?_]
    rcases pq i with h | h
    · rw [(hx i).1 h.1, mx_in χ h.1]; exact SL_refl χ _
    · rw [(hx i).2 h.2, mx_out χ h.1]
      refine ⟨-1, ?_⟩
      rw [dn_even hM χ hst he]
      unfold shk
      rw [ite_eq_left (((by exact_mod_cast he : Even (m : ℤ))).mul_right (-1))]
      exact Prod.ext (by dsimp only; ring) rfl

end Fam

end BLT

end

section

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

set_option linter.unusedSimpArgs false

namespace BLT

open Topology Filter Set

open F1 F16 FUSSPL VIII11M PERC EVEN CLFOLDOPP

open TUBE (Vx Over WallF)

section StarL

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i))

variable {e : Module.Basis B ℝ (B → ℝ)} {s : ℤ} {r r' : B → ℕ} {i k l : B} {p : ℕ}

variable {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A A' : Set (Vx B)} {C C' : Set (ℤ × B)}

variable {Q : (B → ℂ) → B → ℂ} {lam : Vx B → Set (Vx B) → Set (B → ℂ)}

/-- a real vector as a finitely supported function -/
noncomputable def fs (u : B → ℝ) : B →₀ ℝ := Finsupp.equivFunOnFinite.symm u

/-- the vertex number `i` of the time `s` -/
noncomputable def vt {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (s : ℤ) (e : Module.Basis B ℝ (B → ℝ)) (i : B) : Vx B := VIII11M.cl χ st m (s, i) (fs (e i))

theorem fm_vt (h : Fm χ st m s e r y f A) (hi : i ∈ Pls χ s) : VIII11M.cl χ st m (mx χ st s r i) (y (mx χ st s r i)) = vt χ st m s e i := by
  rw [vt, mx_in χ hi]
  congr 1
  refine fs_inj ?_
  have := h.vec i
  rw [mx_in χ hi, sb_in hi] at this
  rw [this]; rfl

include hM hst hm in
theorem fct_fcs (h : Fct χ st m C y f A) : A ∈ Fcs χ st m := (TUBE.over_fcs hM χ hm hst).1 ⟨C, (TUBE.over_iff hM χ hm hst).2 ⟨y, f, h⟩⟩

theorem fm_mem (h : Fm χ st m s e r y f A) (i : B) : VIII11M.cl χ st m (mx χ st s r i) (y (mx χ st s r i)) ∈ A := (h.fct.vec _).2 ⟨_, mx_mem χ i, rfl⟩

/-- the facet number `r` -/
noncomputable def Fa (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (s : ℤ) (e : Module.Basis B ℝ (B → ℝ)) (r : B → ℕ) : Set (Vx B) := Classical.epsilon fun A => ∃ y f, Fm χ st m s e r y f A

theorem fa_congr (h : ∀ l, l ∉ Pls χ s → r l = r' l) : Fa χ st m s e r = Fa χ st m s e r' := by
  have : (fun A => ∃ y f, Fm χ st m s e r y f A) = fun A => ∃ y f, Fm χ st m s e r' y f A := funext fun A => propext
    ⟨fun ⟨y, f, h'⟩ => ⟨y, f, fm_same χ h h'⟩, fun ⟨y, f, h'⟩ => ⟨y, f, fm_same χ (fun l hl => (h l hl).symm) h'⟩⟩
  unfold Fa; rw [this]

include hM hst in
theorem fa_eq (he : Even m) (h : Fm χ st m s e r y f A) : Fa χ st m s e r = A := by
  obtain ⟨y', f', h'⟩ := Classical.epsilon_spec (p := fun A => ∃ y f, Fm χ st m s e r y f A) ⟨A, y, f, h⟩
  exact fm_uniq hM χ hst he h' h fun _ _ => rfl

theorem cone_eq (b : Module.Basis B ℝ (B → ℝ)) {x : B → ℤ × B} (h : ∀ i, (fun j => y (x i) j) = b i) : Cn y x = Oc b := by
  have key : ∀ c : B → ℝ, (fun j => ∑ i, c i * y (x i) j) = ∑ i, c i • b i := fun c => by
    funext j; rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ => by rw [← h]; rfl
  ext u
  constructor
  · rintro ⟨c, hc, rfl⟩ l
    rw [key]
    have : b.coord l (∑ i, c i • b i) = c l := by simp only [map_sum, map_smul, co_self, smul_eq_mul]; simp
    rw [this]; exact hc l
  · intro hu
    exact ⟨fun i => b.coord i u, hu, by rw [key]; exact (b.sum_repr u).symm⟩

theorem face_co (b : Module.Basis B ℝ (B → ℝ)) {x : B → ℤ × B} (h : ∀ i, (fun j => y (x i) j) = b i) {u : B → ℝ} (hu : u ∈ Fc y x k) : (∀ j, j ≠ k → 0 < b.coord j u) ∧ b.coord k u = 0 := by
  obtain ⟨c, h1, h2, rfl⟩ := hu
  have key : (fun j => ∑ i, c i * y (x i) j) = ∑ i, c i • b i := by
    funext j; rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ => by rw [← h]; rfl
  have h3 : ∀ l, b.coord l (∑ i, c i • b i) = c l := fun l => by simp only [map_sum, map_smul, co_self, smul_eq_mul]; simp
  rw [key]
  exact ⟨fun j hj => by rw [h3]; exact h1 j hj, by rw [h3, h2]⟩

include hM hst in
theorem mx_sep (hk : k ∉ Pls χ s) (h : mx χ st s r k = mx χ st s r' l) : r k = r' k := by
  have hh := PERC.two_h hM χ
  have t1 : (mx χ st s r k).1 = s - 1 - (r k : ℤ) * χ.order := by rw [mx_out χ hk]; exact (TUBE.dn_it hM χ hst (r k) (s - 1, k)).1
  by_cases hl : l ∈ Pls χ s
  · rw [h, mx_in χ hl] at t1; dsimp only at t1
    have : (0 : ℤ) ≤ (r k : ℤ) * χ.order := by positivity
    omega
  · have t2 : (mx χ st s r' l).1 = s - 1 - (r' l : ℤ) * χ.order := by rw [mx_out χ hl]; exact (TUBE.dn_it hM χ hst (r' l) (s - 1, l)).1
    have h5 : (r k : ℤ) * χ.order = (r' l : ℤ) * χ.order := by rw [h] at t1; omega
    have h6 : r k = r' l := by exact_mod_cast mul_right_cancel₀ (by omega : (χ.order : ℤ) ≠ 0) h5
    rw [mx_out χ hk, mx_out χ hl, h6] at h
    have := congrArg Prod.snd ((TUBE.dn_inj hM χ hst).iterate _ h)
    dsimp only at this
    rw [h6, this]

include hM hst hm in
/-- a vertex off the time `s` is in the facet number `r'` only if the numbers agree there -/
theorem fm_sep (hr : ∀ i, r i ≤ m) (hr' : ∀ i, r' i ≤ m) (hk : k ∉ Pls χ s) (h' : Fm χ st m s e r' y' f' A') (hv : VIII11M.cl χ st m (mx χ st s r k) (y (mx χ st s r k)) ∈ A') : r k = r' k := by
  obtain ⟨b, hb, e1⟩ := (h'.fct.vec _).1 hv
  obtain ⟨n, h1, -⟩ := (cl_iff hM χ hst).1 e1
  obtain ⟨l, hl⟩ := mx_sl χ hb
  have w := ((Cmp_def χ).1 (mx_cmp hM χ hm hst s hr)).1
  have w' := ((Cmp_def χ).1 (mx_cmp hM χ hm hst s hr')).1
  have h2 : SL χ st m (mx χ st s r k) b := ⟨n, h1⟩
  exact mx_sep hM χ hst hk (win_ne hM χ (w _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))).2 (w' _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))).2 (SL_trans hM χ hst h2 (SL_symm hM χ hst hl)))

/-- the factor of the time `s` -/
noncomputable def ph {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) (s : ℤ) : ℂ := Complex.exp (((Real.pi * ((m : ℝ) * (s : ℝ)) / ((m : ℝ) * (χ.order : ℝ) + 2) : ℝ) : ℂ) * Complex.I)

theorem cv_rc (v : B →₀ ℝ) : cv v = rc fun j => v j := by first | rw [rc_cv] | exact (rc_cv _).symm

include hM hst hm in
theorem r1_ph (hp : m = 2 * p) (h : Fm χ st m s e (fun _ => p) y f A) (i : B) : r1 cs χ m (VIII11M.cl χ st m (mx χ st s (fun _ => p) i) (y (mx χ st s (fun _ => p) i))) = ph χ m s • rc (e i) := by
  rw [r1_cl, cv_rc, h.vec]
  by_cases hi : i ∈ Pls χ s
  · rw [mx_in χ hi, sb_in hi]; rfl
  · have t1 : (mx χ st s (fun _ => p) i).1 = s - 1 - (p : ℤ) * χ.order := by rw [mx_out χ hi]; exact (TUBE.dn_it hM χ hst p (s - 1, i)).1
    rw [t1, sb_out hi]
    have h1 : rc (((-1 : ℝ) ^ p) • e i) = ((-1 : ℂ) ^ p) • rc (e i) := by funext j; simp [rc]
    rw [h1, smul_smul]
    congr 1
    have h0 : ((p : ℂ) * χ.order + 1) ≠ 0 := by exact_mod_cast (by positivity : p * χ.order + 1 ≠ 0)
    have h2 : (((Real.pi * ((m : ℝ) * ((s - 1 - (p : ℤ) * χ.order : ℤ) : ℝ)) / ((m : ℝ) * (χ.order : ℝ) + 2) : ℝ) : ℂ) * Complex.I) = (((Real.pi * ((m : ℝ) * (s : ℝ)) / ((m : ℝ) * (χ.order : ℝ) + 2) : ℝ) : ℂ) * Complex.I) - (p : ℂ) * (Real.pi * Complex.I) := by
      rw [hp]; push_cast
      rw [show (2 * (p : ℂ)) * χ.order + 2 = 2 * (p * χ.order + 1) by ring]
      field_simp; ring
    rw [h2, Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    have h3 : ((-1 : ℂ) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; simp
    have h4 : ((-1 : ℂ) ^ p) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [div_mul_cancel₀ _ h4]; rfl

include hM hst hm in
/-- **THE STAR OF A LABELLING**: the cells of the labels at the vertices of the time `s` -/
theorem star_of (hp : m = 2 * p) (hQ : IsQ cs χ m Q) (hL : LABELS cs χ st m Q lam) (hcb : Cb cs e) (hne : (Pls χ s).Nonempty) {r₀ : B → ℕ} (hr₀ : ∀ i, r₀ i ≤ m) (h : ∃ y f A, Fm χ st m s e r₀ y f A) :
    ∃ D, Star cs Q e (Pls χ s) p (fun r i => lam (vt χ st m s e i) (Fa χ st m s e r)) (ph χ m s) D := by
  obtain ⟨L1, L2, L3, L4, L5, L6, L7⟩ := hL
  have he : Even m := ⟨p, by omega⟩
  have ex : ∀ r : B → ℕ, (∀ l, r l ≤ 2 * p) → ∃ y f, Fm χ st m s e r y f (Fa χ st m s e r) := fun r hr => by
    obtain ⟨y, f, A, h'⟩ := fm_all hM χ hm hst hr₀ h (r := r) (fun i => by rw [hp]; exact hr i)
    exact ⟨y, f, by rwa [fa_eq hM χ hst he h']⟩
  have pp : ∀ l : B, (fun _ : B => p) l ≤ 2 * p := fun l => by dsimp only; omega
  obtain ⟨y₀, f₀, h₀⟩ := ex _ pp
  have hov : Over χ st m (Fa χ st m s e fun _ => p) (Far χ st m s (m / 2)) := by
    rw [far_eq hM χ hst, show m / 2 = p by omega]
    exact (TUBE.over_iff hM χ hm hst).2 ⟨_, _, h₀.fct⟩
  obtain ⟨g, c, hc, hD⟩ := L5 s _ hov
  have ce : ∀ r : B → ℕ, (∀ l, r l ≤ 2 * p) → ∀ i ∈ Pls χ s, vt χ st m s e i ∈ Fa χ st m s e r := fun r hr i hi => by
    obtain ⟨y, f, h'⟩ := ex r hr
    have := fm_mem χ h' i
    rwa [fm_vt χ h' hi] at this
  have en : ∀ r : B → ℕ, (∀ l, r l ≤ 2 * p) → Enu χ st m (Mx χ st m s r) (mx χ st s r) := fun r hr => enu hM χ hm hst fun i => by rw [hp]; exact hr i
  refine ⟨(fun z => c • wC cs g z) '' Cham M, ?_⟩
  constructor
  · intro r hr i hi
    obtain ⟨y, f, h'⟩ := ex r hr
    exact (L1 _ (fct_fcs hM χ hm hst h'.fct) _ (ce r hr i hi)).1
  · intro r hr i hi
    obtain ⟨y, f, h'⟩ := ex r hr
    obtain ⟨ε, h1, h2⟩ := L3 _ _ _ _ _ h'.fct (en r hr) i
    rw [h'.vec, fm_vt χ h' hi, cone_eq _ h'.vec] at h2
    exact ⟨ε, h1, h2⟩
  · intro r r' hrr i hi
    rw [fa_congr χ hrr]
  · intro r hr l hl h1 i hi ε hε
    have hr2 : ∀ i, r i ≤ m := fun i => by rw [hp]; exact hr i
    obtain ⟨y, f, h'⟩ := ex r hr
    obtain ⟨y', f', A', h2, v', c', h3⟩ := fm_dn hM χ hm hst hr2 hl h1 h'
    have hil : i ≠ l := fun h => hl (h ▸ hi)
    obtain ⟨η, h4, h5, h6⟩ := L4 _ _ _ _ _ h'.fct (en r hr) i l hil _ _ _ h3 ε hε
    rw [fm_vt χ h' hi, ← fa_eq hM χ hst he h2, h'.vec] at h6
    rw [h'.vec, sb_in hi] at h5
    obtain ⟨h7, h8⟩ := face_co _ h'.vec h4
    exact ⟨η, h7, h8, h5, h6⟩
  · intro r r' hr hr' i hi k hk hrk
    by_contra hcon
    push Not at hcon
    have hr2 : ∀ i, r i ≤ m := fun i => by rw [hp]; exact hr i
    have hr2' : ∀ i, r' i ≤ m := fun i => by rw [hp]; exact hr' i
    obtain ⟨y, f, h'⟩ := ex r hr
    obtain ⟨y', f', h2⟩ := ex r' hr'
    have hik : i ≠ k := fun h => hk (h ▸ hi)
    refine hrk (fm_sep hM χ hm hst (y := y) hr2 hr2' hk h2 (L6 _ _ _ _ _ h'.fct (en r hr) i k hik _ (fct_fcs hM χ hm hst h2.fct) (by rw [fm_vt χ h' hi]; exact ce r' hr' i hi) fun ε hε => ?_))
    obtain ⟨a, ha, z, h3, h4, h5⟩ := hcon ε hε
    refine ⟨a, ha, z, by rw [fm_vt χ h' hi]; exact h3, by rw [fm_vt χ h' hi]; exact h4, h5.trans ?_⟩
    congr 1; funext j
    have e1 := congrFun (h'.vec i) j
    have e2 := congrFun (h'.vec k) j
    rw [sb_in hi] at e1
    rw [e1, e2]; rfl
  · exact Complex.exp_ne_zero _
  · intro i hi; exact hD _ (ce _ pp i hi)
  · obtain ⟨i, hi⟩ := hne
    rw [← hD _ (ce _ pp i hi)]
    exact (L1 _ (fct_fcs hM χ hm hst h₀.fct) _ (ce _ pp i hi)).1
  · intro i
    obtain ⟨ε, h1, h2⟩ := L3 _ _ _ _ _ h₀.fct (en _ pp) i
    rw [h₀.vec, hD _ (fm_mem χ h₀ i), cone_eq _ h₀.vec] at h2
    exact ⟨ε, h1, h2⟩
  · refine cl_cham hcb (Complex.exp_ne_zero _) hc g fun i => ?_
    change ph χ m s • rc (e i) ∈ _
    rw [← r1_ph hM χ hm hst hp h₀ i, ← hD _ (fm_mem χ h₀ i)]
    exact (L1 _ (fct_fcs hM χ hm hst h₀.fct) _ (fm_mem χ h₀ i)).2

include hM hst hm in
/-- a facet inside a facet is this facet -/
theorem fcs_sub (hA : A ∈ Fcs χ st m) (hA' : A' ∈ Fcs χ st m) (h : A ⊆ A') : A = A' := by
  obtain ⟨C, hC⟩ := (TUBE.over_fcs hM χ hm hst).2 hA
  obtain ⟨C', hC'⟩ := (TUBE.over_fcs hM χ hm hst).2 hA'
  obtain ⟨y, f, F⟩ := (TUBE.over_iff hM χ hm hst).1 hC
  obtain ⟨y', f', F'⟩ := (TUBE.over_iff hM χ hm hst).1 hC'
  have key : ∀ a ∈ C, a ∈ C' ∧ y' a = y a := fun a ha => by
    obtain ⟨b, hb, e⟩ := (F'.vec _).1 (h ((F.vec _).2 ⟨a, ha, rfl⟩))
    obtain ⟨k, rfl, e2⟩ := (cl_iff hM χ hst).1 e.symm
    exact ⟨F'.clu.1.sh b hb k, by rw [tw_all hM χ hst F'.clu.1 F'.tw hb, e2]⟩
  have e1 : C = C' := F.clu.eq_of_le F'.clu.1 fun a ha => (key a ha).1
  subst e1
  ext v; rw [F.vec, F'.vec]
  exact exists_congr fun a => and_congr_right fun ha => by rw [(key a ha).2]

theorem ne_cl {K : Set (B → ℝ)} (h : Ne K e i) : ∃ ε > 0, ∀ u, ‖u - e i‖ < ε → (∀ l, 0 ≤ e.coord l u) → u ∈ closure K := by
  obtain ⟨ε, h1, h2⟩ := h
  refine ⟨ε, h1, fun u h3 h4 => ?_⟩
  have h5 : IsOpen {u : B → ℝ | ‖u - e i‖ < ε} := isOpen_lt (by fun_prop) continuous_const
  exact closure_mono (fun u (hu : u ∈ {u : B → ℝ | ‖u - e i‖ < ε} ∩ Oc e) => (h2 u hu.1).2 hu.2) (h5.inter_closure ⟨h3, oc_cl h4⟩)

include hM hst hm in
/-- **the end of the belt step**: a cell `Zb` that has at `e k` and at `e k + a e j`, `j ≠ k`, the points of the label of the vertex number `k` is this label -/
theorem fin (he : Even m) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hL : LABELS cs χ st m Q lam) (hr : ∀ i, r i ≤ m) (hA : Fm χ st m s e r y f A) (hs : ∀ i, sb e (Pls χ s) r i = e i) (hk : k ∈ Pls χ s) {Zb : Set (B → ℂ)} (hb : Bc cs Q e Zb)
    (h0 : Gs cs Q (lam (vt χ st m s e k) A) (rc (e k)) = Gs cs Q Zb (rc (e k)))
    (h1 : ∀ j, j ≠ k → ∃ ε > (0 : ℝ), ∀ a ∈ Ioo (0 : ℝ) ε, Gs cs Q (lam (vt χ st m s e k) A) (rc (e k + a • e j)) = Gs cs Q Zb (rc (e k + a • e j))) :
    lam (vt χ st m s e k) A = Zb := by
  obtain ⟨L1, L2, L3, L4, L5, L6, L7⟩ := hL
  have hAF := fct_fcs hM χ hm hst hA.fct
  have hv : vt χ st m s e k ∈ A := by have := fm_mem χ hA k; rwa [fm_vt χ hA hk] at this
  obtain ⟨hZ, hz1⟩ := L1 _ hAF _ hv
  have hE := enu hM χ hm hst (s := s) hr
  have hvec : ∀ i, (fun j => y (mx χ st s r i) j) = e i := fun i => (hA.vec i).trans (hs i)
  have hne : Ne (Kc Q (lam (vt χ st m s e k) A)) e k := by
    obtain ⟨ε, h2, h3⟩ := L3 _ _ _ _ _ hA.fct hE k
    rw [hvec, fm_vt χ hA hk, cone_eq _ hvec] at h3
    exact ⟨ε, h2, h3⟩
  obtain ⟨δ, d1, d2⟩ := ne_cl hne
  have S1 := gs_sct hC hZ
  have S2 := gs_sct hC hb.cell
  have ck : e k ∈ closure (Kc Q (lam (vt χ st m s e k) A)) := d2 _ (by simpa using d1) fun l => by rw [co_self]; split_ifs <;> norm_num
  have hvV : vt χ st m s e k ∈ Vtx χ st m ∧ ∃ t : ℝ, 0 < t ∧ Q (r1 cs χ m (vt χ st m s e k)) = rc (t • e k) := by
    have hmk := mx_mem (m := m) (st := st) (r := r) χ (s := s) k
    have hw : (mx χ st s r k).1 ≤ (mx χ st s r k).1 + Lp χ m - 1 := by
      have h1 : Lp χ m = (m : ℤ) * χ.order + 2 := rfl
      have h2 : (0 : ℤ) ≤ (m : ℤ) * χ.order := by positivity
      omega
    have e1 := hA.fct.el (mx χ st s r k).1 _ ((mem_Wn χ).2 ⟨hmk, le_rfl, hw⟩)
    have e2 := hA.fct.clu.1.pl _ hmk
    rw [← fm_vt χ hA hk, e1]
    refine ⟨⟨_, _, e2, rfl⟩, ?_⟩
    obtain ⟨t, t1, t2⟩ := rayq χ hm (st := st) he hQ e2 (f (mx χ st s r k).1)
    refine ⟨t, t1, t2.trans ?_⟩
    rw [← e1, cv_rc, hvec, rc_sm]
  obtain ⟨hvV, t, t1, t2⟩ := hvV
  have hr1 : r1 cs χ m (vt χ st m s e k) ∈ closure Zb := by
    have h2 := (S1.clZ hQ hZ hz1).2
    rw [t2, S1.hom hQ hZ ck t1, h0] at h2
    rw [← h2]
    refine cl_cone hQ hb.cell (Real.rpow_pos_of_pos t1 _) (S2.toCl (hb.sec hQ hC fun l => ?_).1)
    rw [co_self]; split_ifs <;> norm_num
  obtain ⟨A', ⟨a1, a2, a3⟩, -⟩ := L2 _ hvV Zb hb.cell hr1
  have hsub : A ⊆ A' := by
    have hall : ∀ j, VIII11M.cl χ st m (mx χ st s r j) (y (mx χ st s r j)) ∈ A' := fun j => by
      by_cases hj : j = k
      · rw [hj, fm_vt χ hA hk]; exact a2
      · refine L6 _ _ _ _ _ hA.fct hE k j (Ne.symm hj) A' a1 (by rw [fm_vt χ hA hk]; exact a2) fun ε hε => ?_
        obtain ⟨ε', e1, e2⟩ := h1 j hj
        have hT : Tendsto (fun a : ℝ => ‖(e k + a • e j) - e k‖) (𝓝[>] 0) (𝓝 0) := by
          have : Continuous fun a : ℝ => ‖(e k + a • e j) - e k‖ := by fun_prop
          simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        have ev1 : ∀ᶠ a : ℝ in 𝓝[>] 0, a ∈ Ioo 0 ε := Ioo_mem_nhdsGT hε
        have ev2 : ∀ᶠ a : ℝ in 𝓝[>] 0, a ∈ Ioo 0 ε' := Ioo_mem_nhdsGT e1
        obtain ⟨a, h2, h3, h4⟩ := (ev1.and (ev2.and (hT.eventually_lt_const d1))).exists
        have pos : ∀ l, 0 ≤ e.coord l (e k + a • e j) := fun l => by
          rw [map_add, map_smul, co_self, co_self, smul_eq_mul]
          have := h2.1.le
          split_ifs <;> simp [this] <;> linarith
        have c1 := d2 _ h4 pos
        refine ⟨a, h2, Gs cs Q (lam (vt χ st m s e k) A) (rc (e k + a • e j)), by rw [fm_vt χ hA hk]; exact S1.toCl c1, ?_, ?_⟩
        · rw [fm_vt χ hA hk, a3, e2 a h3]; exact S2.toCl (hb.sec hQ hC pos).1
        · rw [S1.val hQ _ (rc_mem c1)]
          congr 1; funext q
          have g1 := congrFun (hvec k) q
          have g2 := congrFun (hvec j) q
          rw [g1, g2]; rfl
    intro v hvA
    obtain ⟨a, ha, rfl⟩ := (hA.fct.vec _).1 hvA
    obtain ⟨j, hj⟩ := mx_sl χ ha
    obtain ⟨n, rfl⟩ := hj
    rw [TUBE.vtx_sh hM χ hst hA.fct (mx_mem χ j) n]; exact hall j
  rw [fcs_sub hM χ hm hst hAF a1 hsub]; exact a3

end StarL

end BLT

end

section

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

set_option linter.unusedSimpArgs false

namespace BLT

open Topology Filter Set

open F1 F16 FUSSPL VIII11M PERC EVEN CLFOLDOPP

open TUBE (Vx Over WallF)

section Belt

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i))

variable {e : Module.Basis B ℝ (B → ℝ)} {s s' : ℤ} {i k l : B} {p c c' : ℕ}

variable {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {A : Set (Vx B)}

variable {Q : (B → ℂ) → B → ℂ} {lam : Vx B → Set (Vx B) → Set (B → ℂ)}

theorem deg_p (hp : m = 2 * p) : (deg χ m : ℝ) = p * χ.order + 1 := by
  have : deg χ m = p * χ.order + 1 := by unfold deg; congr 2; omega
  rw [this]; push_cast; ring

theorem ph_succ (hp : m = 2 * p) (s : ℤ) (u : ℝ) (hu : u = 1 ∨ u = -1) (h : (s' : ℝ) = s + u) : ph χ m s' = Complex.exp (((u * (p * Real.pi / (deg χ m : ℝ)) : ℝ) : ℂ) * Complex.I) * ph χ m s := by
  unfold ph
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, deg_p χ hp, h, hp]
  congr 3
  have h0 : ((p : ℝ) * χ.order + 1) ≠ 0 := by positivity
  push_cast
  rw [show (2 * (p : ℝ)) * χ.order + 2 = 2 * (p * χ.order + 1) by ring]
  field_simp; ring

theorem ph_pow (hp : m = 2 * p) (s : ℤ) : ∃ u : ℝ, (u = 1 ∨ u = -1) ∧ ph χ m s ^ deg χ m = u := by
  refine ⟨(-1) ^ ((p : ℤ) * s), by rcases Int.even_or_odd ((p : ℤ) * s) with h | h; exacts [Or.inl h.neg_one_zpow, Or.inr h.neg_one_zpow], ?_⟩
  unfold ph
  rw [← Complex.exp_nat_mul]
  have h0 : ((p : ℂ) * χ.order + 1) ≠ 0 := by exact_mod_cast (by positivity : p * χ.order + 1 ≠ 0)
  have h2 : (deg χ m : ℂ) = p * χ.order + 1 := by exact_mod_cast deg_p χ hp
  have h3 : (deg χ m : ℂ) * (((Real.pi * ((m : ℝ) * (s : ℝ)) / ((m : ℝ) * (χ.order : ℝ) + 2) : ℝ) : ℂ) * Complex.I) = (((p : ℤ) * s : ℤ) : ℂ) * (Real.pi * Complex.I) := by
    rw [h2, hp]; push_cast
    rw [show (2 * (p : ℂ)) * χ.order + 2 = 2 * (p * χ.order + 1) by ring]
    field_simp
  rw [h3, Complex.exp_int_mul, Complex.exp_pi_mul_I]; push_cast; rfl

include hM hst hm in
/-- **one side of the belt**: if the labels at the vertices of the time `s` are one cell and there are two such vertices, the labels at the time `s'` are this cell -/
theorem side (hp : m = 2 * p) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hL : LABELS cs χ st m Q lam) (hcb : Cb cs e) (hS : Pls χ s' = (Pls χ s)ᶜ)
    (hF : Fm χ st m s e (fun _ => c) y f A) (hF' : Fm χ st m s' e (fun _ => c') y f A)
    (hcc : (c = 2 * p ∧ c' = 0 ∧ (s' : ℝ) = s + 1) ∨ (c = 0 ∧ c' = 2 * p ∧ (s' : ℝ) = s + (-1)))
    {i₁ i₂ : B} (h1 : i₁ ∈ Pls χ s) (h2 : i₂ ∈ Pls χ s) (h12 : i₁ ≠ i₂) {Zb : Set (B → ℂ)} (hZ : ∀ i ∈ Pls χ s, lam (vt χ st m s e i) A = Zb) (hk : k ∈ Pls χ s') :
    lam (vt χ st m s' e k) A = Zb := by
  have he : Even m := ⟨p, by omega⟩
  have hp1 : 1 ≤ p := by omega
  have : Nontrivial B := ⟨⟨i₁, i₂, h12⟩⟩
  have hc : c ≤ m := by rcases hcc with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hc' : c' ≤ m := by rcases hcc with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> omega
  have e1 : (-1 : ℝ) ^ c = 1 := by rcases hcc with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> simp [pow_mul]
  have e2 : (-1 : ℝ) ^ c' = 1 := by rcases hcc with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> simp [pow_mul]
  have b1 : ∀ i, sb e (Pls χ s) (fun _ => c) i = e i := fun i => by
    by_cases hi : i ∈ Pls χ s
    · rw [sb_in hi]
    · rw [sb_out hi, e1, one_smul]
  have b2 : ∀ i, sb e (Pls χ s') (fun _ => c') i = e i := fun i => by
    by_cases hi : i ∈ Pls χ s'
    · rw [sb_in hi]
    · rw [sb_out hi, e2, one_smul]
  obtain ⟨D, St⟩ := star_of hM χ hm hst hp hQ hL hcb ⟨_, h1⟩ (fun _ => hc) ⟨y, f, A, hF⟩
  obtain ⟨D', St'⟩ := star_of hM χ hm hst hp hQ hL hcb ⟨_, hk⟩ (fun _ => hc') ⟨y, f, A, hF'⟩
  have a1 := fa_eq hM χ hst he hF
  have a2 := fa_eq hM χ hst he hF'
  have hc2 : ∀ l : B, (fun _ : B => c) l ≤ 2 * p := fun _ => by dsimp only; omega
  have beq : sb e (Pls χ s) (fun _ => c) = e := Module.Basis.eq_of_apply_eq b1
  have nn : ∀ i ∈ Pls χ s, Ne (Kc Q Zb) e i := fun i hi => by
    have := St.near _ hc2 i hi
    rwa [a1, hZ i hi, beq] at this
  have hcell : IsCell cs Q Zb := by
    have := St.cell _ hc2 i₁ h1
    rwa [a1, hZ i₁ h1] at this
  have hb : Bc cs Q e Zb := ⟨hcell, hcb.full2 hQ hC hcell h12 (nn _ h1) (nn _ h2), fun l => by
    by_cases hl : l = i₁
    · exact ⟨i₂, by rw [hl]; exact h12, nn _ h2⟩
    · exact ⟨i₁, hl, nn _ h1⟩⟩
  obtain ⟨u, u1, u2⟩ := ph_pow χ hp s'
  have hk' : k ∉ Pls χ s := by rw [hS] at hk; exact hk
  have St2 := St'
  rw [hS] at St2
  have := coreB (c := c) (c' := c') St St2 hb hQ hC hcb hp1 (fun i hi => by rw [a1]; exact hZ i hi) ⟨_, h1⟩ (by
    rcases hcc with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
    · exact Or.inl ⟨g1, g2, by rw [ph_succ χ hp s 1 (Or.inl rfl) g3, one_mul]⟩
    · exact Or.inr ⟨g1, g2, by rw [ph_succ χ hp s (-1) (Or.inr rfl) g3, neg_one_mul]⟩) u1 u2 hk'
  rw [a2] at this
  exact fin hM χ hm hst he hQ hC hL (fun _ => hc') hF' b2 hk hb this.1 this.2

end Belt

open Classical in
/-- **THE BELT STEP (E7)** -/
theorem unitProof_BELT : UNIT_BELT := by
  intro B W _ _ M _ _ cs hM χ m hm he st hst h3 Q hQ hC _ _ lam hL
  obtain ⟨p, hp'⟩ := he
  have hp : m = 2 * p := by omega
  have he : Even m := ⟨p, hp'⟩
  intro C y f A hF s hCs l0 l1
  subst hCs
  obtain ⟨e, hcb, F1, F0⟩ := belt_bas hM χ hm hst he hF
  obtain ⟨⟨i₀, hi₀⟩, ⟨k₀, hk₀⟩⟩ := colours (cs := cs) hM χ (by omega) s
  have hS : Pls χ (s + 1) = (Pls χ s)ᶜ := by
    ext i
    constructor
    · intro h; exact pls_not χ h s (by omega)
    · intro h
      rcases pls_or χ (s + 1) i with h' | h'
      · exact h'
      · rw [add_sub_cancel_right] at h'; exact absurd h' h
  have c1 : Joint χ st m s ∅ = Mx χ st m (s + 1) fun _ => 0 := by rw [← far_eq hM χ hst, far_zero χ]
  have c2 : Joint χ st m s ∅ = Mx χ st m s fun _ => m := by rw [← far_eq hM χ hst, far_top hM χ hst]
  have m0 : ∀ i ∈ Pls χ s, ((s, i) : ℤ × B) ∈ Joint χ st m s ∅ ∧ VIII11M.cl χ st m (s, i) (y (s, i)) = vt χ st m s e i := fun i hi => by
    have h1 := mx_mem (m := m) (st := st) (r := fun _ => m) χ (s := s) i
    have h2 := fm_vt χ F0 hi
    rw [mx_in χ hi] at h1 h2
    exact ⟨by rw [c2]; exact h1, h2⟩
  have m1 : ∀ i ∈ Pls χ (s + 1), ((s + 1, i) : ℤ × B) ∈ Joint χ st m s ∅ ∧ VIII11M.cl χ st m (s + 1, i) (y (s + 1, i)) = vt χ st m (s + 1) e i := fun i hi => by
    have h1 := mx_mem (m := m) (st := st) (r := fun _ => 0) χ (s := s + 1) i
    have h2 := fm_vt χ F1 hi
    rw [mx_in χ hi] at h1 h2
    exact ⟨by rw [c1]; exact h1, h2⟩
  refine ⟨(s, i₀), (m0 i₀ hi₀).1, (s + 1, k₀), (m1 k₀ hk₀).1, rfl, rfl, ?_⟩
  rw [(m0 i₀ hi₀).2, (m1 k₀ hk₀).2]
  have k0 : ∀ i ∈ Pls χ s, lam (vt χ st m s e i) A = lam (vt χ st m s e i₀) A := fun i hi => by
    rw [← (m0 i hi).2, ← (m0 i₀ hi₀).2]; exact l0 _ (m0 i hi).1 _ (m0 i₀ hi₀).1 rfl rfl
  have k1 : ∀ i ∈ Pls χ (s + 1), lam (vt χ st m (s + 1) e i) A = lam (vt χ st m (s + 1) e k₀) A := fun i hi => by
    rw [← (m1 i hi).2, ← (m1 k₀ hk₀).2]; exact l1 _ (m1 i hi).1 _ (m1 k₀ hk₀).1 rfl rfl
  obtain ⟨j, hj⟩ : ∃ j, j ≠ i₀ ∧ j ≠ k₀ := by
    by_contra h
    push Not at h
    have : (Finset.univ : Finset B) ⊆ {i₀, k₀} := fun j _ => by
      by_cases hj : j = i₀
      · simp [hj]
      · simp [h j hj]
    have := (Finset.card_le_card this).trans Finset.card_le_two
    rw [Finset.card_univ] at this; omega
  by_cases hjs : j ∈ Pls χ s
  · exact (side hM χ hm hst hp hQ hC hL hcb hS F0 F1 (Or.inl ⟨hp, rfl, by push_cast; ring⟩) hi₀ hjs hj.1.symm k0 hk₀).symm
  · have hj1 : j ∈ Pls χ (s + 1) := by rw [hS]; exact hjs
    exact side hM χ hm hst hp hQ hC hL hcb (by rw [hS, compl_compl]) F1 F0 (Or.inr ⟨rfl, hp, by push_cast; ring⟩) hk₀ hj1 hj.2.symm k1 hi₀

end BLT

end
