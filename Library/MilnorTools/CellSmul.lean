/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.NonnegOfRay
public import Library.MilnorTools.CvSmul
public import Library.MilnorTools.NormalFormGoal
public import Library.MilnorTools.ScalOfComm
public import Library.MilnorTools.RemovableFinite

@[expose] public section

/-!
# Cells of an equivariant flat map: no lines, the chamber, and a vertex in each cell

HAND PROOF. `Q` is an equivariant homogeneous flat map of degree `d ≥ 2` at an even level, a cell `Z` is a component of the set of the regular points with real values, `K = Q(Z)` is an open convex cone, and `G` is the section of `Q` over the tube of `K` (`CELLS`, a hypothesis here). (1) `lift_eq`: two continuous
maps on a connected set with the same composition with `Q` are equal if they agree at one point, when `Q` is locally injective at the values: the set where they agree is open and closed. (2) `noline`: suppose that `K` contains a line `v + t u`. Then `τ ↦ G(v + τ u)` is entire, and `δ |G|^d ≤ |Q(G)| ≤ |v| + |τ| |u|`
with `d ≥ 2`. By the Cauchy estimate on large circles it is constant (`const_of`), so `u = 0`. (3) `cham_cell`: the open chamber is convex and has real regular points only, so it is in one cell. On that cell `z` and its conjugate have the same value of `Q` and agree at a point of the chamber. By (1) all
points of the cell are real, and a connected set of real regular points that meets the chamber is in it. (4) `chamber`: `Q` maps the chamber into the cone `K'` of the vectors with fixed signs on the simple roots. Let `η ∈ K'` be in the closure of `K` and not in `K`. Then `G(η)` is a real point of the closed chamber that is not
regular, so it is on the mirror of a simple root. `Q` maps each mirror into itself, since it commutes with the reflection (`mir`), so `η` is on this mirror, against `η ∈ K'`. So `K` is open and closed in the connected set `K'`, and `K = K'`. (5) `hasv`: the closure of `K` is a closed convex set without a line
(`no_line_cl`). By `ray_ex` it has a point `r ≠ 0` such that one can move from `r` in both directions only along `r`: take a point with a smallest space of such directions; if this space had another direction `u`, go along `u` to the last point of the set, and there the space is smaller. Put `p = G(r)`. By
continuity the frontier of `K` near `r` is only on mirrors through `p` (`front_near`). So a real vector `u` that is on all mirrors through `p` is such a direction (`flat_dir`; finitely many hyperplanes do not fill an open set), and `u` is a multiple of `r`. This applies to the real and the imaginary part of `p`, and,
after a move of `r` into the closed chamber by some `w`, to a vector `w⁻¹ ω_j`. So `p = c w⁻¹ ω_j`. As `Q(p) = r` is real and `Q(w⁻¹ ω_j)` is a real multiple of `w⁻¹ ω_j`, the power `c^d` is real, and `c` has the phase `π n/d` (`phase_ex`). Each such phase occurs at a vertex (`vtx_phase`). The cell is closed under positive
scalars, so this vertex is in the closure of `Z`. (6) `cells_join` collects these clauses.

FIDELITY. This is a support file. It states no printed result of the paper. The clause `ONEWALL` in `cells_join` is a hypothesis there.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

namespace EV6

open Set Metric Filter Topology

section Top

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]

/-- two maps on a connected set with the same composition with `Q` are equal, if they are equal at one point and `Q` is injective near each value of the first -/
theorem lift_eq {T : Type} [TopologicalSpace T] {Z : Type} {Q : Y → Z} {S : Set T} (hS : IsPreconnected S) {f g : T → Y} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hQ : ∀ t ∈ S, ∃ N ∈ 𝓝 (f t), InjOn Q N) (h : ∀ t ∈ S, Q (f t) = Q (g t)) {t₀ : T} (h0 : t₀ ∈ S) (he : f t₀ = g t₀) : EqOn f g S := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  have hf' := continuousOn_iff_continuous_domRestrict.1 hf
  have hg' := continuousOn_iff_continuous_domRestrict.1 hg
  have hc : IsClopen {t : S | f t = g t} := by
    refine ⟨isClosed_eq hf' hg', ?_⟩
    rw [isOpen_iff_mem_nhds]
    rintro ⟨t, ht⟩ (e : f t = g t)
    obtain ⟨N, hN, hNi⟩ := hQ t ht
    have n1 : ∀ᶠ s : S in 𝓝 ⟨t, ht⟩, f s ∈ N := (hf'.tendsto ⟨t, ht⟩).eventually hN
    have n2 : ∀ᶠ s : S in 𝓝 ⟨t, ht⟩, g s ∈ N := (hg'.tendsto ⟨t, ht⟩).eventually (show N ∈ 𝓝 (g t) by rw [← e]; exact hN)
    filter_upwards [n1, n2] with s m1 m2
    exact hNi m1 m2 (h s s.2)
  have := hc.eq_univ ⟨⟨t₀, h0⟩, he⟩
  exact fun t ht => (this ▸ mem_univ (⟨t, ht⟩ : S) : (⟨t, ht⟩ : S) ∈ {t : S | f t = g t})

end Top

open EVEN (rc TK)

section Sec

variable {B : Type} [Fintype B]

/-- the real part -/
def Rp (w : B → ℂ) : B → ℝ := fun j => (w j).re

/-- the imaginary part -/
def Ip (w : B → ℂ) : B → ℝ := fun j => (w j).im

theorem Rp_cont : Continuous (Rp : (B → ℂ) → B → ℝ) := continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j)

theorem rc_cont : Continuous (rc : (B → ℝ) → B → ℂ) := continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)

theorem Rp_add (w v : B → ℂ) : Rp (w + v) = Rp w + Rp v := by funext j; simp [Rp]

theorem Rp_smul (t : ℂ) (w : B → ℂ) : Rp (t • w) = t.re • Rp w - t.im • Ip w := by funext j; simp [Rp, Ip]

theorem Rp_rc (v : B → ℝ) : Rp (rc v) = v := by funext j; simp [Rp, rc]

theorem Ip_rc (v : B → ℝ) : Ip (rc v) = 0 := by funext j; simp [Ip, rc]

theorem ri_eq (w : B → ℂ) : w = rc (Rp w) + Complex.I • rc (Ip w) := by
  funext j; simp only [rc, Rp, Ip, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm]; exact (Complex.re_add_im (w j)).symm

theorem rc_smul (r : ℝ) (v : B → ℝ) : rc (r • v) = (r : ℂ) • rc v := by funext j; simp [rc]

theorem rc_add (u v : B → ℝ) : rc (u + v) = rc u + rc v := by funext j; simp [rc]

theorem mem_TK {K : Set (B → ℝ)} {w : B → ℂ} : w ∈ TK K ↔ Rp w ∈ K := Iff.rfl

theorem cl_TK (K : Set (B → ℝ)) : closure (TK K) = {w | Rp w ∈ closure K} := by
  have h : IsOpenMap (Rp : (B → ℂ) → B → ℝ) := IsOpenMap.piMap (f := fun _ : B => Complex.re) (fun _ => Complex.isOpenMap_re) (Eventually.of_forall fun _ => Complex.re_surjective)
  exact (h.preimage_closure_eq_closure_preimage Rp_cont K).symm

/-- `G` is a section of `Q` over the tube of the open convex cone `K`, with values in `R`, continuous on the closed tube -/
structure Sec (R : Set (B → ℂ)) (Q : (B → ℂ) → B → ℂ) (K : Set (B → ℝ)) (G : (B → ℂ) → B → ℂ) : Prop where
  o : IsOpen K
  c : Convex ℝ K
  n : K.Nonempty
  s : ∀ r : ℝ, 0 < r → ∀ v ∈ K, r • v ∈ K
  ct : ContinuousOn G (closure (TK K))
  an : ∀ w ∈ TK K, AnalyticAt ℂ G w
  rg : ∀ w ∈ TK K, G w ∈ R
  q : ∀ w ∈ TK K, Q (G w) = w

variable {R : Set (B → ℂ)} {Q : (B → ℂ) → B → ℂ} {K K' : Set (B → ℝ)} {G G' : (B → ℂ) → B → ℂ}

/-- a point of the closed cone plus a point of the open cone -/
theorem Sec.add (S : Sec R Q K G) {v u : B → ℝ} (hv : v ∈ closure K) (hu : u ∈ K) : v + u ∈ K := by
  have h := S.c.combo_closure_interior_mem_interior hv (by rw [S.o.interior_eq]; exact hu) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have h2 := S.s 2 two_pos _ (interior_subset h)
  have e : (2 : ℝ) • ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • u) = v + u := by module
  rwa [e] at h2

theorem Sec.q' (S : Sec R Q K G) (hQ : Continuous Q) {w : B → ℂ} (hw : w ∈ closure (TK K)) : Q (G w) = w :=
  (show EqOn (fun w => Q (G w)) id (TK K) from S.q).of_subset_closure (hQ.comp_continuousOn S.ct) continuousOn_id subset_closure le_rfl hw

/-- the section is holomorphic on complex lines in the closed tube -/
theorem Sec.hol (S : Sec R Q K G) {w₀ v : B → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (h : ∀ t ∈ Ω, w₀ + t • v ∈ closure (TK K)) : DifferentiableOn ℂ (fun t : ℂ => G (w₀ + t • v)) Ω := by
  obtain ⟨u, hu⟩ := S.n
  let F : ℝ → ℂ → B → ℂ := fun x t => G (w₀ + t • v + (x : ℂ) • rc u)
  have hin : ∀ x : ℝ, 0 < x → ∀ t ∈ Ω, w₀ + t • v + (x : ℂ) • rc u ∈ TK K := fun x hx t ht => by
    have e : Rp (w₀ + t • v + (x : ℂ) • rc u) = Rp (w₀ + t • v) + x • u := by rw [Rp_add, ← rc_smul, Rp_rc]
    rw [mem_TK, e]
    exact S.add (by have := h t ht; rwa [cl_TK] at this) (S.s x hx u hu)
  have hcl : ∀ x : ℝ, 0 ≤ x → ∀ t ∈ Ω, w₀ + t • v + (x : ℂ) • rc u ∈ closure (TK K) := fun x hx t ht => by
    rcases hx.eq_or_lt with rfl | hx
    · simpa using h t ht
    · exact subset_closure (hin x hx t ht)
  have hlim : TendstoLocallyUniformlyOn F (fun t => G (w₀ + t • v)) (𝓝[>] (0 : ℝ)) Ω := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ]
    intro T hT hTc U hU
    have hF : ContinuousOn (Function.uncurry F) (Ici (0 : ℝ) ×ˢ T) := by
      refine S.ct.comp (Continuous.continuousOn ?_) fun p hp => hcl p.1 hp.1 p.2 (hT hp.2)
      fun_prop
    obtain ⟨V, hV, hV2⟩ := hTc.mem_uniformity_of_prod hF (Set.mem_Ici.2 le_rfl) (UniformSpace.symm hU)
    filter_upwards [nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self hV] with x hx t ht
    have := hV2 x hx t ht
    simpa [F] using this
  refine hlim.differentiableOn ?_ hΩ
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) t ht
  refine DifferentiableAt.differentiableWithinAt ?_
  exact ((S.an _ (hin x hx t ht)).differentiableAt).comp t (by fun_prop)

end Sec

end EV6

namespace EV6

open Topology Filter

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC TUBE

open EVEN (rc TK IsQ Rg Xr IsCell Kc Cn Fc Half CELLS CHAMBER NOLINE Cham ep deg)

section Reg

open F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ}

theorem wC_eq (w : W) (z : B → ℂ) : EVEN.wC cs w z = CLHREAL.wC cs w z := by
  unfold EVEN.wC CLHREAL.wC
  rw [sum_apply]; rfl

theorem Rg_smul {c : ℂ} (hc : c ≠ 0) {z : B → ℂ} (hz : z ∈ Rg cs) : c • z ∈ Rg cs := fun u hu => by
  rw [map_smul, smul_eq_mul]; exact mul_ne_zero hc (hz u hu)

/-- complex conjugation on `V_ℂ` -/
def cjC (z : B → ℂ) : B → ℂ := fun j => (starRingEnd ℂ) (z j)

theorem cjC_cont : Continuous (cjC : (B → ℂ) → B → ℂ) := continuous_pi fun j => Complex.continuous_conj.comp (continuous_apply j)

theorem pr_cjC (u : B →₀ ℝ) (z : B → ℂ) : pr M u (cjC z) = (starRingEnd ℂ) (pr M u z) := by
  unfold CLFOLDOPP.pr; rw [sum_apply, sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [cjC]

theorem Q_cont (hQ : IsQ cs χ m Q) : Continuous Q := continuous_iff_continuousAt.2 fun z => (hQ.ana z).continuousAt

theorem Q_inj (hQ : IsQ cs χ m Q) : ∀ z ∈ Rg cs, ∃ N ∈ 𝓝 z, Set.InjOn Q N := fun z hz => by
  obtain ⟨e, he⟩ := (hQ.inv z).2 hz
  have h : HasStrictFDerivAt Q (e : (B → ℂ) →L[ℂ] B → ℂ) z := by rw [he]; exact (hQ.ana z).hasStrictFDerivAt
  exact ⟨_, (h.toOpenPartialHomeomorph Q).open_source.mem_nhds h.mem_toOpenPartialHomeomorph_source, (h.toOpenPartialHomeomorph Q).injOn⟩

theorem deg_ne : EVEN.deg χ m ≠ 0 := by unfold EVEN.deg; omega

theorem Q_zero' (hQ : IsQ cs χ m Q) : Q 0 = 0 := by
  have h := hQ.hom 0 0
  rwa [zero_smul, zero_pow deg_ne, zero_smul] at h

theorem cell_sub {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) : Z ⊆ Xr cs Q := by obtain ⟨z, -, rfl⟩ := hZ; exact connectedComponentIn_subset _ _

theorem cell_ext {Z S : Set (B → ℂ)} (hZ : IsCell cs Q Z) (hS : IsPreconnected S) (hSX : S ⊆ Xr cs Q) {y : B → ℂ} (h1 : y ∈ S) (h2 : y ∈ Z) : S ⊆ Z := by
  obtain ⟨z, hz, rfl⟩ := hZ
  rw [connectedComponentIn_eq h2]; exact hS.subset_connectedComponentIn h1 hSX

theorem cell_con {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) : IsPreconnected Z := by obtain ⟨z, -, rfl⟩ := hZ; exact isPreconnected_connectedComponentIn

theorem cell_eq {Z Z' : Set (B → ℂ)} (hZ : IsCell cs Q Z) (hZ' : IsCell cs Q Z') {y : B → ℂ} (h1 : y ∈ Z) (h2 : y ∈ Z') : Z = Z' :=
  (cell_ext hZ' (cell_con hZ) (cell_sub hZ) h1 h2).antisymm (cell_ext hZ (cell_con hZ') (cell_sub hZ') h2 h1)

theorem cell_smul (hQ : IsQ cs χ m Q) {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) {r : ℝ} (hr : 0 < r) {z : B → ℂ} (hz : z ∈ Z) : (r : ℂ) • z ∈ Z := by
  have hc : Continuous fun t : ℝ => (t : ℂ) • z := by fun_prop
  have h := cell_ext hZ ((convex_Ioi (0 : ℝ)).isPreconnected.image _ hc.continuousOn) (by
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < t from ht).ne'
    obtain ⟨h1, h2⟩ := cell_sub hZ hz
    refine ⟨Rg_smul ht0 h1, fun i => ?_⟩
    show (Q ((t : ℂ) • z) i).im = 0
    rw [hQ.hom, ← Complex.ofReal_pow, Pi.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, h2 i, mul_zero]) (y := z) ⟨1, Set.mem_Ioi.2 one_pos, by simp⟩ hz
  exact h ⟨r, hr, rfl⟩

/-- the section over the cone of a cell -/
theorem sec_ex (hC : CELLS cs Q) {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) :
    ∃ G, Sec (Rg cs) Q (Kc Q Z) G ∧ (∀ z ∈ Z, G (Q z) = z) ∧ ∀ v ∈ frontier (Kc Q Z), G (rc v) ∉ Rg cs := by
  obtain ⟨h1, h2, h3, h4, -, G, g1, g2, g3, g4⟩ := hC Z hZ
  exact ⟨G, ⟨h1, h2, h3, h4, g1, fun w hw => (g2 w hw).1, fun w hw => (g2 w hw).2.1, fun w hw => (g2 w hw).2.2⟩, g3, g4⟩

theorem real_im {x : B → ℂ} (h : cjC x = x) (u : B →₀ ℝ) : (CLFOLDOPP.pr M u x).im = 0 := by
  have := pr_cjC (M := M) u x
  rw [h] at this; exact Complex.conj_eq_iff_im.1 this.symm

theorem Cham_iff {x : B → ℂ} : x ∈ Cham M ↔ cjC x = x ∧ ∀ j, 0 < (CLFOLDOPP.pr M (simpleRoot j) x).re := by
  constructor
  · rintro ⟨v, rfl, h⟩; exact ⟨by funext i; exact Complex.conj_ofReal _, h⟩
  · rintro ⟨h1, h2⟩
    have e : x = rc (Rp x) := by funext i; exact Complex.ext rfl (Complex.conj_eq_iff_im.1 (congrFun h1 i))
    exact ⟨Rp x, e, by rw [← e]; exact h2⟩

/-- a connected set of real regular points that meets the chamber is in the chamber -/
theorem in_Cham {S : Set (B → ℂ)} (hS : IsPreconnected S) (h : ∀ x ∈ S, x ∈ Rg cs ∧ cjC x = x) {x₀ : B → ℂ} (h0 : x₀ ∈ S) (h1 : x₀ ∈ Cham M) : S ⊆ Cham M := by
  have key : ∀ j, S ⊆ {x | 0 < (CLFOLDOPP.pr M (simpleRoot j) x).re} := fun j => by
    have hc : Continuous fun x => (CLFOLDOPP.pr M (simpleRoot j) x).re := Complex.continuous_re.comp (CLFOLDOPP.pr M (simpleRoot j)).continuous
    refine hS.subset_left_of_subset_union (isOpen_lt continuous_const hc) (v := {x | (CLFOLDOPP.pr M (simpleRoot j) x).re < 0}) (isOpen_lt hc continuous_const) (Set.disjoint_left.2 fun x h1 h2 => lt_asymm (show 0 < (CLFOLDOPP.pr M (simpleRoot j) x).re from h1) h2) (fun x hx => ?_) ⟨x₀, h0, (Cham_iff.1 h1).2 j⟩
    obtain ⟨h2, h3⟩ := h x hx
    have h4 : CLFOLDOPP.pr M (simpleRoot j) x ≠ 0 := LINEZ.regC_root cs h2 ⟨1, j, by rw [F16.Glue.geometricRepresentation_one_apply]⟩
    have h5 : (CLFOLDOPP.pr M (simpleRoot j) x).re ≠ 0 := fun h => h4 (Complex.ext h (real_im h3 _))
    exact (lt_or_gt_of_ne h5).symm
  exact fun x hx => Cham_iff.2 ⟨(h x hx).2, fun j => key j hx⟩

end Reg

end EV6

namespace EV6

open Set Metric Filter Topology

section Ray

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- the directions in which one can go from `r` both ways inside the convex set `C` -/
def Lin {C : Set E} (hc : Convex ℝ C) {r : E} (h : r ∈ C) : Submodule ℝ E where
  carrier := {u | ∃ ε > (0 : ℝ), ∀ s : ℝ, |s| ≤ ε → r + s • u ∈ C}
  zero_mem' := ⟨1, one_pos, fun s _ => by simpa using h⟩
  add_mem' := by
    rintro u v ⟨a, ha, h1⟩ ⟨b, hb, h2⟩
    refine ⟨min a b / 2, half_pos (lt_min ha hb), fun s hs => ?_⟩
    have e1 : |2 * s| ≤ a := by rw [abs_mul, abs_two]; linarith [min_le_left a b]
    have e2 : |2 * s| ≤ b := by rw [abs_mul, abs_two]; linarith [min_le_right a b]
    have := hc (h1 _ e1) (h2 _ e2) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have e : (1 / 2 : ℝ) • (r + (2 * s) • u) + (1 / 2 : ℝ) • (r + (2 * s) • v) = r + s • (u + v) := by module
    rwa [e] at this
  smul_mem' := by
    rintro c u ⟨a, ha, h1⟩
    refine ⟨a / (|c| + 1), by positivity, fun s hs => ?_⟩
    rw [smul_smul]; refine h1 _ ?_
    rw [abs_mul]
    have : |s| * (|c| + 1) ≤ a := (le_div_iff₀ (by positivity)).1 hs
    nlinarith [abs_nonneg s]

/-- **a closed convex set with a point off `0` and without a line has a point `r`, not `0`, such that one can go from `r` both ways only along the line of `r`** -/
theorem ray_ex {C : Set E} (hcl : IsClosed C) (hc : Convex ℝ C) (hne : ∃ v ∈ C, v ≠ 0) (hl : ∀ u : E, u ≠ 0 → ∀ v ∈ C, ∃ t : ℝ, v + t • u ∉ C) :
    ∃ r ∈ C, r ≠ 0 ∧ ∀ u, (∃ ε > (0 : ℝ), ∀ s : ℝ, |s| ≤ ε → r + s • u ∈ C) → ∃ c : ℝ, u = c • r := by
  obtain ⟨v₀, hv₀, hv₀'⟩ := hne
  obtain ⟨L, ⟨r, h, h0, rfl⟩, hmin⟩ := (wellFounded_lt (α := Submodule ℝ E)).has_min {L | ∃ (r : E) (h : r ∈ C), r ≠ 0 ∧ L = Lin hc h} ⟨_, v₀, hv₀, hv₀', rfl⟩
  refine ⟨r, h, h0, fun u hu => ?_⟩
  by_contra! hcon
  have hu0 : u ≠ 0 := fun h => hcon 0 (by rw [h, zero_smul])
  obtain ⟨t, ht⟩ := hl u hu0 r h
  have ht0 : t ≠ 0 := by rintro rfl; exact ht (by simpa using h)
  obtain ⟨w, hw⟩ : ∃ w, w = t • u := ⟨_, rfl⟩
  rw [← hw] at ht
  have hwL : w ∈ Lin hc h := by rw [hw]; exact (Lin hc h).smul_mem t hu
  have hwn : ∀ c : ℝ, w ≠ c • r := fun c hc' => hcon (t⁻¹ * c) (by rw [mul_smul, ← hc', hw, smul_smul, inv_mul_cancel₀ ht0, one_smul])
  have hT : IsCompact (Icc (0 : ℝ) 1 ∩ {s | r + s • w ∈ C}) := isCompact_Icc.inter_right (hcl.preimage (by fun_prop))
  obtain ⟨s₁, ⟨⟨a0, a1⟩, hs₁⟩, hmax⟩ := hT.exists_isGreatest ⟨0, ⟨le_rfl, zero_le_one⟩, by show r + (0 : ℝ) • w ∈ C; simpa using h⟩
  replace hs₁ : r + s₁ • w ∈ C := hs₁
  have hs1 : s₁ < 1 := lt_of_le_of_ne a1 (by rintro rfl; exact ht (by simpa using hs₁))
  have hr₁ : r + s₁ • w ≠ 0 := by
    intro h1
    have hs0 : s₁ ≠ 0 := by rintro rfl; exact h0 (by simpa using h1)
    refine hwn (-s₁⁻¹) ?_
    have : s₁ • w = -r := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h1
    rw [neg_smul, ← smul_neg, ← this, smul_smul, inv_mul_cancel₀ hs0, one_smul]
  refine hmin _ ⟨_, hs₁, hr₁, rfl⟩ (lt_of_le_of_ne ?_ ?_)
  · rintro v ⟨ε, hε, h1⟩
    obtain ⟨δ, hδ, h2⟩ := hwL
    have h3 := h2 (-δ) (by rw [abs_neg, abs_of_pos hδ])
    have hsd : 0 < s₁ + δ := by linarith
    refine ⟨δ / (s₁ + δ) * ε, by positivity, fun s hs => ?_⟩
    have h4 := h1 (s * ((s₁ + δ) / δ)) (by
      rw [abs_mul, abs_of_pos (show 0 < (s₁ + δ) / δ by positivity)]
      calc |s| * ((s₁ + δ) / δ) ≤ (δ / (s₁ + δ) * ε) * ((s₁ + δ) / δ) := mul_le_mul_of_nonneg_right hs (by positivity)
        _ = ε := by field_simp)
    have h5 := hc h4 h3 (show 0 ≤ δ / (s₁ + δ) by positivity) (show 0 ≤ s₁ / (s₁ + δ) by positivity) (by field_simp; ring)
    have e : (δ / (s₁ + δ)) • (r + s₁ • w + (s * ((s₁ + δ) / δ)) • v) + (s₁ / (s₁ + δ)) • (r + (-δ) • w) = r + s • v := by
      match_scalars <;> field_simp <;> ring
    rwa [e] at h5
  · intro he
    have hw2 : w ∈ Lin hc hs₁ := by rw [he]; exact hwL
    obtain ⟨ε, hε, h1⟩ := hw2
    have hp : 0 < min ε (1 - s₁) := lt_min hε (by linarith)
    have h2 := h1 (min ε (1 - s₁)) (by rw [abs_of_pos hp]; exact min_le_left _ _)
    have e : r + s₁ • w + min ε (1 - s₁) • w = r + (s₁ + min ε (1 - s₁)) • w := by module
    rw [e] at h2
    have h3 := hmax ⟨⟨by linarith, by linarith [min_le_right ε (1 - s₁)]⟩, h2⟩
    linarith

end Ray

section Near

variable {B : Type} [Fintype B] {ι : Type*} [Finite ι]

/-- finitely many real hyperplanes do not fill an open set (ob-lean-omega, `BLT.avoid`) -/
theorem avoid (l : ι → (B → ℝ) →ₗ[ℝ] ℝ) (hl : ∀ i, l i ≠ 0) {U : Set (B → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) : ∃ v ∈ U, ∀ i, l i v ≠ 0 := by
  have h1 : Dense (⋂ i : ι, {v : B → ℝ | l i v ≠ 0}) := by
    refine dense_iInter_of_isOpen (fun i => isOpen_ne_fun (LinearMap.continuous_of_finiteDimensional (l i)) continuous_const) fun i => ?_
    have h2 : {v : B → ℝ | l i v ≠ 0} = ((LinearMap.ker (l i) : Submodule ℝ (B → ℝ)) : Set (B → ℝ))ᶜ := by ext v; simp
    rw [h2, ← interior_eq_empty_iff_dense_compl]
    by_contra h3
    have h4 := Submodule.eq_top_of_nonempty_interior' (LinearMap.ker (l i)) (nonempty_iff_ne_empty.2 h3)
    exact hl i (LinearMap.ker_eq_top.1 h4)
  obtain ⟨v, hv, hv'⟩ := h1.exists_mem_open hU hne
  exact ⟨v, hv', fun i => by simpa using mem_iInter.1 hv i⟩

/-- if near `η` the frontier of the open set `K` is on hyperplanes that contain `ξ`, the closure contains `η + ξ`, for `ξ` small (after `BLT.near_flat` of ob-lean-omega) -/
theorem near_flat (l : ι → (B → ℝ) →ₗ[ℝ] ℝ) (hl : ∀ i, l i ≠ 0) {K : Set (B → ℝ)} (ho : IsOpen K) {η : B → ℝ} (hη : η ∈ closure K) {δ : ℝ} (hδ : 0 < δ) {ξ : B → ℝ}
    (hf : ∀ v ∈ frontier K, ‖v - η‖ < δ → ∃ i, l i ξ = 0 ∧ l i v = 0) (hξ' : ‖ξ‖ < δ / 2) : η + ξ ∈ closure K := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨κ₀, hκ₀, h1⟩ := Metric.mem_closure_iff.1 hη (min ε (δ / 2)) (lt_min hε (by linarith))
  obtain ⟨κ, ⟨hκ, h2⟩, h3⟩ := avoid l hl (ho.inter (Metric.isOpen_ball (x := η) (ε := min ε (δ / 2)))) ⟨κ₀, hκ₀, by rw [Metric.mem_ball, dist_comm]; exact h1⟩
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
    obtain ⟨i, i1, i3⟩ := hf _ hu' (by
      calc ‖κ + θ • ξ - η‖ = ‖(κ - η) + θ • ξ‖ := by congr 1; abel
        _ ≤ ‖κ - η‖ + ‖θ • ξ‖ := norm_add_le _ _
        _ < δ / 2 + δ / 2 := by
          refine add_lt_add_of_lt_of_le (h2.trans_le (min_le_right _ _)) ?_
          rw [norm_smul, Real.norm_of_nonneg hθ.1]; nlinarith [norm_nonneg ξ, hθ.2]
        _ = δ := by ring)
    rw [map_add, map_smul, i1, smul_zero, add_zero] at i3
    exact h3 i i3
  refine ⟨κ + ξ, h4 (right_mem_segment ℝ _ _), ?_⟩
  rw [dist_add_right, dist_comm, dist_eq_norm]; exact h2.trans_le (min_le_left _ _)

theorem flat_dir (l : ι → (B → ℝ) →ₗ[ℝ] ℝ) (hl : ∀ i, l i ≠ 0) {K : Set (B → ℝ)} (ho : IsOpen K) {η : B → ℝ} (hη : η ∈ closure K) {δ : ℝ} (hδ : 0 < δ) {u : B → ℝ}
    (hf : ∀ v ∈ frontier K, ‖v - η‖ < δ → ∃ i, l i u = 0 ∧ l i v = 0) : ∃ ε > (0 : ℝ), ∀ s : ℝ, |s| ≤ ε → η + s • u ∈ closure K := by
  refine ⟨δ / (4 * (‖u‖ + 1)), by positivity, fun s hs => near_flat l hl ho hη hδ (fun v hv hd => ?_) ?_⟩
  · obtain ⟨i, h1, h2⟩ := hf v hv hd
    exact ⟨i, by rw [map_smul, h1, smul_zero], h2⟩
  · rw [norm_smul, Real.norm_eq_abs]
    have : |s| * (4 * (‖u‖ + 1)) ≤ δ := (le_div_iff₀ (by positivity)).1 hs
    nlinarith [abs_nonneg s, norm_nonneg u, mul_nonneg (abs_nonneg s) (norm_nonneg u)]

end Near

section Phase

/-- a number with a real power has a phase `π n / d` -/
theorem phase_ex {c : ℂ} {d : ℕ} (hd : d ≠ 0) (hc : c ≠ 0) {r : ℝ} (h : c ^ d = (r : ℂ)) : ∃ n : ℤ, c = ((‖c‖ : ℝ) : ℂ) * Complex.exp ((Real.pi * n / d : ℝ) * Complex.I) := by
  have h1 : c = ((‖c‖ : ℝ) : ℂ) * Complex.exp (c.arg * Complex.I) := (Complex.norm_mul_exp_arg_mul_I c).symm
  have h2 : (((‖c‖ ^ d : ℝ) : ℂ) * Complex.exp ((d * c.arg : ℝ) * Complex.I)).im = 0 := by
    have : ((‖c‖ ^ d : ℝ) : ℂ) * Complex.exp ((d * c.arg : ℝ) * Complex.I) = c ^ d := by
      conv_rhs => rw [h1, mul_pow, ← Complex.exp_nat_mul]
      push_cast; ring_nf
    rw [this, h]; exact Complex.ofReal_im r
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h2
  have h3 := (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.2 hc))
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h3
  refine ⟨n, ?_⟩
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
  have : c.arg = Real.pi * n / d := by rw [eq_div_iff hd']; linarith
  rw [← this]; exact h1

end Phase

end EV6

namespace EV6

open Topology Filter Set

open F16 CLCHART CLHALF CLFOLDOPP EVEN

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

theorem pr_re (b : B →₀ ℝ) (w : B → ℂ) : (pr M b w).re = lr M b (Rp w) := by rw [CLFOLDOPP.pr_apply, lr_ap, Complex.re_sum]; exact Finset.sum_congr rfl fun i _ => by simp [Rp]

theorem pr_im (b : B →₀ ℝ) (w : B → ℂ) : (pr M b w).im = lr M b (Ip w) := by rw [CLFOLDOPP.pr_apply, lr_ap, Complex.im_sum]; exact Finset.sum_congr rfl fun i _ => by simp [Ip]

theorem pr_rc (b : B →₀ ℝ) (v : B → ℝ) : pr M b (rc v) = (lr M b v : ℂ) := Complex.ext (by rw [pr_re, Rp_rc]; rfl) (by rw [pr_im]; simp [Ip, rc, lr_ap])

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

theorem wC_mul (g h : W) (z : B → ℂ) : wC cs (g * h) z = wC cs g (wC cs h z) := by
  rw [wC_eq, wC_eq, wC_eq]; exact CLHREAL.wC_mul cs g h z

theorem wC_one (z : B → ℂ) : wC cs 1 z = z := by rw [wC_eq]; exact CLHREAL.wC_one cs z

theorem wC_inv (g : W) (z : B → ℂ) : wC cs g⁻¹ (wC cs g z) = z := by rw [wC_eq, wC_eq]; exact CLHREAL.wC_inv cs g z

theorem wC_inv' (g : W) (z : B → ℂ) : wC cs g (wC cs g⁻¹ z) = z := by rw [wC_eq, wC_eq]; exact CLHREAL.wC_inv' cs g z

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

end Mir

end EV6

namespace EV6

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF)

open EVEN (rc TK IsQ Rg Xr IsCell Kc CELLS NOLINE HASV Cham ep deg r1)

section Vtx

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i))

variable {Q : (B → ℂ) → B → ℂ}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "ω" => TWM.fundW M

local notation "φ" => F16.CoxeterMatrix.geometricForm M

/-- **near a point `η` of the closed cone the frontier is only on the mirrors through the point `G(η)`** -/
theorem front_near (hQ : IsQ cs χ m Q) {K : Set (B → ℝ)} {G : (B → ℂ) → B → ℂ} (S : Sec (Rg cs) Q K G) (hfr : ∀ v ∈ frontier K, G (rc v) ∉ Rg cs) {η : B → ℝ} (hη : η ∈ closure K) :
    ∃ δ > (0 : ℝ), ∀ v ∈ frontier K, ‖v - η‖ < δ → ∃ i : W × B, pr M (rt cs i) (G (rc η)) = 0 ∧ lr M (rt cs i) v = 0 := by
  have hcl : ∀ v ∈ closure K, rc v ∈ closure (TK K) := fun v hv => by rw [cl_TK]; show Rp (rc v) ∈ closure K; rwa [Rp_rc]
  have hc : ContinuousOn (fun v : B → ℝ => G (rc v)) (closure K) := S.ct.comp rc_cont.continuousOn hcl
  have h1 : ∀ᶠ v in 𝓝[closure K] η, ∀ i : W × B, pr M (rt cs i) (G (rc η)) ≠ 0 → pr M (rt cs i) (G (rc v)) ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    by_cases h : pr M (rt cs i) (G (rc η)) = 0
    · exact Eventually.of_forall fun v h' => absurd h h'
    · have h2 : ContinuousWithinAt (fun v : B → ℝ => pr M (rt cs i) (G (rc v))) (closure K) η := (pr M (rt cs i)).continuous.continuousAt.comp_continuousWithinAt (hc η hη)
      filter_upwards [h2.eventually_ne h] with v hv _ using hv
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  refine ⟨δ, hδ, fun v hv hd => ?_⟩
  have hv' : v ∈ closure K := frontier_subset_closure hv
  have h3 := h2 ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hd, hv'⟩
  have h4 := hfr v hv
  rw [rg_iff] at h4
  push Not at h4
  obtain ⟨i, hi⟩ := h4
  refine ⟨i, by_contra fun h => h3 i h hi, ?_⟩
  have h5 := mir hQ i hi
  rw [S.q' (Q_cont hQ) (hcl v hv'), pr_rc] at h5
  exact_mod_cast h5

/-- the closed cone of a cell has no line -/
theorem no_line_cl {K : Set (B → ℝ)} {G : (B → ℂ) → B → ℂ} (S : Sec (Rg cs) Q K G) (h : ∀ u : B → ℝ, u ≠ 0 → ∀ v ∈ K, ∃ t : ℝ, v + t • u ∉ K) :
    ∀ u : B → ℝ, u ≠ 0 → ∀ v ∈ closure K, ∃ t : ℝ, v + t • u ∉ closure K := by
  intro u hu v hv
  by_contra! hcon
  obtain ⟨k, hk⟩ := S.n
  obtain ⟨t, ht⟩ := h u hu (v + k) (S.add hv hk)
  refine ht ?_
  have := S.add (hcon t) hk
  rwa [add_right_comm] at this

/-- a real vector of the closed chamber and a node `j` where it is positive: a root orthogonal to the vector is orthogonal to `ω_j` -/
theorem om_orth {y : B →₀ ℝ} (hy : ∀ i, 0 ≤ φ (simpleRoot i) y) {j : B} (hj : φ (simpleRoot j) y ≠ 0) {b : B →₀ ℝ} (hb : b ∈ roots cs) (h : φ b y = 0) : b j = 0 := by
  have key : ∀ b : B →₀ ℝ, IsNonneg b → φ b y = 0 → b j = 0 := fun b hb h => by
    have e : φ b y = ∑ i, b i * φ (simpleRoot i) y := by
      have h0 : b = ∑ i, b i • (simpleRoot i : B →₀ ℝ) := by ext j; rw [Finset.sum_apply']; simp [simpleRoot, Finsupp.single_apply]
      conv_lhs => rw [h0]
      rw [map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [e] at h
    exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hb i) (hy i)).1 h j (Finset.mem_univ j))).resolve_right hj
  rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs hb with h1 | h1
  · exact key b h1.2 h
  · have := key (-b) h1.2 (by rw [map_neg, LinearMap.neg_apply, h, neg_zero])
    simpa using this

theorem up_it (n : ℕ) (x : ℤ × B) : (up χ st)^[n] x = (x.1 + (n : ℤ) * χ.order, st^[n] x.2) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, ih]; unfold FUSSPL.up; dsimp only; rw [Function.iterate_succ_apply]; exact Prod.ext (by dsimp only; push_cast; ring) rfl

include hM hst in
theorem lv_upn (n : ℕ) (x : ℤ × B) : lv χ ((up χ st)^[n] x) = ((-1 : ℝ) ^ n) • lv χ x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', lv_up hM χ hst, ih, pow_succ, mul_neg_one, neg_smul]

include hM hst in
theorem pl_upn (n : ℕ) {x : ℤ × B} (hx : IsPl χ x) : IsPl χ ((up χ st)^[n] x) := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact up_pl' hM χ hst ih

include hM hst in
/-- **every phase `π n / d` occurs**: for each `g`, each node `j` and each integer `n` there is a vertex `v` with `r_1(v) = e^(πi n/d) g ω_j` -/
theorem vtx_phase (he : Even m) (g : W) (j : B) (n : ℤ) : ∃ v ∈ Vtx χ st m, r1 cs χ m v = Complex.exp ((Real.pi * n / (deg χ m : ℕ) : ℝ) * Complex.I) • cv (ρ cs g (ω j)) := by
  obtain ⟨p, hp⟩ := he
  have hd : deg χ m = p * χ.order + 1 := by unfold EVEN.deg; rw [hp]; congr 2; omega
  let t0 : ℤ := if χ.colour j then 1 else 0
  have hx0 : IsPl χ (t0, j) := by
    show χ.colour j = decide (t0 % 2 = 1)
    by_cases h : χ.colour j = true
    · simp [t0, h]
    · simp [t0, h]
  obtain ⟨N, k, hN⟩ : ∃ (N : ℕ) (k : ℤ), (p : ℤ) * t0 - N = n + 2 * (deg χ m : ℕ) * k := by
    have hd0 : (0 : ℤ) < 2 * (deg χ m : ℕ) := by rw [hd]; positivity
    refine ⟨((p * t0 - n) % (2 * (deg χ m : ℕ))).toNat, (p * t0 - n) / (2 * (deg χ m : ℕ)), ?_⟩
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hd0.ne')]
    linarith [Int.emod_add_mul_ediv (p * t0 - n) (2 * (deg χ m : ℕ))]
  have h1 := pl_upn hM χ hst N hx0
  refine ⟨_, ⟨(up χ st)^[N] (t0, j), g * (Fw χ t0)⁻¹, h1, rfl⟩, ?_⟩
  have h2 : ρ cs (g * (Fw χ t0)⁻¹) (lv χ ((up χ st)^[N] (t0, j))) = ((-1 : ℝ) ^ N) • ρ cs g (ω j) := by
    rw [lv_upn hM χ hst, map_smul, F16.Glue.geometricRepresentation_mul_apply]
    unfold lv
    rw [F16.Glue.geometricRepresentation_inv_apply_apply]
  rw [EVEN.r1_cl, h2, EVEN.cv_smul', smul_smul]
  congr 1
  have h3 : (((-1 : ℝ) ^ N : ℝ) : ℂ) = Complex.exp (N * (Real.pi * Complex.I)) := by rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]; push_cast; rfl
  have h4 : Complex.exp (((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 := Complex.exp_int_mul_two_pi_mul_I k
  rw [h3, ← Complex.exp_add, ← one_mul (Complex.exp ((Real.pi * n / (deg χ m : ℕ) : ℝ) * Complex.I)), ← Complex.exp_int_mul_two_pi_mul_I (k + N), ← Complex.exp_add]
  congr 1
  have hdC : ((p : ℂ) * χ.order + 1) ≠ 0 := by exact_mod_cast (by positivity : p * χ.order + 1 ≠ 0)
  have hN' : (n : ℂ) = p * t0 - N - 2 * (p * χ.order + 1) * k := by
    have : (n : ℤ) = p * t0 - N - 2 * (p * χ.order + 1 : ℕ) * k := by rw [← hd]; linarith
    rw [this]; push_cast; ring
  rw [up_it, hd]
  dsimp only
  rw [hp]
  push_cast
  rw [hN', show ((p : ℂ) + p) * χ.order + 2 = 2 * (p * χ.order + 1) by ring]
  field_simp
  ring

include hM hm hst in
/-- **EACH CELL HAS A VERTEX** -/
theorem hasv (he : Even m) (hB : Nonempty B) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hL : NOLINE cs Q) : HASV cs χ st m Q := by
  intro Z hZ
  obtain ⟨G, S, hG, hfr⟩ := sec_ex hC hZ
  have hcl : ∀ v ∈ closure (Kc Q Z), rc v ∈ closure (TK (Kc Q Z)) := fun v hv => by rw [cl_TK]; show Rp (rc v) ∈ closure (Kc Q Z); rwa [Rp_rc]
  have hne : ∃ v ∈ closure (Kc Q Z), v ≠ 0 := by
    obtain ⟨j⟩ := hB
    obtain ⟨v, hv, h⟩ := avoid (ι := Unit) (fun _ => (LinearMap.proj j : (B → ℝ) →ₗ[ℝ] ℝ)) (fun _ h => by
      have := LinearMap.congr_fun h (Pi.single j 1); simp at this) S.o S.n
    exact ⟨v, subset_closure hv, fun h0 => h () (by rw [h0, map_zero])⟩
  obtain ⟨r, hr, hr0, hext⟩ := ray_ex isClosed_closure S.c.closure hne (no_line_cl S (hL Z hZ))
  obtain ⟨p, hp⟩ : ∃ p, p = G (rc r) := ⟨_, rfl⟩
  have hQp : Q p = rc r := by rw [hp]; exact S.q' (Q_cont hQ) (hcl r hr)
  obtain ⟨δ, hδ, hf⟩ := front_near χ hQ S hfr hr
  rw [← hp] at hf
  have key : ∀ u : B → ℝ, (∀ i : W × B, pr M (rt cs i) p = 0 → lr M (rt cs i) u = 0) → ∃ c : ℝ, u = c • r := fun u hu =>
    hext u (flat_dir (fun i : W × B => lr M (rt cs i)) (lr_ne cs) S.o hr hδ fun v hv hd => by
      obtain ⟨i, h1, h2⟩ := hf v hv hd
      exact ⟨i, hu i h1, h2⟩)
  obtain ⟨a, ha⟩ := key (Rp p) fun i hi => by rw [← pr_re, hi]; rfl
  obtain ⟨b, hb⟩ := key (Ip p) fun i hi => by rw [← pr_im, hi]; rfl
  have hpr : p = ((a : ℂ) + Complex.I * b) • rc r := by rw [ri_eq p, ha, hb, rc_smul, rc_smul, add_smul, mul_smul]
  let y : B →₀ ℝ := Finsupp.equivFunOnFinite.symm r
  have hyr : cv y = rc r := rfl
  obtain ⟨w, hw⟩ := F19.Glue.exists_mem_closedChamber cs y
  have hwy : ρ cs w y ≠ 0 := fun h => by
    have h1 : y = 0 := by
      have := congrArg (ρ cs w⁻¹) h
      rwa [F16.Glue.geometricRepresentation_inv_apply_apply, map_zero] at this
    exact hr0 (funext fun i => by have := DFunLike.congr_fun h1 i; exact this)
  obtain ⟨j, hj⟩ : ∃ j, φ (simpleRoot j) (ρ cs w y) ≠ 0 := by
    by_contra! h; exact hwy (EVEN.nondeg (cs := cs) h)
  have hlr : ∀ (u : B →₀ ℝ) (z : B →₀ ℝ), lr M u (fun k => z k) = φ u z := fun u z => by
    have h1 := CLSOL.pr_cv (M := M) u z
    rw [show cv z = rc (fun k => z k) from rfl, pr_rc] at h1
    exact_mod_cast h1
  obtain ⟨c₁, hc₁⟩ := key (fun k => ρ cs w⁻¹ (ω j) k) fun i hi => by
    have h1 := mir hQ i hi
    rw [hQp, ← hyr, CLSOL.pr_cv] at h1
    have h1' : φ (rt cs i) y = 0 := by exact_mod_cast h1
    rw [hlr, gf_act, inv_inv]
    have h2 : ρ cs w (rt cs i) ∈ roots cs := by
      refine ⟨w * i.1, i.2, ?_⟩
      rw [F16.Glue.geometricRepresentation_mul_apply]; rfl
    have h3 : φ (ρ cs w (rt cs i)) (ρ cs w y) = 0 := by rw [F16.Glue.geometricForm_geometricRepresentation, h1']
    have h4 := om_orth (cs := cs) hw hj h2 h3
    have h5 := EVEN.ip_om (cs := cs) (ρ cs w (rt cs i)) j
    rw [ip_gf, h4] at h5; linarith
  have hu : cv (ρ cs w⁻¹ (ω j)) = (c₁ : ℂ) • rc r := by rw [← rc_smul, ← hc₁]; rfl
  have hune : cv (ρ cs w⁻¹ (ω j)) ≠ 0 := fun h => by
    refine EVEN.om_ne (cs := cs) j ?_
    have h1 : ρ cs w⁻¹ (ω j) = 0 := Finsupp.ext fun i => by have := congrFun h i; simpa [cv] using this
    have := congrArg (ρ cs w) h1
    rwa [F16.Glue.geometricRepresentation_apply_inv_apply, map_zero] at this
  have hc₁0 : (c₁ : ℂ) ≠ 0 := fun h => hune (by rw [hu, h, zero_smul])
  have hr' : rc r = ((c₁⁻¹ : ℝ) : ℂ) • cv (ρ cs w⁻¹ (ω j)) := by rw [hu, smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ hc₁0, one_smul]
  obtain ⟨c, hc⟩ : ∃ c : ℂ, p = c • cv (ρ cs w⁻¹ (ω j)) := ⟨_, by rw [hpr, hr', smul_smul]⟩
  obtain ⟨e, he1, he2⟩ := EVEN.q_om χ hQ j
  have he0 : (e : ℂ) ≠ 0 := by
    intro h; have : e = 0 := by exact_mod_cast h
    rw [this, mul_zero] at he1; exact lt_irrefl _ he1
  have h6 : (c ^ deg χ m * e) • cv (ρ cs w⁻¹ (ω j)) = ((c₁⁻¹ : ℝ) : ℂ) • cv (ρ cs w⁻¹ (ω j)) := by
    rw [← hr', ← hQp, hc, hQ.hom, ← EVEN.wC_cv, hQ.equi, he2, EVEN.wC_smul, smul_smul]
  have h7 : c ^ deg χ m = ((c₁⁻¹ / e : ℝ) : ℂ) := by
    have := smul_left_injective ℂ hune h6
    rw [Complex.ofReal_div, eq_div_iff he0]; exact this
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    rw [hc, Q_zero' hQ] at hQp
    exact hr0 (funext fun i => by have := congrFun hQp i; simpa [rc] using this.symm)
  obtain ⟨n, hn⟩ := phase_ex deg_ne hc0 h7
  obtain ⟨v, hv, hv1⟩ := vtx_phase hM χ hst he w⁻¹ j n
  refine ⟨v, hv, ?_⟩
  have hpZ : p ∈ closure Z := by
    have hm1 : Set.MapsTo (fun v : B → ℝ => G (rc v)) (Kc Q Z) Z := by
      rintro v ⟨z, hz, hz'⟩
      show G (rc v) ∈ Z
      rw [← hz', hG z hz]; exact hz
    rw [hp]
    exact hm1.closure_of_continuousOn (S.ct.comp rc_cont.continuousOn hcl) hr
  have hcn : 0 < ‖c‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hc0)
  have h8 : r1 cs χ m v = ((‖c‖⁻¹ : ℝ) : ℂ) • p := by
    rw [hv1, hc, smul_smul]
    congr 1
    conv_rhs => rw [hn]
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), Complex.norm_exp_ofReal_mul_I, mul_one, inv_mul_cancel₀ (norm_ne_zero_iff.2 hc0), Complex.ofReal_one, one_mul]
  rw [h8]
  exact (show Set.MapsTo (fun z : B → ℂ => ((‖c‖⁻¹ : ℝ) : ℂ) • z) Z Z from fun z hz => cell_smul hQ hZ hcn hz).closure (continuous_const_smul _) hpZ

end Vtx

theorem unitProof_HASV : EVEN.UNIT_HASV := fun B W _ _ M _ _ cs hM χ m hm he st hst hB Q hQ hC hL =>
  hasv hM χ hm hst he (Fintype.card_pos_iff.1 (by omega)) hQ hC hL

end EV6

namespace EV6

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF)

open EVEN (rc TK IsQ Rg Xr IsCell Kc CELLS NOLINE CHAMBER HASV Cham ep deg r1)

section Nol

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable {χ : F16.Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ}

/-- an entire map with `‖f‖^d ≤ a + b |τ|`, `d ≥ 2`, is constant -/
theorem const_of {f : ℂ → B → ℂ} (hf : Differentiable ℂ f) {δ a b : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b) {d : ℕ} (hd : 2 ≤ d) (h : ∀ τ, δ * ‖f τ‖ ^ d ≤ a + b * ‖τ‖) : ∀ τ τ', f τ = f τ' := by
  refine is_const_of_deriv_eq_zero hf fun c => ?_
  have sq : ∀ τ, ‖f τ‖ ^ 2 ≤ 1 + (a + b * ‖τ‖) / δ := fun τ => by
    have h1 : 0 ≤ (a + b * ‖τ‖) / δ := by positivity
    rcases le_or_gt ‖f τ‖ 1 with h2 | h2
    · nlinarith [norm_nonneg (f τ)]
    · have h3 : ‖f τ‖ ^ 2 ≤ ‖f τ‖ ^ d := pow_le_pow_right₀ h2.le hd
      have h4 : ‖f τ‖ ^ d ≤ (a + b * ‖τ‖) / δ := by rw [le_div_iff₀ hδ]; linarith [h τ]
      linarith
  obtain ⟨A, hA0, hA⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ R : ℝ, 1 ≤ R → ∀ z ∈ Metric.sphere c R, ‖f z‖ ^ 2 ≤ A * R := by
    refine ⟨1 + (a + b * ‖c‖ + b) / δ, by positivity, fun R hR z hz => (sq z).trans ?_⟩
    have h1 : ‖z‖ ≤ ‖c‖ + R := by
      have := norm_add_le c (z - c); rw [add_sub_cancel, mem_sphere_iff_norm.1 hz] at this; exact this
    have h2 : (a + b * ‖z‖) / δ ≤ (a + b * ‖c‖ + b) / δ * R := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hδ.le
      nlinarith [mul_le_mul_of_nonneg_left h1 hb, mul_nonneg hb (norm_nonneg c)]
    nlinarith
  have key : ∀ R : ℝ, 1 ≤ R → ‖deriv f c‖ ^ 2 * R ≤ A := fun R hR => by
    have hR0 : 0 < R := by linarith
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR0 (hf.diffContOnCl) (C := √(A * R)) fun z hz => Real.le_sqrt_of_sq_le (hA R hR z hz)
    rw [le_div_iff₀ hR0] at h1
    have h2 : (‖deriv f c‖ * R) ^ 2 ≤ A * R := (Real.le_sqrt (by positivity) (by positivity)).1 h1
    have h3 : (‖deriv f c‖ ^ 2 * R) * R ≤ A * R := by calc _ = (‖deriv f c‖ * R) ^ 2 := by ring
                                                          _ ≤ _ := h2
    exact le_of_mul_le_mul_right h3 hR0
  by_contra hne
  have h1 : 0 < ‖deriv f c‖ ^ 2 := by have := norm_pos_iff.2 hne; positivity
  have h2 := key (max 1 ((A + 1) / ‖deriv f c‖ ^ 2)) (le_max_left _ _)
  have h3 : A + 1 ≤ ‖deriv f c‖ ^ 2 * max 1 ((A + 1) / ‖deriv f c‖ ^ 2) := by
    calc A + 1 = ‖deriv f c‖ ^ 2 * ((A + 1) / ‖deriv f c‖ ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) h1.le
  linarith

theorem deg_two (hm : 1 ≤ m) (he : Even m) : 2 ≤ deg χ m := by
  unfold EVEN.deg
  obtain ⟨p, rfl⟩ := he
  have h1 : 0 < (p + p) / 2 := by omega
  have h2 : 0 < χ.order := orderOf_pos _
  have := Nat.mul_pos h1 h2; omega

/-- **E2, NO LINE** -/
theorem noline (hm : 1 ≤ m) (he : Even m) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) : NOLINE cs Q := by
  intro Z hZ u hu v hv
  by_contra! hcon
  obtain ⟨G, S, -, -⟩ := sec_ex hC hZ
  have hin : ∀ τ : ℂ, rc v + τ • rc u ∈ TK (Kc Q Z) := fun τ => by
    have e : Rp (rc v + τ • rc u) = v + τ.re • u := by rw [Rp_add, Rp_smul, Rp_rc, Rp_rc, Ip_rc]; simp
    rw [mem_TK, e]; exact hcon τ.re
  have hf : Differentiable ℂ fun τ : ℂ => G (rc v + τ • rc u) := fun τ => ((S.an _ (hin τ)).differentiableAt).comp τ (by fun_prop)
  obtain ⟨δ, hδ, hg⟩ := hQ.grow
  have h1 := const_of hf hδ (norm_nonneg (rc v)) (norm_nonneg (rc u)) (deg_two (χ := χ) hm he) (fun τ => by
    refine (hg _).trans ?_
    rw [S.q _ (hin τ)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, mul_comm]) 1 0
  have h2 := congrArg Q h1
  rw [S.q _ (hin 1), S.q _ (hin 0), one_smul, zero_smul] at h2
  have h3 := add_left_cancel h2
  exact hu (funext fun i => by have := congrFun h3 i; simpa [rc] using this)

end Nol

section Chm

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable {χ : F16.Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ}

local notation "φ" => F16.CoxeterMatrix.geometricForm M

theorem cham_convex : Convex ℝ (Cham M) := by
  intro x hx y hy a b ha hb hab
  rw [Cham_iff] at hx hy ⊢
  refine ⟨?_, fun j => ?_⟩
  · have e : ∀ x y : B → ℂ, cjC (a • x + b • y) = a • cjC x + b • cjC y := fun x y => by funext i; simp [cjC]
    rw [e, hx.1, hy.1]
  · have e : (pr M (simpleRoot j) (a • x + b • y)).re = a * (pr M (simpleRoot j) x).re + b * (pr M (simpleRoot j) y).re := by
      rw [show a • x + b • y = (a : ℂ) • x + (b : ℂ) • y by funext i; simp, map_add, map_smul, map_smul]; simp
    rw [e]
    rcases ha.eq_or_lt with rfl | ha'
    · have : b = 1 := by linarith
      rw [this]; simpa using hy.2 j
    · have := mul_pos ha' (hx.2 j); have := mul_nonneg hb (hy.2 j).le; linarith

theorem cham_ne (cs : CoxeterSystem M W) : (Cham M).Nonempty := by
  let s : B →₀ ℝ := ∑ i, TWM.fundW M i
  refine ⟨cv s, fun i => s i, rfl, fun i => ?_⟩
  rw [show rc (fun i => s i) = cv s from rfl, CLSOL.pr_cv, Complex.ofReal_re]
  simp only [s, map_sum, EVEN.gf_om (cs := cs)]; simp

/-- the chamber has regular points only -/
theorem cham_rg (cs : CoxeterSystem M W) {x : B → ℂ} (hx : x ∈ Cham M) : x ∈ Rg cs := fun u hu h => by
  have h1 := CLHREAL.re_pos cs (b := u.1) (z := x) (Finset.mem_filter.2 ⟨u.2, hu⟩) (Cham_iff.1 hx).2
  rw [h] at h1; exact lt_irrefl _ h1

theorem real_val (hQ : IsQ cs χ m Q) {x : B → ℂ} (h : cjC x = x) : ∀ i, (Q x i).im = 0 := fun i => by
  have h1 := congrFun (hQ.real x) i
  rw [show (fun i => (starRingEnd ℂ) (x i)) = x from h] at h1
  exact Complex.conj_eq_iff_im.1 h1.symm

theorem cham_xr (hQ : IsQ cs χ m Q) : Cham M ⊆ Xr cs Q := fun x hx => ⟨cham_rg cs hx, real_val hQ (Cham_iff.1 hx).1⟩

/-- **the chamber is a cell** (from `IsQ` alone) -/
theorem cham_cell (hQ : IsQ cs χ m Q) : IsCell cs Q (Cham M) := by
  obtain ⟨z, hz⟩ := cham_ne cs
  refine ⟨z, cham_xr hQ hz, Set.Subset.antisymm (cham_convex.isPreconnected.subset_connectedComponentIn hz (cham_xr hQ)) ?_⟩
  have hc : IsPreconnected (connectedComponentIn (Xr cs Q) z) := isPreconnected_connectedComponentIn
  have hs : connectedComponentIn (Xr cs Q) z ⊆ Xr cs Q := connectedComponentIn_subset _ _
  have hz' : z ∈ connectedComponentIn (Xr cs Q) z := mem_connectedComponentIn (cham_xr hQ hz)
  have h1 := lift_eq (Q := Q) hc (f := fun x => x) (g := cjC) continuousOn_id cjC_cont.continuousOn (fun x hx => Q_inj hQ x (hs hx).1) (fun x hx => by
    show Q x = Q (cjC x)
    refine Eq.trans (funext fun i => ?_) (hQ.real x).symm
    exact (Complex.conj_eq_iff_im.2 ((hs hx).2 i)).symm) hz' (Cham_iff.1 hz).1.symm
  exact in_Cham (cs := cs) hc (fun x hx => ⟨(hs hx).1, (h1 hx).symm⟩) hz' hz

/-- **E3, THE CHAMBER CELL AND ITS CONE** -/
theorem chamber (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) : CHAMBER cs χ m Q := by
  have hZ := cham_cell hQ
  refine ⟨hZ, fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨z, hz, hv⟩ j; rw [← hv]; exact hQ.chm z hz j
  obtain ⟨G, S, hG, hfr⟩ := sec_ex hC hZ
  let K' : Set (B → ℝ) := {v | ∀ j, 0 < ep χ m j * (pr M (simpleRoot j) (rc v)).re}
  have hK' : Convex ℝ K' := by
    intro x hx y hy a b ha hb hab j
    have e : (pr M (simpleRoot j) (rc (a • x + b • y))).re = a * (pr M (simpleRoot j) (rc x)).re + b * (pr M (simpleRoot j) (rc y)).re := by
      rw [rc_add, rc_smul, rc_smul, map_add, map_smul, map_smul]; simp
    show 0 < ep χ m j * (pr M (simpleRoot j) (rc (a • x + b • y))).re
    rw [e]
    have h1 := hx j; have h2 := hy j
    rcases ha.eq_or_lt with rfl | ha'
    · have : b = 1 := by linarith
      rw [this]; simpa using h2
    · nlinarith [mul_pos ha' h1, mul_nonneg hb h2.le]
  have hsub : Kc Q (Cham M) ⊆ K' := by rintro v ⟨z, hz, hv⟩ j; rw [← hv]; exact hQ.chm z hz j
  refine fun hv => hK'.isPreconnected.subset_of_closure_inter_subset S.o (by obtain ⟨k, hk⟩ := S.n; exact ⟨k, hsub hk, hk⟩) ?_ (show v ∈ K' from hv)
  rintro η ⟨hη, hη'⟩
  by_contra hno
  have hcl : ∀ v ∈ closure (Kc Q (Cham M)), rc v ∈ closure (TK (Kc Q (Cham M))) := fun v hv => by rw [cl_TK]; show Rp (rc v) ∈ closure (Kc Q (Cham M)); rwa [Rp_rc]
  have h1 : G (rc η) ∉ Rg cs := hfr η (by rw [S.o.frontier_eq]; exact ⟨hη, hno⟩)
  have h2 : G (rc η) ∈ closure (Cham M) := by
    have hm1 : Set.MapsTo (fun v : B → ℝ => G (rc v)) (Kc Q (Cham M)) (Cham M) := by
      rintro v ⟨z, hz, hz'⟩
      show G (rc v) ∈ Cham M
      rw [← hz', hG z hz]; exact hz
    exact hm1.closure_of_continuousOn (S.ct.comp rc_cont.continuousOn hcl) hη
  have h3 : cjC (G (rc η)) = G (rc η) := closure_minimal (fun x hx => (Cham_iff.1 hx).1) (isClosed_eq cjC_cont continuous_id) h2
  have h4 : ∀ j, 0 ≤ (pr M (simpleRoot j) (G (rc η))).re := fun j => by
    have hc : Continuous fun x => (pr M (simpleRoot j) x).re := Complex.continuous_re.comp (pr M (simpleRoot j)).continuous
    exact closure_minimal (fun x hx => ((Cham_iff.1 hx).2 j).le) (isClosed_le continuous_const hc) h2
  obtain ⟨j, hj⟩ : ∃ j, (pr M (simpleRoot j) (G (rc η))).re = 0 := by
    by_contra! h
    exact h1 (cham_rg cs (Cham_iff.2 ⟨h3, fun j => lt_of_le_of_ne (h4 j) (h j).symm⟩))
  have h5 : pr M (rt cs (1, j)) (G (rc η)) = 0 := by
    unfold rt; dsimp only; rw [F16.Glue.geometricRepresentation_one_apply]; exact Complex.ext hj (real_im h3 _)
  have h6 := mir hQ (1, j) h5
  rw [S.q' (Q_cont hQ) (hcl η hη)] at h6
  unfold rt at h6; dsimp only at h6; rw [F16.Glue.geometricRepresentation_one_apply] at h6
  have h7 := hη' j
  rw [h6] at h7; simp at h7

end Chm

theorem cells_join (h : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), F16.IsIrreducible M → ∀ (χ : F16.Bicolouring cs) (m : ℕ), 1 ≤ m → Even m →
    ∀ Q, IsQ cs χ m Q → CELLS cs Q ∧ EVEN.ONEWALL cs Q) : EVEN.UNIT_CELLS := fun B W _ _ M _ _ cs hM χ m hm he Q hQ =>
  have hC := (h B W M cs hM χ m hm he Q hQ).1
  ⟨hC, noline hm he hQ hC, chamber hQ hC, (h B W M cs hM χ m hm he Q hQ).2⟩

end EV6
