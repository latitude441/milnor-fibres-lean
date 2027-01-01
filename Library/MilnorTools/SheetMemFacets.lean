/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step79.MainOpt
public import Library.ParkingComplex.Step84.Main
public import Library.ParkingComplex.Step84.Opt

@[expose] public section

/-!
# The sign law, the unfolded doubled complex and the complete fan are equivalent

HAND PROOF. `SIGN1` is the sign law for the determinants of pairs of clusters. The doubled complex is unfolded if at each ridge its two facets are on different sides of the wall.
(1) From the sign law: `orG_of_go_m` gives an orientation of the facets, and the relative theorems of the library then give that the complex is unfolded (`unfolded`), that it is a complete simplicial fan (`xi`), and the formula for the traces (`traces`).
(2) From the unfolded complex to the sign law (`orG_of_unfolded`): the rays of a facet are independent, so the determinant of a sheet is not `0` (`sheetDet_ne`). For two equal clusters the matrix is diagonal with positive entries. A flip in the second cluster of a pair changes the sign of the determinant, because the two facets are on different sides of a wall (`sheetDet_flip`). The
flips connect all clusters, so the sign law follows by induction along the flips. `facet_det` compares the determinant of a facet with that of a sheet.
(3) From the complete fan to the unfolded complex (`sep_of_fan`, `unfolded_of_xiAt`): two cones of a fan with a common ridge meet only in this ridge, so they are on different sides of it.
(4) `uni_inRegion`: the uniform clock with the angles `πk/(h + 2)` is in the region of the clocks of the theorem on two clocks, by estimates of sines. So the theorem on two clocks gives the sign law.

FIDELITY. This is a support file. It states no printed result of the paper. The file proves implications between the statements; it does not prove the sign law.
-/

namespace SIGFAN

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- **SIGN1, the sign law at the uniform clock.** For every finite irreducible Coxeter system and every colouring of its nodes: for two clusters listed by `a` and `a'`, the window
coordinates `G` of the roots `a' j` over the `a i`, and the elapsed times `E i j`, the determinant of the matrix `sin (π E i j / (h + 2)) * G i j` has the sign of `det G`. -/
def SIGN1 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ χ : Bicolouring cs, F79.MSign cs χ

/-- The two clocks `p`, `q` (real numbers `p k`, `q k` for every integer time `k`) lie in the REGION of the Coxeter number `h`: both are odd and grow by `π` in `h + 2` steps;
(P) every difference `q (i + e) - p i`, `1 ≤ e ≤ h + 1`, is strictly between `0` and `π`; (K) the two-by-two determinants of the dihedral group with the number `h` are positive,
with `[k] = sin (k π / h) / sin (π / h)`, `1 ≤ k ≤ h - 1`. -/
def InRegion (h : ℕ) (p q : ℤ → ℝ) : Prop :=
  ((∀ k, p (k + (h + 2)) = p k + Real.pi) ∧ (∀ k, p (-k) = -p k)) ∧
  ((∀ k, q (k + (h + 2)) = q k + Real.pi) ∧ (∀ k, q (-k) = -q k)) ∧
  (∀ i e : ℤ, 1 ≤ e → e ≤ h + 1 → 0 < q (i + e) - p i ∧ q (i + e) - p i < Real.pi) ∧
  ∀ i k : ℤ, 1 ≤ k → k ≤ h - 1 →
    (Real.sin (k * Real.pi / h) / Real.sin (Real.pi / h)) ^ 2 * (Real.sin (p (i + 1) - p i) * Real.sin (q (i + 1 + k + 1) - q (i + 1 + k))) <
      Real.sin (q (i + 1 + k) - p i) * Real.sin (q (i + 1 + k + 1) - p (i + 1))

/-- **TWO-CLOCK, sign form.** For every finite irreducible Coxeter system with Coxeter number `h`, every colouring, every pair of clocks in the region of `h` and every ordered pair of
clusters: `det G` and the determinant of `sin (q (lev (a' j) + 1) - p (t i j)) * G i j` have a positive product; `t i j = lev (a' j) + 1 - E i j` is the time of the copy of `a i` in the
window of `a' j`. -/
def TWOCLOCK : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (p q : ℤ → ℝ), InRegion χ.order p q →
      ∀ (a a' : B → B →₀ ℝ), Function.Injective a → Function.Injective a' →
        IsCluster χ (Finset.univ.image a) → IsCluster χ (Finset.univ.image a') →
        ∀ G : Matrix B B ℝ, (∀ j, a' j = ∑ i, G i j • F79.winLift χ (HXT41.levIdx χ (a' j) + 1) (a i)) →
          0 < Matrix.det G * Matrix.det (Matrix.of fun i j =>
            Real.sin (q ((HXT41.levIdx χ (a' j) : ℤ) + 1) -
              p ((HXT41.levIdx χ (a' j) : ℤ) + 1 - F79.elapsed χ (HXT41.levIdx χ (a' j) + 1) (a i))) * G i j)

/-- **THE TRACES.** For every finite irreducible Coxeter system, colouring, fundamental weights `ω`, decoration `k` and every `w`: the map `z ↦ w (conj z)` permutes the vertices of the
doubled complex `Ξ(W)` (by `π`), the orbit complex is a complete simplicial fan in the fixed space of this map, it is a homology sphere over `ℤ` (with every link) of dimension
`dim ker (w - 1) + dim ker (w + 1) - 1`, and its two colour classes are the complexes `K(S, w)` and `K(SR, w)`. -/
def TRACES : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ w : W,
      ∃ π : XiVtx B ≃ XiVtx B, (∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = xiT χ w v) ∧
        IsCompleteFan (fixSigma cs w) (orbitSum (xiRay χ k)) (orbitC (Xi cs χ ω k) π) ∧
        IsHomologySphere (orbitC (Xi cs χ ω k) π) ((F71.eDim cs w : ℤ) - 1) ∧
        TraceIsRowAt cs χ ω k w π

def UNIT_SIGFAN : Prop :=
  (SIGN1 ↔ F79.XiUnfoldedAll) ∧ (SIGN1 ↔ XI) ∧ (SIGN1 → TRACES) ∧ (TWOCLOCK → SIGN1)

end SIGFAN

namespace SIGFAN

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

theorem middle : F78.G2MiddleAll := F84.Opt.g2MiddleAll

theorem goSign_all (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) : F79.GoSign cs χ := by
  obtain ⟨hFRWF, hT192, hT193, hT194, hT195, hT196, -, hT197⟩ := F84.Glue.goBundles
  exact hT197.2.2 cs hM χ (F84.ec_plug B W M cs hM χ) (F82.gramLabelAll_of_middle middle B W M cs hM χ)
    (F82.projAll_holds B W M cs hM χ) (hFRWF B W M cs hM χ)
    hT192.1 hT192.2.1 hT192.2.2 hT193.1 hT193.2.2 hT194 hT195 hT196.1 hT196.2

theorem orGAll (h : SIGN1) : F79.OrGAll := fun B W _ _ M _ _ cs hM χ =>
  F79.orG_of_go_m cs χ (goSign_all B W M cs hM χ) (h B W M cs hM χ)

theorem sign1_of_orGAll (h : F79.OrGAll) : SIGN1 := fun B W _ _ M _ _ cs hM χ a a' ha ha' hC hC' G hG =>
  (h B W M cs hM χ a a' ha ha' hC hC' G hG).trans (goSign_all B W M cs hM χ a a' ha ha' hC hC' G hG).symm

theorem unfolded (h : SIGN1) : F79.XiUnfoldedAll :=
  F79.xiUnfoldedAll_rel (orGAll h) F84.flipSignAll_holds F80.Opt77.hx77 F80.Opt79.hx79

theorem xi (h : SIGN1) : XI := by
  obtain ⟨h91, h92, h93, h94, h95, h96, h97⟩ := F80.Opt9x.hx9x
  exact F78.xi_rel (unfolded h) middle h96 h97 h91 h92 h93 h94 h95

theorem traces (h : SIGN1) : TRACES := by
  obtain ⟨h91, h92, h93, h94, -, -, -⟩ := F80.Opt9x.hx9x
  intro B W _ _ M _ _ cs hM χ ω hω k hk w
  have hS := F78.xiSym_glue B W M cs hM χ ω hω k hk w
  obtain ⟨π, hπ⟩ := F74.exists_perm_xiT cs χ ω k w hS
  have hT := F74.xi_trace F74.traceFan cs hM χ ω hω k hk (xi h B W M cs hM χ ω hω k hk) (F78.u1e_glue h91 h92 h93 h94 middle B W M cs hM χ ω hω k hk) w hS π hπ
  refine ⟨π, hπ, hT.1, ?_, hT.2⟩
  have hF := F74.fanSphere _ _ (fixSigma cs w) _ _ hT.1
  rwa [F74.finrank_fixSigma cs w] at hF

end SIGFAN

namespace SIGFAN

open F1 F16 F74

/-- The uniform clock. -/
noncomputable def uni (h : ℕ) : ℤ → ℝ := fun k => Real.pi * k / ((h : ℝ) + 2)

/-- The uniform clock lies in the region, for every `h`. -/
theorem uni_inRegion (h : ℕ) : InRegion h (uni h) (uni h) := by
  have hL : (0 : ℝ) < (h : ℝ) + 2 := by positivity
  have hpi := Real.pi_pos
  have hper : ∀ k : ℤ, uni h (k + (h + 2)) = uni h k + Real.pi := fun k => by
    unfold uni; push_cast; field_simp
  have hodd : ∀ k : ℤ, uni h (-k) = -uni h k := fun k => by
    unfold uni; push_cast; ring
  have hd : ∀ i j : ℤ, uni h j - uni h i = Real.pi * ((j - i : ℤ) : ℝ) / ((h : ℝ) + 2) := fun i j => by
    unfold uni; push_cast; ring
  refine ⟨⟨hper, hodd⟩, ⟨hper, hodd⟩, ?_, ?_⟩
  · intro i e h1 h2
    rw [hd, show i + e - i = e by ring]
    have h1' : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast h1
    have h2' : (e : ℝ) ≤ (h : ℝ) + 1 := by exact_mod_cast h2
    constructor
    · positivity
    · rw [div_lt_iff₀ hL]; nlinarith
  · intro i k h1 h2
    have hh : (2 : ℤ) ≤ h := by omega
    have hh' : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have h0 : (0 : ℝ) < (h : ℝ) := by linarith
    have h1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
    have h2' : (k : ℝ) ≤ (h : ℝ) - 1 := by exact_mod_cast h2
    rw [hd, hd, hd, hd, show i + 1 - i = 1 by ring, show i + 1 + k + 1 - (i + 1 + k) = 1 by ring, show i + 1 + k - i = k + 1 by ring,
      show i + 1 + k + 1 - (i + 1) = k + 1 by ring]
    push_cast
    rw [mul_one]
    set s := Real.sin (Real.pi / ((h : ℝ) + 2)) with hs
    set t := Real.sin (Real.pi / (h : ℝ)) with ht
    have hlt : Real.pi / ((h : ℝ) + 2) < Real.pi / h := by
      apply div_lt_div_of_pos_left hpi h0; linarith
    have hle : Real.pi / (h : ℝ) ≤ Real.pi / 2 := div_le_div_of_nonneg_left hpi.le (by norm_num) hh'
    have hs0 : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
    have hst : s < t := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by have : 0 < Real.pi / ((h : ℝ) + 2) := by positivity
                                                                   linarith) hle hlt
    have ht0 : 0 < t := hs0.trans hst
    set x : ℝ := (h : ℝ) / 2 - k with hx
    have hA : Real.sin (Real.pi * ((k : ℝ) + 1) / ((h : ℝ) + 2)) = Real.cos (|Real.pi * x / ((h : ℝ) + 2)|) := by
      rw [Real.cos_abs, ← Real.sin_pi_div_two_sub]; congr 1; rw [hx]; field_simp; ring
    have hB : Real.sin ((k : ℝ) * Real.pi / (h : ℝ)) = Real.cos (|Real.pi * x / (h : ℝ)|) := by
      rw [Real.cos_abs, ← Real.sin_pi_div_two_sub]; congr 1; rw [hx]; field_simp; ring
    have hB0 : 0 < Real.sin ((k : ℝ) * Real.pi / (h : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · rw [div_lt_iff₀ h0]; nlinarith
    have hAB : Real.sin ((k : ℝ) * Real.pi / (h : ℝ)) ≤ Real.sin (Real.pi * ((k : ℝ) + 1) / ((h : ℝ) + 2)) := by
      rw [hA, hB]
      apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      · rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos h0, div_le_iff₀ h0]
        have : |x| ≤ h := by rw [abs_le]; constructor <;> rw [hx] <;> linarith
        exact mul_le_mul_of_nonneg_left this hpi.le
      · rw [abs_div, abs_div, abs_of_pos h0, abs_of_pos hL]
        exact div_le_div_of_nonneg_left (abs_nonneg _) h0 (by linarith)
    set u := Real.sin ((k : ℝ) * Real.pi / (h : ℝ))
    set v := Real.sin (Real.pi * ((k : ℝ) + 1) / ((h : ℝ) + 2))
    have h3 : u / t * s < v := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ ht0]
      calc u * s < u * t := mul_lt_mul_of_pos_left hst hB0
        _ ≤ v * t := mul_le_mul_of_nonneg_right hAB ht0.le
    have h4 : 0 ≤ u / t * s := by positivity
    calc (u / t) ^ 2 * (s * s) = (u / t * s) * (u / t * s) := by ring
      _ < v * v := mul_self_lt_mul_self h4 h3

theorem sign1_of_twoclock (h : TWOCLOCK) : SIGN1 := by
  intro B W _ _ M _ _ cs hM χ a a' ha ha' hC hC' G hG
  have h1 := h B W M cs hM χ (uni χ.order) (uni χ.order) (uni_inRegion χ.order) a a' ha ha' hC hC' G hG
  have he : (Matrix.of fun i j => Real.sin (uni χ.order ((HXT41.levIdx χ (a' j) : ℤ) + 1) -
      uni χ.order ((HXT41.levIdx χ (a' j) : ℤ) + 1 - F79.elapsed χ (HXT41.levIdx χ (a' j) + 1) (a i))) * G i j) =
      Matrix.of fun i j => Real.sin (Real.pi * (F79.elapsed χ (HXT41.levIdx χ (a' j) + 1) (a i) : ℝ) / ((χ.order : ℝ) + 2)) * G i j := by
    ext i j
    simp only [Matrix.of_apply]
    congr 2
    unfold uni; push_cast; ring
  rw [he] at h1
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [sign_pos h2, sign_pos h3]
  · rw [sign_neg h2, sign_neg h3]

end SIGFAN

namespace SIGFAN

open F1 F16 F74 F76

open HXT41 (levIdx)

open HXT61 (IsFlip)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Back

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- The base sheet of two clusters is a facet of the doubled complex. -/
theorem sheet_mem_facets (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (e e' : B → B →₀ ℝ) (hC : IsCluster χ (Finset.univ.image e)) (hC' : IsCluster χ (Finset.univ.image e')) (r : W)
    (hr : SheetAdj cs χ ω k (Finset.univ.image e) (Finset.univ.image e') r) :
    Finset.univ.image (F79.Kit.sheetVtx cs χ 1 r e e') ∈ facets (Xi cs χ ω k) := by
  rw [F79.Facets.mem_facets_xi_iff cs χ ω k]
  refine ⟨_, _, hC, hC', 1, r, hr, ?_⟩
  ext x
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Sum.exists, F79.Kit.sheetVtx, Sum.elim_inl,
    Sum.elim_inr, exists_exists_eq_and]

theorem ray_sheet (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (r : W) (e e' : B → B →₀ ℝ) (s : B ⊕ B) :
    xiRay χ k (F79.Kit.sheetVtx cs χ 1 r e e' s) = F79.Kit.sheetFam χ k r e e' s := by
  rw [F79.Kit.xiRay_sheetVtx, map_one]
  rfl

/-- Independent rays: the determinant of a base sheet is not zero. -/
theorem sheetDet_ne (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hU : XiUnfolded cs χ ω k) (e e' : B → B →₀ ℝ) (he : Function.Injective e) (he' : Function.Injective e') (hC : IsCluster χ (Finset.univ.image e))
    (hC' : IsCluster χ (Finset.univ.image e')) (r : W) (hr : SheetAdj cs χ ω k (Finset.univ.image e) (Finset.univ.image e') r)
    (b : Module.Basis B ℝ (B →₀ ℝ)) :
    LinearIndependent ℝ (F79.Kit.sheetFam χ k r e e') ∧ (b.prod b).det (F79.Kit.sheetFam χ k r e e') ≠ 0 := by
  have h1 := hU.1 _ (sheet_mem_facets cs χ ω k e e' hC hC' r hr)
  have hinj := F79.Kit.sheetVtx_injective cs χ 1 r e e' he he'
  have h2 := h1.comp (fun s : B ⊕ B => ⟨F79.Kit.sheetVtx cs χ 1 r e e' s, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩)
    (fun s t h => hinj (congrArg Subtype.val h))
  have h3 : LinearIndependent ℝ (F79.Kit.sheetFam χ k r e e') := by
    have : (fun s => F79.Kit.sheetFam χ k r e e' s) = fun s => xiRay χ k (F79.Kit.sheetVtx cs χ 1 r e e' s) := funext fun s => (ray_sheet cs χ k r e e' s).symm
    change LinearIndependent ℝ (fun s => F79.Kit.sheetFam χ k r e e' s)
    rw [this]; exact h2
  refine ⟨h3, ?_⟩
  have hsp : Submodule.span ℝ (Set.range (F79.Kit.sheetFam χ k r e e')) = ⊤ :=
    h3.span_eq_top_of_card_eq_finrank' (Module.finrank_eq_card_basis (b.prod b)).symm
  exact ((Module.Basis.is_basis_iff_det (b.prod b)).1 ⟨h3, hsp⟩).ne_zero

/-- Separation at a ridge of the second copy: a flip of the second cluster changes the sign of the determinant of the sheet. -/
theorem sheetDet_flip (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hU : XiUnfolded cs χ ω k) (e e' : B → B →₀ ℝ) (he : Function.Injective e) (he' : Function.Injective e') (hC : IsCluster χ (Finset.univ.image e))
    (hC' : IsCluster χ (Finset.univ.image e')) (j0 : B) (v : B →₀ ℝ) (hv : v ∉ Set.range e')
    (hC'' : IsCluster χ (Finset.univ.image (Function.update e' j0 v))) (r r' : W)
    (hr : SheetAdj cs χ ω k (Finset.univ.image e) (Finset.univ.image e') r)
    (hr' : SheetAdj cs χ ω k (Finset.univ.image e) (Finset.univ.image (Function.update e' j0 v)) r')
    (b : Module.Basis B ℝ (B →₀ ℝ)) :
    (b.prod b).det (F79.Kit.sheetFam χ k r e e') * (b.prod b).det (F79.Kit.sheetFam χ k r' e (Function.update e' j0 v)) < 0 := by
  have he'' : Function.Injective (Function.update e' j0 v) := F79.Kit.injective_update e' he' j0 v hv
  obtain ⟨hli, hdet⟩ := sheetDet_ne cs χ ω k hU e e' he he' hC hC' r hr b
  have hagree : ∀ j, j ≠ j0 → CoxeterSystem.geometricRepresentation cs r' (xv χ (e' j)) = CoxeterSystem.geometricRepresentation cs r (xv χ (e' j)) := by
    intro j hj
    refine (HXT60.sheet_labels_agree cs χ ω hω k (F79.Base.clusterSpans cs hM χ) _ _ _ hC r r' hr hr' (e' j)
      (Finset.mem_image_of_mem _ (Finset.mem_univ j)) ?_).symm
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, Function.update_of_ne hj v e'⟩
  set w := F79.Kit.sheetFam χ k r' e (Function.update e' j0 v) (Sum.inr j0) with hw
  have hupd : F79.Kit.sheetFam χ k r' e (Function.update e' j0 v) = Function.update (F79.Kit.sheetFam χ k r e e') (Sum.inr j0) w := by
    funext s
    rcases s with i | j
    · rw [Function.update_of_ne (by simp : (Sum.inl i : B ⊕ B) ≠ Sum.inr j0)]
      rfl
    · by_cases hj : j = j0
      · subst hj
        rw [Function.update_self]
      · rw [Function.update_of_ne (fun h => hj (Sum.inr_injective h)), F79.Kit.sheetFam_inr, F79.Kit.sheetFam_inr, Function.update_of_ne hj, hagree j hj]
  set c := Finset.univ.image (F79.Kit.sheetVtx cs χ 1 r e e') with hc
  set c' := Finset.univ.image (F79.Kit.sheetVtx cs χ 1 r' e (Function.update e' j0 v)) with hc'
  have hcm : c ∈ facets (Xi cs χ ω k) := sheet_mem_facets cs χ ω k e e' hC hC' r hr
  have hcm' : c' ∈ facets (Xi cs χ ω k) := sheet_mem_facets cs χ ω k e _ hC hC'' r' hr'
  have hnew' : F79.Kit.sheetVtx cs χ 1 r' e (Function.update e' j0 v) (Sum.inr j0) ∈ c' := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hnew : F79.Kit.sheetVtx cs χ 1 r' e (Function.update e' j0 v) (Sum.inr j0) ∉ c := by
    intro h
    obtain ⟨s, -, hs⟩ := Finset.mem_image.1 h
    rw [F79.Kit.sheetVtx_inr, Function.update_self] at hs
    rcases s with i | j
    · have h2 : false = true := congrArg XiVtx.half hs
      exact absurd h2 (by decide)
    · exact hv ⟨j, congrArg (fun x : XiVtx B => x.vtx.root) hs⟩
  have hsub : c.erase (F79.Kit.sheetVtx cs χ 1 r e e' (Sum.inr j0)) ⊆ c' := by
    intro x hx
    obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_image.2 ⟨s, Finset.mem_univ s, ?_⟩
    rcases s with i | j
    · rfl
    · have hj : j ≠ j0 := fun h => hne (by rw [h])
      rw [F79.Kit.sheetVtx_inr, F79.Kit.sheetVtx_inr, Function.update_of_ne hj, one_mul, one_mul, hagree j hj]
  obtain ⟨ℓ, h1, h0, hneg⟩ := hU.2 c hcm _ (Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inr j0))) c' hcm'
    (fun h => hnew (h ▸ hnew')) hsub
  have hn := hneg _ hnew' hnew
  rw [ray_sheet] at h1 hn
  have h0' : ∀ s, s ≠ Sum.inr j0 → ℓ (F79.Kit.sheetFam χ k r e e' s) = 0 := by
    intro s hs
    have := h0 (F79.Kit.sheetVtx cs χ 1 r e e' s) (Finset.mem_erase.2 ⟨fun h => hs (F79.Kit.sheetVtx_injective cs χ 1 r e e' he he' h),
      Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩)
    rwa [ray_sheet] at this
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range (F79.Kit.sheetFam χ k r e e')) :=
    (hli.span_eq_top_of_card_eq_finrank' (Module.finrank_eq_card_basis (b.prod b)).symm).ge
  let f := Module.Basis.mk hli hsp
  have hwc : w = ∑ s, f.repr w s • F79.Kit.sheetFam χ k r e e' s := by
    conv_lhs => rw [← f.sum_repr w]
    exact Finset.sum_congr rfl fun s _ => by rw [Module.Basis.mk_apply]
  have hℓ : ℓ w = f.repr w (Sum.inr j0) := by
    conv_lhs => rw [hwc]
    rw [map_sum, Finset.sum_eq_single (Sum.inr j0)]
    · rw [map_smul, h1, smul_eq_mul, mul_one]
    · intro s _ hs
      rw [map_smul, h0' s hs, smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hd := F80.Opt79.hx79.2.2.2.1 (b.prod b) (F79.Kit.sheetFam χ k r e e') (Sum.inr j0) (fun s => f.repr w s) w hwc
  rw [hupd, hd, ← hℓ]
  have hsq : 0 < (b.prod b).det (F79.Kit.sheetFam χ k r e e') * (b.prod b).det (F79.Kit.sheetFam χ k r e e') := mul_self_pos.2 hdet
  calc _ = ℓ w * ((b.prod b).det (F79.Kit.sheetFam χ k r e e') * (b.prod b).det (F79.Kit.sheetFam χ k r e e')) := by ring
    _ < 0 := mul_neg_of_neg_of_pos hn hsq

theorem sign_flip {x y s t t' : ℝ} (hx : SignType.sign x = SignType.sign s * SignType.sign t) (hxy : x * y < 0) (ht : t * t' < 0) :
    SignType.sign y = SignType.sign s * SignType.sign t' := by
  have key : ∀ {u v : ℝ}, u * v < 0 → SignType.sign v = -SignType.sign u := by
    intro u v h
    rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [sign_pos h1, sign_neg h2]
    · rw [sign_neg h1, sign_pos h2]; rfl
  rw [key hxy, key ht, hx, mul_neg]

/-- The law for the second cluster `D`: the sheet determinant has the sign `o(C) o(D)`, for every list of `D`. -/
def LawAt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (e : B → B →₀ ℝ)
    (b : Module.Basis B ℝ (B →₀ ℝ)) (D : Finset (B →₀ ℝ)) : Prop :=
  ∀ (e' : B → B →₀ ℝ), Function.Injective e' → Finset.univ.image e' = D → ∀ r : W, SheetAdj cs χ ω k (Finset.univ.image e) D r →
    SignType.sign ((b.prod b).det (F79.Kit.sheetFam χ k r e e')) =
      SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det e) * SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det e')

/-- It is enough to know the law for one list of `D`. -/
theorem lawAt_of_one (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (e : B → B →₀ ℝ) (hC : IsCluster χ (Finset.univ.image e))
    (b : Module.Basis B ℝ (B →₀ ℝ)) (e1 : B → B →₀ ℝ) (hD : IsCluster χ (Finset.univ.image e1)) (r : W)
    (hr : SheetAdj cs χ ω k (Finset.univ.image e) (Finset.univ.image e1) r)
    (h : SignType.sign ((b.prod b).det (F79.Kit.sheetFam χ k r e e1)) =
      SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det e) * SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det e1)) :
    LawAt cs χ ω k e b (Finset.univ.image e1) := by
  intro e' he' him r' hr'
  have hrr : r' = r := HXT60.sheet_unique cs χ ω hω k (F79.Base.clusterSpans cs hM χ) _ _ hC hD r' r hr' hr
  subst hrr
  have hex : ∀ j, ∃ i, e1 i = e' j := fun j => by
    have : e' j ∈ Finset.univ.image e1 := him ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 this
    exact ⟨i, hi⟩
  choose g hg using hex
  have hgi : Function.Injective g := fun i j hij => he' (by rw [← hg i, ← hg j, hij])
  let σ : Equiv.Perm B := Equiv.ofBijective g ((Finite.injective_iff_bijective).1 hgi)
  have he1 : e' = e1 ∘ σ := funext fun j => (hg j).symm
  have hfam : F79.Kit.sheetFam χ k r' e e' = F79.Kit.sheetFam χ k r' e e1 ∘ (Equiv.sumCongr (Equiv.refl B) σ) := by
    funext s
    rcases s with i | j
    · rfl
    · rw [he1]; rfl
  have hs : Equiv.Perm.sign (Equiv.sumCongr (Equiv.refl B) σ) = Equiv.Perm.sign σ := by
    have := Equiv.Perm.sign_sumCongr (1 : Equiv.Perm B) σ
    rw [map_one, one_mul] at this
    exact this
  rw [hfam, he1, AlternatingMap.map_perm, AlternatingMap.map_perm, hs]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h2 | h2
  · rw [h2, one_smul, one_smul]; exact h
  · rw [h2]
    simp only [Units.neg_smul, one_smul, Left.sign_neg]
    rw [h, mul_neg]

theorem orG_of_unfolded (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (hU : XiUnfolded cs χ ω k) : F79.OrG cs χ := by
  intro a a' ha ha' hC hC' G hG
  obtain ⟨b, hb⟩ := F79.Kit.exists_labelBasis cs hM χ a hC
  have hU1 : ∀ C C', IsCluster χ C → IsCluster χ C' → ∃ r : W, SheetAdj cs χ ω k C C' r := by
    obtain ⟨h91, h92, h93, h94, -, -, -⟩ := F80.Opt9x.hx9x
    exact F78.u1e_glue h91 h92 h93 h94 middle B W M cs hM χ ω hω k hk
  have hbase : LawAt cs χ ω k a b (Finset.univ.image a) := by
    obtain ⟨r, hr⟩ := hU1 _ _ hC hC
    refine lawAt_of_one cs hM χ ω hω k a hC b a hC r hr ?_
    have hdiag : ∀ j, a j = ∑ i, (1 : Matrix B B ℝ) i j • F79.winLift χ (levIdx χ (a j) + 1) (a i) := by
      intro j
      rw [Finset.sum_eq_single j]
      · rw [Matrix.one_apply_eq, one_smul]
        simp only [F79.winLift, Nat.le_add_right, ↓reduceIte]
      · intro i _ hij
        rw [Matrix.one_apply_ne hij, zero_smul]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have hgo := goSign_all B W M cs hM χ a a ha ha hC hC 1 hdiag
    rw [show (b.prod b).det (F79.Kit.sheetFam χ k r a a) = _ from
      F79.FacetDet.facet_det F80.Opt77.hx77 F80.Opt79.hx79 cs hM χ ω hω k hk a a ha ha hC hC r hr b hb 1 hdiag, ← hgo]
    have he1 : ∀ x : B →₀ ℝ, F79.elapsed χ (levIdx χ x + 1) x = 1 := by
      intro x
      simp only [F79.elapsed, Nat.le_add_right, ↓reduceIte]
      omega
    have hsd : (Matrix.of fun i j => Real.sin (Real.pi * (F79.elapsed χ (levIdx χ (a j) + 1) (a i) : ℝ) / ((χ.order : ℝ) + 2)) * (1 : Matrix B B ℝ) i j) =
        Matrix.diagonal (fun _ => Real.sin (Real.pi / ((χ.order : ℝ) + 2))) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, he1]
      · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
    have hsin : 0 < Real.sin (Real.pi / ((χ.order : ℝ) + 2)) := by
      have h0 : (0 : ℝ) ≤ (χ.order : ℝ) := Nat.cast_nonneg _
      apply Real.sin_pos_of_pos_of_lt_pi
      · exact div_pos Real.pi_pos (by linarith)
      · exact div_lt_self Real.pi_pos (by linarith)
    rw [hsd, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, sign_pos (pow_pos hsin _), Matrix.det_one, sign_one]
  have hall : ∀ D, Relation.ReflTransGen (IsFlip χ) (Finset.univ.image a) D → LawAt cs χ ω k a b D := by
    intro D hD
    induction hD with
    | refl => exact hbase
    | @tail D D' _ hfl ih =>
      obtain ⟨hcD, hcD', hout, hin⟩ := hfl
      obtain ⟨e', he', hDe⟩ := F79.Kit.exists_enum cs χ hcD
      obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hout
      obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hin
      have hu0 : ∀ x, (x ∈ D ∧ x ∉ D') ↔ x = u := fun x => by
        have := Finset.ext_iff.1 hu x
        simp only [Finset.mem_sdiff, Finset.mem_singleton] at this
        exact this
      have hv0 : ∀ x, (x ∈ D' ∧ x ∉ D) ↔ x = v := fun x => by
        have := Finset.ext_iff.1 hv x
        simp only [Finset.mem_sdiff, Finset.mem_singleton] at this
        exact this
      have hu' : u ∈ D ∧ u ∉ D' := (hu0 u).2 rfl
      have hv' : v ∈ D' ∧ v ∉ D := (hv0 v).2 rfl
      obtain ⟨j0, -, hj0⟩ := Finset.mem_image.1 (hDe ▸ hu'.1 : u ∈ Finset.univ.image e')
      have himg : Finset.univ.image (Function.update e' j0 v) = D' := by
        rw [F79.Kit.image_update e' he' j0 v, hDe, hj0]
        ext x
        rw [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact hv'.1
          · by_contra h3
            exact h1 ((hu0 x).1 ⟨h2, h3⟩)
        · intro h1
          by_cases h2 : x ∈ D
          · exact Or.inr ⟨fun h => hu'.2 (h ▸ h1), h2⟩
          · exact Or.inl ((hv0 x).1 ⟨h1, h2⟩)
      subst himg
      subst hDe
      have hvr : v ∉ Set.range e' := by
        rintro ⟨j, rfl⟩
        exact hv'.2 (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      obtain ⟨r, hr⟩ := hU1 _ _ hC hcD
      obtain ⟨r', hr'⟩ := hU1 _ _ hC hcD'
      refine lawAt_of_one cs hM χ ω hω k a hC b _ hcD' r' hr' ?_
      exact sign_flip (ih e' he' rfl r hr) (sheetDet_flip cs hM χ ω hω k hU a e' ha he' hC hcD j0 v hvr hcD' r r' hr hr' b)
        (F84.flipSignAll_holds B W M cs hM χ e' j0 v he' hvr hcD hcD')
  obtain ⟨r, hr⟩ := hU1 _ _ hC hC'
  have h := hall _ (F78.flipConnected_glue cs χ _ _ hC hC') a' ha' rfl r hr
  rwa [show (b.prod b).det (F79.Kit.sheetFam χ k r a a') = _ from
    F79.FacetDet.facet_det F80.Opt77.hx77 F80.Opt79.hx79 cs hM χ ω hω k hk a a' ha ha' hC hC' r hr b hb G hG] at h

end Back

theorem sign1_of_unfolded (h : F79.XiUnfoldedAll) : SIGN1 := by
  refine sign1_of_orGAll fun B W _ _ M _ _ cs hM χ => ?_
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue B W M cs hM χ
  exact orG_of_unfolded cs hM χ ω hω k hk (h B W M cs hM χ ω hω k hk)

end SIGFAN

namespace SIGFAN

open F1 F16 F74 F76

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- In a simplicial fan the two cones at a ridge lie strictly on opposite sides: if `c'` is `c` with `a` replaced by `a'` and the cones meet in the cone over the common rays, then the
coordinate of `ρ a'` at `a` is negative. -/
theorem sep_of_fan {U ι : Type} [AddCommGroup U] [Module ℝ U] [DecidableEq ι] (ρ : ι → U) (c c' : Finset ι) (a a' : ι) (ha : a ∈ c) (ha' : a' ∉ c)
    (hc' : c' = insert a' (c.erase a)) (hI : LinearIndependent ℝ (fun x : c => ρ (x : ι))) (hI' : LinearIndependent ℝ (fun x : c' => ρ (x : ι)))
    (hsp : ⊤ ≤ Submodule.span ℝ (Set.range (fun x : c => ρ (x : ι)))) (hm : coneOf ρ c ∩ coneOf ρ c' ⊆ coneOf ρ (c.erase a)) :
    ∃ ℓ : U →ₗ[ℝ] ℝ, ℓ (ρ a) = 1 ∧ (∀ b ∈ c.erase a, ℓ (ρ b) = 0) ∧ ℓ (ρ a') < 0 := by
  let f := Module.Basis.mk hI hsp
  have hf : ∀ x : c, f x = ρ (x : ι) := fun x => Module.Basis.mk_apply hI hsp x
  let m : ι → ℝ := fun b => if h : b ∈ c then f.repr (ρ a') ⟨b, h⟩ else 0
  have hsum : ρ a' = ∑ b ∈ c, m b • ρ b := by
    conv_lhs => rw [← f.sum_repr (ρ a')]
    rw [← Finset.sum_coe_sort c]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hf x]
    simp only [m, x.2, dite_eq_left]
  refine ⟨f.coord ⟨a, ha⟩, ?_, ?_, ?_⟩
  · rw [← hf ⟨a, ha⟩, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  · intro b hb
    obtain ⟨hne, hbc⟩ := Finset.mem_erase.1 hb
    rw [← hf ⟨b, hbc⟩, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
    exact fun h => hne (congrArg Subtype.val h).symm
  · by_contra hneg
    have hma : 0 ≤ m a := by
      have : m a = f.coord ⟨a, ha⟩ (ρ a') := by simp only [m, ha, dite_eq_left]; rfl
      rw [this]; exact not_lt.1 hneg
    have ha'e : a' ∉ c.erase a := fun h => ha' (Finset.mem_of_mem_erase h)
    have hna : ∀ b ∈ c.erase a, b ≠ a' := fun b hb h => ha'e (h ▸ hb)
    let T : ℝ := ∑ b ∈ c, |m b|
    have hT : ∀ b ∈ c, 0 ≤ m b + T := fun b hb => by
      have h1 : |m b| ≤ T := Finset.single_le_sum (f := fun b => |m b|) (fun b _ => abs_nonneg _) hb
      have h2 := neg_abs_le (m b)
      linarith
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun b _ => abs_nonneg _
    let x : U := ρ a' + ∑ b ∈ c.erase a, T • ρ b
    have hx : x ∈ coneOf ρ c := by
      refine ⟨fun b => if b = a then m a else m b + T, fun b hb => ?_, ?_⟩
      · dsimp only
        split_ifs
        · exact hma
        · exact hT b hb
      · show ρ a' + ∑ b ∈ c.erase a, T • ρ b = _
        rw [← Finset.add_sum_erase c _ ha]
        beta_reduce
        rw [ite_eq_left rfl, hsum, ← Finset.add_sum_erase c (fun b => m b • ρ b) ha, add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [ite_eq_right (Finset.ne_of_mem_erase hb), add_smul]
    have hx' : x ∈ coneOf ρ c' := by
      refine ⟨fun b => if b = a' then 1 else T, fun b _ => ?_, ?_⟩
      · dsimp only
        split_ifs
        · exact zero_le_one
        · exact hT0
      · rw [hc', Finset.sum_insert ha'e]
        beta_reduce
        rw [ite_eq_left rfl, one_smul]
        show ρ a' + ∑ b ∈ c.erase a, T • ρ b = _
        congr 1
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [ite_eq_right (hna b hb)]
    obtain ⟨l, -, hl⟩ := hm ⟨hx, hx'⟩
    have hdep : ∑ b ∈ c', (if b = a' then (1 : ℝ) else T - l b) • ρ b = 0 := by
      rw [hc', Finset.sum_insert ha'e, ite_eq_left rfl, one_smul]
      have h1 : ∑ b ∈ c.erase a, (if b = a' then (1 : ℝ) else T - l b) • ρ b = ∑ b ∈ c.erase a, T • ρ b - ∑ b ∈ c.erase a, l b • ρ b := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [ite_eq_right (hna b hb), sub_smul]
      rw [h1, ← add_sub_assoc, sub_eq_zero]
      exact hl
    have hmem : a' ∈ c' := hc' ▸ Finset.mem_insert_self a' _
    have := linearIndependent_iff'.1 hI' Finset.univ (fun b : c' => if (b : ι) = a' then (1 : ℝ) else T - l b) (by
      rw [← hdep, ← Finset.sum_coe_sort c']) ⟨a', hmem⟩ (Finset.mem_univ _)
    rw [ite_eq_left rfl] at this
    exact one_ne_zero this

/-- A complete doubled fan is unfolded. -/
theorem unfolded_of_xiAt {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (h : XIAt cs χ ω k) : XiUnfolded cs χ ω k := by
  obtain ⟨-, -, hI, hm, -⟩ := h
  have hf : ∀ c ∈ facets (Xi cs χ ω k), c ∈ Xi cs χ ω k := fun c hc => (Finset.mem_filter.1 hc).1
  refine ⟨fun c hc => hI c (hf c hc), fun c hc a ha c' hc' hne hsub => ?_⟩
  have hcard : c'.card = c.card := (F79.Kit.card_facet cs χ ω k hc').trans (F79.Kit.card_facet cs χ ω k hc).symm
  obtain ⟨a', -, ha'c, hins, hnew⟩ := F79.Kit.ridge_new c c' hcard a ha hne hsub
  have hic : c ∩ c' = c.erase a := by
    rw [hins]
    ext x
    rw [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨h1, rfl | h2⟩
      · exact absurd h1 ha'c
      · exact h2
    · exact fun h => ⟨Finset.mem_of_mem_erase h, Or.inr h⟩
  have hLI := hI c (hf c hc)
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range (fun x : c => xiRay χ k (x : XiVtx B))) := by
    refine (hLI.span_eq_top_of_card_eq_finrank' ?_).ge
    rw [Fintype.card_coe, F79.Kit.card_facet cs χ ω k hc, Module.finrank_prod, Module.finrank_finsupp_self, two_mul]
  obtain ⟨ℓ, h1, h0, hneg⟩ := sep_of_fan (xiRay χ k) c c' a a' ha ha'c hins hLI (hI c' (hf c' hc')) hsp
    (by rw [hm c (hf c hc) c' (hf c' hc'), hic])
  exact ⟨ℓ, h1, h0, fun b hb hbc => by rw [hnew b hb hbc]; exact hneg⟩

theorem sign1_of_xi (h : XI) : SIGN1 :=
  sign1_of_unfolded fun B W _ _ M _ _ cs hM χ ω hω k hk => unfolded_of_xiAt cs χ ω k (h B W M cs hM χ ω hω k hk)

end SIGFAN

theorem SIGFAN.unitProof_SIGFAN : SIGFAN.UNIT_SIGFAN :=
  ⟨⟨SIGFAN.unfolded, SIGFAN.sign1_of_unfolded⟩, ⟨SIGFAN.xi, SIGFAN.sign1_of_xi⟩, SIGFAN.traces, SIGFAN.sign1_of_twoclock⟩
