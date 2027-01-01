/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.NonnegOfRay

@[expose] public section

/-!
# An injective flat map with real frames is onto

HAND PROOF. `S` is the space of the pairs `(x, y)` with the flat charts `w_α`, and `G : S → V_ℂ^reg / W` is a flat map: at each point it is a local inverse of a frame of solutions. The frames are real if they are in a given real form `R` of the solutions. The theorem: if `G` is injective and its frames are real at one point, then `G` is a homeomorphism, and its inverse is a period map (irreducible groups, rank at least 2).
(1) `mutT_nonlin`, `walljump`: a flip of a cluster at the node `k` changes the coordinates by the piecewise linear mutation. Some entry `v_(ke)`, `e ≠ k`, is not `0` (`row_v`, by induction on flips). At a point with the coordinate `k` equal to `0`, the coordinate `e` has different slopes on the two sides, so the mutation is not linear near this point.
(2) `flat_open`: a frame has a local inverse, so `G` is open. `all_real`: the set of the points of `S` with real frames is open and closed, and `S` is connected; so all frames are real.
(3) `core`. Let `P` be the parametrization of a small open set of the target by a box `K₁ × K₂` in real and imaginary parts of a real frame. If the image of `G` meets the box, it contains the box. Near each point of the image, `G` is in a flat chart a real matrix `N`, the same for the real and the imaginary parts. If `y` is in an open cone, all `x` are allowed with `y`, and if `x` is in an open cone, all `y` are allowed with `x`. So `G` can be continued along the full slices, which gives maps `X(r)` and `Y(s)` on
`K₁` and `K₂` with `G(X(r), Y(s)) = P(r, s)`, first for the points in open cones (by injectivity) and then, by density and continuity, for all `(r, s)` with `(X(r), Y(s)) ∈ S`.
Let `(X(r), Y(s)) ∉ S` for some `(r, s)`. Then there are a cluster `c` that holds the support of `Y(s)` and a node `k` such that the coordinate `k` is `0` for both points (`wall`). The support of `Y(s)` is also in the cluster after the flip at `k`. By continuation from near points `Y(s')`, the coordinates of `X(r)` are linear in `r` in both charts. So the change of the charts is linear near `X(r)`, against (1).
(4) `maxi_surj`: by (3) the image of `G` is closed, and by (2) it is open. The target is connected, so `G` is onto. A bijective continuous open map is a homeomorphism, and its inverse is a period map by the definition of the frames (`per_of_flat`).
(5) `unitProof_CLMAXI`: conversely, the inverse of a period map is flat (`flat_of_per`), and the real combinations of its coordinates are a real form (`real_of_per`). So a period map exists exactly if such a `G` exists.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace CLMAXI

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FANCHAR (Lists mem_ap)

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

def IsFrame (cs : CoxeterSystem M W) (χ : Bicolouring cs) (g : (B → ℂ) → B → ℂ) (e : Reg cs) : Prop :=
  (∀ i, IsSol cs χ (fun z => g z i) (vc cs e.1)) ∧ (fderiv ℂ g (vc cs e.1)).IsInvertible

/-- `g` is a frame of the map `G : S → V_ℂ^reg / W` at the point `s`, for the flat chart `w_α` at `s` and the lift `e` of `G(s)`: `w_α(s') = g(e')` for all `s'` near `s` and all lifts `e'` near `e` of `G(s')`. -/
def FrameAt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (G : CS χ → Orb cs) (s : CS χ) (α : CLHALF.Idx χ) (e : Reg cs) (g : (B → ℂ) → B → ℂ) : Prop :=
  s.1 ∈ Ut χ α ∧ G s = oc cs e ∧ IsFrame cs χ g e ∧ ∀ᶠ p : CS χ × Reg cs in 𝓝 (s, e), G p.1 = oc cs p.2 → wm χ α p.1.1 = g (vc cs p.2.1)

/-- A flat map `G : S → V_ℂ^reg / W`: it is continuous, and it has a frame at each point `s`, for each flat chart at `s` and each lift of `G(s)`. -/
def IsFlat (cs : CoxeterSystem M W) (χ : Bicolouring cs) (G : CS χ → Orb cs) : Prop :=
  Continuous G ∧ ∀ (s : CS χ) (α : CLHALF.Idx χ) (e : Reg cs), s.1 ∈ Ut χ α → G s = oc cs e → ∃ g, FrameAt cs χ G s α e g

/-- A real form `R` of the solutions: `R e` is a set of functions near the regular point `e`. (i) Near each regular point `e` there is one frame `q` such that `R e'` is the real span of `q`, for all `e'` near `e`;
(ii) `R` is invariant under `W`: if `f ∈ R(w e)` and `f'(z) = f(w z)` near `e`, then `f' ∈ R(e)`. -/
def IsRealForm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (R : Reg cs → Set ((B → ℂ) → ℂ)) : Prop :=
  (∀ e, ∃ q, IsFrame cs χ q e ∧ ∀ᶠ e' : Reg cs in 𝓝 e, ∀ f, f ∈ R e' ↔ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e'.1), f z = ∑ i, (c i : ℂ) * q z i) ∧
  ∀ (w : W) (e : Reg cs) (f f' : (B → ℂ) → ℂ), f ∈ R (w • e) → (∀ᶠ e' : VC cs in 𝓝 e.1, f' (vc cs e') = f (vc cs (w • e'))) → f' ∈ R e

/-- The frame of `G` is real at one point. -/
def RealAt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (R : Reg cs → Set ((B → ℂ) → ℂ)) (G : CS χ → Orb cs) : Prop :=
  ∃ s α e g, FrameAt cs χ G s α e g ∧ ∀ i, (fun z => g z i) ∈ R e

end Def

def UNIT_CLMAXI : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B → ∀ χ : Bicolouring cs,
    (∀ (R : Reg cs → Set ((B → ℂ) → ℂ)) (G : CS χ → Orb cs), IsRealForm cs χ R → IsFlat cs χ G → Function.Injective G → RealAt cs χ R G →
      ∃ Φ : Orb cs ≃ₜ CS χ, (∀ s, Φ (G s) = s) ∧ IsPer cs χ Φ) ∧
    (HolForm cs χ ↔ ∃ (R : Reg cs → Set ((B → ℂ) → ℂ)) (G : CS χ → Orb cs), IsRealForm cs χ R ∧ IsFlat cs χ G ∧ Function.Injective G ∧ RealAt cs χ R G)

end CLMAXI

namespace CLMAXI

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FANCHAR (Lists mem_ap)

section Comb

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

include hM in
theorem nbr (h2 : 2 ≤ Fintype.card B) (k : B) : ∃ i, i ≠ k ∧ v0 χ k i ≠ 0 := by
  obtain ⟨k', hk'⟩ := Fintype.exists_ne_of_one_lt_card (by omega) k
  obtain ⟨w⟩ := hM.2.preconnected k k'
  cases w with
  | nil => exact absurd rfl hk'
  | @cons _ i _ h _ =>
    have h3 : k ≠ i ∧ M k i ≠ 2 := by
      have := h; unfold coxeterGraph at this; simpa [M.symmetric i k] using this
    refine ⟨i, h3.1.symm, ?_⟩
    have hcos : Real.cos (Real.pi / M k i) ≠ 0 := by
      have h1 : M k i ≠ 1 := M.off_diagonal k i h3.1
      rcases Nat.lt_or_ge (M k i) 3 with h | h
      · have : M k i = 0 := by omega
        rw [this]; simp
      · have h3' : (3 : ℝ) ≤ M k i := by exact_mod_cast h
        refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
        · have : 0 ≤ Real.pi / M k i := by positivity
          linarith [Real.pi_pos]
        · rw [div_lt_div_iff₀ (by linarith) two_pos]; nlinarith [Real.pi_pos]
    have hc : χ.colour k ≠ χ.colour i := fun e => by
      have := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ h3.1 e
      rw [F16.Glue.geometricForm_simpleRoot_simpleRoot] at this
      exact hcos (neg_eq_zero.1 this)
    unfold v0
    cases h4 : χ.colour k <;> cases h5 : χ.colour i <;> simp_all

include hM in
/-- each row of the exchange matrix of each cluster has an entry off the diagonal that is not 0 -/
theorem row_v (h2 : 2 ≤ Fintype.card B) {a : B → B →₀ ℝ} (ha : Lists χ a) : ∀ k : B, ∃ i, i ≠ k ∧ L73W.clExch cs χ a i k ≠ 0 := by
  refine star_ind cs χ hM (τ := ∅) (fun a => ∀ k : B, ∃ i, i ≠ k ∧ L73W.clExch cs χ a i k ≠ 0) (fun a e ha h k => ?_) (fun a a' k hf _ _ _ _ h l => ?_)
    (lists_O cs χ) (fun y hy => absurd hy (Finset.notMem_empty y)) (fun k => ?_) ha (fun y hy => absurd hy (Finset.notMem_empty y))
  · obtain ⟨i, h1, h2⟩ := h (e k)
    refine ⟨e.symm i, fun h3 => h1 (by rw [← h3, Equiv.apply_symm_apply]), ?_⟩
    have : L73W.clExch cs χ (a ∘ e) (e.symm i) k = L73W.clExch cs χ a (e (e.symm i)) (e k) := by
      have h3 : L73EF.gram (L73W.eul cs χ) (a ∘ e) = (L73EF.gram (L73W.eul cs χ) a).submatrix e e := rfl
      show (L73EF.gram (L73W.eul cs χ) (a ∘ e))⁻¹ (e.symm i) k - (L73EF.gram (L73W.eul cs χ) (a ∘ e))⁻¹ k (e.symm i) = _
      rw [h3, Matrix.inv_submatrix_equiv]; rfl
    rw [this, Equiv.apply_symm_apply]; exact h2
  · by_contra hc
    push Not at hc
    have h0 : ∀ i, i ≠ l → mutM (fun i j => L73W.clExch cs χ a j i) k l i = 0 := fun i hi => by rw [← mut_exch cs χ hM hf]; exact hc i hi
    obtain ⟨i, h1, h3⟩ := h l
    by_cases hl : l = k
    · subst hl
      have := h0 i h1
      unfold mutM at this
      rw [ite_eq_left (Or.inl rfl)] at this
      exact h3 (neg_eq_zero.1 this)
    · have h4 : L73W.clExch cs χ a k l = 0 := by
        have := h0 k (Ne.symm hl)
        unfold mutM at this
        rw [ite_eq_left (Or.inr rfl)] at this
        exact neg_eq_zero.1 this
      by_cases hi : i = k
      · rw [hi] at h3; exact h3 h4
      · have := h0 i h1
        unfold mutM at this
        rw [ite_eq_right (by tauto)] at this
        simp only [h4, zero_mul, add_zero, sub_zero, ite_self] at this
        exact h3 this
  · obtain ⟨i, h1, h3⟩ := nbr cs χ hM h2 k
    exact ⟨i, h1, by rwa [v0_eq] at h3⟩

theorem mutT_nonlin {v : Matrix B B ℝ} {k e : B} (he : e ≠ k) (hv : v k e ≠ 0) {ξ : B → ℝ} (h0 : ξ k = 0) (L : Matrix B B ℝ)
    (h : ∀ᶠ η in 𝓝 ξ, mutT v k η = L.mulVec η) : False := by
  have hc : ∀ s : ℝ, Tendsto (fun t : ℝ => ξ + (s * t) • (Pi.single k 1 : B → ℝ)) (𝓝[>] 0) (𝓝 ξ) := fun s => by
    have h1 : Continuous fun t : ℝ => ξ + (s * t) • (Pi.single k 1 : B → ℝ) := by fun_prop
    have h2 := h1.tendsto 0
    simp only [mul_zero, zero_smul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨t, h1, h2, ht⟩ := (((hc 1).eventually h).and (((hc (-1)).eventually h).and self_mem_nhdsWithin)).exists
  have h3 := h.self_of_nhds
  have ht' : (0 : ℝ) < t := ht
  have e1 := congrFun h1 e
  have e2 := congrFun h2 e
  have e3 := congrFun h3 e
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mutT, ite_eq_right he, h0, Pi.single_eq_same, Pi.single_eq_of_ne he] at e1 e2 e3
  apply hv
  have h4 : v k e * t = 0 := by
    split_ifs at e1 e2 e3 with h5
    · rw [max_eq_right (by linarith)] at e1
      rw [max_eq_left (by linarith)] at e2
      simp at e3
      linarith
    · rw [max_eq_left (by linarith)] at e1
      rw [max_eq_right (by linarith)] at e2
      simp at e3
      linarith
  exact (mul_eq_zero.1 h4).resolve_right ht'.ne'

include hM in
/-- the chart change of a flip is the tropical mutation -/
theorem q_mut {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) (φ : TT χ) :
    q χ a' φ.1 = mutT (fun i j => L73W.clExch cs χ a j i) k (q χ a φ.1) := by
  obtain ⟨d, hd, h⟩ := TT_list cs χ φ.2
  have := mut_Q cs χ hM hf (trop_ofF cs χ hd h)
  rwa [Q_ofF, Q_ofF] at this

/-- WALLJUMP: the chart change `q_a' ∘ q_a⁻¹` of a flip at `k` is not linear near a point with the coordinate `k` equal to 0 (irreducible, rank at least 2) -/
theorem walljump (h2 : 2 ≤ Fintype.card B) {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) {ξ : B → ℝ} (h0 : ξ k = 0) (L : Matrix B B ℝ)
    (h : ∀ᶠ η in 𝓝 ξ, q χ a' ((hq cs χ hM hf.1).symm η).1 = L.mulVec η) : False := by
  obtain ⟨e, he, hv⟩ := row_v cs χ hM h2 hf.1 k
  refine mutT_nonlin (v := fun i j => L73W.clExch cs χ a j i) he hv h0 L (h.mono fun η hη => ?_)
  rw [← hη, q_mut cs χ hM hf]
  congr 1
  exact ((hq cs χ hM hf.1).apply_symm_apply η).symm

/-- the open cone of the cluster with the list `c` -/
def opn (c : B → B →₀ ℝ) : Set (TT χ) := {y | ∀ i, 0 < q χ c y.1 i}

theorem opn_open (c : B → B →₀ ℝ) : IsOpen (opn cs χ c) := by
  have : opn cs χ c = ⋂ i, {y | 0 < q χ c y.1 i} := by ext y; simp [opn]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((continuous_apply i).comp (q_cont cs χ χ c))

include hM in
/-- each point of the closed cone of `c` is a limit of points of the open cone -/
theorem opn_near {c : B → B →₀ ℝ} (hc : Lists χ c) {y : TT χ} (hy : y.1 ∈ TTD χ c) {U : Set (TT χ)} (hU : U ∈ 𝓝 y) : ∃ y' ∈ U, y' ∈ opn cs χ c := by
  have h1 : Continuous fun t : ℝ => (hq cs χ hM hc).symm (hq cs χ hM hc y + t • (1 : B → ℝ)) := (hq cs χ hM hc).symm.continuous.comp (by fun_prop)
  have h2 := h1.tendsto 0
  simp only [zero_smul, add_zero, Homeomorph.symm_apply_apply] at h2
  obtain ⟨t, h3, ht⟩ := (((h2.mono_left nhdsWithin_le_nhds).eventually hU).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  refine ⟨_, h3, fun i => ?_⟩
  rw [← hq_apply cs χ hM hc, Homeomorph.apply_symm_apply]
  have h4 : 0 ≤ hq cs χ hM hc y i := by
    rw [hq_apply, q_own cs χ hM hc hy]; exact hy.1.1 _
  have ht' : (0 : ℝ) < t := ht
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  linarith

include hM in
/-- the union of the open cones is dense -/
theorem opn_dense (y : TT χ) {U : Set (TT χ)} (hU : U ∈ 𝓝 y) : ∃ c, ∃ _ : Lists χ c, ∃ y' ∈ U, y' ∈ opn cs χ c := by
  obtain ⟨d, hd, h⟩ := TT_list cs χ y.2
  exact ⟨d, hd, opn_near cs χ hM hd h hU⟩

include hM in
/-- a full slice: `x` is arbitrary if `y` is in an open cone -/
theorem opn_snd {c : B → B →₀ ℝ} (hc : Lists χ c) {y : TT χ} (hy : y ∈ opn cs χ c) (x : TT χ) : (x, y) ∈ Ut χ (⟨c, hc⟩, Finset.univ) := by
  refine ⟨fun i _ => ?_, fun i hi => absurd (Finset.mem_univ i) hi⟩
  have h := hy i
  rwa [q_own cs χ hM hc (cone_of_nonneg cs χ hM hc fun i => (hy i).le)] at h

/-- a full slice: `y` is arbitrary if `x` is in an open cone -/
theorem opn_fst {c : B → B →₀ ℝ} (hc : Lists χ c) {x : TT χ} (hx : x ∈ opn cs χ c) (y : TT χ) : (x, y) ∈ Ut χ (⟨c, hc⟩, ∅) :=
  ⟨fun i hi => absurd hi (Finset.notMem_empty i), fun i _ => hx i⟩

include hM in
theorem Ut_CS {α : CLHALF.Idx χ} {z : TT χ × TT χ} (h : z ∈ Ut χ α) : z ∈ CS χ := (CS_iff cs χ hM z).2 ⟨α, h⟩

include hM in
theorem CS_open : IsOpen (CS χ) := by
  have h : CS χ = ⋃ α, Ut χ α := by ext z; rw [CS_iff cs χ hM, Set.mem_iUnion]
  rw [h]; exact isOpen_iUnion fun α => Ut_open cs χ α

include hM in
/-- a point `(x, y)` that is not in `S`: some cluster `c` holds the support of `y`, and one coordinate `k` is 0 for `x` and for `y` -/
theorem wall {x y : TT χ} (h : (x, y) ∉ CS χ) : ∃ c, ∃ hc : Lists χ c, ∃ k, y.1 ∈ TTD χ c ∧ y.1 (lab hc k) = 0 ∧ q χ c x.1 k = 0 := by
  obtain ⟨d, hd, hy⟩ := TT_list cs χ y.2
  obtain ⟨d', hd', hx⟩ := TT_list cs χ x.2
  obtain ⟨a, ha, hat, h1⟩ := adapted cs χ hM (τ := supp cs y.1) (trop_ofF cs χ hd' hx) hd (has_supp cs hy.2)
  have hya : y.1 ∈ TTD χ a := (TTD_iff cs χ ha).2 ⟨y.2.1, fun b hb => hat b.1 ((mem_supp cs).2 ⟨b, hb, rfl⟩)⟩
  by_contra hc
  push Not at hc
  refine h (Ut_CS cs χ hM (ix_mem cs χ ha (z := (x, y)) ⟨hya, fun i hi => ?_⟩))
  have h2 : 0 ≤ q χ a x.1 i := by
    have := h1 i ((not_supp cs χ ha).2 hi)
    rwa [Q_ofF] at this
  exact lt_of_le_of_ne h2 (Ne.symm (hc a ha i hya hi))

/-- the support of `y` stays in the cluster after the flip at a label with the value 0 -/
theorem flip_TTD {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) {y : Lbl cs → ℝ} (hy : y ∈ TTD χ a) (h0 : y (lab hf.1 k) = 0) : y ∈ TTD χ a' := by
  refine ⟨hy.1, fun b hb => ?_⟩
  obtain ⟨j, hj⟩ := hy.2 b hb
  refine ⟨j, ?_⟩
  by_cases hjk : j = k
  · refine absurd ?_ hb
    rw [← h0]; congr 1; exact Subtype.ext (by rw [← hj, hjk]; rfl)
  · rw [hf.2.2.1 j hjk, hj]

/-- the pair of charts `(q_c, q̄_c)` -/
noncomputable def Wc {c : B → B →₀ ℝ} (hc : Lists χ c) : (TT χ × TT χ) ≃ₜ (B → ℝ) × (B → ℝ) := (hq cs χ hM hc).prodCongr (hqb cs χ hM hc)

/-- a real matrix on `V + iV` -/
def Na (N : Matrix B B ℝ) (b : (B → ℝ) × (B → ℝ)) : (B → ℝ) × (B → ℝ) := (N.mulVec b.1, N.mulVec b.2)

theorem Na_cont (N : Matrix B B ℝ) : Continuous (Na N) := by
  unfold Na
  exact (Continuous.matrix_mulVec continuous_const continuous_fst).prodMk (Continuous.matrix_mulVec continuous_const continuous_snd)

theorem mat_ext {N N' : Matrix B B ℝ} {r : B → ℝ} (h : ∀ᶠ r' in 𝓝 r, N.mulVec r' = N'.mulVec r') : N = N' := by
  have hc : ∀ j, Tendsto (fun t : ℝ => r + t • (Pi.single j 1 : B → ℝ)) (𝓝[>] 0) (𝓝 r) := fun j => by
    have h1 : Continuous fun t : ℝ => r + t • (Pi.single j 1 : B → ℝ) := by fun_prop
    have h2 := h1.tendsto 0
    simp only [zero_smul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  ext i j
  obtain ⟨t, h1, ht⟩ := (((hc j).eventually h).and self_mem_nhdsWithin).exists
  have ht' : (0 : ℝ) < t := ht
  have h2 := h.self_of_nhds
  rw [Matrix.mulVec_add, Matrix.mulVec_add, h2, add_right_inj, Matrix.mulVec_smul, Matrix.mulVec_smul] at h1
  have h3 := congrFun (smul_right_injective _ ht'.ne' h1) i
  simpa using h3

section Core

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {K1 K2 : Set (B → ℝ)} (o1 : IsOpen K1) (o2 : IsOpen K2) (c1 : IsPreconnected K1) (c2 : IsPreconnected K2)
  {Ge : TT χ × TT χ → Y} (hGc : ContinuousOn Ge (CS χ)) (hGi : Set.InjOn Ge (CS χ))
  {P : (B → ℝ) × (B → ℝ) → Y} (hP : ContinuousOn P (K1 ×ˢ K2))
  (hFL : ∀ z ∈ CS χ, ∀ b ∈ K1 ×ˢ K2, ∀ (c : B → B →₀ ℝ) (hc : Lists χ c) (β : Finset B), z ∈ Ut χ (⟨c, hc⟩, β) → Ge z = P b →
    ∃ N : Matrix B B ℝ, IsUnit N ∧ Wc cs χ hM hc z = Na N b ∧ ∀ᶠ b' in 𝓝 b, Ge ((Wc cs χ hM hc).symm (Na N b')) = P b')

include o1 o2 hGc hGi hP hFL in
/-- continuation along a connected set of the box -/
theorem core_path {c : B → B →₀ ℝ} (hc : Lists χ c) (β : Finset B) {N : Matrix B B ℝ} {K : Set ((B → ℝ) × (B → ℝ))} (hK : IsPreconnected K) (hKb : K ⊆ K1 ×ˢ K2)
    {b0 : (B → ℝ) × (B → ℝ)} (hb0 : b0 ∈ K) (hU : ∀ b ∈ K, (Wc cs χ hM hc).symm (Na N b) ∈ Ut χ (⟨c, hc⟩, β))
    (h0 : ∀ᶠ b' in 𝓝 b0, Ge ((Wc cs χ hM hc).symm (Na N b')) = P b') : ∀ b ∈ K, Ge ((Wc cs χ hM hc).symm (Na N b)) = P b := by
  have hf : ∀ N : Matrix B B ℝ, Continuous fun b => (Wc cs χ hM hc).symm (Na N b) := fun N => (Wc cs χ hM hc).symm.continuous.comp (Na_cont N)
  have hSo := CS_open cs χ hM
  suffices h : K ⊆ {b | ∀ᶠ b' in 𝓝 b, Ge ((Wc cs χ hM hc).symm (Na N b')) = P b'} from fun b hb => (h hb).self_of_nhds
  refine hK.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨b0, hb0, h0⟩ ?_
  rintro b ⟨hbc, hb⟩
  have hfr : ∃ᶠ b' in 𝓝 b, ∀ᶠ b'' in 𝓝 b', Ge ((Wc cs χ hM hc).symm (Na N b'')) = P b'' := mem_closure_iff_frequently.1 hbc
  have hz : (Wc cs χ hM hc).symm (Na N b) ∈ CS χ := Ut_CS cs χ hM (hU b hb)
  have e1 : Ge ((Wc cs χ hM hc).symm (Na N b)) = P b := by
    refine tendsto_nhds_unique_of_frequently_eq (l := 𝓝 b) (f := fun b' => Ge ((Wc cs χ hM hc).symm (Na N b'))) (g := P) ?_ ?_ (hfr.mono fun b' h => h.self_of_nhds)
    · exact ((hGc.continuousAt (hSo.mem_nhds hz)).tendsto).comp ((hf N).tendsto b)
    · exact hP.continuousAt ((o1.prod o2).mem_nhds (hKb hb))
  obtain ⟨N', -, h2, h3⟩ := hFL _ hz b (hKb hb) c hc β (hU b hb) e1
  have h2' : (Wc cs χ hM hc).symm (Na N' b) = (Wc cs χ hM hc).symm (Na N b) := by rw [← h2, Homeomorph.symm_apply_apply]
  have h4 : ∀ᶠ b' in 𝓝 b, (Wc cs χ hM hc).symm (Na N b') ∈ CS χ := ((hf N).tendsto b).eventually (hSo.mem_nhds hz)
  have h5 : ∀ᶠ b' in 𝓝 b, (Wc cs χ hM hc).symm (Na N' b') ∈ CS χ := ((hf N').tendsto b).eventually (hSo.mem_nhds (by show (Wc cs χ hM hc).symm (Na N' b) ∈ CS χ; rw [h2']; exact hz))
  obtain ⟨b1, h6, h7⟩ := (hfr.and_eventually (h3.and (h4.and h5)).eventually_nhds).exists
  have h8 : N = N' := by
    have h9 : ∀ᶠ b' in 𝓝 b1, Na N b' = Na N' b' := by
      filter_upwards [h6, h7] with b' e2 e3
      exact (Wc cs χ hM hc).symm.injective (hGi e3.2.1 e3.2.2 (e2.trans e3.1.symm))
    have h10 : Tendsto (fun r : B → ℝ => (r, b1.2)) (𝓝 b1.1) (𝓝 b1) := (Continuous.prodMk_left b1.2).tendsto b1.1
    exact mat_ext ((h10.eventually h9).mono fun r hr => congrArg Prod.fst hr)
  show ∀ᶠ b' in 𝓝 b, _
  rw [h8]; exact h3

include o1 o2 c1 hGc hGi hP hFL in
/-- the full slice `B1 × {s}` -/
theorem core_H {c : B → B →₀ ℝ} (hc : Lists χ c) {x y : TT χ} (hy : y ∈ opn cs χ c) {b : (B → ℝ) × (B → ℝ)} (hb : b ∈ K1 ×ˢ K2) (h : Ge (x, y) = P b) :
    ∃ N : Matrix B B ℝ, IsUnit N ∧ (hq cs χ hM hc).symm (N.mulVec b.1) = x ∧ ∀ r ∈ K1, Ge ((hq cs χ hM hc).symm (N.mulVec r), y) = P (r, b.2) := by
  obtain ⟨N, h1, h2, h3⟩ := hFL _ (Ut_CS cs χ hM (opn_snd cs χ hM hc hy x)) b hb c hc _ (opn_snd cs χ hM hc hy x) h
  have e1 : hq cs χ hM hc x = N.mulVec b.1 := congrArg Prod.fst h2
  have e2 : hqb cs χ hM hc y = N.mulVec b.2 := congrArg Prod.snd h2
  refine ⟨N, h1, by rw [← e1, Homeomorph.symm_apply_apply], fun r hr => ?_⟩
  have hW : ∀ r, (Wc cs χ hM hc).symm (Na N (r, b.2)) = ((hq cs χ hM hc).symm (N.mulVec r), y) := fun r => by
    show ((hq cs χ hM hc).symm (N.mulVec r), (hqb cs χ hM hc).symm (N.mulVec b.2)) = _
    rw [← e2, Homeomorph.symm_apply_apply]
  have := core_path cs χ hM o1 o2 hGc hGi hP hFL hc Finset.univ (N := N) (K := K1 ×ˢ {b.2}) (c1.prod isPreconnected_singleton)
    (Set.prod_mono le_rfl (Set.singleton_subset_iff.2 hb.2)) (b0 := b) ⟨hb.1, rfl⟩ (by
      rintro ⟨r', s'⟩ ⟨-, hs'⟩
      obtain rfl : s' = b.2 := hs'
      rw [hW]; exact opn_snd cs χ hM hc hy _) h3 (r, b.2) ⟨hr, rfl⟩
  rwa [hW] at this

include o1 o2 c2 hGc hGi hP hFL in
/-- the full slice `{r} × B2` -/
theorem core_V {c : B → B →₀ ℝ} (hc : Lists χ c) {x y : TT χ} (hx : x ∈ opn cs χ c) {b : (B → ℝ) × (B → ℝ)} (hb : b ∈ K1 ×ˢ K2) (h : Ge (x, y) = P b) :
    ∃ N : Matrix B B ℝ, IsUnit N ∧ (hqb cs χ hM hc).symm (N.mulVec b.2) = y ∧ ∀ s ∈ K2, Ge (x, (hqb cs χ hM hc).symm (N.mulVec s)) = P (b.1, s) := by
  obtain ⟨N, h1, h2, h3⟩ := hFL _ (Ut_CS cs χ hM (opn_fst cs χ hc hx y)) b hb c hc _ (opn_fst cs χ hc hx y) h
  have e1 : hq cs χ hM hc x = N.mulVec b.1 := congrArg Prod.fst h2
  have e2 : hqb cs χ hM hc y = N.mulVec b.2 := congrArg Prod.snd h2
  refine ⟨N, h1, by rw [← e2, Homeomorph.symm_apply_apply], fun s hs => ?_⟩
  have hW : ∀ s, (Wc cs χ hM hc).symm (Na N (b.1, s)) = (x, (hqb cs χ hM hc).symm (N.mulVec s)) := fun s => by
    show ((hq cs χ hM hc).symm (N.mulVec b.1), (hqb cs χ hM hc).symm (N.mulVec s)) = _
    rw [← e1, Homeomorph.symm_apply_apply]
  have := core_path cs χ hM o1 o2 hGc hGi hP hFL hc ∅ (N := N) (K := {b.1} ×ˢ K2) (isPreconnected_singleton.prod c2)
    (Set.prod_mono (Set.singleton_subset_iff.2 hb.1) le_rfl) (b0 := b) ⟨rfl, hb.2⟩ (by
      rintro ⟨r', s'⟩ ⟨hr', -⟩
      obtain rfl : r' = b.1 := hr'
      rw [hW]; exact opn_fst cs χ hc hx _) h3 (b.1, s) ⟨rfl, hs⟩
  rwa [hW] at this

end Core

omit [Fintype B] [DecidableEq B] in
theorem unit_inv [Fintype B] [DecidableEq B] {N : Matrix B B ℝ} (hN : IsUnit N) (r : B → ℝ) : N.mulVec (N⁻¹.mulVec r) = r ∧ N⁻¹.mulVec (N.mulVec r) = r := by
  have hd : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).1 hN
  constructor
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv N hd, Matrix.one_mulVec]
  · rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul N hd, Matrix.one_mulVec]

/-- the map `r ↦ H⁻¹(N r)` is open -/
theorem back {X : Type} [TopologicalSpace X] (H : X ≃ₜ (B → ℝ)) {N : Matrix B B ℝ} (hN : IsUnit N) {K : Set (B → ℝ)} (hK : IsOpen K) {r : B → ℝ} (hr : r ∈ K) :
    ∀ᶠ x in 𝓝 (H.symm (N.mulVec r)), ∃ r' ∈ K, H.symm (N.mulVec r') = x := by
  have h1 : Continuous fun x => N⁻¹.mulVec (H x) := Continuous.matrix_mulVec continuous_const H.continuous
  have h2 := h1.tendsto (H.symm (N.mulVec r))
  rw [Homeomorph.apply_symm_apply, (unit_inv hN r).2] at h2
  filter_upwards [h2.eventually (hK.mem_nhds hr)] with x hx
  exact ⟨_, hx, by rw [(unit_inv hN _).1, Homeomorph.symm_apply_apply]⟩

section Core

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {K1 K2 : Set (B → ℝ)} (o1 : IsOpen K1) (o2 : IsOpen K2) (c1 : IsPreconnected K1) (c2 : IsPreconnected K2)
  {Ge : TT χ × TT χ → Y} (hGc : ContinuousOn Ge (CS χ)) (hGi : Set.InjOn Ge (CS χ))
  {P : (B → ℝ) × (B → ℝ) → Y} (hP : ContinuousOn P (K1 ×ˢ K2))
  (hFL : ∀ z ∈ CS χ, ∀ b ∈ K1 ×ˢ K2, ∀ (c : B → B →₀ ℝ) (hc : Lists χ c) (β : Finset B), z ∈ Ut χ (⟨c, hc⟩, β) → Ge z = P b →
    ∃ N : Matrix B B ℝ, IsUnit N ∧ Wc cs χ hM hc z = Na N b ∧ ∀ᶠ b' in 𝓝 b, Ge ((Wc cs χ hM hc).symm (Na N b')) = P b')

include o1 o2 hFL in
/-- the set of the points of `S` over the box is open -/
theorem core_open {z : TT χ × TT χ} (hz : z ∈ CS χ) {b : (B → ℝ) × (B → ℝ)} (hb : b ∈ K1 ×ˢ K2) (h : Ge z = P b) : ∀ᶠ z' in 𝓝 z, ∃ b' ∈ K1 ×ˢ K2, Ge z' = P b' := by
  obtain ⟨⟨⟨c, hc⟩, β⟩, hα⟩ := (CS_iff cs χ hM z).1 hz
  obtain ⟨N, hN, h2, h3⟩ := hFL z hz b hb c hc β hα h
  have h1 : Continuous fun z' => Na N⁻¹ (Wc cs χ hM hc z') := (Na_cont _).comp (Wc cs χ hM hc).continuous
  have h4 := h1.tendsto z
  have h5 : Na N⁻¹ (Wc cs χ hM hc z) = b := by rw [h2]; exact Prod.ext (unit_inv hN _).2 (unit_inv hN _).2
  rw [h5] at h4
  filter_upwards [h4.eventually h3, h4.eventually ((o1.prod o2).mem_nhds hb)] with z' h6 h7
  refine ⟨_, h7, ?_⟩
  rw [← h6]
  congr 1
  rw [Homeomorph.eq_symm_apply]
  exact (Prod.ext (unit_inv hN _).1 (unit_inv hN _).1).symm

include o1 o2 c1 c2 hGc hGi hP hFL in
/-- **the core**: if the image of `G` meets the box, it contains the box -/
theorem core (h2 : 2 ≤ Fintype.card B) (h : ∃ z ∈ CS χ, ∃ b ∈ K1 ×ˢ K2, Ge z = P b) : ∀ b ∈ K1 ×ˢ K2, ∃ z ∈ CS χ, Ge z = P b := by
  obtain ⟨⟨x1, y0⟩, hz, b0, hb0, h0⟩ := h
  have hT := core_open cs χ hM o1 o2 hFL hz hb0 h0
  have ht : Tendsto (fun y => (x1, y)) (𝓝 y0) (𝓝 (x1, y0)) := (Continuous.prodMk_right x1).tendsto y0
  obtain ⟨c1', hc1, y1, ⟨b1, hb1, h1⟩, hy1⟩ := opn_dense cs χ hM y0 (ht.eventually hT)
  obtain ⟨N1, hN1, e1, H1⟩ := core_H cs χ hM o1 o2 c1 hGc hGi hP hFL hc1 hy1 hb1 h1
  set X : (B → ℝ) → TT χ := fun r => (hq cs χ hM hc1).symm (N1.mulVec r) with hX
  have hXc : Continuous X := (hq cs χ hM hc1).symm.continuous.comp (Continuous.matrix_mulVec continuous_const continuous_id)
  obtain ⟨c2', hc2, x2, ⟨r2, hr2, e2⟩, hx2⟩ := opn_dense cs χ hM (X b1.1) (back (hq cs χ hM hc1) hN1 o1 hb1.1)
  have h3 : Ge (x2, y1) = P (r2, b1.2) := by rw [← e2]; exact H1 r2 hr2
  obtain ⟨N2, hN2, -, H2⟩ := core_V cs χ hM o1 o2 c2 hGc hGi hP hFL hc2 hx2 (b := (r2, b1.2)) ⟨hr2, hb1.2⟩ h3
  set Yt : (B → ℝ) → TT χ := fun s => (hqb cs χ hM hc2).symm (N2.mulVec s) with hY
  have hYc : Continuous Yt := (hqb cs χ hM hc2).symm.continuous.comp (Continuous.matrix_mulVec continuous_const continuous_id)
  have H3 : ∀ r ∈ K1, ∀ s ∈ K2, ∀ (c : B → B →₀ ℝ) (hc : Lists χ c) (d : B → B →₀ ℝ) (hd : Lists χ d), X r ∈ opn cs χ c → Yt s ∈ opn cs χ d → Ge (X r, Yt s) = P (r, s) := by
    intro r hr s hs c hc d hd hXr hYs
    obtain ⟨N3, -, -, H4⟩ := core_V cs χ hM o1 o2 c2 hGc hGi hP hFL hc hXr (b := (r, b1.2)) ⟨hr, hb1.2⟩ (H1 r hr)
    obtain ⟨N4, -, -, H5⟩ := core_H cs χ hM o1 o2 c1 hGc hGi hP hFL hd hYs (b := (r2, s)) ⟨hr2, hs⟩ (H2 s hs)
    have h4 := hGi (Ut_CS cs χ hM (opn_fst cs χ hc hXr _)) (Ut_CS cs χ hM (opn_snd cs χ hM hd hYs _)) ((H4 s hs).trans (H5 r hr).symm)
    have h5 := H5 r hr
    have h6 : X r = (hq cs χ hM hd).symm (N4.mulVec r) := congrArg Prod.fst h4
    rw [← h6] at h5
    exact h5
  have hSo := CS_open cs χ hM
  have H6 : ∀ r ∈ K1, ∀ s ∈ K2, (X r, Yt s) ∈ CS χ → Ge (X r, Yt s) = P (r, s) := by
    intro r hr s hs hS
    refine tendsto_nhds_unique_of_frequently_eq (l := 𝓝 (r, s)) (f := fun b => Ge (X b.1, Yt b.2)) (g := P) ?_ ?_ ?_
    · exact ((hGc.continuousAt (hSo.mem_nhds hS)).tendsto).comp (((hXc.comp continuous_fst).prodMk (hYc.comp continuous_snd)).tendsto (r, s))
    · exact hP.continuousAt ((o1.prod o2).mem_nhds ⟨hr, hs⟩)
    · rw [Filter.frequently_iff]
      intro U hU
      obtain ⟨U1, U2, hU1, hr1, hU2, hs2, hUU⟩ := mem_nhds_prod_iff'.1 hU
      obtain ⟨c, hc, x', ⟨r', hr', e3⟩, hx'⟩ := opn_dense cs χ hM (X r) (back (hq cs χ hM hc1) hN1 (hU1.inter o1) ⟨hr1, hr⟩)
      obtain ⟨d, hd, y', ⟨s', hs', e4⟩, hy'⟩ := opn_dense cs χ hM (Yt s) (back (hqb cs χ hM hc2) hN2 (hU2.inter o2) ⟨hs2, hs⟩)
      refine ⟨(r', s'), hUU ⟨hr'.1, hs'.1⟩, H3 r' hr'.2 s' hs'.2 c hc d hd ?_ ?_⟩
      · show (hq cs χ hM hc1).symm (N1.mulVec r') ∈ _; rw [e3]; exact hx'
      · show (hqb cs χ hM hc2).symm (N2.mulVec s') ∈ _; rw [e4]; exact hy'
  rintro ⟨r0, s0⟩ ⟨hr0, hs0⟩
  by_cases hS : (X r0, Yt s0) ∈ CS χ
  · exact ⟨_, hS, H6 r0 hr0 s0 hs0 hS⟩
  exfalso
  obtain ⟨c, hc, k, hyc, hyk, hxk⟩ := wall cs χ hM hS
  obtain ⟨c', hf⟩ := CLJUMP.flip_exists cs χ hM hc k
  have H7 : ∀ (d : B → B →₀ ℝ) (hd : Lists χ d), (Yt s0).1 ∈ TTD χ d → ∃ N : Matrix B B ℝ, IsUnit N ∧ ∀ᶠ r in 𝓝 r0, q χ d (X r).1 = N.mulVec r := by
    intro d hd hyd
    obtain ⟨y', ⟨s', hs', e4⟩, hy'⟩ := opn_near cs χ hM hd hyd (back (hqb cs χ hM hc2) hN2 o2 hs0)
    have hy'' : Yt s' ∈ opn cs χ d := by show (hqb cs χ hM hc2).symm (N2.mulVec s') ∈ _; rw [e4]; exact hy'
    have hS' := Ut_CS cs χ hM (opn_snd cs χ hM hd hy'' (X r0))
    obtain ⟨N, hN, h5, h6⟩ := hFL _ hS' (r0, s') ⟨hr0, hs'⟩ d hd _ (opn_snd cs χ hM hd hy'' (X r0)) (H6 r0 hr0 s' hs' hS')
    refine ⟨N, hN, ?_⟩
    have hf1 : Continuous fun b => (Wc cs χ hM hd).symm (Na N b) := (Wc cs χ hM hd).symm.continuous.comp (Na_cont N)
    have h7 : (Wc cs χ hM hd).symm (Na N (r0, s')) = (X r0, Yt s') := by rw [← h5, Homeomorph.symm_apply_apply]
    have h8 : ∀ᶠ b in 𝓝 (r0, s'), (Wc cs χ hM hd).symm (Na N b) ∈ CS χ := (hf1.tendsto (r0, s')).eventually (hSo.mem_nhds (by show (Wc cs χ hM hd).symm (Na N (r0, s')) ∈ CS χ; rw [h7]; exact hS'))
    have h9 : ∀ᶠ r in 𝓝 r0, (X r, Yt s') ∈ CS χ := ((hXc.prodMk continuous_const).tendsto r0).eventually (hSo.mem_nhds hS')
    have h10 : Tendsto (fun r : B → ℝ => (r, s')) (𝓝 r0) (𝓝 (r0, s')) := (Continuous.prodMk_left s').tendsto r0
    filter_upwards [h10.eventually h6, h10.eventually h8, h9, o1.mem_nhds hr0] with r a1 a2 a3 a4
    have h11 := hGi a2 a3 (a1.trans (H6 r a4 s' hs' a3).symm)
    have h12 : (hq cs χ hM hd).symm (N.mulVec r) = X r := congrArg Prod.fst h11
    rw [← h12]
    exact (hq cs χ hM hd).apply_symm_apply _
  obtain ⟨N, hN, h5⟩ := H7 c hc hyc
  obtain ⟨N', -, h6⟩ := H7 c' hf.2.1 (flip_TTD cs χ hf hyc hyk)
  refine walljump cs χ hM h2 hf (ξ := q χ c (X r0).1) hxk (N' * N⁻¹) ?_
  have h7 : Tendsto (hq cs χ hM hc).symm (𝓝 (q χ c (X r0).1)) (𝓝 (X r0)) := by
    have := (hq cs χ hM hc).symm.continuous.tendsto (q χ c (X r0).1)
    have e5 : (hq cs χ hM hc).symm (q χ c (X r0).1) = X r0 := (hq cs χ hM hc).symm_apply_apply _
    rwa [e5] at this
  obtain ⟨V, hV, hVo, hrV⟩ := eventually_nhds_iff.1 (h5.and h6)
  filter_upwards [h7.eventually (back (hq cs χ hM hc1) hN1 hVo hrV)] with η hη
  obtain ⟨r', hr', e6⟩ := hη
  obtain ⟨a1, a2⟩ := hV r' hr'
  have e7 : X r' = (hq cs χ hM hc).symm η := e6
  rw [e7] at a1 a2
  have e8 : q χ c ((hq cs χ hM hc).symm η).1 = η := (hq cs χ hM hc).apply_symm_apply η
  rw [e8] at a1
  rw [a2, a1, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul N ((Matrix.isUnit_iff_isUnit_det N).1 hN), Matrix.mul_one]

end Core

section Frames

variable {cs χ}

/-- the coordinates of a regular point -/
noncomputable def rv (cs : CoxeterSystem M W) (e : Reg cs) : B → ℂ := vc cs e.1

theorem rv_emb : IsOpenEmbedding (rv cs) := (vcH cs).isOpenEmbedding.comp (isOpen_reg cs).isOpenEmbedding_subtypeVal

theorem ev_iff {e : Reg cs} {p : (B → ℂ) → Prop} : (∀ᶠ e' in 𝓝 e, p (rv cs e')) ↔ ∀ᶠ z in 𝓝 (vc cs e.1), p z := by
  rw [show vc cs e.1 = rv cs e from rfl, ← rv_emb.map_nhds_eq e, eventually_map]

theorem reg_ne (e : Reg cs) : ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 (vc cs e.1) ≠ 0 := fun u hu => pr_ne cs (by
  rcases (F16.CpfApi.mem_aPos cs u.1).1 u.2 with h | ⟨i, hi⟩
  · exact h.1
  · exfalso
    have := hu i
    rw [hi] at this
    simp [simpleRoot] at this
    linarith) e.2

theorem sol_ev {f : (B → ℂ) → ℂ} {z : B → ℂ} (h : IsSol cs χ f z) : ∀ᶠ z' in 𝓝 z, IsSol cs χ f z' := by
  filter_upwards [h.1.eventually_analyticAt, h.2.eventually_nhds] with z' h1 h2 using ⟨h1, h2⟩

theorem frame_an {g : (B → ℂ) → B → ℂ} {e : Reg cs} (h : IsFrame cs χ g e) : AnalyticAt ℂ g (vc cs e.1) := AnalyticAt.pi fun i => (h.1 i).1

theorem frame_ev {g : (B → ℂ) → B → ℂ} {e : Reg cs} (h : IsFrame cs χ g e) : ∀ᶠ e' in 𝓝 e, IsFrame cs χ g e' := by
  have h1 : ∀ᶠ z in 𝓝 (vc cs e.1), (∀ i, IsSol cs χ (fun z => g z i) z) ∧ (fderiv ℂ g z).IsInvertible := by
    refine (eventually_all.2 fun i => sol_ev (h.1 i)).and ?_
    obtain ⟨E, hE⟩ := h.2
    have h2 : ContinuousAt (fderiv ℂ g) (vc cs e.1) := (frame_an h).fderiv.continuousAt
    have h3 := E.nhds
    rw [hE] at h3
    filter_upwards [h2.eventually h3] with z hz
    obtain ⟨E', hE'⟩ := hz
    exact ⟨E', hE'⟩
  exact ev_iff.2 h1

/-- a frame has a local inverse -/
theorem frame_inv {g : (B → ℂ) → B → ℂ} {e : Reg cs} (h : IsFrame cs χ g e) : ∃ H : OpenPartialHomeomorph (B → ℂ) (B → ℂ), vc cs e.1 ∈ H.source ∧ ∀ z, H z = g z := by
  obtain ⟨E, hE⟩ := h.2
  have h1 : HasStrictFDerivAt g (E : (B → ℂ) →L[ℂ] (B → ℂ)) (vc cs e.1) := by
    rw [hE]; exact (frame_an h).hasStrictFDerivAt
  exact ⟨h1.toOpenPartialHomeomorph g, h1.mem_toOpenPartialHomeomorph_source, fun z => rfl⟩

/-- the coefficients of a combination of a frame are unique -/
theorem frame_uniq {g : (B → ℂ) → B → ℂ} {e : Reg cs} (h : IsFrame cs χ g e) {c d : B → ℂ} (hcd : ∀ᶠ z in 𝓝 (vc cs e.1), ∑ i, c i * g z i = ∑ i, d i * g z i) : c = d := by
  obtain ⟨E, hE⟩ := h.2
  have h1 : ∀ c : B → ℂ, ∀ w, fderiv ℂ (fun z => ∑ i, c i * g z i) (vc cs e.1) w = ∑ i, c i * E w i := fun c w => by
    have h2 : HasFDerivAt (fun z => ∑ i, c i * g z i) (∑ i, c i • fderiv ℂ (fun z => g z i) (vc cs e.1)) (vc cs e.1) :=
      HasFDerivAt.fun_sum fun i _ => (h.1 i).1.differentiableAt.hasFDerivAt.const_mul (c i)
    rw [h2.fderiv, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.smul_apply, smul_eq_mul, ← fd_coord (fun i => (h.1 i).1.differentiableAt) w i, ← hE]; rfl
  funext j
  have h3 := h1 c (E.symm (Pi.single j 1))
  have hcd' : (fun z => ∑ i, c i * g z i) =ᶠ[𝓝 (vc cs e.1)] fun z => ∑ i, d i * g z i := hcd
  rw [hcd'.fderiv_eq, h1 d, ContinuousLinearEquiv.apply_symm_apply] at h3
  simpa [Pi.single_apply] using h3.symm

/-- two frames with a real change of frame: the real matrix is invertible -/
theorem frame_unit {g q : (B → ℂ) → B → ℂ} {e : Reg cs} (hg : IsFrame cs χ g e) (hq : IsFrame cs χ q e) {N : Matrix B B ℝ}
    (h : ∀ᶠ z in 𝓝 (vc cs e.1), g z = (N.map ((↑) : ℝ → ℂ)).mulVec (q z)) : IsUnit N := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hvN⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  apply hv
  have h1 : (fun i => (v i : ℂ)) = 0 := by
    refine frame_uniq hg (h.mono fun z hz => ?_)
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    have h2 : ∑ i, (v i : ℂ) * g z i = ∑ j, ((Matrix.vecMul v N j : ℝ) : ℂ) * q z j := by
      rw [hz]
      simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.map_apply, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [h2, hvN]; simp
  funext i
  have h2 := congrFun h1 i
  simp only [Pi.zero_apply] at h2 ⊢
  exact_mod_cast h2

/-- the matrix form of a family of real combinations -/
theorem real_mat {g q : (B → ℂ) → B → ℂ} {z₀ : B → ℂ} (h : ∀ i, ∃ c : B → ℝ, ∀ᶠ z in 𝓝 z₀, g z i = ∑ j, (c j : ℂ) * q z j) :
    ∃ N : Matrix B B ℝ, ∀ᶠ z in 𝓝 z₀, g z = (N.map ((↑) : ℝ → ℂ)).mulVec (q z) := by
  choose N hN using h
  refine ⟨N, (eventually_all.2 hN).mono fun z hz => funext fun i => ?_⟩
  rw [hz i]; rfl

end Frames

section Flat

variable {cs χ} {G : CS χ → Orb cs}

/-- **a flat map is open, with the local inverse `w_α⁻¹ ∘ g`** -/
theorem flat_open (hGc : Continuous G) {s : CS χ} {α : CLHALF.Idx χ} {e : Reg cs} {g : (B → ℂ) → B → ℂ} (h : FrameAt cs χ G s α e g) {V : Set (CS χ)} (hV : V ∈ 𝓝 s) (hM : IsIrreducible M) :
    ∀ᶠ e' in 𝓝 e, ∃ s' ∈ V, G s' = oc cs e' ∧ wm χ α s'.1 = g (rv cs e') := by
  obtain ⟨hs, hG, hfr, hev⟩ := h
  obtain ⟨H, hH1, hH2⟩ := frame_inv hfr
  rw [nhds_prod_eq, eventually_prod_iff] at hev
  obtain ⟨p1, hp1, p2, hp2, hp⟩ := hev
  have e0 : wm χ α s.1 = g (rv cs e) := hp hp1.self_of_nhds hp2.self_of_nhds hG
  have hU : ∀ᶠ e' in 𝓝 e, p2 e' ∧ rv cs e' ∈ H.source := hp2.and (ev_iff.2 (H.open_source.mem_nhds hH1))
  have h1 : ∀ᶠ u in 𝓝 (oc cs e), ∃ e', (p2 e' ∧ rv cs e' ∈ H.source) ∧ oc cs e' = u := (oc_quot cs).isOpenMap.image_mem_nhds hU
  have h2 : ∀ᶠ s' in 𝓝 s, s' ∈ V ∧ p1 s' ∧ ∃ e', (p2 e' ∧ rv cs e' ∈ H.source) ∧ oc cs e' = G s' := by
    refine Filter.Eventually.and hV (hp1.and ?_)
    have := hGc.tendsto s
    rw [hG] at this
    exact this.eventually h1
  have h3 : Tendsto (fun e' => (wH cs χ hM α).symm (g (rv cs e'))) (𝓝 e) (𝓝 s.1) := by
    have h4 : Tendsto (fun e' => g (rv cs e')) (𝓝 e) (𝓝 (g (rv cs e))) := ((frame_an hfr).continuousAt.tendsto).comp (rv_emb.continuous.tendsto e)
    have h5 := ((wH cs χ hM α).symm.continuous.tendsto (g (rv cs e))).comp h4
    rw [← e0, ← wH_apply cs χ hM, Homeomorph.symm_apply_apply] at h5
    exact h5
  have h6 : ∀ᶠ z in 𝓝 s.1, ∃ s' : CS χ, s'.1 = z ∧ s' ∈ V ∧ p1 s' ∧ ∃ e', (p2 e' ∧ rv cs e' ∈ H.source) ∧ oc cs e' = G s' := by
    have h7 := (CS_open cs χ hM).isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds h2
    exact Filter.mem_of_superset h7 fun z ⟨s', hs', hz⟩ => ⟨s', hz, hs'⟩
  filter_upwards [h3.eventually h6, hU] with e' ⟨s', hs', hs'V, hs'1, e'', ⟨he1, he2⟩, he3⟩ ⟨he4, he5⟩
  have h8 : wm χ α s'.1 = g (rv cs e') := by rw [hs', ← wH_apply cs χ hM, Homeomorph.apply_symm_apply]
  have h9 : wm χ α s'.1 = g (rv cs e'') := hp hs'1 he1 he3.symm
  have h10 : e'' = e' := rv_emb.injective (H.injOn he2 he5 (by rw [hH2, hH2, ← h9, h8]))
  exact ⟨s', hs'V, by rw [← he3, h10], h8⟩

/-- the frame of a flat map at `s` is a frame at all points near `s` -/
theorem frame_near (hGc : Continuous G) {s : CS χ} {α : CLHALF.Idx χ} {e : Reg cs} {g : (B → ℂ) → B → ℂ} (h : FrameAt cs χ G s α e g) {p : Reg cs → Prop} (hp : ∀ᶠ e' in 𝓝 e, p e') :
    ∀ᶠ s' in 𝓝 s, ∃ e', p e' ∧ FrameAt cs χ G s' α e' g := by
  obtain ⟨hs, hG, hfr, hev⟩ := h
  have h0 := hev.eventually_nhds
  rw [nhds_prod_eq, eventually_prod_iff] at h0
  obtain ⟨p1, hp1, p2, hp2, hpp⟩ := h0
  have hU : ∀ᶠ e' in 𝓝 e, p2 e' ∧ p e' ∧ IsFrame cs χ g e' := hp2.and (hp.and (frame_ev hfr))
  have h1 : ∀ᶠ u in 𝓝 (oc cs e), ∃ e', (p2 e' ∧ p e' ∧ IsFrame cs χ g e') ∧ oc cs e' = u := (oc_quot cs).isOpenMap.image_mem_nhds hU
  have h2 := hGc.tendsto s
  rw [hG] at h2
  have h3 : ∀ᶠ s' : CS χ in 𝓝 s, s'.1 ∈ Ut χ α := (continuous_subtype_val.tendsto s).eventually ((Ut_open cs χ α).mem_nhds hs)
  filter_upwards [h2.eventually h1, h3, hp1] with s' ⟨e', ⟨h4, h5, h6⟩, h7⟩ h8 h9
  exact ⟨e', h5, h8, h7.symm, h6, hpp h9 h4⟩

end Flat

section Real

variable {cs χ} {G : CS χ → Orb cs} {R : Reg cs → Set ((B → ℂ) → ℂ)}

/-- `q` is a real frame at `e`: a frame, and `R e` is its real span -/
def RF (cs : CoxeterSystem M W) (χ : Bicolouring cs) (R : Reg cs → Set ((B → ℂ) → ℂ)) (q : (B → ℂ) → B → ℂ) (e : Reg cs) : Prop :=
  IsFrame cs χ q e ∧ ∀ f, f ∈ R e ↔ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, (c i : ℂ) * q z i

theorem rf_near (hR : IsRealForm cs χ R) (e : Reg cs) : ∃ q, ∀ᶠ e' in 𝓝 e, RF cs χ R q e' := by
  obtain ⟨q, h1, h2⟩ := hR.1 e
  exact ⟨q, (frame_ev h1).and h2⟩

/-- `R e` is closed under real combinations -/
theorem rf_comb (hR : IsRealForm cs χ R) {e : Reg cs} {g : (B → ℂ) → B → ℂ} (hg : ∀ i, (fun z => g z i) ∈ R e) (N : Matrix B B ℝ) (i : B) :
    (fun z => (N.map ((↑) : ℝ → ℂ)).mulVec (g z) i) ∈ R e := by
  obtain ⟨q, hq⟩ := rf_near hR e
  have h1 := hq.self_of_nhds.2
  obtain ⟨C, hC⟩ := real_mat (q := q) fun i => (h1 _).1 (hg i)
  refine (h1 _).2 ⟨fun j => (N * C) i j, hC.mono fun z hz => ?_⟩
  simp only [hz]
  rw [Matrix.mulVec_mulVec, ← map_mulc]; rfl

/-- **the frames of a flat map at one point are all real, or none of them is** -/
theorem real_indep (hM : IsIrreducible M) (hR : IsRealForm cs χ R) (hGc : Continuous G) {s : CS χ} {α α' : CLHALF.Idx χ} {e e' : Reg cs} {g g' : (B → ℂ) → B → ℂ}
    (h : FrameAt cs χ G s α e g) (hr : ∀ i, (fun z => g z i) ∈ R e) (h' : FrameAt cs χ G s α' e' g') : ∀ i, (fun z => g' z i) ∈ R e' := by
  obtain ⟨w, hw⟩ := (oc_eq cs).1 (h.2.1.symm.trans h'.2.1)
  have hwe : w • e' = e := Subtype.ext hw
  obtain ⟨N, K, -, -, hN⟩ := trans_real cs χ hM α' α s.1 h'.1 h.1
  obtain ⟨hs', hG', hfr', hev'⟩ := h'
  rw [nhds_prod_eq, eventually_prod_iff] at hev'
  obtain ⟨p1, hp1, p2, hp2, hpp⟩ := hev'
  have h1 := flat_open hGc h (V := {s' | wm χ α' s'.1 = (N.map ((↑) : ℝ → ℂ)).mulVec (wm χ α s'.1) ∧ p1 s'}) (((continuous_subtype_val.tendsto s).eventually hN).and hp1) hM
  have h2 : Tendsto (fun e'' : Reg cs => w • e'') (𝓝 e') (𝓝 e) := by
    have := (continuous_const_smul w).tendsto e'
    rwa [hwe] at this
  have h3 : ∀ᶠ e'' : Reg cs in 𝓝 e', g' (vc cs e''.1) = (N.map ((↑) : ℝ → ℂ)).mulVec (g (vc cs (w • e''.1))) := by
    filter_upwards [h2.eventually h1, hp2] with e'' ⟨s', ⟨h4, h5⟩, h6, h7⟩ h8
    have h9 : G s' = oc cs e'' := h6.trans ((oc_eq cs).2 ⟨w, rfl⟩)
    have h10 : wm χ α' s'.1 = g' (vc cs e''.1) := hpp h5 h8 h9
    rw [← h10, h4, h7]; rfl
  have h4 : ∀ᶠ v : VC cs in 𝓝 e'.1, g' (vc cs v) = (N.map ((↑) : ℝ → ℂ)).mulVec (g (vc cs (w • v))) := by
    rw [← (isOpen_reg cs).isOpenEmbedding_subtypeVal.map_nhds_eq e', eventually_map]; exact h3
  intro i
  refine hR.2 w e' (fun z => (N.map ((↑) : ℝ → ℂ)).mulVec (g z) i) _ ?_ (h4.mono fun v hv => ?_)
  · rw [hwe]; exact rf_comb hR hr N i
  · exact congrFun hv i

theorem orb_top (hM : IsIrreducible M) (χ : Bicolouring cs) : PreconnectedSpace (Orb cs) ∧ PreconnectedSpace (CS χ) ∧ T2Space (Orb cs) := by
  obtain ⟨ω, k, p, hω, hk, hp⟩ := ex_forget cs χ hM
  obtain ⟨Ψ, hΨ⟩ := PP_homeo cs χ hM hω hk hp
  obtain ⟨z, hz⟩ := CS_nonempty cs χ hM
  obtain ⟨e, he⟩ := oc_surj cs (Ψ.symm ⟨z, hz⟩)
  have h1 : PathConnectedSpace (Reg cs) := isPathConnected_iff_pathConnectedSpace.1 (reg_path cs e.2)
  have h2 : PreconnectedSpace (Orb cs) := ⟨by rw [← (oc_quot cs).surjective.range_eq]; exact isPreconnected_range (oc_cont cs)⟩
  exact ⟨h2, ⟨by rw [← Ψ.surjective.range_eq]; exact isPreconnected_range Ψ.continuous⟩, Ψ.isEmbedding.t2Space⟩

/-- each point of `S` has a frame -/
theorem frame_ex (hM : IsIrreducible M) (hG : IsFlat cs χ G) (s : CS χ) : ∃ α e g, FrameAt cs χ G s α e g := by
  obtain ⟨α, hα⟩ := (CS_iff cs χ hM s.1).1 s.2
  obtain ⟨e, he⟩ := oc_surj cs (G s)
  obtain ⟨g, hg⟩ := hG.2 s α e hα he.symm
  exact ⟨α, e, g, hg⟩

/-- **step 1: if the frames of `G` are real at one point, they are real at all points** -/
theorem all_real (hM : IsIrreducible M) (hR : IsRealForm cs χ R) (hG : IsFlat cs χ G) (h1 : RealAt cs χ R G) {s : CS χ} {α : CLHALF.Idx χ} {e : Reg cs} {g : (B → ℂ) → B → ℂ}
    (h : FrameAt cs χ G s α e g) : ∀ i, (fun z => g z i) ∈ R e := by
  let T : Set (CS χ) := {s | ∃ α e g, FrameAt cs χ G s α e g ∧ ∀ i, (fun z => g z i) ∈ R e}
  have hT1 : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    rintro s ⟨α, e, g, hF, hr⟩
    obtain ⟨q, hq⟩ := rf_near hR e
    obtain ⟨N, hN⟩ := real_mat (q := q) fun i => (hq.self_of_nhds.2 _).1 (hr i)
    have h2 : ∀ᶠ e' in 𝓝 e, RF cs χ R q e' ∧ ∀ᶠ z in 𝓝 (rv cs e'), g z = (N.map ((↑) : ℝ → ℂ)).mulVec (q z) := hq.and (ev_iff.2 hN.eventually_nhds)
    filter_upwards [frame_near hG.1 hF h2] with s' ⟨e', ⟨h3, h4⟩, h5⟩
    exact ⟨α, e', g, h5, fun i => (h3.2 _).2 ⟨N i, h4.mono fun z hz => by rw [hz]; rfl⟩⟩
  have hT2 : IsOpen Tᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    obtain ⟨α, e, g, hF⟩ := frame_ex hM hG s
    obtain ⟨q, hq⟩ := rf_near hR e
    have h2 : ∀ i, ∃ c : B → ℂ, ∀ᶠ z in 𝓝 (vc cs e.1), g z i = ∑ j, c j * q z j := fun i =>
      sol_span cs χ (reg_ne e) (hF.2.2.1.1 i) hq.self_of_nhds.1.1 hq.self_of_nhds.1.2
    choose D hD using h2
    have h3 : ∀ᶠ e' in 𝓝 e, RF cs χ R q e' ∧ ∀ᶠ z in 𝓝 (rv cs e'), ∀ i, g z i = ∑ j, D i j * q z j := hq.and (ev_iff.2 (eventually_all.2 hD).eventually_nhds)
    filter_upwards [frame_near hG.1 hF h3] with s' ⟨e', ⟨h4, h5⟩, h6⟩ hs'
    obtain ⟨α2, e2, g2, h7, h8⟩ := hs'
    have h9 := real_indep hM hR hG.1 h7 h8 h6
    refine hs ⟨α, e, g, hF, fun i => ?_⟩
    obtain ⟨c, hc⟩ := (h4.2 _).1 (h9 i)
    have h10 : (fun j => (c j : ℂ)) = D i := frame_uniq h4.1 (by
      filter_upwards [hc, h5] with z h11 h12
      rw [← h11, h12 i])
    refine (hq.self_of_nhds.2 _).2 ⟨c, (hD i).mono fun z hz => ?_⟩
    rw [hz, ← h10]
  have := (orb_top hM χ).2.1
  have hT : T = Set.univ := IsClopen.eq_univ ⟨⟨hT2⟩, hT1⟩ (by
    obtain ⟨s, α, e, g, h2, h3⟩ := h1
    exact ⟨s, α, e, g, h2, h3⟩)
  have hs : s ∈ T := by rw [hT]; trivial
  obtain ⟨α2, e2, g2, h7, h8⟩ := hs
  exact real_indep hM hR hG.1 h7 h8 h

end Real

section Global

variable {cs χ} {G : CS χ → Orb cs} {R : Reg cs → Set ((B → ℂ) → ℂ)}

theorem range_open (hM : IsIrreducible M) (hG : IsFlat cs χ G) : IsOpenMap G := by
  rw [isOpenMap_iff_nhds_le]
  intro s V hV
  obtain ⟨α, e, g, hF⟩ := frame_ex hM hG s
  have h1 := flat_open hG.1 hF (V := G ⁻¹' V) hV hM
  rw [hF.2.1]
  have h2 : ∀ᶠ u in 𝓝 (oc cs e), ∃ e', (∃ s' ∈ G ⁻¹' V, G s' = oc cs e' ∧ wm χ α s'.1 = g (rv cs e')) ∧ oc cs e' = u := (oc_quot cs).isOpenMap.image_mem_nhds h1
  filter_upwards [h2] with u ⟨e', ⟨s', h3, h4, _⟩, h5⟩
  rw [← h5, ← h4]; exact h3

open Classical in
/-- **MAXI: an injective flat map with real frames is onto** -/
theorem maxi_surj (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hR : IsRealForm cs χ R) (hG : IsFlat cs χ G) (hi : Function.Injective G) (h1 : RealAt cs χ R G) :
    Function.Surjective G := by
  obtain ⟨t1, t2, t3⟩ := orb_top hM χ
  have hcl : IsClosed (Set.range G) := by
    refine isClosed_of_closure_subset fun u hu => ?_
    obtain ⟨e, rfl⟩ := oc_surj cs u
    obtain ⟨q, hq⟩ := rf_near hR e
    obtain ⟨H, hH1, hH2⟩ := frame_inv hq.self_of_nhds.1
    have : Nonempty (Reg cs) := ⟨e⟩
    let K : OpenPartialHomeomorph (Reg cs) ((B → ℝ) × (B → ℝ)) := (rv_emb.toOpenPartialHomeomorph (rv cs)).trans (H.transHomeomorph cxH.symm)
    have hKs : ∀ e', e' ∈ K.source ↔ rv cs e' ∈ H.source := fun e' => by simp [K]
    have hKe : ∀ e', cxH (K e') = q (rv cs e') := fun e' => by
      show cxH (cxH.symm (H (rv cs e'))) = _
      rw [Homeomorph.apply_symm_apply, hH2]
    have heK : e ∈ K.source := (hKs e).2 hH1
    have hsy : Tendsto K.symm (𝓝 (K e)) (𝓝 e) := K.tendsto_symm heK
    have h3 : ∀ᶠ b in 𝓝 (K e), b ∈ K.target ∧ RF cs χ R q (K.symm b) := Filter.Eventually.and (K.open_target.mem_nhds (K.map_source heK)) (hsy.eventually hq)
    obtain ⟨U1, hU1, U2, hU2, hUU⟩ := mem_nhds_prod_iff.1 h3
    obtain ⟨ε1, hε1, hb1⟩ := Metric.mem_nhds_iff.1 hU1
    obtain ⟨ε2, hε2, hb2⟩ := Metric.mem_nhds_iff.1 hU2
    set K1 := Metric.ball (K e).1 ε1
    set K2 := Metric.ball (K e).2 ε2
    have hbox : ∀ b ∈ K1 ×ˢ K2, b ∈ K.target ∧ RF cs χ R q (K.symm b) := fun b hb => hUU ⟨hb1 hb.1, hb2 hb.2⟩
    have hqb : ∀ b ∈ K.target, q (rv cs (K.symm b)) = cxH b := fun b hb => by rw [← hKe, K.right_inv hb]
    let P : (B → ℝ) × (B → ℝ) → Orb cs := fun b => oc cs (K.symm b)
    let Ge : TT χ × TT χ → Orb cs := fun z => if h : z ∈ CS χ then G ⟨z, h⟩ else oc cs e
    have hGe : ∀ s : CS χ, Ge s.1 = G s := fun s => dite_eq_left s.2
    have hGc : ContinuousOn Ge (CS χ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hG.1.congr fun s => (hGe s).symm
    have hGi : Set.InjOn Ge (CS χ) := fun z hz z' hz' h => by
      rw [hGe ⟨z, hz⟩, hGe ⟨z', hz'⟩] at h
      exact congrArg Subtype.val (hi h)
    have hP : ContinuousOn P (K1 ×ˢ K2) := (oc_cont cs).comp_continuousOn (K.continuousOn_symm.mono fun b hb => (hbox b hb).1)
    have hWw : ∀ (c : B → B →₀ ℝ) (hc : Lists χ c) (β : Finset B) z, cxH (Wc cs χ hM hc z) = wm χ (⟨c, hc⟩, β) z := fun c hc β z => rfl
    have hNa : ∀ (N : Matrix B B ℝ) b, cxH (Na N b) = (N.map ((↑) : ℝ → ℂ)).mulVec (cxH b) := fun N b => (cx_mul N b.1 b.2).symm
    have hFL : ∀ z ∈ CS χ, ∀ b ∈ K1 ×ˢ K2, ∀ (c : B → B →₀ ℝ) (hc : Lists χ c) (β : Finset B), z ∈ Ut χ (⟨c, hc⟩, β) → Ge z = P b →
        ∃ N : Matrix B B ℝ, IsUnit N ∧ Wc cs χ hM hc z = Na N b ∧ ∀ᶠ b' in 𝓝 b, Ge ((Wc cs χ hM hc).symm (Na N b')) = P b' := by
      intro z hz b hb c hc β hzU hzb
      rw [hGe ⟨z, hz⟩] at hzb
      obtain ⟨g, hF⟩ := hG.2 ⟨z, hz⟩ (⟨c, hc⟩, β) (K.symm b) hzU hzb
      have hr := all_real hM hR hG h1 hF
      obtain ⟨hbt, hRF⟩ := hbox b hb
      obtain ⟨N, hN⟩ := real_mat (q := q) fun i => (hRF.2 _).1 (hr i)
      have hopen := flat_open hG.1 hF (V := Set.univ) univ_mem hM
      have hN' : ∀ᶠ e' in 𝓝 (K.symm b), g (rv cs e') = (N.map ((↑) : ℝ → ℂ)).mulVec (q (rv cs e')) := ev_iff.2 hN
      have hcont : Tendsto K.symm (𝓝 b) (𝓝 (K.symm b)) := K.continuousAt_symm hbt
      refine ⟨N, frame_unit hF.2.2.1 hRF.1 hN, ?_, ?_⟩
      · apply cxH.injective
        have h4 : wm χ (⟨c, hc⟩, β) z = g (rv cs (K.symm b)) := hF.2.2.2.self_of_nhds hzb
        rw [hWw c hc β, h4, hN'.self_of_nhds, hqb b hbt, hNa]
      · filter_upwards [hcont.eventually hopen, hcont.eventually hN', K.open_target.mem_nhds hbt] with b' ⟨s', _, h5, h6⟩ h7 h8
        have h9 : Wc cs χ hM hc s'.1 = Na N b' := by
          apply cxH.injective
          rw [hWw c hc β, h6, h7, hqb b' h8, hNa]
        rw [← h9, Homeomorph.symm_apply_apply, hGe, h5]
    have h4 : ∀ᶠ e' in 𝓝 e, e' ∈ K.source ∧ K e' ∈ K1 ×ˢ K2 :=
      Filter.Eventually.and (K.open_source.mem_nhds heK) ((K.continuousAt heK).eventually
        ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨Metric.mem_ball_self hε1, Metric.mem_ball_self hε2⟩))
    obtain ⟨u', ⟨e', ⟨h5, h6⟩, h7⟩, s, h8⟩ := mem_closure_iff_nhds.1 hu _ ((oc_quot cs).isOpenMap.image_mem_nhds h4)
    obtain ⟨z, hz, h9⟩ := core cs χ hM Metric.isOpen_ball Metric.isOpen_ball (convex_ball _ _).isPreconnected (convex_ball _ _).isPreconnected hGc hGi hP hFL h2
      ⟨s.1, s.2, K e', h6, by rw [hGe, h8, ← h7]; show oc cs e' = oc cs (K.symm (K e')); rw [K.left_inv h5]⟩ (K e) ⟨Metric.mem_ball_self hε1, Metric.mem_ball_self hε2⟩
    refine ⟨⟨z, hz⟩, ?_⟩
    rw [← hGe ⟨z, hz⟩, h9]
    show oc cs (K.symm (K e)) = _
    rw [K.left_inv heK]
  have hne : (Set.range G).Nonempty := by
    obtain ⟨s, -⟩ := h1
    exact ⟨G s, s, rfl⟩
  have hr : Set.range G = Set.univ := IsClopen.eq_univ ⟨hcl, (range_open hM hG).isOpen_range⟩ hne
  exact Set.range_eq_univ.1 hr

/-- the inverse of a bijective flat map is a period map -/
theorem per_of_flat (hG : IsFlat cs χ G) (Φ : Orb cs ≃ₜ CS χ) (hΦ : ∀ s, Φ (G s) = s) : IsPer cs χ Φ := by
  have hGΦ : ∀ u, G (Φ u) = u := fun u => Φ.injective (hΦ _)
  intro e α hα
  obtain ⟨g, hF⟩ := hG.2 (Φ (oc cs e)) α e hα (hGΦ _)
  refine ⟨g, ?_, hF.2.2.1.1, hF.2.2.1.2, fun f hf => sol_span cs χ (reg_ne e) hf hF.2.2.1.1 hF.2.2.1.2⟩
  have h1 : Tendsto (fun e' => (Φ (oc cs e'), e')) (𝓝 e) (𝓝 (Φ (oc cs e), e)) := ((Φ.continuous.comp (oc_cont cs)).prodMk continuous_id).tendsto e
  exact (h1.eventually hF.2.2.2).mono fun e' h => h (hGΦ _)

/-- the inverse of a period map is a flat map -/
theorem flat_of_per {Φ : Orb cs ≃ₜ CS χ} (hΦ : IsPer cs χ Φ) : IsFlat cs χ Φ.symm := by
  refine ⟨Φ.symm.continuous, fun s α e hs he => ?_⟩
  have hse : Φ (oc cs e) = s := by rw [← he, Homeomorph.apply_symm_apply]
  obtain ⟨g, h1, h2, h3, -⟩ := hΦ e α (by rw [hse]; exact hs)
  refine ⟨g, hs, he, ⟨h2, h3⟩, ?_⟩
  have h4 : ∀ᶠ p : CS χ × Reg cs in 𝓝 (s, e), wm χ α (Φ (oc cs p.2)).1 = g (vc cs p.2.1) := (continuous_snd.tendsto (s, e)).eventually h1
  filter_upwards [h4] with p hp hpe
  rw [← hp, ← hpe, Homeomorph.apply_symm_apply]

/-- the real form of a period map: the real combinations of the flat coordinates of `Φ` -/
def RP (Φ : Orb cs ≃ₜ CS χ) (e : Reg cs) : Set ((B → ℂ) → ℂ) :=
  {f | ∃ α : CLHALF.Idx χ, (Φ (oc cs e)).1 ∈ Ut χ α ∧ ∃ c : B → ℝ, ∀ᶠ e' : VC cs in 𝓝 e.1, ∀ h : e' ∈ Reg cs, f (vc cs e') = ∑ i, (c i : ℂ) * wm χ α (Φ (oc cs ⟨e', h⟩)).1 i}

theorem ev_reg {e : Reg cs} {p : VC cs → Prop} : (∀ᶠ e' : Reg cs in 𝓝 e, p e'.1) ↔ ∀ᶠ e' in 𝓝 e.1, p e' := by
  rw [← (isOpen_reg cs).isOpenEmbedding_subtypeVal.map_nhds_eq e, eventually_map]

theorem real_of_per (hM : IsIrreducible M) {Φ : Orb cs ≃ₜ CS χ} (hΦ : IsPer cs χ Φ) : IsRealForm cs χ (RP Φ) := by
  have hc : Continuous fun e' : Reg cs => (Φ (oc cs e')).1 := continuous_subtype_val.comp (Φ.continuous.comp (oc_cont cs))
  constructor
  · intro e
    obtain ⟨α, hα⟩ := (CS_iff cs χ hM _).1 (Φ (oc cs e)).2
    obtain ⟨g, h1, h2, h3, -⟩ := hΦ e α hα
    refine ⟨g, ⟨h2, h3⟩, ?_⟩
    filter_upwards [h1.eventually_nhds, (hc.tendsto e).eventually ((Ut_open cs χ α).mem_nhds hα)] with e' h4 h5 f
    constructor
    · rintro ⟨α', h6, c, h7⟩
      obtain ⟨N, K, -, -, hN⟩ := trans_real cs χ hM α' α _ h6 h5
      refine ⟨fun j => ∑ i, c i * N i j, ?_⟩
      have h8 : ∀ᶠ e'' : Reg cs in 𝓝 e', f (rv cs e'') = ∑ j, ((∑ i, c i * N i j : ℝ) : ℂ) * g (rv cs e'') j := by
        filter_upwards [ev_reg.2 h7, h4, (hc.tendsto e').eventually hN] with e'' h9 h10 h11
        have h12 : f (rv cs e'') = _ := h9 e''.2
        have h13 : wm χ α (Φ (oc cs e'')).1 = g (rv cs e'') := h10
        rw [h12, h11, h13]
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      exact ev_iff.1 h8
    · rintro ⟨c, h6⟩
      refine ⟨α, h5, c, ?_⟩
      have h7 : ∀ᶠ e'' : Reg cs in 𝓝 e', ∀ h : e''.1 ∈ Reg cs, f (vc cs e''.1) = ∑ i, (c i : ℂ) * wm χ α (Φ (oc cs ⟨e''.1, h⟩)).1 i := by
        filter_upwards [ev_iff.2 h6, h4] with e'' h8 h9 h
        have h10 : wm χ α (Φ (oc cs ⟨e''.1, h⟩)).1 = g (vc cs e''.1) := h9
        rw [h10]; exact h8
      exact ev_reg.1 h7
  · rintro w e f f' ⟨α, h1, c, h2⟩ h3
    have horb : ∀ (e' : VC cs) (h : e' ∈ Reg cs) (h' : w • e' ∈ Reg cs), oc cs ⟨w • e', h'⟩ = oc cs ⟨e', h⟩ := fun e' h h' => (oc_eq cs).2 ⟨w, rfl⟩
    have h4 : oc cs (w • e) = oc cs e := (oc_eq cs).2 ⟨w, rfl⟩
    refine ⟨α, by rwa [h4] at h1, c, ?_⟩
    have h5 : ∀ᶠ e' : VC cs in 𝓝 e.1, ∀ h : w • e' ∈ Reg cs, f (vc cs (w • e')) = ∑ i, (c i : ℂ) * wm χ α (Φ (oc cs ⟨w • e', h⟩)).1 i := ((cont_smul cs w).tendsto e.1).eventually h2
    filter_upwards [h3, h5] with e' h6 h7 h
    rw [h6, h7 (reg_smul cs w h), horb e' h]

end Global

end Comb

end CLMAXI

namespace CLMAXI

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FANCHAR (Lists mem_ap)

theorem unitProof_CLMAXI : UNIT_CLMAXI := by
  intro B W _ _ M _ _ cs hM h2 χ
  have key : ∀ (R : Reg cs → Set ((B → ℂ) → ℂ)) (G : CS χ → Orb cs), IsRealForm cs χ R → IsFlat cs χ G → Function.Injective G → RealAt cs χ R G →
      ∃ Φ : Orb cs ≃ₜ CS χ, (∀ s, Φ (G s) = s) ∧ IsPer cs χ Φ := by
    intro R G hR hG hi h1
    let E : CS χ ≃ₜ Orb cs := (Equiv.ofBijective G ⟨hi, maxi_surj hM h2 hR hG hi h1⟩).toHomeomorphOfContinuousOpen hG.1 (range_open hM hG)
    have hE : ∀ s, E.symm (G s) = s := fun s => E.symm_apply_apply s
    exact ⟨E.symm, hE, per_of_flat hG E.symm hE⟩
  refine ⟨key, fun ⟨Φ, hΦ⟩ => ?_, fun ⟨R, G, hR, hG, hi, h1⟩ => ?_⟩
  · refine ⟨RP Φ, Φ.symm, real_of_per hM hΦ, flat_of_per hΦ, Φ.symm.injective, ?_⟩
    obtain ⟨z, hz⟩ := CS_nonempty cs χ hM
    obtain ⟨α, e, g, hF⟩ := frame_ex hM (flat_of_per hΦ) ⟨z, hz⟩
    refine ⟨_, α, e, g, hF, fun i => ?_⟩
    have hse : Φ (oc cs e) = ⟨z, hz⟩ := by rw [← hF.2.1, Homeomorph.apply_symm_apply]
    refine ⟨α, by rw [hse]; exact hF.1, Pi.single i 1, ev_reg.1 ?_⟩
    have h1 : Tendsto (fun e' => (Φ (oc cs e'), e')) (𝓝 e) (𝓝 (⟨z, hz⟩, e)) := by
      have := ((Φ.continuous.comp (oc_cont cs)).prodMk continuous_id).tendsto e
      simp only [Function.comp, id] at this
      rwa [hse] at this
    filter_upwards [h1.eventually hF.2.2.2] with e' h2 h
    have h3 : wm χ α (Φ (oc cs ⟨e'.1, h⟩)).1 = g (vc cs e'.1) := h2 (Homeomorph.symm_apply_apply _ _)
    rw [h3, Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (fun h => absurd (Finset.mem_univ i) h)]; simp
  · obtain ⟨Φ, -, hΦ⟩ := key R G hR hG hi h1
    exact ⟨Φ, hΦ⟩

end CLMAXI
