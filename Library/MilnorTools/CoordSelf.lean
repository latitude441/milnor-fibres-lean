/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.CvSmul
public import Library.MilnorTools.CoordCont

@[expose] public section

/-!
# Cells and facets correspond

HAND PROOF. The file proves `unitProof_FACECELL`, for even m: the cells of the labelling and the facets of the complex correspond, and the half turns correspond to the flips.
(1) The closure of the open cone of a basis is the set of points with coordinates ≥ 0 (`clos_co`), and the cone determines its rays (`same_rays`). An open convex cone that near each ray is the cone of a basis is equal to this cone (`cone_eq`): by convexity it is on the positive side of each wall, and it contains the open cone.
(2) The map Q is one to one on the closure of a cell (`inj_clos`). So two vertices in the closure of one cell with proportional vectors are equal (`vtx_eq`).
(3) Rank at least two (`facecell2`). The labels at the vertices of a facet A agree, and they define a cell. Its image is the cone of A by (1). The map from facets to cells is injective by (1) and (2), and it is onto by the clauses of the labelling. The clause on half turns follows from the hypothesis that one wall has one neighbour.
(4) Rank one (`facecell1`). Here h = 2, a cell is an open ray (`ray_cell`), and a facet is one vertex. The argument of a point of a cell is a multiple of π/(2q + 1), and this multiple gives the vertex. The half turn is written as an explicit rotation.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

section

namespace EVEN

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF)

open SOLM (IsSolm)

section Cone2

variable {B : Type} [Fintype B] [DecidableEq B] (b : Module.Basis B ℝ (B → ℝ))

theorem coord_self (i k : B) : b.coord k (b i) = if i = k then 1 else 0 := by
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

theorem coord_s (k : B) : b.coord k (∑ j, b j) = 1 := by
  rw [map_sum]; simp only [coord_self]; simp

theorem isOpen_co : IsOpen (Co fun i => b i) := by
  have : (Co fun i => b i) = ⋂ k, {u | 0 < b.coord k u} := by ext u; rw [mem_co]; simp
  rw [this]; exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (coord_cont b k)

theorem clos_co (u : B → ℝ) : u ∈ closure (Co fun i => b i) ↔ ∀ k, 0 ≤ b.coord k u := by
  constructor
  · intro h k
    have hcl : IsClosed {u | 0 ≤ b.coord k u} := isClosed_le continuous_const (coord_cont b k)
    exact closure_minimal (fun v hv => ((mem_co b v).1 hv k).le) hcl h
  · intro h
    have ht : Tendsto (fun δ : ℝ => u + δ • ∑ j, b j) (𝓝[>] 0) (𝓝 u) := by
      have : ContinuousAt (fun δ : ℝ => u + δ • ∑ j, b j) 0 := by fun_prop
      have h2 := this.tendsto; simp only [zero_smul, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    refine (mem_co b _).2 fun k => ?_
    rw [map_add, map_smul, coord_s, smul_eq_mul, mul_one]
    have := h k; have h3 : (0 : ℝ) < δ := hδ; linarith

variable {b}

/-- two bases with the same open cone have the same rays -/
theorem same_rays {b' : Module.Basis B ℝ (B → ℝ)} (h : (Co fun i => b i) = Co fun i => b' i) (j : B) : ∃ (i : B) (c : ℝ), 0 < c ∧ b' j = c • b i := by
  have h1 : ∀ k, 0 ≤ b.coord k (b' j) := (clos_co b _).1 (by rw [h]; exact (clos_co b' _).2 fun k => by rw [coord_self]; split_ifs <;> norm_num)
  have h2 : ∀ i k, 0 ≤ b'.coord k (b i) := fun i => (clos_co b' _).1 (by rw [← h]; exact (clos_co b _).2 fun k => by rw [coord_self]; split_ifs <;> norm_num)
  have h3 : b' j = ∑ i, b.coord i (b' j) • b i := (b.sum_repr (b' j)).symm
  obtain ⟨k, hk⟩ : ∃ k, b.coord k (b' j) ≠ 0 := by
    by_contra hn
    push Not at hn
    refine b'.ne_zero j ?_
    rw [h3]; exact Finset.sum_eq_zero fun i _ => by rw [hn i, zero_smul]
  have hk' : 0 < b.coord k (b' j) := lt_of_le_of_ne (h1 k) hk.symm
  have h4 : ∀ l, l ≠ j → b'.coord l (b k) = 0 := by
    intro l hl
    have h5 : ∑ i, b.coord i (b' j) * b'.coord l (b i) = 0 := by
      have := congrArg (b'.coord l) h3
      rw [coord_self, if_neg (Ne.symm hl), map_sum] at this
      rw [this]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (h1 i) (h2 i l)).1 h5 k (Finset.mem_univ k)
    exact (mul_eq_zero.1 h6).resolve_left hk
  have h7 : b k = b'.coord j (b k) • b' j := by
    conv_lhs => rw [← b'.sum_repr (b k)]
    refine Finset.sum_eq_single j (fun l _ hl => ?_) (fun h => absurd (Finset.mem_univ j) h)
    have := h4 l hl
    rw [Module.Basis.coord_apply] at this; rw [this, zero_smul]
  have h8 : b'.coord j (b k) ≠ 0 := fun h => b.ne_zero k (by rw [h7, h, zero_smul])
  refine ⟨k, (b'.coord j (b k))⁻¹, inv_pos.2 (lt_of_le_of_ne (h2 k j) h8.symm), ?_⟩
  have h9 := congrArg (fun z => (b'.coord j (b k))⁻¹ • z) h7
  rw [smul_smul, inv_mul_cancel₀ h8, one_smul] at h9
  exact h9.symm

/-- **from the local cones to the cone** -/
theorem cone_eq [Nonempty B] {K : Set (B → ℝ)} (h2 : ∀ k : B, ∃ i, i ≠ k) (ho : IsOpen K) (hc : Convex ℝ K) (hne : K.Nonempty) (hs : ∀ r : ℝ, 0 < r → ∀ v ∈ K, r • v ∈ K)
    (hn : ∀ i, ∃ ε > 0, ∀ u, ‖u - b i‖ < ε → (u ∈ K ↔ u ∈ Co fun i => b i)) : K = Co fun i => b i := by
  refine Set.Subset.antisymm (fun u hu => (mem_co b u).2 fun k => ?_) ?_
  · obtain ⟨i, hi⟩ := h2 k
    exact side ho hc hi (hn i) u hu
  · have h3 : ∀ i, b i ∈ closure K := by
      intro i
      obtain ⟨ε, he, hn⟩ := hn i
      have ht : Tendsto (fun δ : ℝ => b i + δ • ∑ j, b j) (𝓝[>] 0) (𝓝 (b i)) := by
        have : ContinuousAt (fun δ : ℝ => b i + δ • ∑ j, b j) 0 := by fun_prop
        have h2 := this.tendsto; simp only [zero_smul, add_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin, ht.eventually (Metric.ball_mem_nhds _ he)] with δ hδ hd
      refine (hn _ (by rw [← dist_eq_norm]; exact hd)).2 ((mem_co b _).2 fun k => ?_)
      rw [map_add, map_smul, coord_s, coord_self, smul_eq_mul, mul_one]
      have h3 : (0 : ℝ) < δ := hδ; split_ifs <;> linarith
    have h4 : (Co fun i => b i) ⊆ closure K := by
      rintro u ⟨c, hc', rfl⟩
      rw [sum_eq]
      have hS : 0 < ∑ i, c i := Finset.sum_pos (fun i _ => hc' i) Finset.univ_nonempty
      have h5 := hc.closure.sum_mem (t := Finset.univ) (w := fun i => c i / ∑ i, c i) (z := fun i => b i) (fun i _ => (div_pos (hc' i) hS).le) (by rw [← Finset.sum_div, div_self hS.ne']) fun i _ => h3 i
      have h6 : (∑ i, c i) • (∑ i, (c i / ∑ i, c i) • b i) ∈ closure K := map_mem_closure (f := fun v : B → ℝ => (∑ i, c i) • v) (by fun_prop) h5 fun v hv => hs _ hS v hv
      rw [Finset.smul_sum] at h6
      convert h6 using 2 with i
      rw [smul_smul, mul_div_cancel₀ _ hS.ne']
    have h5 := interior_maximal h4 (isOpen_co b)
    rwa [hc.interior_closure_eq_interior_of_nonempty_interior (by rwa [ho.interior_eq]), ho.interior_eq] at h5

/-- at the points of the open face opposite to `b k` the cone is a half ball -/
theorem wl_face {k : B} {c : B → ℝ} (hc : ∀ j, j ≠ k → 0 < c j) (hck : c k = 0) : (fun j => ∑ i, c i * b i j) ∈ Wl (Co fun i => b i) (b.coord k) := by
  refine ⟨by rw [coord_sum]; exact hck, ?_⟩
  set η := (fun j => ∑ i, c i * b i j) with hη
  have ev2 : ∀ᶠ v in 𝓝 η, ∀ j, j ≠ k → 0 < b.coord j v := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j = k
    · exact Filter.Eventually.of_forall fun v h => absurd hj h
    · have : 0 < b.coord j η := by rw [hη, coord_sum]; exact hc j hj
      filter_upwards [(coord_cont b j).continuousAt.eventually (Ioi_mem_nhds this)] with v hv _ using hv
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 ev2
  refine ⟨r, hr, fun v hv => ?_⟩
  rw [mem_co]
  refine ⟨fun h => h k, fun h j => ?_⟩
  by_cases hj : j = k
  · rw [hj]; exact h
  · exact h2 (y := v) (by rw [dist_eq_norm]; exact hv) j hj

end Cone2

section Cell

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ}

theorem q_cont (hQ : IsQ cs χ m Q) : Continuous Q := continuous_iff_continuousAt.2 fun z => (hQ.ana z).continuousAt

theorem cell_sub {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) : Z ⊆ Xr cs Q := by
  obtain ⟨z, -, rfl⟩ := hZ; exact connectedComponentIn_subset _ _

theorem q_smul (hQ : IsQ cs χ m Q) (s : ℝ) (z : B → ℂ) : Q ((s : ℂ) • z) = ((s ^ deg χ m : ℝ) : ℂ) • Q z := by rw [hQ.hom, Complex.ofReal_pow]

theorem xr_smul (hQ : IsQ cs χ m Q) {s : ℝ} (hs : 0 < s) {z : B → ℂ} (hz : z ∈ Xr cs Q) : (s : ℂ) • z ∈ Xr cs Q := by
  refine ⟨fun u hu => ?_, fun i => ?_⟩
  · rw [map_smul, smul_eq_mul]; exact mul_ne_zero (by exact_mod_cast hs.ne') (hz.1 u hu)
  · rw [q_smul hQ, Pi.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, hz.2 i, mul_zero]

/-- a cell is a cone -/
theorem cell_smul (hQ : IsQ cs χ m Q) {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) {s : ℝ} (hs : 0 < s) {z : B → ℂ} (hz : z ∈ Z) : (s : ℂ) • z ∈ Z := by
  have hzX := cell_sub hZ hz
  obtain ⟨z0, h0, rfl⟩ := hZ
  rw [connectedComponentIn_eq hz]
  have hp : IsPreconnected ((fun s : ℝ => (s : ℂ) • z) '' Set.Ioi 0) := isPreconnected_Ioi.image _ (by fun_prop)
  refine hp.subset_connectedComponentIn ⟨1, Set.mem_Ioi.2 one_pos, by simp⟩ ?_ ⟨s, hs, rfl⟩
  rintro _ ⟨s, hs, rfl⟩; exact xr_smul hQ hs hzX

theorem clos_smul (hQ : IsQ cs χ m Q) {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) {s : ℝ} (hs : 0 < s) {z : B → ℂ} (hz : z ∈ closure Z) : (s : ℂ) • z ∈ closure Z :=
  map_mem_closure (f := fun z : B → ℂ => (s : ℂ) • z) (by fun_prop) hz fun z hz => cell_smul hQ hZ hs hz

theorem re_mem {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) {z : B → ℂ} (hz : z ∈ Z) : (fun j => (Q z j).re) ∈ Kc Q Z :=
  ⟨z, hz, funext fun i => Complex.ext (by simp [rc]) (by simp [rc, (cell_sub hZ hz).2 i])⟩

/-- `Q` is one to one on the closure of a cell -/
theorem inj_clos (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) {p p' : B → ℂ} (hp : p ∈ closure Z) (hp' : p' ∈ closure Z) (h : Q p = Q p') : p = p' := by
  obtain ⟨-, -, -, -, -, G, g1, -, g3, -⟩ := hC Z hZ
  have hmap : Set.MapsTo Q Z (TK (Kc Q Z)) := fun z hz => re_mem hZ hz
  have h1 : ContinuousOn (fun p => G (Q p)) (closure Z) := g1.comp (q_cont hQ).continuousOn (hmap.closure (q_cont hQ))
  have key : Set.EqOn (fun p => G (Q p)) id (closure Z) := Set.EqOn.of_subset_closure (fun z hz => g3 z hz) h1 continuousOn_id subset_closure le_rfl
  have e1 := key hp; have e2 := key hp'
  simp only [id] at e1 e2
  rw [← e1, ← e2, h]

/-- a real value at the closure is in the closed cone -/
theorem val_clos (hQ : IsQ cs χ m Q) {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) {p : B → ℂ} (hp : p ∈ closure Z) {v : B → ℝ} (h : Q p = rc v) : v ∈ closure (Kc Q Z) := by
  have := map_mem_closure (f := fun z => fun j => (Q z j).re) (by have := q_cont hQ; fun_prop) hp fun z hz => re_mem hZ hz
  have e : (fun j => (Q p j).re) = v := funext fun j => by rw [h]; simp [rc]
  rwa [e] at this

end Cell

section Main2

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i))

variable {C : Set (ℤ × B)} {A : Set (Vx B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {x : B → ℤ × B} {Q : (B → ℂ) → B → ℂ}

include hM hm in
theorem val_vtx (he : Even m) (hQ : IsQ cs χ m Q) (hA : Fct χ st m C y f A) {a : ℤ × B} (ha : a ∈ C) :
    cl χ st m a (y a) ∈ Vtx χ st m ∧ ∃ t : ℝ, 0 < t ∧ Q (r1 cs χ m (cl χ st m a (y a))) = (t : ℂ) • cv (y a) := by
  have hLL := LL_ge hM χ hm
  have hpl := hA.clu.1.pl a ha
  rw [hA.el a.1 a ((mem_Wn χ).2 ⟨ha, le_rfl, by omega⟩)]
  exact ⟨⟨a, _, hpl, rfl⟩, rayq χ hm he hQ hpl _⟩

include hM hm hst in
/-- two vertices at the closure of one cell with proportional vectors are equal -/
theorem vtx_eq (he : Even m) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) {v u : Vx B} (hv : v ∈ Vtx χ st m) (hu : u ∈ Vtx χ st m)
    (cv' : r1 cs χ m v ∈ closure Z) (cu' : r1 cs χ m u ∈ closure Z) {t t' c : ℝ} (ht : 0 < t) (ht' : 0 < t') (hc : 0 < c) {yv yu : B →₀ ℝ}
    (ev : Q (r1 cs χ m v) = (t : ℂ) • cv yv) (eu : Q (r1 cs χ m u) = (t' : ℂ) • cv yu) (h : yv = c • yu) : v = u := by
  have hd : deg χ m ≠ 0 := by unfold deg; omega
  have hx : 0 < t * c / t' := by positivity
  set s : ℝ := (t * c / t') ^ ((deg χ m : ℝ)⁻¹) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hx _
  have hsd : s ^ deg χ m = t * c / t' := Real.rpow_inv_natCast_pow hx.le hd
  refine r1_inj hM χ hm he hst hv hu hs0 (inj_clos hQ hC hZ cv' (clos_smul hQ hZ hs0 cu') ?_)
  rw [q_smul hQ, hsd, eu, ev, h, cv_smul', smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, div_mul_cancel₀ _ ht'.ne']

theorem co_cn {e : Module.Basis B ℝ (B → ℝ)} (hbe : ∀ i, e i = fun j => y (x i) j) : (Co fun i => e i) = Cn y x := by
  unfold Co Cn; simp only [hbe]

include hM hm hst in
/-- one cell, two facets with this cell and the same cone: the vertices of one are vertices of the other -/
theorem sub_of (he : Even m) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) {C' : Set (ℤ × B)} {A' : Set (Vx B)} {y' : ℤ × B → B →₀ ℝ} {f' : ℤ → W} {x' : B → ℤ × B}
    (hA : Fct χ st m C y f A) (hx : Enu χ st m C x) (hA' : Fct χ st m C' y' f' A') (hx' : Enu χ st m C' x') (h : Cn y x = Cn y' x')
    (cA : ∀ v ∈ A, r1 cs χ m v ∈ closure Z) (cA' : ∀ v ∈ A', r1 cs χ m v ∈ closure Z) : A' ⊆ A := by
  intro v hv
  rw [vert_rng hM χ hst hA' hx'] at hv
  obtain ⟨j, rfl⟩ := hv
  obtain ⟨e, hbe⟩ := bas_ex' hM χ hm hst he hA hx
  obtain ⟨e', hbe'⟩ := bas_ex' hM χ hm hst he hA' hx'
  obtain ⟨i, c, hc, hi⟩ := same_rays (b := e) (b' := e') (by rw [co_cn hbe, co_cn hbe', h]) j
  have h1 : y' (x' j) = c • y (x i) := Finsupp.ext fun l => by
    rw [hbe, hbe'] at hi; exact congrFun hi l
  obtain ⟨v1, t, ht, h2⟩ := val_vtx hM χ hm he hQ hA' (hx'.1 j)
  obtain ⟨u1, t', ht', h3⟩ := val_vtx hM χ hm he hQ hA (hx.1 i)
  have mv : cl χ st m (x' j) (y' (x' j)) ∈ A' := (hA'.vec _).2 ⟨_, hx'.1 j, rfl⟩
  have mu : cl χ st m (x i) (y (x i)) ∈ A := (hA.vec _).2 ⟨_, hx.1 i, rfl⟩
  dsimp only
  rw [vtx_eq hM χ hm hst he hQ hC hZ v1 u1 (cA' _ mv) (cA _ mu) ht ht' hc h2 h3 h1]
  exact mu

include hM hm hst in
/-- **E10 in rank at least two** -/
theorem facecell2 (he : Even m) (h2 : 2 ≤ Fintype.card B) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hO : ONEWALL cs Q) {lam : Vx B → Set (Vx B) → Set (B → ℂ)} (hL : LABELS cs χ st m Q lam)
    (hag : ∀ A ∈ Fcs χ st m, Agree lam A) : FACECELL cs χ st m Q := by
  have := hM.1
  have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨L1, L2, L3, L4, L5, -, L7⟩ := hL
  set cel : Set (Vx B) → Set (B → ℂ) := fun A => if h : A.Nonempty then lam h.choose A else ∅ with hdef
  have hcel : ∀ A ∈ Fcs χ st m, ∀ v ∈ A, cel A = lam v A := fun A hA v hv => by
    have hn : A.Nonempty := ⟨v, hv⟩
    simp only [hdef, dif_pos hn]
    exact hag A hA _ hn.choose_spec v hv
  have hmem : ∀ {C y f A x}, Fct χ st m C y f A → Enu χ st m C x → ∀ i, cl χ st m (x i) (y (x i)) ∈ A := fun h hx i => (h.vec _).2 ⟨_, hx.1 i, rfl⟩
  have hfcs : ∀ {C y f A}, Fct χ st m C y f A → A ∈ Fcs χ st m := fun h => (TUBE.over_fcs hM χ hm hst).1 ⟨_, (TUBE.over_iff hM χ hm hst).2 ⟨_, _, h⟩⟩
  have hdata : ∀ A ∈ Fcs χ st m, ∃ C y f x, Fct χ st m C y f A ∧ Enu χ st m C x := fun A hA => by
    obtain ⟨C, y, f, h⟩ := fcs_ex hM χ hm hst hA
    obtain ⟨x, hx⟩ := enu_ex hM χ hm hst h.clu
    exact ⟨C, y, f, x, h, hx⟩
  have hcell : ∀ A ∈ Fcs χ st m, IsCell cs Q (cel A) ∧ ∀ v ∈ A, r1 cs χ m v ∈ closure (cel A) := fun A hA => by
    obtain ⟨C, y, f, x, h, hx⟩ := hdata A hA
    refine ⟨?_, fun v hv => by rw [hcel A hA v hv]; exact (L1 A hA v hv).2⟩
    have i : B := Classical.arbitrary B
    rw [hcel A hA _ (hmem h hx i)]; exact (L1 A hA _ (hmem h hx i)).1
  have hcone : ∀ C y f A x, Fct χ st m C y f A → Enu χ st m C x → Kc Q (cel A) = Cn y x := fun C y f A x h hx => by
    obtain ⟨e, hbe⟩ := bas_ex' hM χ hm hst he h hx
    obtain ⟨o1, o2, o3, o4, -⟩ := hC _ (hcell A (hfcs h)).1
    rw [← co_cn hbe]
    refine cone_eq (fun k => exists_ne k) o1 o2 o3 o4 fun i => ?_
    rw [co_cn hbe, hbe, hcel A (hfcs h) _ (hmem h hx i)]
    exact L3 C y f A x h hx i
  have hinj : ∀ A ∈ Fcs χ st m, ∀ A' ∈ Fcs χ st m, cel A = cel A' → A' ⊆ A := fun A hA A' hA' heq => by
    obtain ⟨C, y, f, x, h, hx⟩ := hdata A hA
    obtain ⟨C', y', f', x', h', hx'⟩ := hdata A' hA'
    exact sub_of hM χ hm hst he hQ hC (hcell A hA).1 h hx h' hx' (by rw [← hcone _ _ _ _ _ h hx, ← hcone _ _ _ _ _ h' hx', heq]) (hcell A hA).2 (by rw [heq]; exact (hcell A' hA').2)
  refine ⟨cel, ⟨fun A hA => (hcell A hA).1, fun A hA A' hA' h => ?_, fun Z hZ => ?_⟩, hcone, fun A hA v hv => ⟨fun h => ?_, fun h => (hcell A hA).2 v h⟩, fun s A hA => ?_, fun C y f A x h hx k A' v' c hw η hη => ?_⟩
  · exact Set.Subset.antisymm (hinj A' hA' A hA h.symm) (hinj A hA A' hA' h)
  · obtain ⟨v, hv, h1⟩ := L7 Z hZ
    obtain ⟨A, ⟨h3, h4, h5⟩, -⟩ := L2 v hv Z hZ h1
    exact ⟨A, h3, by rw [hcel A h3 v h4]; exact h5⟩
  · obtain ⟨A₁, ⟨h3, h4, h5⟩, -⟩ := L2 v hv _ (hcell A hA).1 h
    exact hinj A hA A₁ h3 (by rw [hcel A₁ h3 v h4]; exact h5.symm) h4
  · have hF : A ∈ Fcs χ st m := (TUBE.over_fcs hM χ hm hst).1 ⟨_, hA⟩
    obtain ⟨g, c, hc, h⟩ := L5 s A hA
    obtain ⟨C, y, f, x, h', hx⟩ := hdata A hF
    have i : B := Classical.arbitrary B
    exact ⟨g, c, hc, by rw [hcel A hF _ (hmem h' hx i)]; exact h _ (hmem h' hx i)⟩
  · have hF := hfcs h
    obtain ⟨C₁, C₁', b₁, b₁', c₁, y₁, y₁', f₁, f₁', hW⟩ := TUBE.wd_of hM χ hm hst hw
    have hF' := hfcs hW.fa'
    obtain ⟨s1, s2, s3, s4, s5⟩ := TUBE.wall1 hM χ hm hst hw
    obtain ⟨e, hbe⟩ := bas_ex' hM χ hm hst he h hx
    obtain ⟨i, hik⟩ := exists_ne k
    have hvi := hmem h hx i
    have hvi' : cl χ st m (x i) (y (x i)) ∈ A' := ((s5 _).1 ⟨hvi, fun h1 => hik (vert_inj hM χ hst h hx h1)⟩).1
    have hK : Kc Q (cel A) = Co fun i => e i := by rw [hcone C y f A x h hx, co_cn hbe]
    have hFc : ∀ η ∈ Fc y x k, η ∈ Wl (Kc Q (cel A)) (e.coord k) := by
      rintro _ ⟨c, h1, h2, rfl⟩
      have := wl_face (b := e) h1 h2
      rw [hK]; simp only [hbe] at this ⊢; exact this
    have hconv : Convex ℝ (Fc y x k) := by
      rintro _ ⟨c, h1, h2, rfl⟩ _ ⟨c', h1', h2', rfl⟩ a b ha hb hab
      refine ⟨fun i => a * c i + b * c' i, fun i hi => ?_, by simp [h2, h2'], ?_⟩
      · rcases ha.eq_or_lt with rfl | ha
        · have : b = 1 := by linarith
          rw [this]; simpa using h1' i hi
        · exact add_pos_of_pos_of_nonneg (mul_pos ha (h1 i hi)) (mul_nonneg hb (h1' i hi).le)
      · funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    have hpos : 0 < e.coord k (fun j => y (x k) j) := by rw [← hbe, coord_self, if_pos rfl]; exact one_pos
    obtain ⟨O1, O2⟩ := hO _ (hcell A hF).1 (Fc y x k) (e.coord k) (fun j => y (x k) j) hconv (fun η h => (hFc η h).1) hpos fun η h => (hFc η h).2
    obtain ⟨Z₁, z1, z2⟩ := O1 η hη
    obtain ⟨η', h3, -, h4⟩ := L4 C y f A x h hx i k hik A' v' c hw 1 one_pos
    have h5 := O2 η hη η' h3 Z₁ _ z1 (L1 A' hF' _ hvi').1 z2 (by rw [hcel A hF _ hvi]; exact h4)
    rw [hcel A' hF' _ hvi', ← h5]; exact z2

end Main2

end EVEN

end

section

namespace EVEN

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF)

open SOLM (IsSolm)

section Rk1

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i))

variable {C : Set (ℤ × B)} {A : Set (Vx B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {x : B → ℤ × B} {Q : (B → ℂ) → B → ℂ}

variable {o : B} (ho : ∀ j, j = o)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "ω" => TWM.fundW M

include ho in
theorem ord2 : χ.order = 2 := by
  have hprod : ∀ b : Bool, χ.prod b = if χ.colour o = b then cs.simple o else 1 := by
    intro b
    unfold F16.Bicolouring.prod
    by_cases hb : χ.colour o = b
    · have hf : (Finset.univ.filter (fun j => χ.colour j = b)) = {o} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun _ => ho j, fun hj => by rw [hj]; exact hb⟩
      refine (Finset.noncommProd_congr hf (fun _ _ => rfl) _).trans ?_
      rw [Finset.noncommProd_singleton, if_pos hb]
    · have hf : (Finset.univ.filter (fun j => χ.colour j = b)) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hj
        rw [ho j] at hj
        exact hb hj
      refine (Finset.noncommProd_congr hf (fun _ _ => rfl) _).trans ?_
      refine (Finset.noncommProd_empty _ _).trans ?_
      rw [if_neg hb]
  have hc : χ.prod true * χ.prod false = cs.simple o := by
    rw [hprod true, hprod false]
    cases χ.colour o <;> simp
  unfold F16.Bicolouring.order
  rw [hc]
  apply orderOf_eq_prime (cs.simple_sq o)
  intro h
  have hl := cs.length_simple o
  rw [h, cs.length_one] at hl
  omega

include ho in
theorem sum1 {R : Type} [AddCommMonoid R] (F : B → R) : ∑ i, F i = F o := Fintype.sum_eq_single o fun j hj => absurd (ho j) hj

include ho in
theorem ne1 {R : Type} [Zero R] {z : B → R} (h : z ≠ 0) : z o ≠ 0 := fun h0 => h (funext fun j => by rw [ho j]; exact h0)

include ho in
theorem dim1 {z z0 : B → ℂ} (h : z0 ≠ 0) : z = (z o / z0 o) • z0 := funext fun j => by
  rw [ho j, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (ne1 ho h)]

theorem q0 (hQ : IsQ cs χ m Q) : Q 0 = 0 := by
  have h := hQ.hom 0 0
  have hd : deg χ m ≠ 0 := by unfold deg; omega
  rwa [zero_smul, zero_pow hd, zero_smul] at h

theorem rc_inj {u v : B → ℝ} (h : rc u = rc v) : u = v := funext fun j => Complex.ofReal_injective (congrFun h j)

include ho in
/-- the vector `0` is not in the image of a cell -/
theorem zero_not (hC : CELLS cs Q) (hN : NOLINE cs Q) {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) : (0 : B → ℝ) ∉ Kc Q Z := by
  intro h0
  obtain ⟨o1, -, -, o4, -⟩ := hC Z hZ
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 o1 0 h0
  obtain ⟨t, ht⟩ := hN Z hZ (fun _ => 1) (fun h => one_ne_zero (congrFun h o)) 0 h0
  refine ht ?_
  set u : B → ℝ := 0 + t • fun _ => 1 with hu
  have h1 : 0 < ‖u‖ + 1 := by positivity
  have h2 : (r / (‖u‖ + 1) / 2) • u ∈ Kc Q Z := hb (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have : r / (‖u‖ + 1) / 2 * ‖u‖ ≤ r / (‖u‖ + 1) / 2 * (‖u‖ + 1) := by gcongr; linarith
    have h3 : r / (‖u‖ + 1) / 2 * (‖u‖ + 1) = r / 2 := by field_simp
    linarith)
  have h3 := o4 (r / (‖u‖ + 1) / 2)⁻¹ (by positivity) _ h2
  rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h3

include ho in
theorem cell_ne (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hN : NOLINE cs Q) {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) {p : B → ℂ} (hp : p ∈ Z) : p ≠ 0 := by
  rintro rfl
  exact zero_not ho hC hN hZ ⟨0, hp, by rw [q0 χ hQ]; funext j; simp [rc]⟩

theorem root_ex {t : ℝ} (d : ℕ) (hd : d ≠ 0) (ht : 0 < t) : ∃ s : ℝ, 0 < s ∧ s ^ d = t :=
  ⟨t ^ ((d : ℝ)⁻¹), Real.rpow_pos_of_pos ht _, Real.rpow_inv_natCast_pow ht.le hd⟩

theorem deg_ne : deg χ m ≠ 0 := by unfold deg; omega

include ho in
/-- **a cell in rank one is one open ray** -/
theorem ray_cell (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hN : NOLINE cs Q) {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) {p : B → ℂ} (hp : p ∈ Z) : Z = {z | ∃ s : ℝ, 0 < s ∧ z = (s : ℂ) • p} := by
  ext z
  constructor
  swap
  · rintro ⟨s, hs, rfl⟩; exact cell_smul hQ hZ hs hp
  intro hz
  obtain ⟨o1, o2, -, o4, -⟩ := hC Z hZ
  have r0 := zero_not ho hC hN hZ
  have val : ∀ z ∈ Z, Q z = rc fun j => (Q z j).re := fun z hz => funext fun i => Complex.ext (by simp [rc]) (by simp [rc, (cell_sub hZ hz).2 i])
  have k1 := re_mem hZ hp
  have k2 := re_mem hZ hz
  set v : B → ℝ := fun j => (Q p j).re with hv
  set v' : B → ℝ := fun j => (Q z j).re with hv'
  have v0 : v o ≠ 0 := ne1 ho fun h => r0 (h ▸ k1)
  have v0' : v' o ≠ 0 := ne1 ho fun h => r0 (h ▸ k2)
  obtain ⟨k, hk⟩ : ∃ k : ℝ, v' = k • v := ⟨v' o / v o, funext fun j => by rw [ho j, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ v0]⟩
  have hk0 : 0 < k := by
    by_contra hn
    have hn' : k < 0 := lt_of_le_of_ne (not_lt.1 hn) fun h => v0' (by rw [hk, h]; simp)
    have h1 := o4 (-k)⁻¹ (inv_pos.2 (by linarith)) _ k2
    rw [hk, smul_smul, show (-k)⁻¹ * k = -1 by rw [inv_neg, neg_mul, inv_mul_cancel₀ hn'.ne]] at h1
    have h2 := o2 k1 h1 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rw [smul_smul, ← add_smul] at h2
    norm_num at h2; exact r0 h2
  obtain ⟨s, hs, hsd⟩ := root_ex (deg χ m) (deg_ne χ) hk0
  refine ⟨s, hs, inj_clos hQ hC hZ (subset_closure hz) (subset_closure (cell_smul hQ hZ hs hp)) ?_⟩
  rw [q_smul hQ, hsd, val z hz, val p hp, ← hv, ← hv', hk]
  funext j; simp [rc]

include ho in
theorem ray_clos {p z : B → ℂ} (hp : p ≠ 0) (hz : z ∈ closure {z | ∃ s : ℝ, 0 < s ∧ z = (s : ℂ) • p}) : ∃ s : ℝ, 0 ≤ s ∧ z = (s : ℂ) • p := by
  have hF : IsClosed {w : ℂ | w.im = 0 ∧ 0 ≤ w.re} := (isClosed_eq Complex.continuous_im continuous_const).inter (isClosed_le continuous_const Complex.continuous_re)
  have h1 : z o / p o ∈ closure {w : ℂ | w.im = 0 ∧ 0 ≤ w.re} := map_mem_closure (f := fun z : B → ℂ => z o / p o) (by fun_prop) hz (by
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    rw [Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (ne1 ho hp)]
    exact ⟨Complex.ofReal_im s, hs.le⟩)
  rw [hF.closure_eq] at h1
  refine ⟨(z o / p o).re, h1.2, ?_⟩
  rw [show (((z o / p o).re : ℝ) : ℂ) = z o / p o from Complex.ext (by simp) (by simp [h1.1])]
  exact dim1 ho hp

include ho in
/-- each nonzero point is regular -/
theorem rg1 (hK : CHAMBER cs χ m Q) : ∃ z0 ∈ Cham M, z0 ≠ 0 ∧ ∀ z : B → ℂ, z ≠ 0 → z ∈ Rg cs := by
  obtain ⟨⟨z0, h0, he⟩, -⟩ := hK
  have h1 : z0 ∈ Cham M := by rw [he]; exact mem_connectedComponentIn h0
  have h2 : z0 ≠ 0 := by
    rintro rfl
    obtain ⟨v, e, h⟩ := h1
    have := h o; rw [← e, map_zero] at this; simp at this
  refine ⟨z0, h1, h2, fun z hz u hu => ?_⟩
  rw [dim1 (z := z) ho h2, map_smul, smul_eq_mul]
  exact mul_ne_zero (div_ne_zero (ne1 ho hz) (ne1 ho h2)) (h0.1 u hu)

theorem cv_ne {u : B →₀ ℝ} (h : u ≠ 0) : cv u ≠ 0 := fun h0 => h (Finsupp.ext fun i => by have := congrFun h0 i; simpa [cv] using this)

include hM hm in
/-- the point `r_1(v)` of a vertex -/
theorem vtx1 (he : Even m) (hQ : IsQ cs χ m Q) {v : Vx B} (hv : v ∈ Vtx χ st m) : r1 cs χ m v ≠ 0 ∧ ∀ i, (Q (r1 cs χ m v) i).im = 0 := by
  obtain ⟨a, g, ha, rfl⟩ := hv
  have h0 : ρ cs g (lv χ a) ≠ 0 := by
    unfold lv; intro h
    refine om_ne (cs := cs) a.2 ?_
    rw [← rho_inv cs (Fw χ a.1) (ω a.2), ← rho_inv cs g (ρ cs (Fw χ a.1) (ω a.2)), h, map_zero, map_zero]
  obtain ⟨t, ht, h⟩ := rayq (st := st) χ hm he hQ ha g
  refine ⟨by rw [r1_cl]; exact smul_ne_zero (Complex.exp_ne_zero _) (cv_ne h0), fun i => ?_⟩
  rw [h, Pi.smul_apply, smul_eq_mul, Complex.im_ofReal_mul]; simp [cv]

include hM hm hst in
/-- each vertex is in a facet -/
theorem vtx_fac {v : Vx B} (hv : v ∈ Vtx χ st m) : ∃ C y f A, Fct χ st m C y f A ∧ v ∈ A := by
  obtain ⟨a, g, ha, rfl⟩ := hv
  have hpc : IsPC χ st m {b | SL χ st m a b} := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨k, rfl⟩; exact sh_pl' hM χ hst ha k
    · rintro b hb k; exact SL_trans hM χ hst hb ⟨k, rfl⟩
    · intro b hb c hc h; exact absurd (SL_trans hM χ hst (SL_symm hM χ hst hb) hc) h
  obtain ⟨D, h1, h2⟩ := cl_ext hM χ hm hst hpc
  have h3 : a ∈ D := h1 (SL_refl χ a)
  obtain ⟨y, f, h4, h5⟩ := fct_ex hM χ hm hst h2 g a.1
  refine ⟨D, y, f, _, h4, (h4.vec _).2 ⟨a, h3, ?_⟩⟩
  have hLL := LL_ge hM χ hm
  rw [h4.el a.1 a ((mem_Wn χ).2 ⟨h3, le_rfl, by omega⟩), h5]

include ho in
theorem sgn1 (a : ℤ × B) {ε : ℝ} (h : ε = 1 ∨ ε = -1) : ∃ g : W, ρ cs g (lv χ a) = ε • ω o := by
  obtain ⟨t, j⟩ := a
  obtain rfl := ho j
  unfold lv
  rcases h with rfl | rfl
  · exact ⟨(Fw χ t)⁻¹, by rw [one_smul]; exact rho_inv cs _ _⟩
  · refine ⟨cs.simple j * (Fw χ t)⁻¹, ?_⟩
    rw [rho_mul, rho_inv, F16.Glue.geometricRepresentation_simple_apply, gf_om (cs := cs), if_pos rfl]
    have h1 : ω j = (ω j j) • (simpleRoot j : B →₀ ℝ) := Finsupp.ext fun i => by rw [ho i]; simp [simpleRoot]
    have h2 := gf_om (cs := cs) j j
    rw [h1, map_smul, F16.Glue.geometricForm_simpleRoot_self, if_pos rfl, smul_eq_mul, mul_one] at h2
    rw [h1, h2]; module

/-- the cell of a vertex in rank one -/
noncomputable def Zv (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Q : (B → ℂ) → B → ℂ) (v : Vx B) : Set (B → ℂ) := connectedComponentIn (Xr cs Q) (r1 cs χ m v)

include hM hm hst ho in
/-- **E10 in rank one** -/
theorem facecell1 (he : Even m) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hN : NOLINE cs Q) (hK : CHAMBER cs χ m Q) : FACECELL cs χ st m Q := by
  have := hM.1
  obtain ⟨z0, hz0, z00, hrg⟩ := rg1 χ ho hK
  have h2 := ord2 (cs := cs) χ ho
  have hd := deg_ne (m := m) χ
  have hx1 : ∀ v ∈ Vtx χ st m, r1 cs χ m v ∈ Xr cs Q := fun v hv => ⟨hrg _ (vtx1 hM χ hm he hQ hv).1, (vtx1 hM χ hm he hQ hv).2⟩
  have hZ : ∀ v ∈ Vtx χ st m, IsCell cs Q (Zv cs χ m Q v) := fun v hv => ⟨_, hx1 v hv, rfl⟩
  have hin : ∀ v ∈ Vtx χ st m, r1 cs χ m v ∈ Zv cs χ m Q v := fun v hv => mem_connectedComponentIn (hx1 v hv)
  have hray : ∀ v ∈ Vtx χ st m, Zv cs χ m Q v = {z | ∃ s : ℝ, 0 < s ∧ z = (s : ℂ) • r1 cs χ m v} := fun v hv => ray_cell χ ho hQ hC hN (hZ v hv) (hin v hv)
  have hone : ∀ {C y f A x}, Fct χ st m C y f A → Enu χ st m C x → cl χ st m (x o) (y (x o)) ∈ Vtx χ st m ∧ ∀ v, v ∈ A ↔ v = cl χ st m (x o) (y (x o)) := fun {C y f A x} h hx => by
    refine ⟨(val_vtx hM χ hm he hQ h (hx.1 o)).1, fun v => ?_⟩
    rw [vert_rng hM χ hst h hx]
    exact ⟨fun ⟨i, hi⟩ => by rw [← hi, ho i], fun e => ⟨o, e.symm⟩⟩
  have hfcs : ∀ {C y f A}, Fct χ st m C y f A → A ∈ Fcs χ st m := fun h => (TUBE.over_fcs hM χ hm hst).1 ⟨_, (TUBE.over_iff hM χ hm hst).2 ⟨_, _, h⟩⟩
  have hdata : ∀ A ∈ Fcs χ st m, ∃ C y f x, Fct χ st m C y f A ∧ Enu χ st m C x := fun A hA => by
    obtain ⟨C, y, f, h⟩ := fcs_ex hM χ hm hst hA
    obtain ⟨x, hx⟩ := enu_ex hM χ hm hst h.clu
    exact ⟨C, y, f, x, h, hx⟩
  have hsing : ∀ A ∈ Fcs χ st m, ∃ v ∈ Vtx χ st m, ∀ u, u ∈ A ↔ u = v := fun A hA => by
    obtain ⟨C, y, f, x, h, hx⟩ := hdata A hA
    exact ⟨_, (hone h hx).1, (hone h hx).2⟩
  set cel : Set (Vx B) → Set (B → ℂ) := fun A => if h : A.Nonempty then Zv cs χ m Q h.choose else ∅ with hdef
  have hcel : ∀ A ∈ Fcs χ st m, ∀ v ∈ A, cel A = Zv cs χ m Q v := fun A hA v hv => by
    have hn : A.Nonempty := ⟨v, hv⟩
    obtain ⟨u, -, hu⟩ := hsing A hA
    simp only [hdef, dif_pos hn]
    rw [(hu _).1 hn.choose_spec, (hu _).1 hv]
  have hclo : ∀ v ∈ Vtx χ st m, ∀ u ∈ Vtx χ st m, r1 cs χ m u ∈ closure (Zv cs χ m Q v) → u = v := fun v hv u hu h => by
    rw [hray v hv] at h
    obtain ⟨s, hs, e⟩ := ray_clos ho (vtx1 hM χ hm he hQ hv).1 h
    have hs' : 0 < s := lt_of_le_of_ne hs fun h0 => (vtx1 hM χ hm he hQ hu).1 (by rw [e, ← h0, Complex.ofReal_zero, zero_smul])
    exact r1_inj hM χ hm he hst hu hv hs' e
  have honto : ∀ Z, IsCell cs Q Z → ∃ v ∈ Vtx χ st m, Z = Zv cs χ m Q v := fun Z hZ' => by
    obtain ⟨p, hp⟩ : Z.Nonempty := by obtain ⟨z, hz, rfl⟩ := hZ'; exact ⟨z, mem_connectedComponentIn hz⟩
    have hp0 := cell_ne χ ho hQ hC hN hZ' hp
    have hom0 : cv (ω o) ≠ 0 := cv_ne (om_ne (cs := cs) o)
    obtain ⟨w, hw⟩ : ∃ w : ℂ, p = w • cv (ω o) := ⟨_, dim1 ho hom0⟩
    have hw0 : w ≠ 0 := by rintro rfl; exact hp0 (by rw [hw, zero_smul])
    obtain ⟨q, hq⟩ := he
    have hdq : deg χ m = 2 * q + 1 := by unfold deg; rw [h2]; omega
    obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℝ) * Real.pi = (deg χ m : ℝ) * w.arg := by
      refine Real.sin_eq_zero_iff.1 ?_
      obtain ⟨c, hc, h3⟩ := q_om χ hQ o
      have hc0 : c ≠ 0 := fun h => by rw [h, mul_zero] at hc; exact lt_irrefl _ hc
      have h4 := (cell_sub hZ' hp).2 o
      rw [hw, hQ.hom, h3, smul_smul, Pi.smul_apply, smul_eq_mul, show cv (ω o) o = (((ω o) o : ℝ) : ℂ) from rfl, mul_assoc, ← Complex.ofReal_mul, Complex.im_mul_ofReal] at h4
      have h5 : (ω o) o ≠ 0 := fun h => ne1 ho hom0 (by show (((ω o) o : ℝ) : ℂ) = 0; rw [h]; simp)
      have h6 := (mul_eq_zero.1 h4).resolve_right (mul_ne_zero hc0 h5)
      have h7 : w ^ deg χ m = ((‖w‖ ^ deg χ m : ℝ) : ℂ) * Complex.exp (((deg χ m : ℝ) * w.arg : ℝ) * Complex.I) := by
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
        rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
      rw [h7, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h6
      exact (mul_eq_zero.1 h6).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.2 hw0))
    set j : ℤ := if χ.colour o = true then 1 else 0 with hj
    set t : ℤ := -2 * n + (2 * q + 1) * j with ht
    have hpl : IsPl χ (t, o) := by
      unfold IsPl
      dsimp only
      cases hc : χ.colour o
      · rw [hj, hc] at ht; simp at ht; rw [ht]; symm; rw [decide_eq_false_iff_not]; omega
      · rw [hj, hc] at ht; simp at ht; rw [ht]; symm; rw [decide_eq_true_iff]; omega
    set k : ℤ := q * j - n with hk
    have hsg : ((-1 : ℝ) ^ k = 1 ∨ (-1 : ℝ) ^ k = -1) := by
      rcases Int.even_or_odd k with h | h
      · exact Or.inl h.neg_one_zpow
      · exact Or.inr h.neg_one_zpow
    obtain ⟨g, hg⟩ := sgn1 (cs := cs) χ ho (t, o) hsg
    refine ⟨cl χ st m (t, o) (ρ cs g (lv χ (t, o))), ⟨_, g, hpl, rfl⟩, ?_⟩
    set v := cl χ st m (t, o) (ρ cs g (lv χ (t, o))) with hv
    have hvV : v ∈ Vtx χ st m := ⟨_, g, hpl, rfl⟩
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hpv : p = ((‖w‖ : ℝ) : ℂ) • r1 cs χ m v := by
      rw [hv, r1_cl, hg, cv_smul', smul_smul, smul_smul, hw]
      congr 1
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
      rw [mul_assoc]
      congr 1
      have hdR : ((2 : ℝ) * q + 1) ≠ 0 := by positivity
      have h3 : w.arg = n * Real.pi / (2 * q + 1) := by
        rw [hdq] at hn; push_cast at hn; rw [hn]; field_simp
      have h4 : Real.pi * ((m : ℝ) * (t : ℝ)) / ((m : ℝ) * (χ.order : ℝ) + 2) = w.arg + (k : ℝ) * Real.pi := by
        rw [h3, h2, hq, ht, hk]; push_cast; field_simp; ring
      dsimp only
      rw [h4]; push_cast
      rw [add_mul, Complex.exp_add, mul_assoc (k : ℂ) (Real.pi : ℂ) Complex.I, Complex.exp_int_mul, Complex.exp_pi_mul_I]
      rcases Int.even_or_odd k with h | h <;> simp [h.neg_one_zpow]
    have h8 : r1 cs χ m v ∈ Z := by
      have := cell_smul hQ hZ' (inv_pos.2 hwn) hp
      rwa [hpv, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hwn.ne', Complex.ofReal_one, one_smul] at this
    rw [hray v hvV]; exact ray_cell χ ho hQ hC hN hZ' h8
  have hcell : ∀ A ∈ Fcs χ st m, IsCell cs Q (cel A) := fun A hA => by
    obtain ⟨v, hv, h⟩ := hsing A hA
    rw [hcel A hA v ((h v).2 rfl)]; exact hZ v hv
  refine ⟨cel, ⟨hcell, fun A hA A' hA' h => ?_, fun Z hZ' => ?_⟩, fun C y f A x h hx => ?_, fun A hA v hv => ?_, fun s A hA => ?_, fun C y f A x h hx k A' v' c hw η hη => ?_⟩
  · obtain ⟨v, hv, e⟩ := hsing A hA
    obtain ⟨v', hv', e'⟩ := hsing A' hA'
    rw [hcel A hA v ((e v).2 rfl), hcel A' hA' v' ((e' v').2 rfl)] at h
    have : v = v' := hclo v' hv' v hv (by rw [← h]; exact subset_closure (hin v hv))
    ext u; rw [e, e', this]
  · obtain ⟨v, hv, e⟩ := honto Z hZ'
    obtain ⟨C, y, f, A, h, hvA⟩ := vtx_fac hM χ hm hst hv
    exact ⟨A, hfcs h, by rw [hcel A (hfcs h) v hvA, e]⟩
  · obtain ⟨hv, e⟩ := hone h hx
    obtain ⟨-, t, ht, hQt⟩ := val_vtx hM χ hm he hQ h (hx.1 o)
    rw [hcel A (hfcs h) _ ((e _).2 rfl), hray _ hv]
    ext u
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, h3⟩
      refine ⟨fun _ => s ^ deg χ m * t, fun _ => by positivity, rc_inj ?_⟩
      rw [← h3, q_smul hQ, hQt, smul_smul, ← Complex.ofReal_mul]
      funext j; rw [Pi.smul_apply]; simp only [rc]; rw [sum1 ho]; simp [cv]
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨s, hs, hsd⟩ := root_ex (deg χ m) hd (div_pos (hc o) ht)
      refine ⟨_, ⟨s, hs, rfl⟩, ?_⟩
      rw [q_smul hQ, hQt, hsd, smul_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ ht.ne']
      funext j; rw [Pi.smul_apply]; simp only [rc]; rw [sum1 ho]; simp [cv]
  · obtain ⟨u, hu, e⟩ := hsing A hA
    rw [hcel A hA u ((e u).2 rfl), e]
    exact ⟨fun h => hclo u hu v hv h, fun h => by rw [h]; exact subset_closure (hin u hu)⟩
  · have hF : A ∈ Fcs χ st m := (TUBE.over_fcs hM χ hm hst).1 ⟨_, hA⟩
    obtain ⟨u, hu, e⟩ := hsing A hF
    refine ⟨1, r1 cs χ m u o / z0 o, div_ne_zero (ne1 ho (vtx1 hM χ hm he hQ hu).1) (ne1 ho z00), ?_⟩
    rw [hcel A hF u ((e u).2 rfl), hray u hu, ray_cell χ ho hQ hC hN hK.1 hz0]
    have h1 : ∀ z : B → ℂ, wC cs 1 z = z := fun z => by
      rw [dim1 (z := z) ho z00, wC_smul]
      obtain ⟨v0, hv0, -⟩ := hz0
      congr 1
      rw [hv0, show rc v0 = cv (Finsupp.equivFunOnFinite.symm v0) from rfl, wC_cv, rho_one]
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_image, h1]
    have h3 := dim1 (z := r1 cs χ m u) ho z00
    constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨_, ⟨s, hs, rfl⟩, by rw [smul_comm, ← h3]⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, by rw [smul_comm, ← h3]⟩
  · obtain ⟨hv, e⟩ := hone h hx
    obtain rfl := ho k
    obtain ⟨-, t, ht, hQt⟩ := val_vtx hM χ hm he hQ h (hx.1 k)
    obtain ⟨C₁, C₁', b₁, b₁', c₁, y₁, y₁', f₁, f₁', hW⟩ := TUBE.wd_of hM χ hm hst hw
    have hF := hfcs h
    have hF' := hfcs hW.fa'
    have w2 := (TUBE.wc_facts hM χ hm hst hW.wc).2.1
    have hLL := LL_ge hM χ hm
    have hvA' : v' ∈ A' := (hW.fa'.vec _).2 ⟨_, w2, hW.hv'⟩
    have hv' : v' ∈ Vtx χ st m := by rw [hW.hv']; exact (val_vtx hM χ hm he hQ hW.fa' w2).1
    have hbt : b₁'.1 = b₁.1 + 2 := by have := hW.wc.nx.lo; have := hW.wc.nx.hi; rw [h2] at this; push_cast at this; omega
    have hyy : y₁' b₁' = -y₁ b₁ := by
      have g1 := hW.fa.el b₁.1 b₁ ((mem_Wn χ).2 ⟨hW.wc.mem, by omega, by omega⟩)
      have g2 := hW.fa'.el b₁.1 b₁' ((mem_Wn χ).2 ⟨w2, by omega, by have := hW.wc.nx.hi; omega⟩)
      have g3 : y₁ b₁ + y₁' b₁' = 0 := by
        rw [g1, g2, hW.el, ← map_add, hW.wc.lr, map_sum]
        refine Finset.sum_eq_zero fun q hq => ?_
        have hq' := ((mem_Wn χ).1 hq).1
        obtain ⟨x₁, hx₁⟩ := enu_ex hM χ hm hst hW.fa.clu
        obtain ⟨i, hi, -⟩ := hx₁.2 b₁ hW.wc.mem
        obtain ⟨i', hi', -⟩ := hx₁.2 q hq'.1
        rw [ho i] at hi; rw [ho i'] at hi'
        exact absurd (SL_trans hM χ hst (SL_symm hM χ hst hi) hi') hq'.2
      exact (neg_eq_of_add_eq_zero_right g3).symm
    obtain ⟨q, hq⟩ := id he
    have hdq : deg χ m = 2 * q + 1 := by unfold deg; rw [h2]; omega
    have hnext : r1 cs χ m v' = Complex.exp (-((Real.pi : ℂ) / (deg χ m : ℂ)) * Complex.I) • r1 cs χ m (cl χ st m (x k) (y (x k))) := by
      rw [hW.hv, hW.hv', r1_cl, r1_cl, hyy, show cv (-y₁ b₁) = (-1 : ℂ) • cv (y₁ b₁) by funext i; simp [cv], smul_smul, smul_smul, ← Complex.exp_add]
      congr 1
      rw [mul_neg_one, ← Complex.exp_add_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨1, ?_⟩
      rw [hbt, h2, hdq, hq]
      have hdC : ((2 : ℂ) * q + 1) ≠ 0 := by exact_mod_cast (by positivity : 2 * q + 1 ≠ 0)
      push_cast
      rw [show ((q : ℂ) + q) * 2 + 2 = 2 * (2 * q + 1) by ring]
      have hI : ((2 : ℂ) * q + 1) * ((2 : ℂ) * q + 1)⁻¹ = 1 := mul_inv_cancel₀ hdC
      simp only [div_eq_mul_inv, mul_inv]
      linear_combination (Real.pi * Complex.I) * hI
    set u := cl χ st m (x k) (y (x k)) with hu
    have hη0 : η = 0 := by
      obtain ⟨c', -, h3, rfl⟩ := hη
      funext j; rw [sum1 ho, h3]; simp
    rw [hcel A hF u ((e u).2 rfl), hcel A' hF' v' hvA', hη0]
    have hdC : (deg χ m : ℂ) ≠ 0 := by exact_mod_cast hd
    refine ⟨1, fun a θ => (((a / t) ^ ((deg χ m : ℝ)⁻¹) : ℝ) : ℂ) • (Complex.exp (-((θ : ℂ) / (deg χ m : ℂ)) * Complex.I) • r1 cs χ m u), one_pos, ?_, fun a ha => ?_⟩
    · refine Continuous.continuousOn ?_
      have h3 : Continuous fun p : ℝ × ℝ => (p.1 / t) ^ ((deg χ m : ℝ)⁻¹) := (continuous_fst.div_const t).rpow_const fun _ => Or.inr (by positivity)
      have h4 : Continuous fun p : ℝ × ℝ => Complex.exp (-((p.2 : ℂ) / (deg χ m : ℂ)) * Complex.I) := by fun_prop
      exact (Complex.continuous_ofReal.comp h3).smul (h4.smul continuous_const)
    · have hat : 0 < a / t := div_pos ha.1 ht
      have hs : 0 < (a / t) ^ ((deg χ m : ℝ)⁻¹) := Real.rpow_pos_of_pos hat _
      have hsd : ((a / t) ^ ((deg χ m : ℝ)⁻¹)) ^ deg χ m = a / t := Real.rpow_inv_natCast_pow hat.le hd
      refine ⟨?_, ?_, fun θ hθ => ⟨hrg _ (smul_ne_zero (by exact_mod_cast hs.ne') (smul_ne_zero (Complex.exp_ne_zero _) (vtx1 hM χ hm he hQ hv).1)), ?_⟩⟩
      · simp only [Complex.ofReal_zero, zero_div, neg_zero, zero_mul, Complex.exp_zero, one_smul]
        exact cell_smul hQ (hZ u hv) hs (hin u hv)
      · dsimp only
        rw [← hnext]; exact cell_smul hQ (hZ v' hv') hs (hin v' hv')
      · dsimp only
        rw [q_smul hQ, hsd, hQ.hom, hQt, ← Complex.exp_nat_mul, smul_smul, smul_smul]
        have h5 : (deg χ m : ℂ) * (-((θ : ℂ) / (deg χ m : ℂ)) * Complex.I) = -(θ * Complex.I) := by field_simp
        have h6 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
        rw [h5]
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rc, cv, Pi.zero_apply, Complex.ofReal_zero, zero_add]
        push_cast; field_simp

end Rk1

/-- **E10** -/
theorem unitProof_FACECELL : UNIT_FACECELL := by
  intro B W _ _ M _ _ cs hM χ m hm he st hst Q hQ
  refine ⟨fun h1 hC hN hK => ?_, fun h2 hC _ hO lam hL hag => facecell2 hM χ hm hst he h2 hQ hC hO hL hag⟩
  obtain ⟨o, ho⟩ := Fintype.card_eq_one_iff.1 h1
  exact facecell1 hM χ hm hst ho he hQ hC hN hK

end EVEN

end
