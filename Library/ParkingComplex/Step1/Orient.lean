/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Defs

@[expose] public section

/-!
# A homology sphere has an orientation

HAND PROOF. Let `Δ` be a homology `d`-sphere. Its `d`-cycles are the multiples of one cycle `γ ≠ 0`.
The claim is `γ(F) = ±1` for each facet `F`; the proof is an induction on `d` (`gen_nat`).

If `|γ|` has the same value `a` on all facets, then `γ = a · sign γ`, and `a ≠ 0`, so `sign γ` is
also a cycle and thus a multiple of `γ`; so `a = 1` (`final_step`). This settles `d = -1`.

For `d = 0`: `Δ` has two different points `x, y`, as `γ ≠ 0` has the sum `0`. The cycle `[x] - [y]`
is a multiple of `γ` and has the value `1` at `x`, so `γ(x) = ±1` (`case_zero`).

For `d ≥ 1`: at a vertex `v` the restriction of `γ` to the facets that contain `v` is, up to signs,
a cycle of the link of `v`, which is a homology `(d-1)`-sphere. By induction it is a multiple of a
cycle with the values `±1`, so `|γ|` is constant on the facets that contain `v` (`vertex_const`).
Let `U` be the set of the vertices such that `|γ|` has the value `|γ(F₀)|` on all facets through the
vertex. Each face that meets `U` is in `U`. As `H~_0(Δ) = 0`, a set of vertices with this property
that contains a vertex contains all vertices: if `u ∈ U` and `w ∉ U`, then `[u] - [w] = ∂y`, and the
part of `y` in `U` has the boundary `[u]`, whose sum is `1`, but a boundary has the sum `0`
(`no_split`). So `|γ|` is constant and `final_step` applies.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F1.Orient

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type*} [LinearOrder V] [Fintype V]

omit [LinearOrder V] [Fintype V] in
theorem mem_supp_iff {K : Finset (Finset V)} {c : Finset V → ℤ} :
    c ∈ supp K ↔ ∀ s, s ∉ K → c s = 0 := Iff.rfl

omit [LinearOrder V] [Fintype V] in
theorem mem_gradeC_iff {n : ℤ} {c : Finset V → ℤ} :
    c ∈ gradeC V n ↔ ∀ s : Finset V, (s.card : ℤ) ≠ n + 1 → c s = 0 := Iff.rfl

theorem gbd_apply (c : Finset V → ℤ) (t : Finset V) :
    gbd c t = ∑ v ∈ tᶜ, sign (insert v t) v * c (insert v t) := rfl

/-- The augmentation: `(gbd c) ∅ = ∑_v c {v}`. -/
theorem gbd_empty (c : Finset V → ℤ) : gbd c ∅ = ∑ v, c {v} := by
  simp [gbd_apply, sign, Finset.filter_singleton]

/-- The `0`-chain `[u] - [w]`. -/
def pairChain (u w : V) : Finset V → ℤ :=
  fun s => (if s = {u} then 1 else 0) - (if s = {w} then 1 else 0)

omit [Fintype V] in
theorem pairChain_mem {Δ : Finset (Finset V)} {u w : V} (hu : {u} ∈ Δ) (hw : {w} ∈ Δ) :
    pairChain u w ∈ supp Δ ⊓ gradeC V 0 := by
  refine Submodule.mem_inf.2 ⟨mem_supp_iff.2 fun s hs => ?_, mem_gradeC_iff.2 fun s hs => ?_⟩
  · have h1 : s ≠ {u} := fun h => hs (h ▸ hu)
    have h2 : s ≠ {w} := fun h => hs (h ▸ hw)
    simp [pairChain, h1, h2]
  · have h1 : s ≠ {u} := by rintro rfl; simp at hs
    have h2 : s ≠ {w} := by rintro rfl; simp at hs
    simp [pairChain, h1, h2]

theorem gbd_pairChain (hC : ChainFacts V) (u w : V) : gbd (pairChain u w) = 0 := by
  have hg : pairChain u w ∈ gradeC V (-1 + 1) := by
    refine mem_gradeC_iff.2 fun s hs => ?_
    have h1 : s ≠ {u} := by rintro rfl; simp at hs
    have h2 : s ≠ {w} := by rintro rfl; simp at hs
    simp [pairChain, h1, h2]
  have hg' := mem_gradeC_iff.1 (hC.gbd_grade (-1) _ hg)
  funext t
  by_cases ht : t = ∅
  · subst ht
    rw [gbd_empty]
    simp [pairChain]
  · show gbd (pairChain u w) t = 0
    apply hg' t
    have : t.card ≠ 0 := by rwa [Ne, Finset.card_eq_zero]
    omega

/-- The restriction of a chain to the faces contained in `U`. -/
def restr (U : Finset V) (y : Finset V → ℤ) : Finset V → ℤ :=
  fun s => if s ⊆ U then y s else 0

theorem gbd_restr_singleton {Δ : Finset (Finset V)} {U : Finset V}
    (hU : ∀ s ∈ Δ, ∀ x ∈ s, x ∈ U → s ⊆ U) {y : Finset V → ℤ} (hy : y ∈ supp Δ) (v : V) :
    gbd (restr U y) {v} = if v ∈ U then gbd y {v} else 0 := by
  rw [gbd_apply, gbd_apply]
  have hvmem : ∀ x : V, v ∈ insert x ({v} : Finset V) :=
    fun x => Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  split_ifs with hv
  · refine Finset.sum_congr rfl (fun x _ => ?_)
    congr 1
    unfold restr
    split_ifs with hs
    · rfl
    · by_cases hmem : insert x {v} ∈ Δ
      · exact absurd (hU _ hmem v (hvmem x) hv) hs
      · exact (mem_supp_iff.1 hy _ hmem).symm
  · refine Finset.sum_eq_zero (fun x _ => ?_)
    have : ¬ insert x {v} ⊆ U := fun h => hv (h (hvmem x))
    simp [restr, this]

/-- If every `0`-cycle of `Δ` bounds, no set `U` of vertices that is a union of components (every face
meeting `U` lies in `U`) can contain one vertex of `Δ` and miss another. -/
theorem no_split (hC : ChainFacts V) {Δ : Finset (Finset V)}
    (h0 : ∀ z ∈ supp Δ ⊓ gradeC V 0, gbd z = 0 → ∃ y ∈ supp Δ ⊓ gradeC V (0 + 1), gbd y = z)
    (U : Finset V) (hU : ∀ s ∈ Δ, ∀ x ∈ s, x ∈ U → s ⊆ U)
    {u w : V} (hu : {u} ∈ Δ) (hw : {w} ∈ Δ) (huU : u ∈ U) (hwU : w ∉ U) : False := by
  obtain ⟨y, hy, hyz⟩ := h0 _ (pairChain_mem hu hw) (gbd_pairChain hC u w)
  have hyΔ : y ∈ supp Δ := (Submodule.mem_inf.1 hy).1
  have hpt : ∀ v, gbd (restr U y) {v} = if v = u then 1 else 0 := by
    intro v
    rw [gbd_restr_singleton hU hyΔ v, hyz]
    by_cases hvU : v ∈ U
    · have hvw : v ≠ w := fun h => hwU (h ▸ hvU)
      rw [ite_eq_left hvU]
      simp [pairChain, hvw]
    · have hvu : v ≠ u := fun h => hvU (h ▸ huU)
      rw [ite_eq_right hvU, ite_eq_right hvu]
  have hsum1 : ∑ v, gbd (restr U y) {v} = 1 := by
    simp only [hpt]
    simp
  have hsum0 : ∑ v, gbd (restr U y) {v} = 0 := by
    have := gbd_empty (gbd (restr U y))
    rw [hC.gbd_gbd] at this
    exact this.symm
  rw [hsum0] at hsum1
  exact zero_ne_one hsum1

/-- If a nonzero generator `γ` of the `d`-cycles has the same absolute value `a` on every face with
`d + 1` vertices, then `a = 1`: `γ = a • sign γ`, and `sign γ` is a cycle, hence a multiple of `γ`. -/
theorem final_step {Δ : Finset (Finset V)} {d : ℤ} {γ : Finset V → ℤ}
    (hγ : γ ∈ supp Δ ⊓ gradeC V d) (hγc : gbd γ = 0) (hγ0 : γ ≠ 0)
    (hgen : ∀ z ∈ supp Δ ⊓ gradeC V d, gbd z = 0 → ∃ c : ℤ, z = c • γ)
    (a : ℕ) (ha : ∀ F ∈ Δ, (F.card : ℤ) = d + 1 → (γ F).natAbs = a) :
    ∀ F ∈ Δ, (F.card : ℤ) = d + 1 → γ F = 1 ∨ γ F = -1 := by
  obtain ⟨hγs, hγg⟩ := Submodule.mem_inf.1 hγ
  have hγs' := mem_supp_iff.1 hγs
  have hγg' := mem_gradeC_iff.1 hγg
  have hdec : γ = (a : ℤ) • (fun s => Int.sign (γ s)) := by
    funext s
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases h0 : γ s = 0
    · simp [h0]
    · have hsΔ : s ∈ Δ := by
        by_contra h
        exact h0 (hγs' s h)
      have hsc : (s.card : ℤ) = d + 1 := by
        by_contra h
        exact h0 (hγg' s h)
      rw [← ha s hsΔ hsc, mul_comm]
      exact (Int.sign_mul_natAbs (γ s)).symm
  have ha0 : (a : ℤ) ≠ 0 := by
    intro h
    apply hγ0
    rw [hdec, h, zero_smul]
  have hζm : (fun s => Int.sign (γ s)) ∈ supp Δ ⊓ gradeC V d := by
    refine Submodule.mem_inf.2 ⟨mem_supp_iff.2 fun s hs => ?_, mem_gradeC_iff.2 fun s hs => ?_⟩
    · simp [hγs' s hs]
    · simp [hγg' s hs]
  have hζc : gbd (fun s => Int.sign (γ s)) = 0 := by
    have h1 : (a : ℤ) • gbd (fun s => Int.sign (γ s)) = 0 := by
      rw [← map_smul, ← hdec, hγc]
    exact (smul_eq_zero.1 h1).resolve_left ha0
  obtain ⟨m, hm⟩ := hgen _ hζm hζc
  have ham : (a : ℤ) * m = 1 := by
    have h1 : ((a : ℤ) * m - 1) • γ = 0 := by
      rw [sub_smul, mul_smul, ← hm, ← hdec, one_smul, sub_self]
    have := (smul_eq_zero.1 h1).resolve_right hγ0
    exact sub_eq_zero.1 this
  have ha1 : (a : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg a) ham
  intro F hF hFc
  have hn : (γ F).natAbs = 1 := by
    rw [ha F hF hFc]
    exact_mod_cast ha1
  rcases Int.natAbs_eq_iff.1 hn with h | h
  · left; simpa using h
  · right; simpa using h

theorem case_zero (hC : ChainFacts V) {Δ : Finset (Finset V)} {γ : Finset V → ℤ}
    (hγ : γ ∈ supp Δ ⊓ gradeC V 0) (hγc : gbd γ = 0) (hγ0 : γ ≠ 0)
    (hgen : ∀ z ∈ supp Δ ⊓ gradeC V 0, gbd z = 0 → ∃ c : ℤ, z = c • γ) :
    ∀ F ∈ Δ, (F.card : ℤ) = 0 + 1 → γ F = 1 ∨ γ F = -1 := by
  intro F hF hFc
  obtain ⟨x, rfl⟩ : ∃ x, F = {x} := Finset.card_eq_one.1 (by omega)
  obtain ⟨hγs, hγg⟩ := Submodule.mem_inf.1 hγ
  have hγs' := mem_supp_iff.1 hγs
  have hγg' := mem_gradeC_iff.1 hγg
  have hsecond : ∃ y, y ≠ x ∧ {y} ∈ Δ := by
    by_contra hno
    push Not at hno
    apply hγ0
    have hγx : γ {x} = 0 := by
      have h := gbd_empty γ
      have hs : ∑ v, γ {v} = γ {x} :=
        Finset.sum_eq_single x (fun b _ hb => hγs' _ (hno b hb))
          (fun h => absurd (Finset.mem_univ x) h)
      rw [hs, hγc] at h
      exact h.symm
    funext s
    by_cases hs : (s.card : ℤ) = 0 + 1
    · obtain ⟨y, rfl⟩ : ∃ y, s = {y} := Finset.card_eq_one.1 (by omega)
      by_cases hyx : y = x
      · subst hyx
        exact hγx
      · exact hγs' _ (hno y hyx)
    · exact hγg' s hs
  obtain ⟨y, hyx, hy⟩ := hsecond
  obtain ⟨c, hc⟩ := hgen (pairChain x y) (pairChain_mem hF hy) (gbd_pairChain hC x y)
  have h1 : pairChain x y {x} = 1 := by
    simp [pairChain, Ne.symm hyx]
  rw [hc] at h1
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  have h2 : γ {x} * c = 1 := by
    rw [mul_comm]
    exact h1
  exact Int.eq_one_or_neg_one_of_mul_eq_one h2

/-- The induction hypothesis in the form used at the links of vertices. -/
def IHat (d : ℤ) : Prop :=
  ∀ (Δ' : Finset (Finset V)), IsHomologySphere Δ' (d - 1) → ∀ γ' : Finset V → ℤ,
    γ' ∈ supp Δ' ⊓ gradeC V (d - 1) → gbd γ' = 0 → γ' ≠ 0 →
    (∀ z ∈ supp Δ' ⊓ gradeC V (d - 1), gbd z = 0 → ∃ c : ℤ, z = c • γ') →
    ∀ F ∈ Δ', (F.card : ℤ) = d - 1 + 1 → γ' F = 1 ∨ γ' F = -1

/-- At a vertex `v`, `|γ|` is constant on the faces with `d + 1` vertices containing `v`: the row
`slant γ {v} {v}` is a multiple `c_v` of a `±1` generator of the top cycles of `lk v`. -/
theorem vertex_const (hC : ChainFacts V) (hB : BridgeFacts V) (hS : SphereFacts V)
    {Δ : Finset (Finset V)} {d : ℤ} (hΔ : IsHomologySphere Δ d) {γ : Finset V → ℤ}
    (hγ : γ ∈ supp Δ ⊓ gradeC V d) (hγc : gbd γ = 0) (IH : IHat (V := V) d)
    {v : V} (hv : {v} ∈ Δ) :
    ∃ c : ℕ, ∀ F ∈ Δ, (F.card : ℤ) = d + 1 → v ∈ F → (γ F).natAbs = c := by
  obtain ⟨hγs, hγg⟩ := Submodule.mem_inf.1 hγ
  have hγs' := mem_supp_iff.1 hγs
  have hγg' := mem_gradeC_iff.1 hγg
  have hL : IsHomologySphere (link Δ {v}) (d - 1) := by
    have := hS.sphere_link Δ d {v} hΔ hv
    simpa using this
  have hLc : IsComplex (link Δ {v}) := hL.1
  have hne : Nonempty (homology (link Δ {v}) (d - 1) ≃ₗ[ℤ] ℤ) := by
    have := (hL.2 ∅ hLc.1 (d - 1)).1 (by simp)
    rwa [hS.link_empty] at this
  obtain ⟨γv, hγv, hγvc, hγv0, hgenv⟩ :=
    hB.top_cyclic (link Δ {v}) (d - 1) hLc (hS.sphere_card_le _ _ hL) hne
  have hrc : gbd (slant γ {v} {v}) = 0 := congrFun (hC.slant_cycle γ {v} hγc) {v}
  have hrm : slant γ {v} {v} ∈ supp (link Δ {v}) ⊓ gradeC V (d - 1) := by
    refine Submodule.mem_inf.2 ⟨mem_supp_iff.2 fun ρ hρ => ?_, mem_gradeC_iff.2 fun ρ hρ => ?_⟩
    · unfold slant
      split_ifs with h
      · have h0 : γ ({v} ∪ ρ) = 0 := by
          apply hγs'
          intro hmem
          apply hρ
          simp only [link, Finset.mem_filter]
          refine ⟨hΔ.1.2 _ hmem _ Finset.subset_union_right, h.2.symm, ?_⟩
          rwa [Finset.union_comm]
        rw [h0, mul_zero]
      · rfl
    · unfold slant
      split_ifs with h
      · have h0 : γ ({v} ∪ ρ) = 0 := by
          apply hγg'
          rw [Finset.card_union_of_disjoint h.2, Finset.card_singleton]
          push_cast
          omega
        rw [h0, mul_zero]
      · rfl
  obtain ⟨c, hc⟩ := hgenv _ hrm hrc
  refine ⟨c.natAbs, fun F hF hFc hvF => ?_⟩
  have hdisj : Disjoint ({v} : Finset V) (F.erase v) :=
    Finset.disjoint_singleton_left.2 (Finset.notMem_erase v F)
  have hunion : {v} ∪ F.erase v = F := by
    rw [← Finset.insert_eq, Finset.insert_erase hvF]
  have hρL : F.erase v ∈ link Δ {v} := by
    simp only [link, Finset.mem_filter]
    refine ⟨hΔ.1.2 F hF _ (Finset.erase_subset v F), hdisj.symm, ?_⟩
    rw [Finset.union_comm, hunion]
    exact hF
  have hρc : ((F.erase v).card : ℤ) = d - 1 + 1 := by
    rw [Finset.card_erase_of_mem hvF]
    have : 1 ≤ F.card := Finset.card_pos.2 ⟨v, hvF⟩
    omega
  have h1 : slant γ {v} {v} (F.erase v) = theta {v} (F.erase v) * γ F := by
    unfold slant
    rw [ite_eq_left ⟨rfl, hdisj⟩, hunion]
  have h2 : slant γ {v} {v} (F.erase v) = c * γv (F.erase v) := by
    rw [hc, Pi.smul_apply, smul_eq_mul]
  have hθ : (theta {v} (F.erase v)).natAbs = 1 := by
    simp [theta, Int.natAbs_pow]
  have hγvρ : (γv (F.erase v)).natAbs = 1 := by
    rcases IH _ hL γv hγv hγvc hγv0 hgenv _ hρL hρc with h | h <;> simp [h]
  have := congrArg Int.natAbs (h1.symm.trans h2)
  rw [Int.natAbs_mul, Int.natAbs_mul, hθ, hγvρ] at this
  simpa using this

theorem step_case (hC : ChainFacts V) (hB : BridgeFacts V) (hS : SphereFacts V)
    {Δ : Finset (Finset V)} {d : ℤ} (hd : 1 ≤ d) (hΔ : IsHomologySphere Δ d) {γ : Finset V → ℤ}
    (hγ : γ ∈ supp Δ ⊓ gradeC V d) (hγc : gbd γ = 0) (hγ0 : γ ≠ 0)
    (hgen : ∀ z ∈ supp Δ ⊓ gradeC V d, gbd z = 0 → ∃ c : ℤ, z = c • γ) (IH : IHat (V := V) d) :
    ∀ F ∈ Δ, (F.card : ℤ) = d + 1 → γ F = 1 ∨ γ F = -1 := by
  classical
  have hvc : ∀ v, {v} ∈ Δ → ∃ c : ℕ, ∀ F ∈ Δ, (F.card : ℤ) = d + 1 → v ∈ F → (γ F).natAbs = c :=
    fun v hv => vertex_const hC hB hS hΔ hγ hγc IH hv
  have hsing : ∀ s ∈ Δ, ∀ x ∈ s, ({x} : Finset V) ∈ Δ :=
    fun s hs x hx => hΔ.1.2 s hs {x} (Finset.singleton_subset_iff.2 hx)
  obtain ⟨F₀, hF₀, -, hF₀c⟩ := hS.sphere_facet Δ d hΔ ∅ hΔ.1.1
  let U : Finset V := Finset.univ.filter
    (fun x => ∀ F ∈ Δ, (F.card : ℤ) = d + 1 → x ∈ F → (γ F).natAbs = (γ F₀).natAbs)
  have hU : ∀ s ∈ Δ, ∀ x ∈ s, x ∈ U → s ⊆ U := by
    intro s hs x hx hxU y hy
    obtain ⟨F, hF, hsF, hFc⟩ := hS.sphere_facet Δ d hΔ s hs
    have hFa : (γ F).natAbs = (γ F₀).natAbs := (Finset.mem_filter.1 hxU).2 F hF hFc (hsF hx)
    obtain ⟨c, hc⟩ := hvc y (hsing s hs y hy)
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun G hG hGc hyG => ?_⟩
    rw [hc G hG hGc hyG, ← hc F hF hFc (hsF hy), hFa]
  have h0 : ∀ z ∈ supp Δ ⊓ gradeC V 0, gbd z = 0 → ∃ y ∈ supp Δ ⊓ gradeC V (0 + 1), gbd y = z := by
    have hsub : Subsingleton (homology Δ 0) := by
      have := (hΔ.2 ∅ hΔ.1.1 0).2 (by simp only [Finset.card_empty, Nat.cast_zero, sub_zero]; omega)
      rwa [hS.link_empty] at this
    exact (hB.vanish_iff Δ 0 hΔ.1).1 hsub
  have hall : ∀ F ∈ Δ, (F.card : ℤ) = d + 1 → (γ F).natAbs = (γ F₀).natAbs := by
    intro F hF hFc
    by_contra hne
    obtain ⟨w, hw⟩ : F.Nonempty := by
      rw [← Finset.card_pos]
      omega
    obtain ⟨u, hu⟩ : F₀.Nonempty := by
      rw [← Finset.card_pos]
      omega
    have huU : u ∈ U := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun G hG hGc huG => ?_⟩
      obtain ⟨c, hc⟩ := hvc u (hsing F₀ hF₀ u hu)
      rw [hc G hG hGc huG, ← hc F₀ hF₀ hF₀c hu]
    have hwU : w ∉ U := fun h => hne ((Finset.mem_filter.1 h).2 F hF hFc hw)
    exact no_split hC h0 U hU (hsing F₀ hF₀ u hu) (hsing F hF w hw) huU hwU
  exact final_step hγ hγc hγ0 hgen _ hall

theorem gen_nat (hC : ChainFacts V) (hB : BridgeFacts V) (hS : SphereFacts V) :
    ∀ n : ℕ, ∀ (Δ : Finset (Finset V)) (d : ℤ), d + 1 = n → IsHomologySphere Δ d →
      ∀ γ : Finset V → ℤ, γ ∈ supp Δ ⊓ gradeC V d → gbd γ = 0 → γ ≠ 0 →
      (∀ z ∈ supp Δ ⊓ gradeC V d, gbd z = 0 → ∃ c : ℤ, z = c • γ) →
      ∀ F ∈ Δ, (F.card : ℤ) = d + 1 → γ F = 1 ∨ γ F = -1 := by
  intro n
  induction n with
  | zero =>
    intro Δ d hd _ γ hγ hγc hγ0 hgen
    refine final_step hγ hγc hγ0 hgen (γ ∅).natAbs (fun F _ hFc => ?_)
    have : F = ∅ := Finset.card_eq_zero.1 (by omega)
    rw [this]
  | succ k ih =>
    intro Δ d hd hΔ γ hγ hγc hγ0 hgen
    rcases k with _ | k
    · have hd0 : d = 0 := by omega
      subst hd0
      exact case_zero hC hγ hγc hγ0 hgen
    · have hd1 : 1 ≤ d := by omega
      refine step_case hC hB hS hd1 hΔ hγ hγc hγ0 hgen ?_
      intro Δ' hΔ' γ' hγ' hγ'c hγ'0 hgen' F hF hFc
      exact ih Δ' (d - 1) (by push_cast at hd ⊢; omega) hΔ' γ' hγ' hγ'c hγ'0 hgen' F hF hFc

theorem generator_pm_one (hC : ChainFacts V) (hB : BridgeFacts V) (hS : SphereFacts V)
    (Δ : Finset (Finset V)) (d : ℤ) (hΔ : IsHomologySphere Δ d) (γ : Finset V → ℤ)
    (hγ : γ ∈ supp Δ ⊓ gradeC V d) (hγc : gbd γ = 0) (hγ0 : γ ≠ 0)
    (hgen : ∀ z ∈ supp Δ ⊓ gradeC V d, gbd z = 0 → ∃ c : ℤ, z = c • γ) :
    ∀ F ∈ Δ, (F.card : ℤ) = d + 1 → γ F = 1 ∨ γ F = -1 := by
  intro F hF hFc
  have hn : d + 1 = (((d + 1).toNat : ℕ) : ℤ) := by omega
  exact gen_nat hC hB hS (d + 1).toNat Δ d hn hΔ γ hγ hγc hγ0 hgen F hF hFc

theorem orientExists (hC : ChainFacts V) (hB : BridgeFacts V) (hS : SphereFacts V) :
    OrientExists V := by
  intro Δ d hΔ
  have hne : Nonempty (homology Δ d ≃ₗ[ℤ] ℤ) := by
    have := (hΔ.2 ∅ hΔ.1.1 d).1 (by simp)
    rwa [hS.link_empty] at this
  obtain ⟨γ, hγ, hγc, hγ0, hgen⟩ := hB.top_cyclic Δ d hΔ.1 (hS.sphere_card_le Δ d hΔ) hne
  exact ⟨γ, hγ, hγc, generator_pm_one hC hB hS Δ d hΔ γ hγ hγc hγ0 hgen⟩

end F1.Orient
