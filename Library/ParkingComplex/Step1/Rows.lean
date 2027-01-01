/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Defs

@[expose] public section

/-!
# The rows of the double complex are exact modulo the slants

HAND PROOF. Let `Δ` be a homology `d`-sphere with an orientation `ζ`, and let `rowSub` be the span
of the slants of `ζ` at the faces of `Δ[B]`. By the formula for the differential of a slant,
`rowSub` is a subcomplex of the double complex (`row_le_cells`, `idcD_rowSub_mem`), and each row of
an element of it is a multiple of the slant row (`rowSub_row`).

One row (`row_cycle`): let the boundary of `x` be in `rowSub`, and let all rows of `x` at sets
smaller than `σ` be `0`. Then the boundary of the row `x_σ` is a multiple of the slant row, and
`x_σ` is a chain of the link of `σ`, a homology `(d - |σ|)`-sphere. The degrees show that `x_σ` is a
cycle. Below the top degree of the link it is a boundary. In the top degree the cycles of the link
are the multiples of the slant row, whose entries are `±1`. So `x_σ = c · slant row + ∂w`.

One step (`fix_row`): subtract `c · slant ζ σ` and the total differential of the chain that is `w`
in the row `σ`. The row `σ` of the new `x` is `0`, and the other rows at sets of at most `|σ|`
elements do not change, because the vertical part of the differential changes only rows with more
elements.

Induction over the rows in the order of `|σ|` makes `x` zero. So `x` is a boundary modulo `rowSub`
(`row_relAcyclic`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F1.Rows

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type*} [LinearOrder V] [Fintype V]

omit [LinearOrder V] [Fintype V] in
theorem mem_gradeT_iff' {n : ℤ} {c : Finset V → Finset V → ℤ} :
    c ∈ gradeT V n ↔ ∀ σ ρ : Finset V, (ρ.card : ℤ) ≠ n → c σ ρ = 0 := Iff.rfl

omit [Fintype V] in
theorem mem_cellsT_iff' {Δ : Finset (Finset V)} {B : Finset V} {c : Finset V → Finset V → ℤ} :
    c ∈ cellsT Δ B ↔ ∀ σ ρ : Finset V, ¬ (σ ⊆ B ∧ Disjoint σ ρ ∧ σ ∪ ρ ∈ Δ) → c σ ρ = 0 :=
  Iff.rfl

theorem idcH_apply' (c : Finset V → Finset V → ℤ) (σ : Finset V) : idcH c σ = gbd (c σ) := rfl

theorem idcD_apply' (B : Finset V) (c : Finset V → Finset V → ℤ) :
    idcD B c = idcH c + idcU B c := rfl

omit [Fintype V] in
theorem idcU_apply' (B : Finset V) (c : Finset V → Finset V → ℤ) (σ ρ : Finset V) :
    idcU B c σ ρ = ∑ v ∈ (σ ∩ B) \ ρ, sign (insert v ρ) v * c (σ.erase v) (insert v ρ) := rfl

theorem gbd_apply' (c : Finset V → ℤ) (t : Finset V) :
    gbd c t = ∑ v ∈ tᶜ, sign (insert v t) v * c (insert v t) := rfl

omit [Fintype V] in
theorem slant_ne' (ζ : Finset V → ℤ) {σ σ' : Finset V} (h : σ' ≠ σ) : slant ζ σ σ' = 0 := by
  funext ρ
  simp [slant, h]

omit [Fintype V] in
theorem slant_self' (ζ : Finset V → ℤ) (σ ρ : Finset V) :
    slant ζ σ σ ρ = if Disjoint σ ρ then theta σ ρ * ζ (σ ∪ ρ) else 0 := by
  simp [slant]

omit [Fintype V] in
theorem mem_induced_iff' {Δ : Finset (Finset V)} {B σ : Finset V} :
    σ ∈ induced Δ B ↔ σ ∈ Δ ∧ σ ⊆ B := by
  simp [induced]

omit [Fintype V] in
theorem mem_link_iff' {Δ : Finset (Finset V)} {σ ρ : Finset V} (hΔ : IsComplex Δ) :
    ρ ∈ link Δ σ ↔ Disjoint σ ρ ∧ σ ∪ ρ ∈ Δ := by
  simp only [link, Finset.mem_filter]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1.symm, by rwa [Finset.union_comm]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hΔ.2 _ h2 _ Finset.subset_union_right, h1.symm, by rwa [Finset.union_comm]⟩

section Orient

variable {Δ : Finset (Finset V)} {d : ℤ} {ζ : Finset V → ℤ}

theorem zeta_supp' (hζ : IsOrient Δ d ζ) {s : Finset V} (hs : s ∉ Δ) : ζ s = 0 :=
  (Submodule.mem_inf.1 hζ.1).1 s hs

theorem zeta_grade' (hζ : IsOrient Δ d ζ) {s : Finset V} (hs : (s.card : ℤ) ≠ d + 1) : ζ s = 0 :=
  (Submodule.mem_inf.1 hζ.1).2 s hs

/-- A slant at a non-face vanishes. -/
theorem slant_eq_zero_of_not_mem' (hΔc : IsComplex Δ) (hζ : IsOrient Δ d ζ) {σ : Finset V}
    (hσ : σ ∉ Δ) : slant ζ σ = 0 := by
  funext σ' ρ
  simp only [slant, Pi.zero_apply]
  split_ifs with h
  · rw [zeta_supp' hζ, mul_zero]
    intro hmem
    exact hσ (hΔc.2 _ hmem _ Finset.subset_union_left)
  · rfl

/-- A slant at any `σ ⊆ B` lies in `rowSub` (it is `0` when `σ ∉ Δ`). -/
theorem slant_mem_rowSub' (hΔc : IsComplex Δ) (hζ : IsOrient Δ d ζ) {B σ : Finset V}
    (hσB : σ ⊆ B) : slant ζ σ ∈ rowSub Δ B ζ := by
  by_cases hσ : σ ∈ Δ
  · exact Submodule.subset_span ⟨σ, mem_induced_iff'.2 ⟨hσ, hσB⟩, rfl⟩
  · rw [slant_eq_zero_of_not_mem' hΔc hζ hσ]
    exact Submodule.zero_mem _

end Orient

/-- (internal) -/
theorem row_le_cells (Δ : Finset (Finset V)) (d : ℤ) (ζ : Finset V → ℤ) (B : Finset V)
    (hζ : IsOrient Δ d ζ) : rowSub Δ B ζ ≤ cellsT Δ B := by
  rw [rowSub, Submodule.span_le]
  rintro _ ⟨σ, hσ, rfl⟩
  have hσ' : σ ∈ Δ ∧ σ ⊆ B := mem_induced_iff'.1 hσ
  show slant ζ σ ∈ cellsT Δ B
  intro σ' ρ hcell
  simp only [slant]
  split_ifs with h
  · obtain ⟨rfl, hdisj⟩ := h
    rw [zeta_supp' hζ, mul_zero]
    intro hmem
    exact hcell ⟨hσ'.2, hdisj, hmem⟩
  · rfl

section RowSub

variable {Δ : Finset (Finset V)} {d : ℤ} {ζ : Finset V → ℤ} {B : Finset V}

/-- (a) `rowSub` is `idcD`-stable. -/
theorem idcD_rowSub_mem (hC : ChainFacts V) (hΔc : IsComplex Δ) (hζ : IsOrient Δ d ζ)
    {r : Finset V → Finset V → ℤ} (hr : r ∈ rowSub Δ B ζ) : idcD B r ∈ rowSub Δ B ζ := by
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, hσ, rfl⟩ := hx
    have hσ' : σ ∈ Δ ∧ σ ⊆ B := mem_induced_iff'.1 hσ
    rw [idcD_apply', hC.slant_cycle ζ σ hζ.2.1, zero_add, hC.slant_u]
    refine Submodule.sum_mem _ (fun v hv => Submodule.smul_mem _ _ ?_)
    apply slant_mem_rowSub' hΔc hζ
    rw [Finset.mem_sdiff] at hv
    exact Finset.insert_subset hv.1 hσ'.2
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

omit [Fintype V] in
/-- (b) Every row of an element of `rowSub` is a multiple of the slant row. -/
theorem rowSub_row {r : Finset V → Finset V → ℤ} (hr : r ∈ rowSub Δ B ζ) (σ : Finset V) :
    ∃ c : ℤ, r σ = c • slant ζ σ σ := by
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨τ, -, rfl⟩ := hx
    by_cases h : τ = σ
    · subst h
      exact ⟨1, by rw [one_smul]⟩
    · exact ⟨0, by rw [slant_ne' ζ (Ne.symm h), zero_smul]⟩
  | zero => exact ⟨0, by rw [zero_smul]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [Pi.add_apply, ha, hb, add_smul]⟩
  | smul a x _ hx =>
    obtain ⟨b, hb⟩ := hx
    exact ⟨a * b, by rw [Pi.smul_apply, hb, mul_smul]⟩

end RowSub

section OneRow

variable {Δ : Finset (Finset V)} {d : ℤ} {ζ : Finset V → ℤ} {B : Finset V}

/-- (c), one row: if all rows of `x` below `|σ|` vanish, row `σ` of `x` is `c • slant row + gbd w` with `w`
a chain of degree `n` on the cells of row `σ` (and `c = 0` unless `σ ∈ Δ[B]`). -/
theorem row_cycle (hC : ChainFacts V) (hB : BridgeFacts V) (hS : SphereFacts V)
    (hΔ : IsHomologySphere Δ d) (hζ : IsOrient Δ d ζ) {n : ℤ} {x : Finset V → Finset V → ℤ}
    (hx : x ∈ cellsT Δ B ⊓ gradeT V n) (hDx : idcD B x ∈ rowSub Δ B ζ) (σ : Finset V)
    (hlow : ∀ τ : Finset V, τ.card < σ.card → x τ = 0) :
    ∃ c : ℤ, ∃ w : Finset V → ℤ, (c = 0 ∨ σ ∈ induced Δ B) ∧
      (∀ ρ, w ρ ≠ 0 → σ ⊆ B ∧ Disjoint σ ρ ∧ σ ∪ ρ ∈ Δ) ∧ w ∈ gradeC V n ∧
      x σ = c • slant ζ σ σ + gbd w := by
  obtain ⟨hxc, hxg⟩ := Submodule.mem_inf.1 hx
  rw [mem_cellsT_iff'] at hxc
  rw [mem_gradeT_iff'] at hxg
  by_cases hσ : σ ∈ induced Δ B
  swap
  · refine ⟨0, 0, Or.inl rfl, fun ρ h => absurd rfl h, Submodule.zero_mem _, ?_⟩
    rw [map_zero, zero_smul, add_zero]
    funext ρ
    apply hxc
    rintro ⟨hσB, -, hmem⟩
    exact hσ (mem_induced_iff'.2 ⟨hΔ.1.2 _ hmem _ Finset.subset_union_left, hσB⟩)
  have hσ' : σ ∈ Δ ∧ σ ⊆ B := mem_induced_iff'.1 hσ
  have hcard := hS.sphere_card_le Δ d hΔ
  have hz_supp : x σ ∈ supp (link Δ σ) := by
    intro ρ hρ
    apply hxc
    rintro ⟨-, hdisj, hmem⟩
    exact hρ ((mem_link_iff' hΔ.1).2 ⟨hdisj, hmem⟩)
  have hz_grade : x σ ∈ gradeC V (n - 1) := by
    intro ρ hρ
    apply hxg
    intro h
    apply hρ
    omega
  have hrow : idcD B x σ = gbd (x σ) := by
    rw [idcD_apply', Pi.add_apply, idcH_apply']
    have hU : idcU B x σ = 0 := by
      funext ρ
      rw [idcU_apply', Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro v hv
      have hvσ : v ∈ σ := (Finset.mem_inter.1 (Finset.mem_sdiff.1 hv).1).1
      rw [hlow (σ.erase v) (Finset.card_erase_lt_of_mem hvσ)]
      simp
    rw [hU, add_zero]
  obtain ⟨c', hc'⟩ := rowSub_row hDx σ
  rw [hrow] at hc'
  have hz_cyc : gbd (x σ) = 0 := by
    funext ρ
    rw [Pi.zero_apply]
    by_cases hρ : (ρ.card : ℤ) = d + 1 - σ.card
    · rw [gbd_apply']
      apply Finset.sum_eq_zero
      intro v hv
      rw [hxc σ (insert v ρ) ?_, mul_zero]
      rintro ⟨-, hdisj', hmem⟩
      have h1 := hcard _ hmem
      rw [Finset.card_union_of_disjoint hdisj',
        Finset.card_insert_of_notMem (Finset.mem_compl.1 hv)] at h1
      push_cast at h1
      omega
    · rw [hc', Pi.smul_apply, slant_self']
      split_ifs with hdisj
      · rw [zeta_grade' hζ, mul_zero, smul_zero]
        rw [Finset.card_union_of_disjoint hdisj]
        push_cast
        omega
      · rw [smul_zero]
  have hlk : IsComplex (link Δ σ) := hS.isComplex_link Δ σ hΔ.1 hσ'.1
  by_cases hn : n - 1 = d - σ.card
  ·
    have hsph := (hΔ.2 σ hσ'.1 (d - σ.card)).1 rfl
    have hbound : ∀ s ∈ link Δ σ, (s.card : ℤ) ≤ d - σ.card + 1 := by
      intro s hs
      rw [mem_link_iff' hΔ.1] at hs
      have h1 := hcard _ hs.2
      rw [Finset.card_union_of_disjoint hs.1] at h1
      push_cast at h1
      omega
    obtain ⟨γ, -, -, -, hγgen⟩ := hB.top_cyclic (link Δ σ) (d - σ.card) hlk hbound hsph
    have hS_mem : slant ζ σ σ ∈ supp (link Δ σ) ⊓ gradeC V (d - σ.card) := by
      refine Submodule.mem_inf.2 ⟨?_, ?_⟩
      · intro ρ hρ
        rw [slant_self']
        split_ifs with hdisj
        · rw [zeta_supp' hζ, mul_zero]
          intro hmem
          exact hρ ((mem_link_iff' hΔ.1).2 ⟨hdisj, hmem⟩)
        · rfl
      · intro ρ hρ
        rw [slant_self']
        split_ifs with hdisj
        · rw [zeta_grade' hζ, mul_zero]
          rw [Finset.card_union_of_disjoint hdisj]
          push_cast
          omega
        · rfl
    have hS_cyc : gbd (slant ζ σ σ) = 0 := by
      have := congrFun (hC.slant_cycle ζ σ hζ.2.1) σ
      rwa [idcH_apply'] at this
    obtain ⟨c₀, hc₀⟩ := hγgen _ hS_mem hS_cyc
    have hz_mem : x σ ∈ supp (link Δ σ) ⊓ gradeC V (d - σ.card) := by
      refine Submodule.mem_inf.2 ⟨hz_supp, ?_⟩
      rw [← hn]
      exact hz_grade
    obtain ⟨c₁, hc₁⟩ := hγgen _ hz_mem hz_cyc
    obtain ⟨F, hF, hσF, hFcard⟩ := hS.sphere_facet Δ d hΔ σ hσ'.1
    have hdisjF : Disjoint σ (F \ σ) := Finset.disjoint_sdiff
    have hunion : σ ∪ (F \ σ) = F := Finset.union_sdiff_of_subset hσF
    have hSF : IsUnit (slant ζ σ σ (F \ σ)) := by
      rw [slant_self', ite_eq_left hdisjF, hunion, theta]
      refine IsUnit.mul (Int.isUnit_iff.2 (neg_one_pow_eq_or ℤ _)) ?_
      exact Int.isUnit_iff.2 (hζ.2.2 F hF hFcard)
    have hc₀unit : c₀ = 1 ∨ c₀ = -1 := by
      have h2 : slant ζ σ σ (F \ σ) = c₀ * γ (F \ σ) := by
        rw [hc₀]
        rfl
      rw [h2] at hSF
      exact Int.isUnit_iff.1 (IsUnit.mul_iff.1 hSF).1
    refine ⟨c₁ * c₀, 0, Or.inr hσ, fun ρ h => absurd rfl h, Submodule.zero_mem _, ?_⟩
    rw [map_zero, add_zero, hc₁, hc₀, smul_smul]
    rcases hc₀unit with h | h <;> subst h <;> simp
  ·
    have hsub := (hΔ.2 σ hσ'.1 (n - 1)).2 hn
    have hz_mem : x σ ∈ supp (link Δ σ) ⊓ gradeC V (n - 1) :=
      Submodule.mem_inf.2 ⟨hz_supp, hz_grade⟩
    obtain ⟨y, hy, hyz⟩ := (hB.vanish_iff (link Δ σ) (n - 1) hlk).1 hsub (x σ) hz_mem hz_cyc
    obtain ⟨hysupp, hygrade⟩ := Submodule.mem_inf.1 hy
    refine ⟨0, y, Or.inl rfl, ?_, ?_, ?_⟩
    · intro ρ hρ
      have hρl : ρ ∈ link Δ σ := by
        by_contra h
        exact hρ (hysupp ρ h)
      rw [mem_link_iff' hΔ.1] at hρl
      exact ⟨hσ'.2, hρl.1, hρl.2⟩
    · rwa [sub_add_cancel] at hygrade
    · rw [zero_smul, zero_add, hyz]

/-- (c), one step: kill row `σ` of `x` by subtracting an element of `rowSub` and a boundary `idcD y₀`, without
changing the other rows of size `≤ |σ|`. -/
theorem fix_row (hC : ChainFacts V) (hB : BridgeFacts V) (hS : SphereFacts V)
    (hΔ : IsHomologySphere Δ d) (hζ : IsOrient Δ d ζ) {n : ℤ} {x : Finset V → Finset V → ℤ}
    (hx : x ∈ cellsT Δ B ⊓ gradeT V n) (hDx : idcD B x ∈ rowSub Δ B ζ) (σ : Finset V)
    (hlow : ∀ τ : Finset V, τ.card < σ.card → x τ = 0) :
    ∃ x' y₀ : Finset V → Finset V → ℤ, x' ∈ cellsT Δ B ⊓ gradeT V n ∧ idcD B x' ∈ rowSub Δ B ζ ∧
      y₀ ∈ cellsT Δ B ⊓ gradeT V (n + 1) ∧ x - idcD B y₀ - x' ∈ rowSub Δ B ζ ∧
      x' σ = 0 ∧ ∀ τ : Finset V, τ ≠ σ → τ.card ≤ σ.card → x' τ = x τ := by
  obtain ⟨c, w, hcσ, hwcell, hwgrade, hxσ⟩ := row_cycle hC hB hS hΔ hζ hx hDx σ hlow
  obtain ⟨hxc, hxg⟩ := Submodule.mem_inf.1 hx
  let y₀ : Finset V → Finset V → ℤ := fun τ => if τ = σ then w else 0
  have hy₀σ : y₀ σ = w := ite_eq_left rfl
  have hy₀ne : ∀ τ, τ ≠ σ → y₀ τ = 0 := fun τ h => ite_eq_right h
  have hr : c • slant ζ σ ∈ rowSub Δ B ζ := by
    rcases hcσ with h | h
    · rw [h, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ c (Submodule.subset_span ⟨σ, h, rfl⟩)
  have hy₀cell : y₀ ∈ cellsT Δ B := by
    intro τ ρ hτρ
    by_cases h : τ = σ
    · subst h
      rw [hy₀σ]
      by_contra hw
      exact hτρ (hwcell ρ hw)
    · rw [hy₀ne τ h]
      rfl
  have hy₀grade : y₀ ∈ gradeT V (n + 1) := by
    intro τ ρ hρ
    by_cases h : τ = σ
    · subst h
      rw [hy₀σ]
      exact hwgrade ρ hρ
    · rw [hy₀ne τ h]
      rfl
  have hU : ∀ τ : Finset V, τ.card ≤ σ.card → idcU B y₀ τ = 0 := by
    intro τ hτ
    funext ρ
    rw [idcU_apply', Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro v hv
    have hvτ : v ∈ τ := (Finset.mem_inter.1 (Finset.mem_sdiff.1 hv).1).1
    have hne : τ.erase v ≠ σ := by
      intro h
      have := Finset.card_erase_lt_of_mem hvτ
      rw [h] at this
      omega
    rw [hy₀ne _ hne]
    simp
  have hDy₀σ : idcD B y₀ σ = gbd w := by
    rw [idcD_apply', Pi.add_apply, idcH_apply', hy₀σ, hU σ le_rfl, add_zero]
  have hDy₀τ : ∀ τ : Finset V, τ ≠ σ → τ.card ≤ σ.card → idcD B y₀ τ = 0 := by
    intro τ h hτ
    rw [idcD_apply', Pi.add_apply, idcH_apply', hy₀ne τ h, map_zero,
      hU τ hτ, add_zero]
  have hrgrade : c • slant ζ σ ∈ gradeT V n := by
    intro τ ρ hρ
    rw [Pi.smul_apply, Pi.smul_apply]
    by_cases h : τ = σ
    · subst h
      have h1 : c • slant ζ τ τ = x τ - gbd w := eq_sub_of_add_eq hxσ.symm
      have h2 := congrFun h1 ρ
      rw [Pi.smul_apply] at h2
      rw [h2, Pi.sub_apply, hxg τ ρ hρ]
      have hgw : gbd w ∈ gradeC V (n - 1) := by
        apply hC.gbd_grade
        rw [sub_add_cancel]
        exact hwgrade
      rw [hgw ρ (by omega), sub_zero]
    · rw [slant_ne' ζ h]
      simp
  refine ⟨x - c • slant ζ σ - idcD B y₀, y₀, ?_, ?_, Submodule.mem_inf.2 ⟨hy₀cell, hy₀grade⟩, ?_, ?_,
    ?_⟩
  · refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · exact sub_mem (sub_mem hxc (row_le_cells Δ d ζ B hζ hr)) (hC.idcD_cells Δ B hΔ.1 y₀ hy₀cell)
    · exact sub_mem (sub_mem hxg hrgrade) (hC.idcD_grade B n y₀ hy₀grade)
  · rw [map_sub, map_sub, hC.idcD_idcD, sub_zero]
    exact sub_mem hDx (idcD_rowSub_mem hC hΔ.1 hζ hr)
  · have : x - idcD B y₀ - (x - c • slant ζ σ - idcD B y₀) = c • slant ζ σ := by abel
    rw [this]
    exact hr
  · rw [Pi.sub_apply, Pi.sub_apply, hDy₀σ, Pi.smul_apply, hxσ]
    abel
  · intro τ h hτ
    rw [Pi.sub_apply, Pi.sub_apply, hDy₀τ τ h hτ, Pi.smul_apply, slant_ne' ζ h, smul_zero,
      sub_zero, sub_zero]

end OneRow

/-- (internal) Induction on the smallest `|σ|` of a row where `x` is not in `rowSub`: that row of `x` is a
cycle of `lk σ` (a homology `(d - |σ|)`-sphere), hence a boundary below the top degree and a multiple of
the slant in the top degree. -/
theorem row_relAcyclic (hC : ChainFacts V) (hB : BridgeFacts V) (hS : SphereFacts V)
    (Δ : Finset (Finset V)) (d : ℤ) (ζ : Finset V → ℤ) (B : Finset V) (hΔ : IsHomologySphere Δ d)
    (hζ : IsOrient Δ d ζ) (n : ℤ) :
    RelAcyclic (idcD B) (gradeT V) (rowSub Δ B ζ) (cellsT Δ B) n := by
  have key : ∀ m j : ℕ, Fintype.card V + 1 ≤ j + m →
      ∀ x ∈ cellsT Δ B ⊓ gradeT V n, idcD B x ∈ rowSub Δ B ζ →
      (∀ τ : Finset V, τ.card < j → x τ = 0) →
      ∃ y ∈ cellsT Δ B ⊓ gradeT V (n + 1), x - idcD B y ∈ rowSub Δ B ζ := by
    intro m
    induction m with
    | zero =>
      intro j hj x _ _ hlow
      have hx0 : x = 0 := by
        funext τ
        apply hlow
        have := Finset.card_le_univ τ
        omega
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      rw [hx0, map_zero, sub_zero]
      exact Submodule.zero_mem _
    | succ m ih =>
      intro j hj
      have hQ := ih (j + 1) (by omega)
      have hS' : ∀ S : Finset (Finset V), ∀ x ∈ cellsT Δ B ⊓ gradeT V n, idcD B x ∈ rowSub Δ B ζ →
          (∀ τ : Finset V, τ.card < j → x τ = 0) →
          (∀ τ : Finset V, τ.card = j → τ ∉ S → x τ = 0) →
          ∃ y ∈ cellsT Δ B ⊓ gradeT V (n + 1), x - idcD B y ∈ rowSub Δ B ζ := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro x hx hDx hlow hj'
          apply hQ x hx hDx
          intro τ hτ
          rcases Nat.lt_succ_iff_lt_or_eq.1 hτ with h | h
          · exact hlow τ h
          · exact hj' τ h (Finset.notMem_empty τ)
        | insert σ S _ ih' =>
          intro x hx hDx hlow hj'
          by_cases hσj : σ.card = j
          · obtain ⟨x', y₀, hx', hDx', hy₀, hdiff, hx'σ, hx'τ⟩ :=
              fix_row hC hB hS hΔ hζ hx hDx σ (by rw [hσj]; exact hlow)
            have hlow' : ∀ τ : Finset V, τ.card < j → x' τ = 0 := by
              intro τ hτ
              rw [hx'τ τ (by rintro rfl; omega) (by omega)]
              exact hlow τ hτ
            have hj'' : ∀ τ : Finset V, τ.card = j → τ ∉ S → x' τ = 0 := by
              intro τ hτ hτS
              by_cases h : τ = σ
              · subst h
                exact hx'σ
              · rw [hx'τ τ h (by omega)]
                exact hj' τ hτ (by simp [h, hτS])
            obtain ⟨y₁, hy₁, hy₁d⟩ := ih' x' hx' hDx' hlow' hj''
            refine ⟨y₀ + y₁, add_mem hy₀ hy₁, ?_⟩
            have : x - idcD B (y₀ + y₁) = (x - idcD B y₀ - x') + (x' - idcD B y₁) := by
              rw [map_add]
              abel
            rw [this]
            exact add_mem hdiff hy₁d
          · apply ih' x hx hDx hlow
            intro τ hτ hτS
            apply hj' τ hτ
            simp only [Finset.mem_insert, not_or]
            exact ⟨by rintro rfl; exact hσj hτ, hτS⟩
      intro x hx hDx hlow
      exact hS' Finset.univ x hx hDx hlow (fun τ _ h => absurd (Finset.mem_univ τ) h)
  intro x hx hDx
  exact key (Fintype.card V + 1) 0 (by omega) x hx hDx (fun τ h => absurd h (Nat.not_lt_zero _))

theorem rowFacts (hC : ChainFacts V) (hB : BridgeFacts V) (hS : SphereFacts V) : RowFacts V :=
  fun Δ d ζ B hΔ hζ =>
    ⟨row_le_cells Δ d ζ B hζ, fun n => row_relAcyclic hC hB hS Δ d ζ B hΔ hζ n⟩

end F1.Rows
