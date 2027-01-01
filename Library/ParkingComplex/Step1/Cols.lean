/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Defs

@[expose] public section

/-!
# The columns of the double complex are exact

HAND PROOF. Let `Δ` be a complex, `A` a set of vertices and `B = Aᶜ`. A cell is a pair `(σ, ρ)` with
`σ ⊆ B`, `σ ∩ ρ = ∅` and `σ ∪ ρ ∈ Δ`. The cells `(∅, ρ)` with `ρ ∈ Δ[A]` span a subcomplex `colSub`.
The map `c ↦ (c at σ = ∅, 0 elsewhere)` identifies it with the chains of `Δ[A]`, with the degree
raised by one: on it the vertical part `idcU` is `0`, and the boundary of `c` has no value outside
`Δ[A]` (`col_transport`).

The quotient is acyclic. Let `b` be the pivot of the cell, that is, the least vertex of `(σ ∪ ρ) ∩
B`. The operator `colK` moves the pivot between `ρ` and `σ`. The exchange identity for signs
(`sign_exchange`) gives `idcU (colK c) + colK (idcU c) = c` at each cell whose union meets `B`
(`col_identity`; the two cases are `b ∈ σ` and `b ∈ ρ`).

Induction on the largest `|σ|` that occurs outside `colSub` (`col_layers`): let `x` have its
boundary in `colSub`, and let `x_k` be the layer of `x` with `|σ| = k`. The layer `k + 1` of the
boundary shows `idcU x_k = 0`, so `idcU (colK x_k) = x_k`. The operator `colK` lowers `|σ|` by one,
so `x` minus the boundary of `colK x_k` has only layers below `k` outside `colSub`. After finitely
many steps `x` is a boundary modulo `colSub`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F1.Cols

open F1

attribute [local instance high] Finset.decidableDforallFinset

set_option linter.unusedSectionVars false

variable {V : Type*} [LinearOrder V] [Fintype V]

theorem mem_supp_iff (K : Finset (Finset V)) (c : Finset V → ℤ) :
    c ∈ supp K ↔ ∀ s, s ∉ K → c s = 0 := Iff.rfl

theorem mem_gradeC_iff (n : ℤ) (c : Finset V → ℤ) :
    c ∈ gradeC V n ↔ ∀ s : Finset V, (s.card : ℤ) ≠ n + 1 → c s = 0 := Iff.rfl

theorem mem_gradeT_iff (n : ℤ) (c : Finset V → Finset V → ℤ) :
    c ∈ gradeT V n ↔ ∀ σ ρ : Finset V, (ρ.card : ℤ) ≠ n → c σ ρ = 0 := Iff.rfl

theorem mem_cellsT_iff (Δ : Finset (Finset V)) (B : Finset V) (c : Finset V → Finset V → ℤ) :
    c ∈ cellsT Δ B ↔ ∀ σ ρ : Finset V, ¬ (σ ⊆ B ∧ Disjoint σ ρ ∧ σ ∪ ρ ∈ Δ) → c σ ρ = 0 :=
  Iff.rfl

theorem mem_colSub_iff (Δ : Finset (Finset V)) (A : Finset V) (c : Finset V → Finset V → ℤ) :
    c ∈ colSub Δ A ↔ ∀ σ ρ : Finset V, ¬ (σ = ∅ ∧ ρ ∈ induced Δ A) → c σ ρ = 0 := Iff.rfl

theorem gbd_apply (c : Finset V → ℤ) (t : Finset V) :
    gbd c t = ∑ v ∈ tᶜ, sign (insert v t) v * c (insert v t) := rfl

theorem idcH_apply (c : Finset V → Finset V → ℤ) (σ : Finset V) : idcH c σ = gbd (c σ) := rfl

theorem idcU_apply (B : Finset V) (c : Finset V → Finset V → ℤ) (σ ρ : Finset V) :
    idcU B c σ ρ = ∑ v ∈ (σ ∩ B) \ ρ, sign (insert v ρ) v * c (σ.erase v) (insert v ρ) := rfl

theorem idcD_apply (B : Finset V) (c : Finset V → Finset V → ℤ) (σ ρ : Finset V) :
    idcD B c σ ρ = idcH c σ ρ + idcU B c σ ρ := rfl

theorem sign_mul_self (s : Finset V) (x : V) : sign s x * sign s x = 1 := by
  unfold sign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

theorem sign_insert_of_notMem (s : Finset V) (a x : V) (ha : a ∉ s) :
    sign (insert a s) x = if a < x then -sign s x else sign s x := by
  unfold sign
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun h' => ha (Finset.mem_filter.1 h').1), pow_succ]
    ring
  · rfl

theorem sign_insert_self (s : Finset V) (a : V) (ha : a ∉ s) : sign (insert a s) a = sign s a := by
  rw [sign_insert_of_notMem s a a ha, ite_eq_right (lt_irrefl a)]

/-- The sign identity behind `idcU ∘ colK + colK ∘ idcU = id` (the two ways of exchanging the pivot `b`
of `ρ` with a vertex `v` of `σ` cancel). -/
theorem sign_exchange (ρ : Finset V) (v b : V) (hv : v ∉ ρ) (hb : b ∈ ρ) (hvb : v ≠ b) :
    sign (insert v ρ) v * sign (insert v ρ) b + sign ρ b * sign (insert v (ρ.erase b)) v = 0 := by
  obtain ⟨s, rfl, hbs⟩ : ∃ s, ρ = insert b s ∧ b ∉ s :=
    ⟨ρ.erase b, (Finset.insert_erase hb).symm, Finset.notMem_erase b ρ⟩
  have hvs : v ∉ s := fun h => hv (Finset.mem_insert_of_mem h)
  have e1 : sign (insert v (insert b s)) v = if b < v then -sign s v else sign s v := by
    rw [sign_insert_self _ _ hv, sign_insert_of_notMem _ _ _ hbs]
  have e2 : sign (insert v (insert b s)) b = if v < b then -sign s b else sign s b := by
    rw [sign_insert_of_notMem _ _ _ hv, sign_insert_self _ _ hbs]
  have e3 : sign (insert b s) b = sign s b := sign_insert_self _ _ hbs
  have e4 : sign (insert v ((insert b s).erase b)) v = sign s v := by
    rw [Finset.erase_insert hbs, sign_insert_self _ _ hvs]
  rw [e1, e2, e3, e4]
  rcases lt_or_gt_of_ne hvb with h | h
  · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h]; ring
  · rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le)]; ring

theorem union_erase_insert {σ ρ : Finset V} {v : V} (hv : v ∈ σ) :
    σ.erase v ∪ insert v ρ = σ ∪ ρ := by
  ext x
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
  by_cases hx : x = v
  · subst hx; simp [hv]
  · simp [hx]

theorem insert_union_erase {σ ρ : Finset V} {b : V} (hb : b ∈ ρ) :
    insert b σ ∪ ρ.erase b = σ ∪ ρ := by
  ext x
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
  by_cases hx : x = b
  · subst hx; simp [hb]
  · simp [hx]

theorem isComplex_induced (Δ : Finset (Finset V)) (A : Finset V) (hΔ : IsComplex Δ) :
    IsComplex (induced Δ A) := by
  refine ⟨Finset.mem_filter.2 ⟨hΔ.1, Finset.empty_subset _⟩, fun s hs t hts => ?_⟩
  rw [induced, Finset.mem_filter] at hs ⊢
  exact ⟨hΔ.2 s hs.1 t hts, hts.trans hs.2⟩

theorem insert_notMem_induced (Δ : Finset (Finset V)) (A ρ : Finset V) (v : V) (hv : v ∈ Aᶜ) :
    insert v ρ ∉ induced Δ A := by
  intro h
  rw [induced, Finset.mem_filter] at h
  exact Finset.mem_compl.1 hv (h.2 (Finset.mem_insert_self v ρ))

/-- The column embedding `Φ c σ ρ = if σ = ∅ then c ρ else 0`. -/
def colPhi : (Finset V → ℤ) →ₗ[ℤ] (Finset V → Finset V → ℤ) where
  toFun c σ ρ := if σ = ∅ then c ρ else 0
  map_add' a a' := by
    ext σ ρ
    by_cases h : σ = ∅ <;> simp [h]
  map_smul' r a := by
    ext σ ρ
    by_cases h : σ = ∅ <;> simp [h]

theorem colPhi_apply (c : Finset V → ℤ) (σ ρ : Finset V) :
    colPhi c σ ρ = if σ = ∅ then c ρ else 0 := rfl

/-- (internal) `colSub Δ A` is `C~(Δ[A])` shifted up by one: `Φ c σ ρ = if σ = ∅ then c ρ else 0`. -/
theorem col_transport (hC : ChainFacts V) (Δ : Finset (Finset V)) (A : Finset V) (hΔ : IsComplex Δ) :
    Transport gbd (gradeC V) (supp (induced Δ A)) (idcD Aᶜ) (gradeT V) (colSub Δ A) 1 := by
  unfold Transport
  refine ⟨colPhi, fun x hx => hC.gbd_supp _ (isComplex_induced Δ A hΔ) x hx, ?_, ?_, ?_⟩
  ·
    intro x hx
    ext σ ρ
    rw [idcD_apply, idcH_apply, idcU_apply, colPhi_apply]
    by_cases hσ : σ = ∅
    · subst hσ
      rw [ite_eq_left rfl]
      have e : colPhi x ∅ = x := by
        ext ρ
        rw [colPhi_apply, ite_eq_left rfl]
      rw [e]
      simp
    · rw [ite_eq_right hσ]
      have e : colPhi x σ = 0 := by
        ext ρ
        rw [colPhi_apply, ite_eq_right hσ]
        rfl
      rw [e, map_zero, Pi.zero_apply, zero_add]
      symm
      refine Finset.sum_eq_zero (fun v hv => ?_)
      rw [colPhi_apply]
      have hvB : v ∈ Aᶜ := (Finset.mem_inter.1 (Finset.mem_sdiff.1 hv).1).2
      rw [(mem_supp_iff _ x).1 hx (insert v ρ) (insert_notMem_induced Δ A ρ v hvB)]
      simp
  ·
    intro n
    ext y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
      refine Submodule.mem_inf.2 ⟨?_, ?_⟩
      · rw [mem_colSub_iff]
        intro σ ρ h
        rw [colPhi_apply]
        split_ifs with hσ
        · exact (mem_supp_iff _ x).1 hx1 ρ (fun hρ => h ⟨hσ, hρ⟩)
        · rfl
      · rw [mem_gradeT_iff]
        intro σ ρ h
        rw [colPhi_apply]
        split_ifs
        · exact (mem_gradeC_iff _ x).1 hx2 ρ h
        · rfl
    · intro hy
      obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.1 hy
      refine ⟨y ∅, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
      · rw [mem_supp_iff]
        intro s hs
        exact (mem_colSub_iff _ _ y).1 hy1 ∅ s (fun h => hs h.2)
      · rw [mem_gradeC_iff]
        intro s hs
        exact (mem_gradeT_iff _ y).1 hy2 ∅ s hs
      · ext σ ρ
        rw [colPhi_apply]
        split_ifs with hσ
        · rw [hσ]
        · exact ((mem_colSub_iff _ _ y).1 hy1 σ ρ (fun h => hσ h.1)).symm
  ·
    intro x _ hx
    ext ρ
    have h := congrFun (congrFun hx ∅) ρ
    rw [colPhi_apply, ite_eq_left rfl] at h
    simpa using h

/-- (internal) -/
theorem col_le_cells (Δ : Finset (Finset V)) (A : Finset V) : colSub Δ A ≤ cellsT Δ Aᶜ := by
  intro c hc
  rw [mem_colSub_iff] at hc
  rw [mem_cellsT_iff]
  intro σ ρ h
  apply hc
  rintro ⟨rfl, hρ⟩
  exact h ⟨Finset.empty_subset _, Finset.disjoint_empty_left ρ,
    by rw [Finset.empty_union]; exact (Finset.mem_filter.1 hρ).1⟩

/-- `b` is the pivot of `τ`: the least vertex of `τ ∩ B`. -/
def IsPiv (B τ : Finset V) (b : V) : Prop :=
  b ∈ τ ∩ B ∧ ∀ x ∈ τ ∩ B, b ≤ x

instance (B τ : Finset V) (b : V) : Decidable (IsPiv B τ b) :=
  inferInstanceAs (Decidable (b ∈ τ ∩ B ∧ ∀ x ∈ τ ∩ B, b ≤ x))

theorem piv_unique {B τ : Finset V} {b b' : V} (h : IsPiv B τ b) (h' : IsPiv B τ b') : b = b' :=
  le_antisymm (h.2 b' h'.1) (h'.2 b h.1)

theorem piv_exists {B τ : Finset V} (h : (τ ∩ B).Nonempty) : ∃ b, IsPiv B τ b :=
  ⟨(τ ∩ B).min' h, Finset.min'_mem _ h, fun x hx => Finset.min'_le _ x hx⟩

/-- The contracting homotopy of the columns: on a cell `(σ, ρ)` whose pivot `b` (the least vertex of
`(σ ∪ ρ) ∩ B`) lies in `σ`, `K (σ, ρ) = sign (insert b ρ) b • (σ.erase b, insert b ρ)`; as a formula,
`(K c) σ ρ = ∑_{b ∈ ρ \ σ} [b pivot of σ ∪ ρ] sign ρ b * c (insert b σ) (ρ.erase b)`. -/
def colK (B : Finset V) : (Finset V → Finset V → ℤ) →ₗ[ℤ] (Finset V → Finset V → ℤ) where
  toFun c σ ρ :=
    ∑ b ∈ ρ \ σ, if IsPiv B (σ ∪ ρ) b then sign ρ b * c (insert b σ) (ρ.erase b) else 0
  map_add' a a' := by
    ext σ ρ
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    split_ifs <;> ring
  map_smul' r a := by
    ext σ ρ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    split_ifs <;> ring

theorem colK_apply (B : Finset V) (c : Finset V → Finset V → ℤ) (σ ρ : Finset V) :
    colK B c σ ρ =
      ∑ b ∈ ρ \ σ, if IsPiv B (σ ∪ ρ) b then sign ρ b * c (insert b σ) (ρ.erase b) else 0 := rfl

theorem colK_apply_of_piv (B : Finset V) (c : Finset V → Finset V → ℤ) (σ ρ : Finset V) (b : V)
    (hb : IsPiv B (σ ∪ ρ) b) :
    colK B c σ ρ = if b ∈ ρ \ σ then sign ρ b * c (insert b σ) (ρ.erase b) else 0 := by
  rw [colK_apply]
  have h : ∀ b' ∈ ρ \ σ,
      (if IsPiv B (σ ∪ ρ) b' then sign ρ b' * c (insert b' σ) (ρ.erase b') else 0) =
        if b = b' then sign ρ b' * c (insert b' σ) (ρ.erase b') else 0 := by
    intro b' _
    by_cases hbb : b = b'
    · subst hbb
      rw [ite_eq_left hb, ite_eq_left rfl]
    · rw [ite_eq_right hbb, ite_eq_right (fun h' => hbb (piv_unique hb h'))]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]

/-- `idcU` maps cells to cells. -/
theorem idcU_cells (Δ : Finset (Finset V)) (B : Finset V) (c : Finset V → Finset V → ℤ)
    (hc : c ∈ cellsT Δ B) : idcU B c ∈ cellsT Δ B := by
  rw [mem_cellsT_iff] at hc ⊢
  intro σ ρ hσρ
  rw [idcU_apply]
  refine Finset.sum_eq_zero (fun v hv => ?_)
  rw [Finset.mem_sdiff, Finset.mem_inter] at hv
  obtain ⟨⟨hvσ, hvB⟩, hvρ⟩ := hv
  rw [hc _ _ ?_, mul_zero]
  rintro ⟨h1, h2, h3⟩
  apply hσρ
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    by_cases hxv : x = v
    · exact hxv ▸ hvB
    · exact h1 (Finset.mem_erase.2 ⟨hxv, hx⟩)
  · rw [Finset.disjoint_left]
    intro x hxσ hxρ
    have hxv : x ≠ v := fun h => hvρ (h ▸ hxρ)
    exact Finset.disjoint_left.1 h2 (Finset.mem_erase.2 ⟨hxv, hxσ⟩) (Finset.mem_insert_of_mem hxρ)
  · rwa [union_erase_insert hvσ] at h3

/-- `colK` maps cells to cells. -/
theorem colK_cells (Δ : Finset (Finset V)) (B : Finset V) (c : Finset V → Finset V → ℤ)
    (hc : c ∈ cellsT Δ B) : colK B c ∈ cellsT Δ B := by
  rw [mem_cellsT_iff] at hc ⊢
  intro σ ρ hσρ
  rw [colK_apply]
  refine Finset.sum_eq_zero (fun b hb => ?_)
  rw [Finset.mem_sdiff] at hb
  obtain ⟨hbρ, hbσ⟩ := hb
  split_ifs
  · rw [hc _ _ ?_, mul_zero]
    rintro ⟨h1, h2, h3⟩
    apply hσρ
    refine ⟨fun x hx => h1 (Finset.mem_insert_of_mem hx), ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxσ hxρ
      have hxb : x ≠ b := fun h => hbσ (h ▸ hxσ)
      exact Finset.disjoint_left.1 h2 (Finset.mem_insert_of_mem hxσ) (Finset.mem_erase.2 ⟨hxb, hxρ⟩)
    · rwa [insert_union_erase hbρ] at h3
  · rfl

/-- `colK` raises the degree by one. -/
theorem colK_grade (B : Finset V) (n : ℤ) (c : Finset V → Finset V → ℤ) (hc : c ∈ gradeT V n) :
    colK B c ∈ gradeT V (n + 1) := by
  rw [mem_gradeT_iff] at hc ⊢
  intro σ ρ hρ
  rw [colK_apply]
  refine Finset.sum_eq_zero (fun b hb => ?_)
  have hbρ := (Finset.mem_sdiff.1 hb).1
  split_ifs
  · rw [hc _ _ ?_, mul_zero]
    rw [Finset.card_erase_of_mem hbρ]
    have := Finset.card_pos.2 ⟨b, hbρ⟩
    omega
  · rfl

/-- `colK` lowers the number of marked vertices by one. -/
theorem colK_layer (B : Finset V) (k : ℕ) (c : Finset V → Finset V → ℤ)
    (hc : ∀ σ ρ : Finset V, σ.card ≠ k → c σ ρ = 0) (σ : Finset V) (hσ : k ≤ σ.card)
    (ρ : Finset V) : colK B c σ ρ = 0 := by
  rw [colK_apply]
  refine Finset.sum_eq_zero (fun b hb => ?_)
  have hbσ := (Finset.mem_sdiff.1 hb).2
  split_ifs
  · rw [hc _ _ ?_, mul_zero]
    rw [Finset.card_insert_of_notMem hbσ]
    omega
  · rfl

/-- Column exactness (Koszul): `idcU (colK c) + colK (idcU c) = c` at every cell `(σ, ρ)` whose union
`σ ∪ ρ` meets `B` (pivot `b`). -/
theorem col_identity (B : Finset V) (c : Finset V → Finset V → ℤ) (σ ρ : Finset V) (hσB : σ ⊆ B)
    (hdis : Disjoint σ ρ) (b : V) (hb : IsPiv B (σ ∪ ρ) b) :
    idcU B (colK B c) σ ρ + colK B (idcU B c) σ ρ = c σ ρ := by
  have hbB : b ∈ B := (Finset.mem_inter.1 hb.1).2
  have hbτ : b ∈ σ ∪ ρ := (Finset.mem_inter.1 hb.1).1
  have hS : (σ ∩ B) \ ρ = σ := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨⟨h, _⟩, _⟩
      exact h
    · intro h
      exact ⟨⟨h, hσB h⟩, Finset.disjoint_left.1 hdis h⟩
  have h1 : idcU B (colK B c) σ ρ = ∑ v ∈ σ, sign (insert v ρ) v *
      (if b ∈ insert v ρ \ σ.erase v then
        sign (insert v ρ) b * c (insert b (σ.erase v)) ((insert v ρ).erase b) else 0) := by
    rw [idcU_apply, hS]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [colK_apply_of_piv B c (σ.erase v) (insert v ρ) b (by rwa [union_erase_insert hv])]
  rw [h1, colK_apply_of_piv B _ σ ρ b hb]
  rcases Finset.mem_union.1 hbτ with hbσ | hbρ
  ·
    have hbρ : b ∉ ρ := Finset.disjoint_left.1 hdis hbσ
    rw [ite_eq_right (fun h => hbρ (Finset.mem_sdiff.1 h).1), add_zero]
    rw [Finset.sum_eq_single b]
    · rw [ite_eq_left (Finset.mem_sdiff.2 ⟨Finset.mem_insert_self b ρ, Finset.notMem_erase b σ⟩),
        Finset.insert_erase hbσ, Finset.erase_insert hbρ, ← mul_assoc, sign_mul_self, one_mul]
    · intro v _ hvb
      rw [ite_eq_right, mul_zero]
      intro h
      exact (Finset.mem_sdiff.1 h).2 (Finset.mem_erase.2 ⟨Ne.symm hvb, hbσ⟩)
    · intro h
      exact absurd hbσ h
  ·
    have hbσ : b ∉ σ := fun h => Finset.disjoint_left.1 hdis h hbρ
    rw [ite_eq_left (Finset.mem_sdiff.2 ⟨hbρ, hbσ⟩)]
    have hS' : (insert b σ ∩ B) \ ρ.erase b = insert b σ := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨⟨h, _⟩, _⟩
        exact h
      · rintro (rfl | h)
        · exact ⟨⟨Or.inl rfl, hbB⟩, fun h' => h'.1 rfl⟩
        · exact ⟨⟨Or.inr h, hσB h⟩, fun h' => Finset.disjoint_left.1 hdis h h'.2⟩
    rw [idcU_apply, hS', Finset.sum_insert hbσ, Finset.insert_erase hbρ, Finset.erase_insert hbσ]
    have hsum : (∑ v ∈ σ, sign (insert v ρ) v *
        (if b ∈ insert v ρ \ σ.erase v then
          sign (insert v ρ) b * c (insert b (σ.erase v)) ((insert v ρ).erase b) else 0)) +
        sign ρ b * (∑ v ∈ σ, sign (insert v (ρ.erase b)) v *
          c ((insert b σ).erase v) (insert v (ρ.erase b))) = 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun v hv => ?_)
      have hvb : v ≠ b := fun h => hbσ (h ▸ hv)
      have hvρ : v ∉ ρ := Finset.disjoint_left.1 hdis hv
      rw [ite_eq_left (Finset.mem_sdiff.2 ⟨Finset.mem_insert_of_mem hbρ,
        fun h => hbσ (Finset.mem_of_mem_erase h)⟩)]
      have e : c (insert b (σ.erase v)) ((insert v ρ).erase b) =
          c ((insert b σ).erase v) (insert v (ρ.erase b)) := by
        rw [Finset.erase_insert_of_ne hvb, Finset.erase_insert_of_ne (Ne.symm hvb)]
      rw [e, show ∀ p q r s X : ℤ, p * (q * X) + r * (s * X) = (p * q + r * s) * X from
        fun _ _ _ _ _ => by ring, sign_exchange ρ v b hvρ hbρ hvb, zero_mul]
    rw [show ∀ S₁ s c₀ S₂ : ℤ, S₁ + s * (s * c₀ + S₂) = (S₁ + s * S₂) + (s * s) * c₀ from
      fun _ _ _ _ => by ring, hsum, sign_mul_self, zero_add, one_mul]

/-- The top layer of `x`: its restriction to the cells outside `colSub Δ A` with `|σ| = k`. -/
def topLayer (Δ : Finset (Finset V)) (A : Finset V) (k : ℕ) (x : Finset V → Finset V → ℤ) :
    Finset V → Finset V → ℤ :=
  fun σ ρ => if σ.card = k ∧ ¬ (σ = ∅ ∧ ρ ∈ induced Δ A) then x σ ρ else 0

theorem topLayer_apply (Δ : Finset (Finset V)) (A : Finset V) (k : ℕ)
    (x : Finset V → Finset V → ℤ) (σ ρ : Finset V) :
    topLayer Δ A k x σ ρ = if σ.card = k ∧ ¬ (σ = ∅ ∧ ρ ∈ induced Δ A) then x σ ρ else 0 := rfl

/-- The induction on the largest number of marked vertices outside the column subcomplex. -/
theorem col_layers (hC : ChainFacts V) (Δ : Finset (Finset V)) (A : Finset V) (hΔ : IsComplex Δ)
    (n : ℤ) (k : ℕ) :
    ∀ x ∈ cellsT Δ Aᶜ ⊓ gradeT V n, idcD Aᶜ x ∈ colSub Δ A →
      (∀ σ ρ : Finset V, ¬ (σ = ∅ ∧ ρ ∈ induced Δ A) → k ≤ σ.card → x σ ρ = 0) →
      ∃ y ∈ cellsT Δ Aᶜ ⊓ gradeT V (n + 1), x - idcD Aᶜ y ∈ colSub Δ A := by
  induction k with
  | zero =>
    intro x _ _ hv
    refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero, sub_zero, mem_colSub_iff]
    intro σ ρ h
    exact hv σ ρ h (Nat.zero_le _)
  | succ k ih =>
    intro x hx hDx hv
    obtain ⟨hxc, hxg⟩ := Submodule.mem_inf.1 hx
    have hxt_c : topLayer Δ A k x ∈ cellsT Δ Aᶜ := by
      rw [mem_cellsT_iff]
      intro σ ρ h
      rw [topLayer_apply]
      split_ifs
      · exact (mem_cellsT_iff _ _ _).1 hxc σ ρ h
      · rfl
    have hxt_g : topLayer Δ A k x ∈ gradeT V n := by
      rw [mem_gradeT_iff]
      intro σ ρ h
      rw [topLayer_apply]
      split_ifs
      · exact (mem_gradeT_iff _ _).1 hxg σ ρ h
      · rfl
    have hxt_layer : ∀ σ ρ : Finset V, σ.card ≠ k → topLayer Δ A k x σ ρ = 0 := by
      intro σ ρ h
      rw [topLayer_apply, ite_eq_right (fun h' => h h'.1)]
    have hu : idcU Aᶜ (topLayer Δ A k x) = 0 := by
      ext σ' ρ'
      rw [Pi.zero_apply, Pi.zero_apply]
      by_cases hcard : σ'.card = k + 1
      · have hne : σ' ≠ ∅ := by
          rintro rfl
          simp at hcard
        have e1 : idcU Aᶜ (topLayer Δ A k x) σ' ρ' = idcU Aᶜ x σ' ρ' := by
          rw [idcU_apply, idcU_apply]
          refine Finset.sum_congr rfl (fun v hv => ?_)
          have hvσ : v ∈ σ' := (Finset.mem_inter.1 (Finset.mem_sdiff.1 hv).1).1
          have hvB : v ∈ Aᶜ := (Finset.mem_inter.1 (Finset.mem_sdiff.1 hv).1).2
          rw [topLayer_apply, ite_eq_left ⟨by rw [Finset.card_erase_of_mem hvσ]; omega,
            fun h => insert_notMem_induced Δ A ρ' v hvB h.2⟩]
        have e2 : idcH x σ' ρ' = 0 := by
          rw [idcH_apply, gbd_apply]
          refine Finset.sum_eq_zero (fun v _ => ?_)
          rw [hv σ' (insert v ρ') (fun h => hne h.1) (by omega), mul_zero]
        have e3 : idcD Aᶜ x σ' ρ' = 0 := (mem_colSub_iff _ _ _).1 hDx σ' ρ' (fun h => hne h.1)
        rw [idcD_apply, e2, zero_add] at e3
        rw [e1, e3]
      · rw [idcU_apply]
        refine Finset.sum_eq_zero (fun v hv => ?_)
        have hvσ : v ∈ σ' := (Finset.mem_inter.1 (Finset.mem_sdiff.1 hv).1).1
        rw [hxt_layer _ _ ?_, mul_zero]
        rw [Finset.card_erase_of_mem hvσ]
        have := Finset.card_pos.2 ⟨v, hvσ⟩
        omega
    have hK : idcU Aᶜ (colK Aᶜ (topLayer Δ A k x)) = topLayer Δ A k x := by
      ext σ ρ
      by_cases hcell : σ ⊆ Aᶜ ∧ Disjoint σ ρ ∧ σ ∪ ρ ∈ Δ
      · by_cases hne : ((σ ∪ ρ) ∩ Aᶜ).Nonempty
        · obtain ⟨b, hb⟩ := piv_exists hne
          have h := col_identity Aᶜ (topLayer Δ A k x) σ ρ hcell.1 hcell.2.1 b hb
          rw [hu, map_zero, Pi.zero_apply, Pi.zero_apply, add_zero] at h
          exact h
        · have hσ : σ = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro z hz
            exact hne ⟨z, Finset.mem_inter.2 ⟨Finset.mem_union_left _ hz, hcell.1 hz⟩⟩
          subst hσ
          rw [idcU_apply, topLayer_apply, ite_eq_right]
          · simp
          · rintro ⟨_, h⟩
            apply h
            refine ⟨rfl, Finset.mem_filter.2 ⟨by simpa using hcell.2.2, ?_⟩⟩
            intro z hz
            by_contra hzA
            exact hne ⟨z, Finset.mem_inter.2 ⟨Finset.mem_union_right _ hz, Finset.mem_compl.2 hzA⟩⟩
      · rw [(mem_cellsT_iff _ _ _).1 (idcU_cells _ _ _ (colK_cells _ _ _ hxt_c)) σ ρ hcell,
          (mem_cellsT_iff _ _ _).1 hxt_c σ ρ hcell]
    have hw : colK Aᶜ (topLayer Δ A k x) ∈ cellsT Δ Aᶜ ⊓ gradeT V (n + 1) :=
      Submodule.mem_inf.2 ⟨colK_cells _ _ _ hxt_c, colK_grade _ _ _ hxt_g⟩
    obtain ⟨hwc, hwg⟩ := Submodule.mem_inf.1 hw
    have hDw : idcD Aᶜ (colK Aᶜ (topLayer Δ A k x)) ∈ cellsT Δ Aᶜ ⊓ gradeT V n :=
      Submodule.mem_inf.2 ⟨hC.idcD_cells Δ Aᶜ hΔ _ hwc, hC.idcD_grade Aᶜ n _ hwg⟩
    have hx' : x - idcD Aᶜ (colK Aᶜ (topLayer Δ A k x)) ∈ cellsT Δ Aᶜ ⊓ gradeT V n :=
      sub_mem hx hDw
    have hDx' : idcD Aᶜ (x - idcD Aᶜ (colK Aᶜ (topLayer Δ A k x))) ∈ colSub Δ A := by
      rw [map_sub, hC.idcD_idcD, sub_zero]
      exact hDx
    have hv' : ∀ σ ρ : Finset V, ¬ (σ = ∅ ∧ ρ ∈ induced Δ A) → k ≤ σ.card →
        (x - idcD Aᶜ (colK Aᶜ (topLayer Δ A k x))) σ ρ = 0 := by
      intro σ ρ h hk
      have hw0 : idcH (colK Aᶜ (topLayer Δ A k x)) σ ρ = 0 := by
        rw [idcH_apply]
        have h0 : colK Aᶜ (topLayer Δ A k x) σ = 0 :=
          funext (colK_layer Aᶜ k _ hxt_layer σ hk)
        rw [h0, map_zero]
        rfl
      have hu' : idcU Aᶜ (colK Aᶜ (topLayer Δ A k x)) σ ρ = topLayer Δ A k x σ ρ := by
        rw [hK]
      rw [Pi.sub_apply, Pi.sub_apply, idcD_apply, hw0, zero_add, hu', topLayer_apply]
      by_cases hk' : σ.card = k
      · rw [ite_eq_left ⟨hk', h⟩, sub_self]
      · rw [ite_eq_right (fun h' => hk' h'.1), hv σ ρ h (by omega), sub_zero]
    obtain ⟨y', hy', hxy'⟩ := ih _ hx' hDx' hv'
    refine ⟨y' + colK Aᶜ (topLayer Δ A k x), add_mem hy' hw, ?_⟩
    have e : x - idcD Aᶜ (y' + colK Aᶜ (topLayer Δ A k x)) =
        x - idcD Aᶜ (colK Aᶜ (topLayer Δ A k x)) - idcD Aᶜ y' := by
      rw [map_add]
      abel
    rw [e]
    exact hxy'

/-- (internal) The Koszul columns (fixed `τ = σ ∪ ρ ⊄ A`) are exact; induction on the largest `|σ ∪ ρ|`
outside the column subcomplex (for homogeneous chains: the largest `|σ|`, `col_layers`). -/
theorem col_relAcyclic (hC : ChainFacts V) (Δ : Finset (Finset V)) (A : Finset V) (hΔ : IsComplex Δ)
    (n : ℤ) : RelAcyclic (idcD Aᶜ) (gradeT V) (colSub Δ A) (cellsT Δ Aᶜ) n := by
  unfold RelAcyclic
  intro x hx hDx
  exact col_layers hC Δ A hΔ n (Fintype.card V + 1) x hx hDx (fun σ ρ _ h => absurd h (by
    have := Finset.card_le_univ σ
    omega))

theorem colFacts (hC : ChainFacts V) : ColFacts V :=
  fun Δ A hΔ => ⟨col_transport hC Δ A hΔ, col_le_cells Δ A, fun n => col_relAcyclic hC Δ A hΔ n⟩

end F1.Cols
