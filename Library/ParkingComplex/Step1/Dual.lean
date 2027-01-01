/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Defs

@[expose] public section

/-!
# The slants of an orientation form a copy of the cochains

HAND PROOF. Let `Δ` be a homology `d`-sphere with an orientation `ζ` (a `d`-cycle with the value `1`
or `-1` on each facet), and let `B` be a set of vertices. Put `ε σ = (-1)^(|σ|(|σ|-1)/2)` and `Φ c =
∑_σ c(σ) ε(σ) slant ζ σ`.

(1) `Φ` commutes with the differentials: since `ζ` is a cycle, the total differential of `slant ζ σ`
is the signed sum of the `slant ζ (σ ∪ v)` for `v ∈ B ∖ σ`. After the change of the index `s = σ ∪
v` the coefficient at `s` is the coboundary of `c`, because `ε (s ∖ v) · (-1)^#{x ∈ s ∖ v : v < x} =
sign s v · ε s` (`eps_sign`, from `C(k+1,2) = C(k,2) + k`).

(2) The image of the chains of `Δ[B]` is the span `rowSub` of the slants at the faces of `Δ[B]`. An
entry of `slant ζ σ` at `(σ, ρ)` is `0` unless `|σ| + |ρ| = d + 1`, so `Φ` carries dimension `-n` to
degree `n + d` (`phi_map_grade`).

(3) `Φ` is injective: a face `σ` is in a facet `F` with `d + 1` vertices, and the entry of `Φ c` at
`(σ, F ∖ σ)` is `± c(σ)`, because `ζ F = ±1` (`phi_inj`).

So the cochain complex of `Δ[B]` is the complex `rowSub` with the shift `d` (`dual_transport`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F1.Dual

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type*} [LinearOrder V] [Fintype V]

omit [LinearOrder V] [Fintype V] in
theorem mem_supp {K : Finset (Finset V)} {c : Finset V → ℤ} :
    c ∈ supp K ↔ ∀ s, s ∉ K → c s = 0 := Iff.rfl

omit [LinearOrder V] [Fintype V] in
theorem mem_gradeC {n : ℤ} {c : Finset V → ℤ} :
    c ∈ gradeC V n ↔ ∀ s : Finset V, (s.card : ℤ) ≠ n + 1 → c s = 0 := Iff.rfl

omit [LinearOrder V] [Fintype V] in
theorem mem_gradeT {n : ℤ} {c : Finset V → Finset V → ℤ} :
    c ∈ gradeT V n ↔ ∀ σ ρ : Finset V, (ρ.card : ℤ) ≠ n → c σ ρ = 0 := Iff.rfl

omit [Fintype V] in
theorem gcobd_apply (K : Finset (Finset V)) (c : Finset V → ℤ) (s : Finset V) :
    gcobd K c s = if s ∈ K then ∑ v ∈ s, sign s v * c (s.erase v) else 0 := rfl

/-- The twist `ε σ = (-1)^(|σ| choose 2)`. -/
def eps (σ : Finset V) : ℤ := (-1) ^ (σ.card.choose 2)

omit [LinearOrder V] [Fintype V] in
theorem eps_mul_self (σ : Finset V) : eps σ * eps σ = 1 := by
  unfold eps
  rw [← mul_pow]
  norm_num

omit [LinearOrder V] [Fintype V] in
theorem eps_ne_zero (σ : Finset V) : eps σ ≠ 0 := pow_ne_zero _ (by norm_num)

theorem choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]

omit [Fintype V] in
/-- EXACT sign identity: for `v ∈ s`,
`ε (s ∖ v) * (-1)^#{x ∈ s ∖ v : v < x} = sign s v * ε s`
(`C(k+1, 2) = C(k, 2) + k` with `k = |s ∖ v| = #{x < v} + #{x > v}`). -/
theorem eps_sign (s : Finset V) {v : V} (hv : v ∈ s) :
    eps (s.erase v) * (-1 : ℤ) ^ ((s.erase v).filter (fun x => v < x)).card =
      sign s v * eps s := by
  have hs : s.card = (s.erase v).card + 1 := (Finset.card_erase_add_one hv).symm
  have hlt : s.filter (fun u => u < v) = (s.erase v).filter (fun u => u < v) := by
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
    simp
  have hcongr : (s.erase v).filter (fun u => u < v) = (s.erase v).filter (fun x => ¬ v < x) := by
    apply Finset.filter_congr
    intro x hx
    have hne : x ≠ v := Finset.ne_of_mem_erase hx
    constructor
    · intro h
      exact not_lt.mpr h.le
    · intro h
      exact lt_of_le_of_ne (not_lt.mp h) hne
  have hab : ((s.erase v).filter (fun x => v < x)).card + ((s.erase v).filter (fun u => u < v)).card
      = (s.erase v).card := by
    rw [hcongr]
    exact Finset.card_filter_add_card_filter_not _
  unfold eps sign
  rw [hs, choose_two_succ, hlt]
  rw [← hab]
  generalize ((s.erase v).filter (fun x => v < x)).card = a
  generalize ((s.erase v).filter (fun u => u < v)).card = b
  rw [← pow_add, ← pow_add]
  have h2 : b + ((a + b).choose 2 + (a + b)) = ((a + b).choose 2 + a) + 2 * b := by ring
  rw [h2, pow_add _ ((a + b).choose 2 + a), pow_mul]
  norm_num

/-- `Φ c = ∑_σ (c σ * ε σ) • slant ζ σ`. -/
def phi (ζ : Finset V → ℤ) : (Finset V → ℤ) →ₗ[ℤ] (Finset V → Finset V → ℤ) where
  toFun c := ∑ σ : Finset V, (c σ * eps σ) • slant ζ σ
  map_add' a b := by
    simp only [Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
  map_smul' r a := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul, mul_assoc]

theorem phi_def (ζ c : Finset V → ℤ) : phi ζ c = ∑ σ : Finset V, (c σ * eps σ) • slant ζ σ := rfl

omit [Fintype V] in
theorem slant_apply_of_ne (ζ : Finset V → ℤ) {σ σ' : Finset V} (h : σ' ≠ σ) (ρ : Finset V) :
    slant ζ σ σ' ρ = 0 := by
  simp [slant, h]

omit [Fintype V] in
theorem slant_apply_eq_ite (ζ : Finset V → ℤ) (σ σ' ρ : Finset V) :
    slant ζ σ σ' ρ = if σ' = σ then slant ζ σ' σ' ρ else 0 := by
  by_cases h : σ' = σ
  · subst h
    simp
  · rw [ite_eq_right h, slant_apply_of_ne ζ h]

/-- Row `σ` of `Φ c` is `(c σ * ε σ) •` (row `σ` of `slant ζ σ`). -/
theorem phi_apply (ζ c : Finset V → ℤ) (σ ρ : Finset V) :
    phi ζ c σ ρ = c σ * eps σ * slant ζ σ σ ρ := by
  rw [phi_def, Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single σ]
  · simp only [Pi.smul_apply, smul_eq_mul]
  · intro τ _ hτ
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [slant_apply_of_ne ζ (Ne.symm hτ), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ σ) h

omit [Fintype V] in
/-- Off `Δ` the slants vanish: every `σ ∪ ρ ⊇ σ` lies outside `Δ`. -/
theorem slant_eq_zero_of_not_mem {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) {ζ : Finset V → ℤ}
    (hζ : ζ ∈ supp Δ) {σ : Finset V} (hσ : σ ∉ Δ) (σ' ρ : Finset V) : slant ζ σ σ' ρ = 0 := by
  unfold slant
  split_ifs with h
  · rw [mem_supp.mp hζ (σ ∪ ρ) (fun hm => hσ (hΔ.2 _ hm σ Finset.subset_union_left)), mul_zero]
  · rfl

omit [Fintype V] in
/-- Degrees: the entry of `slant ζ σ` at `(σ', ρ)` vanishes unless `|σ| + |ρ| = d + 1`. -/
theorem slant_grade {d : ℤ} {ζ : Finset V → ℤ} (hζ : ζ ∈ gradeC V d) {σ σ' ρ : Finset V}
    (h : (σ.card : ℤ) + ρ.card ≠ d + 1) : slant ζ σ σ' ρ = 0 := by
  unfold slant
  split_ifs with h'
  · rw [mem_gradeC.mp hζ (σ ∪ ρ) (by rw [Finset.card_union_of_disjoint h'.2]; push_cast; exact h),
      mul_zero]
  · rfl

/-- `idcD B (slant ζ σ) = ∑_{v ∈ B ∖ σ} (-1)^#{x ∈ σ : v < x} • slant ζ (insert v σ)` for a cycle `ζ`. -/
theorem idcD_slant (hC : ChainFacts V) (B : Finset V) {ζ : Finset V → ℤ} (hζ : gbd ζ = 0)
    (σ : Finset V) :
    idcD B (slant ζ σ) =
      ∑ v ∈ B \ σ, ((-1 : ℤ) ^ (σ.filter (fun x => v < x)).card) • slant ζ (insert v σ) := by
  rw [idcD, LinearMap.add_apply, hC.slant_cycle ζ σ hζ, zero_add, hC.slant_u]

/-- Reindexing `(σ, v) ↦ s = insert v σ` (`v ∈ B`, `v ∉ σ`). -/
theorem reindex (B s : Finset V) (g : Finset V → V → ℤ) :
    ∑ σ : Finset V, ∑ v ∈ B \ σ, (if s = insert v σ then g σ v else 0) =
      ∑ v ∈ B, if v ∈ s then g (s.erase v) v else 0 := by
  rw [Finset.sum_comm' (t' := B) (s' := fun v => Finset.univ.filter (fun σ : Finset V => v ∉ σ))
    (fun σ v => by
      simp only [Finset.mem_univ, Finset.mem_sdiff, Finset.mem_filter, true_and]
      tauto)]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v ∈ s
  · rw [ite_eq_left hv, Finset.sum_eq_single (s.erase v)]
    · rw [ite_eq_left (Finset.insert_erase hv).symm]
    · intro σ hσ hne
      have hvσ : v ∉ σ := (Finset.mem_filter.mp hσ).2
      rw [ite_eq_right]
      intro h
      apply hne
      rw [h, Finset.erase_insert hvσ]
    · intro h
      exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase v s⟩)).elim
  · rw [ite_eq_right hv]
    apply Finset.sum_eq_zero
    intro σ _
    rw [ite_eq_right]
    intro h
    apply hv
    rw [h]
    exact Finset.mem_insert_self v σ

/-- The entries of `idcD B (Φ x)`, reindexed by the target face `s`. -/
theorem idcD_phi_apply (hC : ChainFacts V) (B : Finset V) {ζ : Finset V → ℤ} (hζ : gbd ζ = 0)
    (x : Finset V → ℤ) (s ρ : Finset V) :
    idcD B (phi ζ x) s ρ = ∑ v ∈ B, if v ∈ s then
      x (s.erase v) * eps (s.erase v) * (-1 : ℤ) ^ ((s.erase v).filter (fun y => v < y)).card
        * slant ζ s s ρ else 0 := by
  have key := reindex B s (fun σ v =>
    x σ * eps σ * (-1 : ℤ) ^ (σ.filter (fun y => v < y)).card * slant ζ s s ρ)
  rw [← key, phi_def, map_sum]
  simp only [map_smul, idcD_slant hC B hζ, Finset.smul_sum, smul_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro v _
  rw [slant_apply_eq_ite ζ (insert v σ) s ρ]
  split_ifs with h
  · rfl
  · rw [mul_zero]

/-- (2): `Φ (gcobd K x) = idcD B (Φ x)` for `x` supported on `K = Δ[B]`. -/
theorem phi_comm (hC : ChainFacts V) {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) (B : Finset V)
    {ζ : Finset V → ℤ} (hζs : ζ ∈ supp Δ) (hζc : gbd ζ = 0)
    (x : Finset V → ℤ) (hx : x ∈ supp (induced Δ B)) :
    phi ζ (gcobd (induced Δ B) x) = idcD B (phi ζ x) := by
  funext s ρ
  rw [phi_apply, idcD_phi_apply hC B hζc x s ρ, gcobd_apply]
  by_cases hsK : s ∈ induced Δ B
  · have hsB : s ⊆ B := (Finset.mem_filter.mp hsK).2
    rw [ite_eq_left hsK, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsB, Finset.sum_mul,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v hv
    rw [mul_assoc (x (s.erase v)) (eps (s.erase v)), eps_sign s hv]
    ring
  · rw [ite_eq_right hsK, zero_mul, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro v hvB
    split_ifs with hvs
    · by_cases hsB : s ⊆ B
      · have hsΔ : s ∉ Δ := fun h => hsK (Finset.mem_filter.mpr ⟨h, hsB⟩)
        rw [slant_eq_zero_of_not_mem hΔ hζs hsΔ, mul_zero]
      · have hx0 : x (s.erase v) = 0 := by
          apply mem_supp.mp hx
          intro hm
          apply hsB
          intro w hw
          by_cases hwv : w = v
          · rw [hwv]
            exact hvB
          · exact (Finset.mem_filter.mp hm).2 (Finset.mem_erase.mpr ⟨hwv, hw⟩)
        rw [hx0]
        ring
    · rfl

/-- The row subcomplex lies in the image of the chains of `Δ[B]` (each slant is `Φ` of `ε σ` at `σ`). -/
theorem rowSub_le_map (Δ : Finset (Finset V)) (B : Finset V) (ζ : Finset V → ℤ) :
    rowSub Δ B ζ ≤ (supp (induced Δ B)).map (phi ζ) := by
  rw [rowSub, Submodule.span_le]
  rintro _ ⟨σ, hσ, rfl⟩
  refine Submodule.mem_map.mpr ⟨fun t => if t = σ then eps σ else 0, ?_, ?_⟩
  · refine mem_supp.mpr (fun t ht => ?_)
    rw [ite_eq_right]
    rintro rfl
    exact ht hσ
  · funext σ' ρ
    rw [phi_apply]
    by_cases h : σ' = σ
    · subst h
      rw [ite_eq_left rfl, eps_mul_self, one_mul]
    · rw [ite_eq_right h, zero_mul, zero_mul, slant_apply_of_ne ζ h]

/-- The image of the chains of `Δ[B]` lies in the row subcomplex. -/
theorem map_le_rowSub (Δ : Finset (Finset V)) (B : Finset V) (ζ : Finset V → ℤ) :
    (supp (induced Δ B)).map (phi ζ) ≤ rowSub Δ B ζ := by
  rintro _ ⟨x, hx, rfl⟩
  rw [phi_def]
  apply Submodule.sum_mem
  intro σ _
  by_cases hσ : σ ∈ induced Δ B
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, hσ, rfl⟩)
  · rw [mem_supp.mp hx σ hσ, zero_mul, zero_smul]
    exact Submodule.zero_mem _

/-- (3): `Φ` maps the cochains of `Δ[B]` of index `n` (dimension `-n`) onto `rowSub ⊓ gradeT (n + d)`. -/
theorem phi_map_grade (Δ : Finset (Finset V)) (d : ℤ) (ζ : Finset V → ℤ) (B : Finset V)
    (hζg : ζ ∈ gradeC V d) (n : ℤ) :
    (supp (induced Δ B) ⊓ gradeRev V n).map (phi ζ) = rowSub Δ B ζ ⊓ gradeT V (n + d) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hxs, hxg⟩ := Submodule.mem_inf.mp hx
    refine Submodule.mem_inf.mpr ⟨map_le_rowSub Δ B ζ (Submodule.mem_map_of_mem hxs), ?_⟩
    refine mem_gradeT.mpr (fun σ ρ hρ => ?_)
    rw [phi_apply]
    by_cases hσ : (σ.card : ℤ) = -n + 1
    · rw [slant_grade hζg (by omega), mul_zero]
    · rw [mem_gradeC.mp hxg σ hσ, zero_mul, zero_mul]
  · intro r hr
    obtain ⟨hr1, hr2⟩ := Submodule.mem_inf.mp hr
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp (rowSub_le_map Δ B ζ hr1)
    refine Submodule.mem_map.mpr
      ⟨fun σ => if (σ.card : ℤ) = -n + 1 then c σ else 0, ?_, ?_⟩
    · refine Submodule.mem_inf.mpr ⟨mem_supp.mpr (fun σ hσ => ?_), mem_gradeC.mpr (fun σ hσ => ?_)⟩
      · simp only [mem_supp.mp hc σ hσ, ite_self]
      · simp only [ite_eq_right hσ]
    · funext σ ρ
      rw [phi_apply, phi_apply]
      split_ifs with hσ
      · rfl
      · rw [zero_mul, zero_mul]
        by_cases hρ : (ρ.card : ℤ) = n + d
        · rw [slant_grade hζg (by omega), mul_zero]
        · have h0 := mem_gradeT.mp hr2 σ ρ hρ
          rw [phi_apply] at h0
          exact h0.symm

/-- (4): `Φ` is injective on the chains of `Δ[B]`. -/
theorem phi_inj (hS : SphereFacts V) {Δ : Finset (Finset V)} {d : ℤ} {ζ : Finset V → ℤ}
    (B : Finset V) (hΔ : IsHomologySphere Δ d)
    (hζF : ∀ F ∈ Δ, (F.card : ℤ) = d + 1 → ζ F = 1 ∨ ζ F = -1)
    (x : Finset V → ℤ) (hx : x ∈ supp (induced Δ B)) (h0 : phi ζ x = 0) : x = 0 := by
  funext σ
  by_cases hσ : σ ∈ induced Δ B
  · have hσΔ : σ ∈ Δ := (Finset.mem_filter.mp hσ).1
    obtain ⟨F, hF, hσF, hFc⟩ := hS.sphere_facet Δ d hΔ σ hσΔ
    have h1 := congrFun (congrFun h0 σ) (F \ σ)
    rw [phi_apply] at h1
    have hdisj : Disjoint σ (F \ σ) := Finset.disjoint_sdiff
    have hun : σ ∪ (F \ σ) = F := Finset.union_sdiff_of_subset hσF
    simp only [slant, true_and, ite_eq_left hdisj, hun, Pi.zero_apply] at h1
    have hz : ζ F ≠ 0 := by
      rcases hζF F hF hFc with h | h <;> rw [h] <;> norm_num
    have ht : theta σ (F \ σ) ≠ 0 := pow_ne_zero _ (by norm_num)
    rcases mul_eq_zero.mp h1 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd h (eps_ne_zero σ)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h ht
      · exact absurd h hz
  · exact mem_supp.mp hx σ hσ

/-- (internal) The transport from the cochain complex of `Δ[B]` to the row subcomplex, shift `d`, by
`Φ c = ∑_σ (c σ * ε σ) • slant ζ σ`, `ε σ = (-1)^(|σ| choose 2)`. -/
theorem dual_transport (hC : ChainFacts V) (hS : SphereFacts V) (Δ : Finset (Finset V)) (d : ℤ)
    (ζ : Finset V → ℤ) (B : Finset V) (hΔ : IsHomologySphere Δ d) (hζ : IsOrient Δ d ζ) :
    Transport (gcobd (induced Δ B)) (gradeRev V) (supp (induced Δ B)) (idcD B) (gradeT V)
      (rowSub Δ B ζ) d := by
  obtain ⟨hζ1, hζc, hζF⟩ := hζ
  have hζs : ζ ∈ supp Δ := (Submodule.mem_inf.mp hζ1).1
  have hζg : ζ ∈ gradeC V d := (Submodule.mem_inf.mp hζ1).2
  exact ⟨phi ζ, fun x _ => hC.gcobd_supp _ x, fun x hx => phi_comm hC hΔ.1 B hζs hζc x hx,
    fun n => phi_map_grade Δ d ζ B hζg n, fun x hx h0 => phi_inj hS B hΔ hζF x hx h0⟩

theorem dualFacts (hC : ChainFacts V) (hS : SphereFacts V) : DualFacts V :=
  fun Δ d ζ B hΔ hζ => dual_transport hC hS Δ d ζ B hΔ hζ

end F1.Dual
