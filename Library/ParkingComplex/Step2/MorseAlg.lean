/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step1.Main
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

/-!
# Homology of a complex with an acyclic matching

HAND PROOF. Let `M` be a matching of the faces of a complex `Δ`, with pairs `(σ, τ)` of a face `σ`
and a face `τ` with one vertex more, and let `r` be a level function that becomes smaller along each
gradient step. Let `U` be the chains supported on the upper faces `τ`.

(1) A chain `c` in `U` whose boundary is `0` at each lower face is `0`: at a pair of the highest
level with `c(τ) ≠ 0` only `τ` contributes to the boundary at `σ` (`eq_zero_of_uSupp`). (2) For each
`y` there is a chain `c` in `U` whose boundary has the values of `y` at the lower faces: solve first
at the pairs of the highest level and then go down (`exists_sol_aux`). So `c = sol y` is unique,
linear in `y`, and raises the dimension by one.

(3) Let `z` be a cycle. The chain `w = z - ∂(sol z)` is a cycle and is `0` at the lower faces. If it
is `0` also at the critical faces, it is in `U`, so it is `0` by (1), and `z` is a boundary
(`cycle_eq_bd`). If all critical faces have dimension `d`, this holds for each cycle of a dimension
other than `d`; so the homology is `0` there.

(4) In dimension `d` let `θ(z)` be the values of `z - ∂(sol z)` at the critical faces. By (3) the
kernel of `θ` is the group of the boundaries (`ker_theta`; for a boundary `∂w` the chain `w` has no
critical face, so it is in `U` up to a correction that (1) and (2) control). `θ` is surjective: for
a critical face `σ` the chain `[σ] - sol(∂[σ])` is a cycle with the value `1` at `σ` and `0` at the
other critical faces (`theta_surjective`). So `H~_d` is free on the critical faces.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F2.MorseAlg

open F1 F2

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type*} [LinearOrder V]

/-- (internal) The chains supported on the upper faces `p.2` of the pairs of `M`. -/
def USupp (M : Finset (Finset V × Finset V)) (c : Finset V → ℤ) : Prop :=
  ∀ s, (∀ p ∈ M, p.2 ≠ s) → c s = 0

/-- (internal) The elementary chain `[t]`. -/
def elem (t : Finset V) : Finset V → ℤ :=
  fun s => if s = t then 1 else 0

omit [LinearOrder V] in
theorem gradeC_zero {n : ℤ} {c : Finset V → ℤ} (h : c ∈ gradeC V n) {s : Finset V}
    (hs : (s.card : ℤ) ≠ n + 1) : c s = 0 :=
  (F1.Bridge.mem_gradeC_iff n c).1 h s hs

omit [LinearOrder V] in
theorem supp_zero {K : Finset (Finset V)} {c : Finset V → ℤ} (h : c ∈ supp K) {s : Finset V}
    (hs : s ∉ K) : c s = 0 :=
  (F1.Bridge.mem_supp_iff K c).1 h s hs

theorem sign_mul_self (s : Finset V) (v : V) : sign s v * sign s v = 1 := by
  unfold sign
  rw [← mul_pow]
  norm_num

theorem sign_ne_zero (s : Finset V) (v : V) : sign s v ≠ 0 := by
  unfold sign
  exact pow_ne_zero _ (by norm_num)

theorem exists_insert_of_cover {s t : Finset V} (h : IsCover s t) : ∃ u ∉ s, insert u s = t :=
  Finset.exists_eq_insert_iff.2 ⟨h.1, h.2.symm⟩

theorem cover_insert {s : Finset V} {v : V} (hv : v ∉ s) : IsCover s (insert v s) :=
  ⟨Finset.subset_insert v s, Finset.card_insert_of_notMem hv⟩

theorem insert_ne_insert {s : Finset V} {u v : V} (hu : u ∉ s) (huv : v ≠ u) :
    insert v s ≠ insert u s := by
  intro heq
  have : u ∈ insert v s := heq ▸ Finset.mem_insert_self u s
  rcases Finset.mem_insert.1 this with h1 | h1
  · exact huv h1.symm
  · exact hu h1

section Fin

variable [Fintype V]

/-- The boundary at `σ` when only the face `insert u σ` among the cofaces of `σ` carries a coefficient. -/
theorem gbd_apply_insert (c : Finset V → ℤ) (σ : Finset V) (u : V) (hu : u ∉ σ)
    (h : ∀ v, v ∉ σ → v ≠ u → c (insert v σ) = 0) :
    gbd c σ = sign (insert u σ) u * c (insert u σ) := by
  rw [F1.Bridge.gbd_apply, Finset.sum_eq_single u]
  · intro v hv hvu
    rw [h v (Finset.mem_compl.1 hv) hvu, mul_zero]
  · intro hu'
    exact absurd (Finset.mem_compl.2 hu) hu'

theorem cover_of_gbd_elem_ne_zero {σ τ : Finset V} (h : gbd (elem τ) σ ≠ 0) : IsCover σ τ := by
  rw [F1.Bridge.gbd_apply] at h
  obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hvt : insert v σ = τ := by
    by_contra hc
    apply hne
    simp [elem, hc]
  rw [← hvt]
  exact cover_insert (Finset.mem_compl.1 hv)

theorem gbd_elem_mul_self {σ τ : Finset V} (h : IsCover σ τ) :
    gbd (elem τ) σ * gbd (elem τ) σ = 1 := by
  obtain ⟨u, hu, rfl⟩ := exists_insert_of_cover h
  rw [gbd_apply_insert (elem (insert u σ)) σ u hu]
  · simp [elem, sign_mul_self]
  · intro v _ hvu
    simp [elem, insert_ne_insert hu hvu]

end Fin

section Triangular

variable [Fintype V] {M : Finset (Finset V × Finset V)} {r : Finset V → ℕ}

/-- (1) A chain supported on the upper faces whose boundary vanishes on every lower face is `0`. -/
theorem eq_zero_of_uSupp (hcov : ∀ p ∈ M, IsCover p.1 p.2) (hr : IsMorseLevel M r)
    (c : Finset V → ℤ) (hc : USupp M c) (hD : ∀ p ∈ M, gbd c p.1 = 0) : c = 0 := by
  by_contra hne
  have hS : (M.filter (fun p => c p.2 ≠ 0)).Nonempty := by
    obtain ⟨s, hs⟩ : ∃ s, c s ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    by_contra hemp
    apply hs
    apply hc
    intro p hp hps
    apply hemp
    exact ⟨p, Finset.mem_filter.2 ⟨hp, by rw [hps]; exact hs⟩⟩
  obtain ⟨p, hpS, hpmax⟩ := Finset.exists_max_image _ (fun p => r p.2) hS
  obtain ⟨hpM, hp0⟩ := Finset.mem_filter.1 hpS
  obtain ⟨u, hu, hpu⟩ := exists_insert_of_cover (hcov p hpM)
  have key := hD p hpM
  rw [gbd_apply_insert c p.1 u hu, hpu] at key
  · exact hp0 ((mul_eq_zero.1 key).resolve_left (sign_ne_zero _ _))
  · intro v hv hvu
    by_contra hcv
    have hex : ¬ ∀ q ∈ M, q.2 ≠ insert v p.1 := fun h => hcv (hc _ h)
    push Not at hex
    obtain ⟨q, hqM, hq2⟩ := hex
    have hqp : q ≠ p := by
      intro hqp
      rw [hqp, ← hpu] at hq2
      exact insert_ne_insert hu hvu hq2.symm
    have hcovq : IsCover p.1 q.2 := by
      rw [hq2]
      exact cover_insert hv
    have hlt := hr q hqM p hpM (Ne.symm hqp) hcovq
    have hle := hpmax q (Finset.mem_filter.2 ⟨hqM, by rw [hq2]; exact hcv⟩)
    omega

/-- (2) Solvability below a level bound `k`, by induction on `k` (the pairs of level `k` are solved first). -/
theorem exists_sol_aux (hcov : ∀ p ∈ M, IsCover p.1 p.2) (hr : IsMorseLevel M r) (k : ℕ) :
    ∀ y : Finset V → ℤ, (∀ p ∈ M, k ≤ r p.2 → y p.1 = 0) →
      ∃ c, USupp M c ∧ ∀ p ∈ M, gbd c p.1 = y p.1 := by
  induction k with
  | zero =>
    intro y hy
    refine ⟨0, fun _ _ => rfl, fun p hp => ?_⟩
    rw [map_zero, hy p hp (Nat.zero_le _), Pi.zero_apply]
  | succ k ih =>
    intro y hy
    obtain ⟨c0, hc0def⟩ : ∃ c0 : Finset V → ℤ,
        c0 = ∑ q ∈ M.filter (fun q => r q.2 = k), (gbd (elem q.2) q.1 * y q.1) • elem q.2 :=
      ⟨_, rfl⟩
    have hc0 : ∀ p ∈ M, k ≤ r p.2 → gbd c0 p.1 = y p.1 := by
      intro p hpM hpk
      rw [hc0def, map_sum, Finset.sum_apply]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single p]
      · have h1 := gbd_elem_mul_self (hcov p hpM)
        calc gbd (elem p.2) p.1 * y p.1 * gbd (elem p.2) p.1
            = gbd (elem p.2) p.1 * gbd (elem p.2) p.1 * y p.1 := by ring
          _ = y p.1 := by rw [h1, one_mul]
      · intro q hq hqp
        obtain ⟨hqM, hqk⟩ := Finset.mem_filter.1 hq
        have h0 : gbd (elem q.2) p.1 = 0 := by
          by_contra h0
          have hlt := hr q hqM p hpM (Ne.symm hqp) (cover_of_gbd_elem_ne_zero h0)
          omega
        rw [h0, mul_zero]
      · intro hp
        have hne : r p.2 ≠ k := fun h => hp (Finset.mem_filter.2 ⟨hpM, h⟩)
        rw [hy p hpM (by omega), mul_zero, zero_mul]
    obtain ⟨c1, hc1U, hc1⟩ := ih (y - gbd c0) (fun p hp hk => by
      rw [Pi.sub_apply, hc0 p hp hk, sub_self])
    refine ⟨c0 + c1, ?_, ?_⟩
    · intro s hs
      rw [Pi.add_apply, hc1U s hs, add_zero, hc0def, Finset.sum_apply]
      refine Finset.sum_eq_zero (fun q hq => ?_)
      have hqs := hs q (Finset.mem_filter.1 hq).1
      simp [elem, Ne.symm hqs]
    · intro p hp
      rw [map_add, Pi.add_apply, hc1 p hp, Pi.sub_apply]
      ring

theorem exists_sol (hcov : ∀ p ∈ M, IsCover p.1 p.2) (hr : IsMorseLevel M r) (y : Finset V → ℤ) :
    ∃ c, USupp M c ∧ ∀ p ∈ M, gbd c p.1 = y p.1 :=
  exists_sol_aux hcov hr (M.sup (fun p => r p.2) + 1) y (fun p hp hk => by
    have := Finset.le_sup (f := fun p => r p.2) hp
    omega)

theorem sol_unique (hcov : ∀ p ∈ M, IsCover p.1 p.2) (hr : IsMorseLevel M r)
    {c c' : Finset V → ℤ} (hc : USupp M c) (hc' : USupp M c')
    (h : ∀ p ∈ M, gbd c p.1 = gbd c' p.1) : c = c' := by
  have h0 := eq_zero_of_uSupp hcov hr (c - c')
    (fun s hs => by rw [Pi.sub_apply, hc s hs, hc' s hs, sub_zero])
    (fun p hp => by rw [map_sub, Pi.sub_apply, h p hp, sub_self])
  exact sub_eq_zero.1 h0

/-- (internal) The solution operator `φ⁻¹ ∘ π_D` (as a function; linear by `sol_add`, `sol_smul`). -/
noncomputable def sol (hcov : ∀ p ∈ M, IsCover p.1 p.2) (hr : IsMorseLevel M r)
    (y : Finset V → ℤ) : Finset V → ℤ :=
  Classical.choose (exists_sol hcov hr y)

variable (hcov : ∀ p ∈ M, IsCover p.1 p.2) (hr : IsMorseLevel M r)

theorem sol_uSupp (y : Finset V → ℤ) : USupp M (sol hcov hr y) :=
  (Classical.choose_spec (exists_sol hcov hr y)).1

theorem sol_spec (y : Finset V → ℤ) : ∀ p ∈ M, gbd (sol hcov hr y) p.1 = y p.1 :=
  (Classical.choose_spec (exists_sol hcov hr y)).2

theorem sol_eq_of (y c : Finset V → ℤ) (hc : USupp M c) (hcy : ∀ p ∈ M, gbd c p.1 = y p.1) :
    sol hcov hr y = c :=
  sol_unique hcov hr (sol_uSupp hcov hr y) hc
    (fun p hp => by rw [sol_spec hcov hr y p hp, hcy p hp])

theorem sol_add (a b : Finset V → ℤ) : sol hcov hr (a + b) = sol hcov hr a + sol hcov hr b :=
  sol_eq_of hcov hr _ _
    (fun s hs => by rw [Pi.add_apply, sol_uSupp hcov hr a s hs, sol_uSupp hcov hr b s hs, add_zero])
    (fun p hp => by
      rw [map_add, Pi.add_apply, Pi.add_apply, sol_spec hcov hr a p hp, sol_spec hcov hr b p hp])

theorem sol_smul (m : ℤ) (a : Finset V → ℤ) : sol hcov hr (m • a) = m • sol hcov hr a :=
  sol_eq_of hcov hr _ _
    (fun s hs => by rw [Pi.smul_apply, sol_uSupp hcov hr a s hs, smul_zero])
    (fun p hp => by rw [map_smul, Pi.smul_apply, Pi.smul_apply, sol_spec hcov hr a p hp])

/-- The solution of a graded chain is graded (uniqueness against the truncation). -/
theorem sol_grade (n : ℤ) (y : Finset V → ℤ) (hy : y ∈ gradeC V n) :
    sol hcov hr y ∈ gradeC V (n + 1) := by
  have hU : USupp M (fun s => if (s.card : ℤ) = n + 1 + 1 then sol hcov hr y s else 0) := by
    intro s hs
    dsimp only
    rw [sol_uSupp hcov hr y s hs, ite_self]
  have hsolve : ∀ p ∈ M,
      gbd (fun s => if (s.card : ℤ) = n + 1 + 1 then sol hcov hr y s else 0) p.1 = y p.1 := by
    intro p hp
    rw [F1.Bridge.gbd_apply]
    by_cases hcard : (p.1.card : ℤ) = n + 1
    · rw [← sol_spec hcov hr y p hp, F1.Bridge.gbd_apply]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      have hc : ((insert v p.1).card : ℤ) = n + 1 + 1 := by
        rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hv)]
        push_cast
        rw [hcard]
      rw [ite_eq_left hc]
    · rw [gradeC_zero hy hcard]
      refine Finset.sum_eq_zero (fun v hv => ?_)
      have hc : ¬ ((insert v p.1).card : ℤ) = n + 1 + 1 := by
        rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hv)]
        push_cast
        intro h
        exact hcard (by linarith)
      rw [ite_eq_right hc, mul_zero]
  have heq := sol_eq_of hcov hr y _ hU hsolve
  rw [F1.Bridge.mem_gradeC_iff]
  intro s hs
  rw [heq]
  dsimp only
  rw [ite_eq_right hs]

end Triangular

section Partition

variable {Δ : Finset (Finset V)} {M : Finset (Finset V × Finset V)}

theorem hcov_of (hM : IsMatching Δ M) : ∀ p ∈ M, IsCover p.1 p.2 :=
  fun p hp => (hM.1 p hp).2.2

/-- In a matching, no lower face is an upper face. -/
theorem upper_ne_lower (hM : IsMatching Δ M) : ∀ p ∈ M, ∀ q ∈ M, q.2 ≠ p.1 := by
  intro p hp q hq h
  have hx : p.1 ∈ Δ := (hM.1 p hp).1
  have hcard := Finset.card_le_one.1 (hM.2 p.1 hx)
  have hpq : p = q := hcard p (Finset.mem_filter.2 ⟨hp, Or.inl rfl⟩) q
    (Finset.mem_filter.2 ⟨hq, Or.inr h⟩)
  subst hpq
  have hc := (hM.1 p hp).2.2.2
  rw [h] at hc
  omega

theorem uSupp_lower (hM : IsMatching Δ M) {c : Finset V → ℤ} (hc : USupp M c) :
    ∀ p ∈ M, c p.1 = 0 :=
  fun p hp => hc p.1 (fun q hq => upper_ne_lower hM p hp q hq)

theorem uSupp_crit {c : Finset V → ℤ} (hc : USupp M c) : ∀ σ ∈ critical Δ M, c σ = 0 := by
  intro σ hσ
  apply hc
  intro p hp
  exact ((Finset.mem_filter.1 hσ).2 p hp).2

theorem uSupp_supp (hM : IsMatching Δ M) {c : Finset V → ℤ} (hc : USupp M c) : c ∈ supp Δ := by
  rw [F1.Bridge.mem_supp_iff]
  intro s hs
  apply hc
  intro p hp hps
  exact hs (hps ▸ (hM.1 p hp).2.1)

theorem lower_not_crit {p : Finset V × Finset V} (hp : p ∈ M) : p.1 ∉ critical Δ M := by
  intro h
  exact ((Finset.mem_filter.1 h).2 p hp).1 rfl

/-- A chain on `Δ` that vanishes on the lower and on the critical faces is supported on the upper faces. -/
theorem uSupp_of {w : Finset V → ℤ} (hw : w ∈ supp Δ) (hD : ∀ p ∈ M, w p.1 = 0)
    (hC : ∀ σ ∈ critical Δ M, w σ = 0) : USupp M w := by
  intro s hs
  by_cases hsΔ : s ∈ Δ
  · by_cases hcr : s ∈ critical Δ M
    · exact hC s hcr
    · have hex : ∃ p ∈ M, ¬ (p.1 ≠ s ∧ p.2 ≠ s) := by
        by_contra hno
        push Not at hno
        exact hcr (Finset.mem_filter.2 ⟨hsΔ, hno⟩)
      obtain ⟨p, hp, hps⟩ := hex
      by_cases h1 : p.1 = s
      · rw [← h1]
        exact hD p hp
      · exact absurd (by tauto : p.2 = s) (hs p hp)
  · exact supp_zero hw hsΔ

end Partition

section Homology

variable [Fintype V] {Δ : Finset (Finset V)} {M : Finset (Finset V × Finset V)} {r : Finset V → ℕ}
  (hΔ : IsComplex Δ) (hM : IsMatching Δ M) (hr : IsMorseLevel M r)

theorem sol_supp (y : Finset V → ℤ) : sol (hcov_of hM) hr y ∈ supp Δ :=
  uSupp_supp hM (sol_uSupp (hcov_of hM) hr y)

include hΔ in
theorem cycle_eq_bd (z : Finset V → ℤ) (hz : z ∈ supp Δ) (hgz : gbd z = 0)
    (hC : ∀ σ ∈ critical Δ M, (z - gbd (sol (hcov_of hM) hr z)) σ = 0) :
    z = gbd (sol (hcov_of hM) hr z) := by
  have CF := F1.Chain.chainFacts (V := V)
  have hw : z - gbd (sol (hcov_of hM) hr z) ∈ supp Δ :=
    Submodule.sub_mem _ hz (CF.gbd_supp Δ hΔ _ (sol_supp hM hr z))
  have hU : USupp M (z - gbd (sol (hcov_of hM) hr z)) :=
    uSupp_of hw (fun p hp => by rw [Pi.sub_apply, sol_spec (hcov_of hM) hr z p hp, sub_self]) hC
  have h0 := eq_zero_of_uSupp (hcov_of hM) hr _ hU (fun p _ => by
    rw [map_sub gbd z, hgz, CF.gbd_gbd, sub_zero, Pi.zero_apply])
  exact sub_eq_zero.1 h0

variable (d : ℤ) (hcrit : ∀ s ∈ critical Δ M, (s.card : ℤ) = d + 1)

include hΔ hM hr hcrit in
/-- Vanishing outside degree `d`. -/
theorem vanish_of_ne (i : ℤ) (hi : i ≠ d) (z : Finset V → ℤ) (hz : z ∈ supp Δ ⊓ gradeC V i)
    (hgz : gbd z = 0) : ∃ y ∈ supp Δ ⊓ gradeC V (i + 1), gbd y = z := by
  have CF := F1.Chain.chainFacts (V := V)
  obtain ⟨hzs, hzg⟩ := Submodule.mem_inf.1 hz
  have hsg := sol_grade (hcov_of hM) hr i z hzg
  refine ⟨sol (hcov_of hM) hr z, Submodule.mem_inf.2 ⟨sol_supp hM hr z, hsg⟩, ?_⟩
  refine (cycle_eq_bd hΔ hM hr z hzs hgz (fun σ hσ => ?_)).symm
  have hcσ := hcrit σ hσ
  have hne : (σ.card : ℤ) ≠ i + 1 := by
    rw [hcσ]
    intro h
    exact hi (by linarith)
  rw [Pi.sub_apply, gradeC_zero hzg hne, gradeC_zero (CF.gbd_grade i _ hsg) hne, sub_zero]

/-- (internal) `θ(z) = π_Crit(z - ∂ φ⁻¹(π_D z))` on the `d`-cycles. -/
noncomputable def theta :
    ↥(supp Δ ⊓ gradeC V d ⊓ LinearMap.ker (gbd (V := V))) →ₗ[ℤ] (↥(critical Δ M) → ℤ) where
  toFun z σ := (z.1 - gbd (sol (hcov_of hM) hr z.1)) σ.1
  map_add' a b := by
    funext σ
    simp only [Submodule.coe_add, sol_add, map_add, Pi.add_apply, Pi.sub_apply]
    ring
  map_smul' m a := by
    funext σ
    simp only [Submodule.coe_smul, sol_smul, map_smul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

include hΔ hcrit in
theorem ker_theta :
    LinearMap.ker (theta hM hr d) =
      (Submodule.map (gbd (V := V)) (supp Δ ⊓ gradeC V (d + 1))).comap
        (supp Δ ⊓ gradeC V d ⊓ LinearMap.ker (gbd (V := V))).subtype := by
  have CF := F1.Chain.chainFacts (V := V)
  ext z
  obtain ⟨hz1, hz3⟩ := Submodule.mem_inf.1 z.2
  obtain ⟨hzs, hzg⟩ := Submodule.mem_inf.1 hz1
  have hgz : gbd z.1 = 0 := LinearMap.mem_ker.1 hz3
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_map]
  constructor
  · intro hθ
    have hC : ∀ σ ∈ critical Δ M, (z.1 - gbd (sol (hcov_of hM) hr z.1)) σ = 0 :=
      fun σ hσ => congrFun hθ ⟨σ, hσ⟩
    refine ⟨sol (hcov_of hM) hr z.1,
      Submodule.mem_inf.2 ⟨sol_supp hM hr _, sol_grade (hcov_of hM) hr d _ hzg⟩, ?_⟩
    exact (cycle_eq_bd hΔ hM hr z.1 hzs hgz hC).symm
  · rintro ⟨w, hw, hwz⟩
    obtain ⟨hws, hwg⟩ := Submodule.mem_inf.1 hw
    have hs0U := sol_uSupp (hcov_of hM) hr z.1
    have hs0g := sol_grade (hcov_of hM) hr d _ hzg
    have hs0S := sol_spec (hcov_of hM) hr z.1
    have hs0s := sol_supp hM hr z.1
    funext σ
    show (z.1 - gbd (sol (hcov_of hM) hr z.1)) σ.1 = 0
    generalize sol (hcov_of hM) hr z.1 = s0 at hs0U hs0g hs0S hs0s ⊢
    have hw's : w - s0 ∈ supp Δ := Submodule.sub_mem _ hws hs0s
    have hw'g : w - s0 ∈ gradeC V (d + 1) := Submodule.sub_mem _ hwg hs0g
    have hgw' : gbd (w - s0) = z.1 - gbd s0 := by rw [map_sub gbd w s0, hwz]
    have hs1U := sol_uSupp (hcov_of hM) hr (w - s0)
    have hs1g := sol_grade (hcov_of hM) hr (d + 1) _ hw'g
    have hs1S := sol_spec (hcov_of hM) hr (w - s0)
    have hs1s := sol_supp hM hr (w - s0)
    generalize sol (hcov_of hM) hr (w - s0) = s1 at hs1U hs1g hs1S hs1s
    have hU : USupp M (w - s0 - gbd s1) := by
      refine uSupp_of (Submodule.sub_mem _ hw's (CF.gbd_supp Δ hΔ _ hs1s)) (fun p hp => ?_)
        (fun τ hτ => ?_)
      · rw [Pi.sub_apply, hs1S p hp, sub_self]
      · have hne : (τ.card : ℤ) ≠ d + 1 + 1 := by rw [hcrit τ hτ]; omega
        rw [Pi.sub_apply, Pi.sub_apply, gradeC_zero hwg hne, uSupp_crit hs0U τ hτ,
          gradeC_zero (CF.gbd_grade (d + 1) _ hs1g) hne]
        simp
    have hbd : gbd (w - s0 - gbd s1) = z.1 - gbd s0 := by
      rw [map_sub gbd (w - s0) (gbd s1), CF.gbd_gbd, sub_zero, hgw']
    have h0 := eq_zero_of_uSupp (hcov_of hM) hr _ hU (fun p hp => by
      rw [hbd, Pi.sub_apply, hs0S p hp, sub_self])
    rw [← hbd, h0, map_zero, Pi.zero_apply]

include hΔ hcrit in
theorem theta_surjective : Function.Surjective (theta hM hr d) := by
  intro e
  have CF := F1.Chain.chainFacts (V := V)
  obtain ⟨ce, hcedef⟩ : ∃ ce : Finset V → ℤ,
      ce = fun s => if h : s ∈ critical Δ M then e ⟨s, h⟩ else 0 := ⟨_, rfl⟩
  have hces : ce ∈ supp Δ := by
    rw [F1.Bridge.mem_supp_iff]
    intro s hs
    rw [hcedef]
    dsimp only
    rw [dite_eq_right (fun (h : s ∈ critical Δ M) => hs (Finset.mem_filter.1 h).1)]
  have hceg : ce ∈ gradeC V (d - 1 + 1) := by
    rw [F1.Bridge.mem_gradeC_iff]
    intro s hs
    rw [hcedef]
    dsimp only
    rw [dite_eq_right (fun (h : s ∈ critical Δ M) => hs (by rw [hcrit s h]; ring))]
  have hceD : ∀ p ∈ M, ce p.1 = 0 := by
    intro p hp
    rw [hcedef]
    dsimp only
    rw [dite_eq_right (lower_not_crit hp)]
  have hgce : gbd ce ∈ gradeC V (d - 1) := CF.gbd_grade (d - 1) ce hceg
  have hxU := sol_uSupp (hcov_of hM) hr (gbd ce)
  have hxS := sol_spec (hcov_of hM) hr (gbd ce)
  have hxs := sol_supp hM hr (gbd ce)
  have hxg := sol_grade (hcov_of hM) hr (d - 1) _ hgce
  generalize sol (hcov_of hM) hr (gbd ce) = x at hxU hxS hxs hxg
  have hzs : ce - x ∈ supp Δ := Submodule.sub_mem _ hces hxs
  have hzg' : ce - x ∈ gradeC V (d - 1 + 1) := Submodule.sub_mem _ hceg hxg
  have hzg : ce - x ∈ gradeC V d := by
    have h := hzg'
    rwa [sub_add_cancel] at h
  have htg : gbd (ce - x) ∈ gradeC V (d - 1) := CF.gbd_grade (d - 1) _ hzg'
  have htU : USupp M (gbd (ce - x)) := by
    refine uSupp_of (CF.gbd_supp Δ hΔ _ hzs) (fun p hp => ?_) (fun σ hσ => ?_)
    · rw [map_sub gbd ce x, Pi.sub_apply, hxS p hp, sub_self]
    · refine gradeC_zero htg ?_
      rw [hcrit σ hσ]
      omega
  have ht0 : gbd (ce - x) = 0 := eq_zero_of_uSupp (hcov_of hM) hr _ htU
    (fun p _ => by rw [CF.gbd_gbd, Pi.zero_apply])
  have hzmem : ce - x ∈ supp Δ ⊓ gradeC V d ⊓ LinearMap.ker (gbd (V := V)) :=
    Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hzs, hzg⟩, LinearMap.mem_ker.2 ht0⟩
  refine ⟨⟨ce - x, hzmem⟩, ?_⟩
  have hsol0 : sol (hcov_of hM) hr (ce - x) = 0 :=
    sol_eq_of (hcov_of hM) hr _ 0 (fun _ _ => rfl) (fun p hp => by
      rw [map_zero, Pi.sub_apply, hceD p hp, uSupp_lower hM hxU p hp, sub_zero, Pi.zero_apply])
  funext σ
  show (ce - x - gbd (sol (hcov_of hM) hr (ce - x))) σ.1 = e σ
  rw [hsol0, map_zero, sub_zero, Pi.sub_apply, uSupp_crit hxU σ.1 σ.2, sub_zero, hcedef]
  dsimp only
  rw [dite_eq_left σ.2]

end Homology

theorem morse_of_level [Fintype V] (Δ : Finset (Finset V)) (M : Finset (Finset V × Finset V)) (d : ℤ)
    (r : Finset V → ℕ) (hΔ : IsComplex Δ) (hM : IsMatching Δ M) (hr : IsMorseLevel M r)
    (hcrit : ∀ s ∈ critical Δ M, (s.card : ℤ) = d + 1) :
    (∀ i : ℤ, i ≠ d → Subsingleton (homology Δ i)) ∧
      Nonempty (homology Δ d ≃ₗ[ℤ] (critical Δ M → ℤ)) := by
  have BF := F1.Bridge.bridgeFacts (V := V)
  constructor
  · intro i hi
    rw [BF.vanish_iff Δ i hΔ]
    intro z hz hgz
    exact vanish_of_ne hΔ hM hr d hcrit i hi z hz hgz
  · obtain ⟨g⟩ := BF.homology_equiv Δ d hΔ
    have e : GH gbd (gradeC V) (supp Δ) d ≃ₗ[ℤ] (↥(critical Δ M) → ℤ) :=
      (Submodule.quotEquivOfEq _ _ (ker_theta hΔ hM hr d hcrit).symm).trans
        (LinearMap.quotKerEquivOfSurjective (theta hM hr d) (theta_surjective hΔ hM hr d hcrit))
    exact ⟨g.trans e⟩

theorem morseProp_of [Fintype V] (hlev : MorseLevelProp V) : MorseProp V := by
  intro Δ M d hΔ hM hacyc hcrit
  obtain ⟨r, hr⟩ := hlev Δ M hM hacyc
  exact morse_of_level Δ M d r hΔ hM hr hcrit

end F2.MorseAlg
