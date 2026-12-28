/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.FixedPlanes

/-!
# Section 7.2: tools for the plane graph

HAND PROOF.
`sd_bij`: the linear map from the barycentric subdivision of a finite complex to the complex is a bijection of the realizations. Injective: let `x = Σ y_q b_q` with the `q` in a chain, `y_q ≥ 0`, `b_q` the barycentre of `q`. Then `y_q ≠ 0` exactly when each coordinate of `x` on `q` is positive and larger than each coordinate off `q`. So two such sums with the value `x` have the same faces, in one chain. If the coefficients differ, take the largest face `q` with a difference and the next largest one `q'`; at a vertex in `q` and not in `q'` the sums differ. Surjective: induction on the number of positive coordinates of `x`; take away the smallest positive coordinate from all positive coordinates.
`graph_quot`: let `Z` be a finite CW complex of dimension at most `1`, on which a finite group `C` acts and permutes the cells freely, and let `p` be a continuous map from `Z` whose fibres are the `C`-orbits. Take one cell from each orbit of cells. The images are points and arcs in the image of `p`: they are different, they do not meet, the ends of an arc are vertices, and they cover the image of `p`. If `V + |C| D = E + 2 |C|` for the numbers of the cells of `Z`, then `v + D = e + 2` for the numbers of the orbits.

FIDELITY. `FinGraph X v e` (with `IsGr`) says in plain terms that `X` is a finite graph with `v` vertices and `e` edges in a space: `v` different points `a i`, `e` paths `b j` on `[-1, 1]`, continuous, injective on the open interval, also for two different paths, that meet no vertex on the open interval, with both ends at vertices, and `X` is the union. These are tools; the paper does not state them.

Reader verdicts:
- `MilnorFibres.PlaneGraph.graph_quot`: STRONGER, Section 7.2 Planes: "X is the quotient of the finite graph X_E by the free action of mu_D" (step; not a numbered statement): A general lemma: any finite group, any free finite one-dimensional complex; the Euler number of the complex is a hypothesis; it gives the graph and its Euler number that this step uses.
- `MilnorFibres.PlaneGraph.sd_surj`: WEAKER, Section 7.1 The stages: "We subdivide Delta such that all fixed sets are subcomplexes": Only the surjectivity of the subdivision map; `sd_inj` is the injectivity. Missing: that the fixed sets are subcomplexes.
- `MilnorFibres.PlaneGraph.sd_inj`: WEAKER, Section 7.1 The stages: "We subdivide Delta such that all fixed sets are subcomplexes": Only the injectivity of the subdivision map; `sd_surj` is the surjectivity. Missing: that the fixed sets are subcomplexes.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.PlaneGraph
open Set Topology Function

/-- the points `a i` and the paths `b j` on `[-1, 1]` are the vertices and the edges of a finite graph with the point set `X` -/
def IsGr {T : Type} [TopologicalSpace T] (X : Set T) {v e : ℕ} (a : Fin v → T) (b : Fin e → ℝ → T) : Prop :=
  Injective a ∧ (∀ j, ContinuousOn (b j) (Icc (-1) 1)) ∧
    (∀ j, ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ j', ∀ t' ∈ Ioo (-1 : ℝ) 1, b j t = b j' t' → j = j' ∧ t = t') ∧
    (∀ i j, ∀ t ∈ Ioo (-1 : ℝ) 1, a i ≠ b j t) ∧ (∀ j, b j (-1) ∈ range a ∧ b j 1 ∈ range a) ∧
    X = range a ∪ ⋃ j, b j '' Icc (-1) 1

/-- `X` is a finite graph with `v` vertices and `e` edges -/
def FinGraph {T : Type} [TopologicalSpace T] (X : Set T) (v e : ℕ) : Prop := ∃ (a : Fin v → T) (b : Fin e → ℝ → T), IsGr X a b

section Sub
open N3REC HXP3T95HT
variable {V : Type} [Fintype V] [DecidableEq V] {K : Finset (Finset V)}

theorem level' {y : Fc K → ℝ} (hy : y ∈ HXP3T95HW.Coord (chK K)) {q : Fc K} (h : y q ≠ 0) : TT (sdF y) q ≠ 0 := by
  classical
  obtain ⟨h0, h2, c, hc, h1⟩ := mem_co.1 hy
  have hc := mem_chK.1 hc
  have mc : ∀ q, y q ≠ 0 → q ∈ c := fun q h => by_contra fun h' => h (h1 q h')
  have t0 : ∀ (q : Fc K) v, 0 ≤ y q * (if v ∈ q.s then ((q.s.card : ℝ))⁻¹ else 0) := fun q v => mul_nonneg (h0 q) (by split_ifs <;> positivity)
  have qp : 0 < y q := lt_of_le_of_ne (h0 q) h.symm
  have qc : (0 : ℝ) < ((q.s.card : ℝ))⁻¹ := inv_pos.2 (by exact_mod_cast q.ne.card_pos)
  rw [TT_ne (mem_co.1 (sdF_mem hy)).1]
  intro v hv
  refine ⟨Finset.sum_pos' (fun q _ => t0 q v) ⟨q, Finset.mem_univ q, by rw [if_pos hv]; exact mul_pos qp qc⟩, fun w hw => ?_⟩
  refine Finset.sum_lt_sum (fun q' _ => ?_) ⟨q, Finset.mem_univ q, by rw [if_pos hv, if_neg hw, mul_zero]; exact mul_pos qp qc⟩
  by_cases h3 : y q' = 0
  · rw [h3, zero_mul, zero_mul]
  · by_cases h4 : w ∈ q'.s
    · have h5 : q.s ⊆ q'.s := (hc q (mc q h) q' (mc q' h3)).resolve_right fun h => hw (h h4)
      rw [if_pos h4, if_pos (h5 hv)]
    · rw [if_neg h4, mul_zero]; exact t0 q' v

theorem sd_inj : Injective (sd K) := fun y y' h => by
  classical
  have hx : sdF y.1 = sdF y'.1 := congrArg Subtype.val h
  obtain ⟨-, -, c, hc, h1⟩ := mem_co.1 y.2
  have hc := mem_chK.1 hc
  have h3 : ∀ q, y'.1 q ≠ 0 → y.1 q ≠ 0 := fun q hq => level y.2 (by rw [hx]; exact level' y'.2 hq)
  refine Subtype.ext (funext fun q0 => by_contra fun hq0 => ?_)
  let T : Finset (Fc K) := Finset.univ.filter fun q => y.1 q ≠ y'.1 q
  have mT : ∀ q, q ∈ T ↔ y.1 q ≠ y'.1 q := fun q => by simp [T]
  have hT : IsCh T := hc.sub fun q hq => by
    by_contra h4
    have h5 := h1 q h4
    exact (mT q).1 hq (by rw [h5]; exact (by_contra fun h6 => h3 q (fun h7 => h6 h7.symm) h5))
  obtain ⟨q, hq, htop⟩ := hT.top ⟨q0, (mT q0).2 hq0⟩
  obtain ⟨v, hv, hv'⟩ : ∃ v ∈ q.s, ∀ q' ∈ T.erase q, v ∉ q'.s := by
    by_cases he : (T.erase q).Nonempty
    · obtain ⟨m, hm, h4⟩ := (hT.sub (Finset.erase_subset q T)).top he
      obtain ⟨m1, m2⟩ := Finset.mem_erase.1 hm
      have h5 : ¬ q.s ⊆ m.s := fun h6 => m1 (Fc.ext (Finset.Subset.antisymm (htop m m2) h6))
      obtain ⟨v, v1, v2⟩ := Finset.not_subset.1 h5
      exact ⟨v, v1, fun q' h6 h7 => v2 (h4 q' h6 h7)⟩
    · obtain ⟨v, hv⟩ := q.ne
      exact ⟨v, hv, fun q' h => (he ⟨q', h⟩).elim⟩
  have h6 : ∑ q', (y.1 q' - y'.1 q') * (if v ∈ q'.s then ((q'.s.card : ℝ))⁻¹ else 0) = 0 := by
    have := congrFun hx v
    unfold sdF at this
    simp only [sub_mul, Finset.sum_sub_distrib]; rw [this, sub_self]
  rw [Finset.sum_eq_single q (fun q' _ h7 => ?_) (fun h => (h (Finset.mem_univ q)).elim), if_pos hv] at h6
  · refine (mul_ne_zero (sub_ne_zero.2 ((mT q).1 hq)) (inv_ne_zero ?_)) h6
    exact_mod_cast q.ne.card_pos.ne'
  · by_cases h8 : q' ∈ T
    · rw [if_neg (hv' q' (Finset.mem_erase.2 ⟨h7, h8⟩)), mul_zero]
    · rw [not_not.1 fun h => h8 ((mT q').2 h), sub_self, zero_mul]

theorem sd_lift (hK : F1.IsComplex K) : ∀ (n : ℕ) (x : V → ℝ), (∀ v, 0 ≤ x v) → (Finset.univ.filter fun v => x v ≠ 0).card = n → (Finset.univ.filter fun v => x v ≠ 0) ∈ K →
    ∃ y : Fc K → ℝ, (∀ q, 0 ≤ y q) ∧ (∃ c : Finset (Fc K), IsCh c ∧ (∀ q ∈ c, q.s ⊆ Finset.univ.filter fun v => x v ≠ 0) ∧ ∀ q, q ∉ c → y q = 0) ∧ sdF y = x := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x x0 hn hs
    let s : Finset V := Finset.univ.filter fun v => x v ≠ 0
    have ms : ∀ v, v ∈ s ↔ x v ≠ 0 := fun v => by simp [s]
    by_cases he : s.Nonempty
    · obtain ⟨v0, hv0, hmin⟩ := Finset.exists_min_image s x he
      let x' : V → ℝ := fun v => if v ∈ s then x v - x v0 else 0
      have hsub : (Finset.univ.filter fun v => x' v ≠ 0) ⊆ s := fun v hv => by
        by_contra h; exact (Finset.mem_filter.1 hv).2 (if_neg h)
      have hlt : (Finset.univ.filter fun v => x' v ≠ 0).card < n := by
        rw [← hn]
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨v0, hv0, fun h => (Finset.mem_filter.1 h).2 ?_⟩)
        change (if v0 ∈ s then x v0 - x v0 else 0) = 0
        rw [if_pos hv0, sub_self]
      obtain ⟨y, y0, ⟨c, hc, hcs, yc⟩, hy⟩ := ih _ hlt x' (fun v => by
        change 0 ≤ if v ∈ s then x v - x v0 else 0
        split_ifs with h; exacts [sub_nonneg.2 (hmin v h), le_rfl]) rfl (hK.2 s hs _ hsub)
      let Q : Fc K := ⟨s, hs, he⟩
      have cp : (0 : ℝ) < s.card := by exact_mod_cast he.card_pos
      refine ⟨fun q => y q + if q = Q then (s.card : ℝ) * x v0 else 0, fun q => add_nonneg (y0 q) (by split_ifs; exacts [mul_nonneg cp.le (x0 v0), le_rfl]), ⟨insert Q c, ?_, ?_, ?_⟩, ?_⟩
      · intro a ha b hb
        rcases Finset.mem_insert.1 ha with rfl | ha
        · rcases Finset.mem_insert.1 hb with rfl | hb
          · exact Or.inl (Finset.Subset.refl _)
          · exact Or.inr ((hcs b hb).trans hsub)
        · rcases Finset.mem_insert.1 hb with rfl | hb
          · exact Or.inl ((hcs a ha).trans hsub)
          · exact hc a ha b hb
      · intro q hq
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact Finset.Subset.refl _
        · exact (hcs q hq).trans hsub
      · intro q hq
        rw [Finset.mem_insert, not_or] at hq
        change y q + _ = 0
        rw [yc q hq.2, if_neg hq.1, add_zero]
      · funext v
        have h1 : sdF (fun q => y q + if q = Q then (s.card : ℝ) * x v0 else 0) v = sdF y v + (s.card : ℝ) * x v0 * (if v ∈ s then ((s.card : ℝ))⁻¹ else 0) := by
          unfold sdF
          simp only [add_mul, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single Q (fun q _ h => by rw [if_neg h, zero_mul]) (fun h => (h (Finset.mem_univ Q)).elim), if_pos rfl]
        rw [h1, hy]
        change (if v ∈ s then x v - x v0 else 0) + _ = _
        by_cases hv : v ∈ s
        · rw [if_pos hv, if_pos hv]; field_simp; ring
        · rw [if_neg hv, if_neg hv, mul_zero, add_zero]; exact (not_not.1 fun h => hv ((ms v).2 h)).symm
    · refine ⟨fun _ => 0, fun _ => le_rfl, ⟨∅, fun a ha => (Finset.notMem_empty a ha).elim, fun q hq => (Finset.notMem_empty q hq).elim, fun _ _ => rfl⟩, funext fun v => ?_⟩
      have h1 : x v = 0 := not_not.1 fun h => he ⟨v, (ms v).2 h⟩
      unfold sdF; rw [h1]; simp

theorem sd_surj (hK : F1.IsComplex K) : Surjective (sd K) := fun x => by
  classical
  obtain ⟨x0, x1, t, ht, x2⟩ := mem_co.1 x.2
  obtain ⟨y, y0, ⟨c, hc, -, yc⟩, hy⟩ := sd_lift hK _ x.1 x0 rfl (hK.2 t ht _ fun v hv => by_contra fun h => (Finset.mem_filter.1 hv).2 (x2 v h))
  refine ⟨⟨y, mem_co.2 ⟨y0, ?_, c, mem_chK.2 hc, yc⟩⟩, Subtype.ext hy⟩
  rw [← x1, ← hy]
  unfold sdF
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast q.ne.card_pos.ne'), mul_one]

end Sub

section Quot
open Metric Topology.RelCWComplex ContinuousMap N3LAT N3REC Fr1Pr
variable {C : Type} [Group C] [_root_.Finite C] {Z : Type} [TopologicalSpace Z] [T2Space Z] [CWComplex (univ : Set Z)] [RelCWComplex.Finite (univ : Set Z)]

theorem cell_eq {n k : ℕ} {c : cell (univ : Set Z) n} {d : cell (univ : Set Z) k} {y : Fin n → ℝ} {z : Fin k → ℝ} (hy : y ∈ ball (0 : Fin n → ℝ) 1) (hz : z ∈ ball (0 : Fin k → ℝ) 1)
    (h : map n c y = map k d z) : (⟨n, c⟩ : Σ n, cell (univ : Set Z) n) = ⟨k, d⟩ := by
  by_contra hne
  exact Set.disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne hne) (mem_image_of_mem _ hy) (by rw [h]; exact mem_image_of_mem _ hz)

theorem i1 {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : (fun _ => t) ∈ ball (0 : Fin 1 → ℝ) 1 := by
  rw [mem_ball_zero_iff, pi_norm_const, Real.norm_eq_abs, abs_lt]; exact ht
theorem i2 {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : (fun _ => t) ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_const, Real.norm_eq_abs, abs_le]; exact ht

theorem graph_quot (hd : ∀ n ≥ 2, IsEmpty (cell (univ : Set Z) n)) (tr : C → Z → Z) (sm : ∀ n, C → cell (univ : Set Z) n → cell (univ : Set Z) n)
    (one : ∀ n c, sm n 1 c = c) (mul : ∀ n g g' c, sm n (g * g') c = sm n g (sm n g' c)) (free : ∀ n g c, sm n g c = c → g = 1)
    (map_sm : ∀ n g e, ∀ y ∈ closedBall (0 : Fin n → ℝ) 1, map n (sm n g e) y = tr g (map n e y)) {D : ℕ}
    (hχ : Nat.card (cell (univ : Set Z) 0) + Nat.card C * D = Nat.card (cell (univ : Set Z) 1) + Nat.card C * 2)
    {T : Type} [TopologicalSpace T] (p : Z → T) (pc : Continuous p) (hp : ∀ x y, p x = p y ↔ ∃ g, y = tr g x) : ∃ v e : ℕ, v + D = e + 2 ∧ FinGraph (range p) v e := by
  classical
  have f0 : ∀ n, _root_.Finite (cell (univ : Set Z) n) := fun n => FiniteType.finite_cell (C := (univ : Set Z)) n
  obtain ⟨P, r, r1, r2, r3⟩ := orb_reps (sm 0) (one 0) (mul 0) (free 0)
  obtain ⟨M, s, s1, s2, s3⟩ := orb_reps (sm 1) (one 1) (mul 1) (free 1)
  have hPM : P + D = M + 2 := by
    rw [← r3, ← s3, ← Nat.mul_add, ← Nat.mul_add] at hχ
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hχ
  have z0 : ∀ n, (0 : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 := fun n => mem_ball_self one_pos
  have pv : ∀ c, p (map 0 c 0) ∈ range fun i => p (map 0 (r i) 0) := fun c => by
    obtain ⟨g, i, rfl⟩ := r1 c
    exact ⟨i, (hp _ _).2 ⟨g, map_sm 0 g _ _ (ball_subset_closedBall (z0 0))⟩⟩
  have pe : ∀ e, ∀ y ∈ sphere (0 : Fin 1 → ℝ) 1, p (map 1 e y) ∈ range fun i => p (map 0 (r i) 0) := fun e y hy => by
    obtain ⟨c, hc⟩ := vtx (N3LAT.cell_sph 1 e hy)
    rw [← hc]; exact pv c
  refine ⟨P, M, hPM, fun i => p (map 0 (r i) 0), fun j t => p (map 1 (s j) fun _ => t), fun i i' h => ?_, fun j => ?_, fun j t ht j' t' ht' h => ?_, fun i j t ht h => ?_, fun j => ⟨pe _ _ ?_, pe _ _ ?_⟩, ?_⟩
  · obtain ⟨g, hg⟩ := (hp _ _).1 h
    rw [← map_sm 0 g _ _ (ball_subset_closedBall (z0 0))] at hg
    have h1 : r i' = sm 0 g (r i) := pt_inj hg
    exact ((r2 1 g i' i (by rw [one]; exact h1)).2).symm
  · exact pc.comp_continuousOn ((RelCWComplex.continuousOn 1 (s j)).comp (continuous_pi fun _ => continuous_id).continuousOn fun t ht => i2 ht)
  · obtain ⟨g, hg⟩ := (hp _ _).1 h
    rw [← map_sm 1 g _ _ (ball_subset_closedBall (i1 ht))] at hg
    have h1 : s j' = sm 1 g (s j) := eq_of_heq (Sigma.mk.inj (cell_eq (i1 ht') (i1 ht) hg)).2
    obtain ⟨h2, h3⟩ := s2 1 g j' j (by rw [one]; exact h1)
    subst h3
    rw [← h1] at hg
    refine ⟨rfl, ?_⟩
    have h4 := (map 1 (s j')).injOn (by rw [RelCWComplex.source_eq]; exact i1 ht') (by rw [RelCWComplex.source_eq]; exact i1 ht) hg
    exact (congrFun h4 0).symm
  · obtain ⟨g, hg⟩ := (hp _ _).1 h
    rw [← map_sm 0 g _ _ (ball_subset_closedBall (z0 0))] at hg
    have h1 := congrArg Sigma.fst (cell_eq (i1 ht) (z0 0) hg)
    exact one_ne_zero h1
  · rw [mem_sphere_zero_iff_norm, pi_norm_const]; norm_num
  · rw [mem_sphere_zero_iff_norm, pi_norm_const]; norm_num
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      have hz := sub_skel (C := (univ : Set Z)) 2 hd (mem_univ z)
      obtain hz | ⟨j, y, hy, rfl⟩ := CellAct.sk_cases 1 z hz
      · obtain ⟨c, rfl⟩ := vtx hz; exact Or.inl (pv c)
      · obtain ⟨g, i, rfl⟩ := s1 j
        have hy2 : y = fun _ => y 0 := funext fun k => by rw [Subsingleton.elim k 0]
        refine Or.inr (mem_iUnion.2 ⟨i, y 0, ?_, ?_⟩)
        · rw [mem_closedBall_zero_iff, hy2, pi_norm_const, Real.norm_eq_abs, abs_le] at hy; exact hy
        · exact (hp _ _).2 ⟨g, by rw [← hy2]; exact map_sm 1 g _ _ hy⟩
    · rintro _ (⟨i, rfl⟩ | h)
      · exact ⟨_, rfl⟩
      · obtain ⟨j, t, -, rfl⟩ := mem_iUnion.1 h
        exact ⟨_, rfl⟩
end Quot
end MilnorFibres.PlaneGraph
end
#print axioms MilnorFibres.PlaneGraph.sd_inj
#print axioms MilnorFibres.PlaneGraph.sd_surj
#print axioms MilnorFibres.PlaneGraph.graph_quot
