/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.PlaneBouquet.Roots
public import Library.PlaneBouquet.Arcs

@[expose] public section

/-!
# The zero set of a family with finitely many real branch points is a bouquet of circles

STATEMENT (`zz_bouquet`). Let `P x` be monic polynomials of degree `m ≥ 1` with coefficients continuous in `x ∈ ℂ`, and let `D ⊂ ℝ` be finite with `P x` separable for `x ∉ D`.
If `Z = {(x, z) | P x (z) = 0}` is path connected, then `Z` is homotopy equivalent to a wedge of finitely many circles.

HAND PROOF. By `sections` there are `m` continuous functions `u_s` on the closed upper half plane and `m` continuous functions `l_s` on the closed lower half plane that give all the roots. Their graphs are
finitely many closed sets that cover `Z`.
1. Move `(x, z)` in the graph of `u_s` to `(x_t, u_s(x_t))`, `x_t = Re x + i (1 - t) Im x`, and the same with `l_s`. For real `x` the point does not move; for `x` not real there is only one graph through the
point, because `P x` is separable. So this is well defined and continuous, and `Z` is deformed into its part over `ℝ`.
2. Take `a < b` with `D ⊂ [a, b]`. Over `ℝ` move `(x, u_s(x))` to `((1 - t) x + t c(x), u_s(...))`, where `c` is the nearest point of `[a, b]`. For `x ∈ D` the point does not move, and for `x ∉ D` there is only one `s`.
So `Z` is homotopy equivalent to its part `E` over `[a, b]`.
3. Take `a = q_0 < q_1 < ... < q_N = b` such that `D ⊂ {q_i}` and such that of two consecutive `q_i` at least one is not in `D`. The arcs `t ↦ (x, u_s(x))`, `x = (1 - t) q_i + t q_{i+1}`, satisfy the conditions of `arcs_bouquet`.
-/

noncomputable section
open Set Topology Polynomial unitInterval

namespace WLevel

/-- a homotopy given on finitely many closed pieces -/
theorem glue {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y] [Finite ι] (G : ι → Set X) (hG : ∀ i, IsClosed (G i)) (hcov : ∀ x, ∃ i, x ∈ G i)
    (f : ι → X → Y) (hf : ∀ i, ContinuousOn (f i) (G i)) (hag : ∀ i j x, x ∈ G i → x ∈ G j → f i x = f j x) :
    ∃ F : C(X, Y), ∀ i, ∀ x ∈ G i, F x = f i x := by
  choose k hk using hcov
  have h1 : ∀ i, ∀ x ∈ G i, f (k x) x = f i x := fun i x hx => hag _ _ x (hk x) hx
  refine ⟨⟨fun x => f (k x) x, ?_⟩, h1⟩
  exact (locallyFinite_of_finite G).continuous (eq_univ_of_forall fun x => mem_iUnion.2 ⟨k x, hk x⟩) hG fun i => (hf i).congr (h1 i)

/-- a deformation along finitely many graphs -/
theorem graph_def {ι : Type} [Finite ι] {Z : Set (ℂ × ℂ)} (A : ι → Set ℂ) (hA : ∀ i, IsClosed (A i)) (y : ι → ℂ → ℂ) (hy : ∀ i, ContinuousOn (y i) (A i))
    (hin : ∀ i, ∀ x ∈ A i, (x, y i x) ∈ Z) (hcov : ∀ q ∈ Z, ∃ i, q.1 ∈ A i ∧ q.2 = y i q.1)
    (ρ : I × ℂ → ℂ) (hρ : Continuous ρ) (hρA : ∀ i t, ∀ x ∈ A i, ρ (t, x) ∈ A i) (h0 : ∀ i, ∀ x ∈ A i, ρ (0, x) = x)
    (hag : ∀ i j x, x ∈ A i → x ∈ A j → y i x = y j x → i = j ∨ ∀ t, ρ (t, x) = x)
    (B : Set ℂ) (hB : ∀ i, ∀ x ∈ A i, ρ (1, x) ∈ B) (hBfix : ∀ i, ∀ x ∈ A i, x ∈ B → ∀ t, ρ (t, x) = x) :
    Nonempty (ContinuousMap.HomotopyEquiv Z {q : ℂ × ℂ | q ∈ Z ∧ q.1 ∈ B}) := by
  have hmem : ∀ i, ∀ x ∈ A i, ∀ t, (ρ (t, x), y i (ρ (t, x))) ∈ Z := fun i x hx t => hin i _ (hρA i t x hx)
  let G : ι → Set (I × Z) := fun i => {p | p.2.1.1 ∈ A i ∧ p.2.1.2 = y i p.2.1.1}
  have hyc : ∀ i, ContinuousOn (fun p : I × Z => y i p.2.1.1) {p | p.2.1.1 ∈ A i} := fun i =>
    (hy i).comp (by fun_prop : Continuous fun p : I × Z => p.2.1.1).continuousOn fun p hp => hp
  have hG : ∀ i, IsClosed (G i) := fun i => by
    have hc : IsClosed {p : I × Z | p.2.1.1 ∈ A i} := (hA i).preimage (by fun_prop : Continuous fun p : I × Z => p.2.1.1)
    have h1 : ContinuousOn (fun p : I × Z => p.2.1.2 - y i p.2.1.1) {p | p.2.1.1 ∈ A i} :=
      (by fun_prop : Continuous fun p : I × Z => p.2.1.2).continuousOn.sub (hyc i)
    have h2 := h1.preimage_isClosed_of_isClosed hc (isClosed_singleton (x := (0 : ℂ)))
    convert h2 using 1
    ext p
    simp [G, sub_eq_zero]
  obtain ⟨F, hF⟩ := glue G hG (fun p => by obtain ⟨i, h1, h2⟩ := hcov p.2.1 p.2.2; exact ⟨i, h1, h2⟩)
    (fun i p => ((ρ (p.1, p.2.1.1), y i (ρ (p.1, p.2.1.1))) : ℂ × ℂ)) (fun i => by
      have h1 : Continuous fun p : I × Z => ρ (p.1, p.2.1.1) := hρ.comp (by fun_prop)
      exact h1.continuousOn.prodMk ((hy i).comp h1.continuousOn fun p hp => hρA i p.1 _ hp.1))
    (fun i j p hi hj => by
      rcases hag i j _ hi.1 hj.1 (hi.2.symm.trans hj.2) with rfl | h
      · rfl
      · show (ρ (p.1, p.2.1.1), y i (ρ (p.1, p.2.1.1))) = (ρ (p.1, p.2.1.1), y j (ρ (p.1, p.2.1.1)))
        rw [h p.1, ← hi.2, ← hj.2])
  have hFZ : ∀ p, F p ∈ Z := fun p => by
    obtain ⟨i, h1, h2⟩ := hcov p.2.1 p.2.2
    rw [hF i p ⟨h1, h2⟩]; exact hmem i _ h1 p.1
  have hF0 : ∀ q : Z, F (0, q) = q.1 := fun q => by
    obtain ⟨i, h1, h2⟩ := hcov q.1 q.2
    rw [hF i (0, q) ⟨h1, h2⟩]
    show (ρ (0, q.1.1), y i (ρ (0, q.1.1))) = q.1
    rw [h0 i _ h1, ← h2]
  have hF1 : ∀ q : Z, (F (1, q)).1 ∈ B := fun q => by
    obtain ⟨i, h1, h2⟩ := hcov q.1 q.2
    rw [hF i (1, q) ⟨h1, h2⟩]; exact hB i _ h1
  have hFB : ∀ (q : Z) t, q.1.1 ∈ B → F (t, q) = q.1 := fun q t hq => by
    obtain ⟨i, h1, h2⟩ := hcov q.1 q.2
    rw [hF i (t, q) ⟨h1, h2⟩]
    show (ρ (t, q.1.1), y i (ρ (t, q.1.1))) = q.1
    rw [hBfix i _ h1 hq, ← h2]
  let r : C(Z, {q : ℂ × ℂ | q ∈ Z ∧ q.1 ∈ B}) := ⟨fun q => ⟨F (1, q), hFZ _, hF1 q⟩, by fun_prop⟩
  let j : C({q : ℂ × ℂ | q ∈ Z ∧ q.1 ∈ B}, Z) := ⟨fun q => ⟨q.1, q.2.1⟩, by fun_prop⟩
  refine ⟨⟨r, j, ?_, ?_⟩⟩
  · refine ContinuousMap.Homotopic.symm ⟨{
      toFun := fun p => ⟨F p, hFZ p⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun q => Subtype.ext (hF0 q)
      map_one_left := fun q => rfl }⟩
  · have : r.comp j = ContinuousMap.id _ := by
      ext1 q
      exact Subtype.ext (hFB ⟨q.1, q.2.1⟩ 1 q.2.2)
    rw [this]

/-- the division of an interval -/
theorem division (D : Finset ℝ) : ∃ (N : ℕ) (q : ℕ → ℝ), 0 < N ∧ StrictMono q ∧ (∀ d ∈ D, ∃ i ≤ N, q i = d) ∧ ∀ i, q i ∉ D ∨ q (i + 1) ∉ D := by
  classical
  -- an increasing sequence through all points of `D`
  have h1 : ∃ (M : ℕ) (r : ℕ → ℝ), StrictMono r ∧ ∀ d ∈ D, ∃ i ≤ M, r i = d := by
    induction D using Finset.induction_on_max with
    | empty => exact ⟨0, fun i => i, Nat.strictMono_cast, fun d hd => absurd hd (Finset.notMem_empty d)⟩
    | insert a s ha ih =>
      obtain ⟨M, r, hr, hs⟩ := ih
      by_cases hM : ∃ i ≤ M, a ≤ r i
      · -- cut the sequence before `a`
        let k := Nat.find hM
        have hk := Nat.find_spec hM
        have hlt : ∀ i < k, r i < a := fun i hi => by
          have h2 := Nat.find_min hM hi
          push Not at h2
          exact h2 (hi.le.trans hk.1)
        refine ⟨k, fun i => if i < k then r i else a + (i - k : ℝ), ?_, fun d hd => ?_⟩
        · refine strictMono_nat_of_lt_succ fun i => ?_
          by_cases h3 : i + 1 < k
          · simp only [h3, (by omega : i < k), ite_true]; exact hr (Nat.lt_succ_self i)
          · by_cases h4 : i < k
            · have : i + 1 = k := by omega
              simp only [h4, h3, ite_true, ite_false]
              rw [← this]; push_cast; linarith [hlt i h4]
            · simp only [h4, h3, ite_false]; push_cast; linarith
        · rcases Finset.mem_insert.1 hd with rfl | hd
          · exact ⟨k, le_rfl, by simp⟩
          · obtain ⟨i, hi, e⟩ := hs d hd
            have h5 : i < k := by
              by_contra hcon
              have h6 := hr.monotone (not_lt.1 hcon)
              have h7 := ha d hd
              have h8 : a ≤ r k := hk.2
              linarith
            exact ⟨i, h5.le, by simp [h5, e]⟩
      · push Not at hM
        refine ⟨M + 1, fun i => if i < M + 1 then r i else a + (i - (M + 1) : ℝ), ?_, fun d hd => ?_⟩
        · refine strictMono_nat_of_lt_succ fun i => ?_
          by_cases h3 : i + 1 < M + 1
          · simp only [h3, (by omega : i < M + 1), ite_true]; exact hr (Nat.lt_succ_self i)
          · by_cases h4 : i < M + 1
            · have : i = M := by omega
              subst this
              simp only [h4, h3, ite_true, ite_false]
              push_cast; linarith [hM i le_rfl]
            · simp only [h4, h3, ite_false]; push_cast; linarith
        · rcases Finset.mem_insert.1 hd with rfl | hd
          · exact ⟨M + 1, le_rfl, by simp⟩
          · obtain ⟨i, hi, e⟩ := hs d hd
            exact ⟨i, by omega, by simp [(by omega : i < M + 1), e]⟩
  obtain ⟨M, r, hr, hD⟩ := h1
  -- points between two consecutive `r i` that are not in `D`
  have h2 : ∀ i, ∃ c, r i < c ∧ c < r (i + 1) ∧ c ∉ D := fun i => by
    obtain ⟨c, hc, hc'⟩ := ((Ioo_infinite (hr (Nat.lt_succ_self i))).sdiff D.finite_toSet).nonempty
    exact ⟨c, hc.1, hc.2, hc'⟩
  choose c hc1 hc2 hc3 using h2
  refine ⟨2 * M + 1, fun i => if i % 2 = 0 then r (i / 2) else c (i / 2), by omega, ?_, fun d hd => ?_, fun i => ?_⟩
  · refine strictMono_nat_of_lt_succ fun i => ?_
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · simp only [h, (by omega : (i + 1) % 2 = 1), (by omega : (i + 1) / 2 = i / 2), ite_true, one_ne_zero, ite_false]; exact hc1 _
    · simp only [h, (by omega : (i + 1) % 2 = 0), (by omega : (i + 1) / 2 = i / 2 + 1), ite_true, one_ne_zero, ite_false]; exact hc2 _
  · obtain ⟨i, hi, e⟩ := hD d hd
    exact ⟨2 * i, by omega, by simp [e]⟩
  · rcases Nat.mod_two_eq_zero_or_one i with h | h
    · right; simp only [(by omega : (i + 1) % 2 = 1), one_ne_zero, ite_false]; exact hc3 _
    · left; simp only [h, one_ne_zero, ite_false]; exact hc3 _

/-- the part over an interval: finitely many functions that agree only at finitely many points -/
theorem strip_bouquet {m : ℕ} (hm : 0 < m) (D : Finset ℝ) {N : ℕ} {q : ℕ → ℝ} (hN : 0 < N) (hq : StrictMono q) (hqD : ∀ d ∈ D, ∃ i ≤ N, q i = d)
    (hqq : ∀ i, q i ∉ D ∨ q (i + 1) ∉ D) (c : Fin m → ℝ → ℂ) (hc : ∀ s, Continuous (c s)) (hne : ∀ x ∉ D, ∀ s s', c s x = c s' x → s = s')
    (E : Set (ℂ × ℂ)) (hE : E = {p | ∃ x ∈ Icc (q 0) (q N), ∃ s, p = ((x : ℂ), c s x)}) (hconn : ConnectedSpace E) :
    ∃ β : ℕ, Nonempty (ContinuousMap.HomotopyEquiv E (P3T95H.SphereWedge (1 : ℤ) β)) := by
  classical
  have : Nonempty (Fin N × Fin m) := ⟨(⟨0, hN⟩, ⟨0, hm⟩)⟩
  let τ : ℕ → I → ℝ := fun i t => q i + (t : ℝ) * (q (i + 1) - q i)
  have hpos : ∀ i, 0 < q (i + 1) - q i := fun i => sub_pos.2 (hq (Nat.lt_succ_self i))
  have τ0 : ∀ i, τ i 0 = q i := fun i => by simp [τ]
  have τ1 : ∀ i, τ i 1 = q (i + 1) := fun i => by simp [τ]
  have τm : ∀ i t, q i ≤ τ i t ∧ τ i t ≤ q (i + 1) := fun i t => by
    have h1 := t.2.1; have h2 := t.2.2; have h3 := hpos i
    simp only [τ]; constructor <;> nlinarith
  have τe0 : ∀ i t, τ i t = q i → t = 0 := fun i t h => by
    have h3 := hpos i
    simp only [τ] at h
    exact Subtype.ext (by show (t : ℝ) = 0; have : (t : ℝ) * (q (i + 1) - q i) = 0 := by linarith
                          exact (mul_eq_zero.1 this).resolve_right h3.ne')
  have τe1 : ∀ i t, τ i t = q (i + 1) → t = 1 := fun i t h => by
    have h3 := hpos i
    simp only [τ] at h
    exact Subtype.ext (by show (t : ℝ) = 1; have : ((t : ℝ) - 1) * (q (i + 1) - q i) = 0 := by linarith
                          linarith [(mul_eq_zero.1 this).resolve_right h3.ne'])
  have hIcc : ∀ i, i < N → ∀ t, τ i t ∈ Icc (q 0) (q N) := fun i hi t =>
    ⟨(hq.monotone (Nat.zero_le i)).trans (τm i t).1, (τm i t).2.trans (hq.monotone hi)⟩
  let γ : Fin N × Fin m → C(I, E) := fun j => ⟨fun t => ⟨((τ j.1 t : ℂ), c j.2 (τ j.1 t)), by rw [hE]; exact ⟨_, hIcc j.1 j.1.2 t, j.2, rfl⟩⟩, by
    have h1 : Continuous fun t : I => τ j.1 t := by fun_prop
    exact ((Complex.continuous_ofReal.comp h1).prodMk ((hc j.2).comp h1)).subtype_mk _⟩
  have hγ1 : ∀ j t, (γ j t).1 = ((τ j.1 t : ℂ), c j.2 (τ j.1 t)) := fun j t => rfl
  have hget : ∀ j j' t t', γ j t = γ j' t' → τ j.1 t = τ j'.1 t' ∧ c j.2 (τ j.1 t) = c j'.2 (τ j'.1 t') := fun j j' t t' h => by
    have h1 := congrArg Subtype.val h
    rw [hγ1, hγ1] at h1
    exact ⟨Complex.ofReal_injective (congrArg Prod.fst h1), congrArg Prod.snd h1⟩
  refine arcs_bouquet γ ?_ ?_ ?_ ?_
  · rintro ⟨p, hp⟩
    have hp' := hp
    rw [hE] at hp'
    obtain ⟨x, hx, s, rfl⟩ := hp'
    -- the interval that contains `x`
    have hex : ∃ i, x ≤ q (i + 1) := ⟨N - 1, by rw [Nat.sub_add_cancel hN]; exact hx.2⟩
    have hk := Nat.find_spec hex
    have hkN : Nat.find hex < N := by
      have := Nat.find_min' hex (show x ≤ q (N - 1 + 1) by rw [Nat.sub_add_cancel hN]; exact hx.2)
      omega
    have hk0 : q (Nat.find hex) ≤ x := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
      · rw [h]; exact hx.1
      · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
        rw [Nat.sub_add_cancel h] at this
        exact (not_le.1 this).le
    have h3 := hpos (Nat.find hex)
    refine ⟨(⟨Nat.find hex, hkN⟩, s), ⟨(x - q (Nat.find hex)) / (q (Nat.find hex + 1) - q (Nat.find hex)), div_nonneg (by linarith) h3.le, (div_le_one h3).2 (by linarith)⟩, Subtype.ext ?_⟩
    have h4 : τ (Nat.find hex) ⟨(x - q (Nat.find hex)) / (q (Nat.find hex + 1) - q (Nat.find hex)), div_nonneg (by linarith) h3.le, (div_le_one h3).2 (by linarith)⟩ = x := by
      show q _ + (x - q (Nat.find hex)) / (q (Nat.find hex + 1) - q (Nat.find hex)) * (q (Nat.find hex + 1) - q (Nat.find hex)) = x
      rw [div_mul_cancel₀ _ h3.ne']; ring
    rw [hγ1]
    show ((τ (Nat.find hex) _ : ℂ), c s (τ (Nat.find hex) _)) = _
    rw [h4]
  · rintro ⟨i, s⟩ ⟨i', s'⟩ t t' h
    obtain ⟨h1, h2⟩ := hget _ _ _ _ h
    dsimp only at h1 h2
    -- a point that is not an end
    have inner : ∀ (i i' : Fin N) t t', τ i t = τ i' t' → t ≠ 0 → t ≠ 1 → i = i' ∧ t = t' := by
      intro i i' t t' e h3 h4
      have a1 : q i < τ i t := lt_of_le_of_ne (τm i t).1 fun e' => h3 (τe0 _ _ e'.symm)
      have a2 : τ i t < q (i + 1) := lt_of_le_of_ne (τm i t).2 fun e' => h4 (τe1 _ _ e')
      have b1 : (i : ℕ) < i' + 1 := hq.lt_iff_lt.1 (a1.trans_le (e ▸ (τm i' t').2))
      have b2 : (i' : ℕ) < i + 1 := hq.lt_iff_lt.1 (lt_of_le_of_lt (τm i' t').1 (e ▸ a2))
      have b3 : i = i' := Fin.ext (by omega)
      subst b3
      refine ⟨rfl, Subtype.ext ?_⟩
      have h5 := hpos i
      simp only [τ] at e
      exact mul_right_cancel₀ h5.ne' (by linarith)
    by_cases h3 : t = 0 ∨ t = 1
    · by_cases h4 : t' = 0 ∨ t' = 1
      · exact Or.inr ⟨h3, h4⟩
      · push Not at h4
        obtain ⟨rfl, rfl⟩ := inner i' i t' t h1.symm h4.1 h4.2
        exact absurd h3 (by push Not; exact h4)
    · push Not at h3
      obtain ⟨rfl, rfl⟩ := inner i i' t t' h1 h3.1 h3.2
      left
      have hnD : τ i t ∉ D := fun hD => by
        obtain ⟨k, -, hk⟩ := hqD _ hD
        have a1 : q i < q k := hk ▸ lt_of_le_of_ne (τm i t).1 fun e' => h3.1 (τe0 _ _ e'.symm)
        have a2 : q k < q (i + 1) := hk ▸ lt_of_le_of_ne (τm i t).2 fun e' => h3.2 (τe1 _ _ e')
        have b1 := hq.lt_iff_lt.1 a1
        have b2 := hq.lt_iff_lt.1 a2
        omega
      exact ⟨by rw [hne _ hnD s s' h2], rfl⟩
  · intro j h
    have h1 := (hget _ _ _ _ h).1
    rw [τ0, τ1] at h1
    linarith [hpos j.1]
  · rintro ⟨i, s⟩ ⟨i', s'⟩ h
    have g0 : ∀ j, ((γ j 0).1.1, (γ j 1).1.1) = ((q j.1 : ℂ), (q (j.1 + 1) : ℂ)) := fun j => by rw [hγ1, hγ1, τ0, τ1]
    have hlt : ∀ i : ℕ, q i < q (i + 1) := fun i => hq (Nat.lt_succ_self i)
    have m0 : γ (i, s) 0 ∈ ({γ (i', s') 0, γ (i', s') 1} : Set E) := h ▸ mem_insert _ _
    have m1 : γ (i, s) 1 ∈ ({γ (i', s') 0, γ (i', s') 1} : Set E) := h ▸ mem_insert_of_mem _ rfl
    rcases m0 with m0 | m0 <;> rcases m1 with m1 | m1
    · have a1 := (hget _ _ _ _ (m0.trans m1.symm)).1
      rw [τ0, τ1] at a1; exact absurd a1 (hlt _).ne
    · obtain ⟨a1, a2⟩ := hget _ _ _ _ m0
      obtain ⟨b1, b2⟩ := hget _ _ _ _ m1
      dsimp only at a1 a2 b1 b2
      rw [τ0, τ0] at a1 a2
      rw [τ1, τ1] at b1 b2
      have e : i = i' := Fin.ext (hq.injective a1)
      subst e
      rcases hqq i with h3 | h3
      · rw [hne _ h3 s s' a2]
      · rw [hne _ h3 s s' b2]
    · have a1 := (hget _ _ _ _ m0).1
      have b1 := (hget _ _ _ _ m1).1
      dsimp only at a1 b1
      rw [τ0, τ1] at a1
      rw [τ1, τ0] at b1
      linarith [hlt i, hlt i']
    · have a1 := (hget _ _ _ _ (m0.trans (mem_singleton_iff.1 m1).symm)).1
      rw [τ0, τ1] at a1; exact absurd a1 (hlt _).ne

/-- **The zero set is a bouquet of circles.** -/
theorem zz_bouquet {m : ℕ} (hm : 0 < m) {P : ℂ → ℂ[X]} (h : Fam m P) (D : Finset ℝ) (hs : ∀ x : ℂ, (∀ d ∈ D, x ≠ (d : ℂ)) → (P x).Separable)
    (hconn : PathConnectedSpace {q : ℂ × ℂ | (P q.1).eval q.2 = 0}) :
    ∃ β : ℕ, Nonempty (ContinuousMap.HomotopyEquiv {q : ℂ × ℂ | (P q.1).eval q.2 = 0} (P3T95H.SphereWedge (1 : ℤ) β)) := by
  classical
  obtain ⟨N, q, hN, hq, hqD, hqq⟩ := division D
  have hre : ∀ x : ℂ, x.im = 0 → x = (x.re : ℂ) := fun x hx => Complex.ext (by simp) (by simp [hx])
  have cu : closure {x : ℂ | 0 < x.im} = {x | 0 ≤ x.im} := Complex.closure_setOfPred_lt_im 0
  have cl : closure {x : ℂ | x.im < 0} = {x | x.im ≤ 0} := Complex.closure_setOfPred_im_lt 0
  obtain ⟨u, hu, hu'⟩ := sections h (A := {x : ℂ | 0 < x.im}) (isOpen_lt continuous_const Complex.continuous_im) (convex_halfSpace_im_gt 0) ⟨Complex.I, by simp⟩
    fun x hx => hs x fun d _ e => by rw [e] at hx; simp at hx
  obtain ⟨l, hl, hl'⟩ := sections h (A := {x : ℂ | x.im < 0}) (isOpen_lt Complex.continuous_im continuous_const) (convex_halfSpace_im_lt 0) ⟨-Complex.I, by simp⟩
    fun x hx => hs x fun d _ e => by rw [e] at hx; simp at hx
  rw [cu] at hu hu'
  rw [cl] at hl hl'
  -- two functions that agree at a point with a separable polynomial are the same
  have uni : ∀ (y : Fin m → ℂ → ℂ) (x : ℂ), (P x).Separable → (∀ z, (P x).eval z = ∏ s, (z - y s x)) → ∀ s s', y s x = y s' x → s = s' := by
    intro y x hsep hev s s' e
    by_contra hne
    have h1 : P x = ∏ s, (X - C (y s x)) := Polynomial.funext fun z => by rw [hev z, Polynomial.eval_prod]; simp
    have h2 : (X - C (y s x)) * (X - C (y s x)) ∣ P x := by
      rw [h1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
      refine mul_dvd_mul_left _ ?_
      have h3 := Finset.dvd_prod_of_mem (fun s => X - C (y s x)) (Finset.mem_erase.2 ⟨fun e' => hne e'.symm, Finset.mem_univ s'⟩)
      rwa [← e] at h3
    exact Polynomial.not_isUnit_X_sub_C _ (hsep.squarefree _ h2)
  have zer : ∀ (y : Fin m → ℂ → ℂ) (x z : ℂ), (∀ z, (P x).eval z = ∏ s, (z - y s x)) → ((P x).eval z = 0 ↔ ∃ s, z = y s x) := fun y x z hev => by
    rw [hev z, Finset.prod_eq_zero_iff]; simp [sub_eq_zero]
  -- step 1
  let A : Bool × Fin m → Set ℂ := fun i => if i.1 then {x | 0 ≤ x.im} else {x | x.im ≤ 0}
  let y : Bool × Fin m → ℂ → ℂ := fun i => if i.1 then u i.2 else l i.2
  let ρ : I × ℂ → ℂ := fun p => (p.2.re : ℂ) + (((1 - (p.1 : ℝ)) * p.2.im : ℝ) : ℂ) * Complex.I
  have ρim : ∀ p, (ρ p).im = (1 - (p.1 : ℝ)) * p.2.im := fun p => by simp [ρ]
  have ρre : ∀ p, (ρ p).re = p.2.re := fun p => by simp [ρ]
  obtain ⟨e1⟩ := graph_def (Z := {q : ℂ × ℂ | (P q.1).eval q.2 = 0}) A
    (by
      rintro ⟨b, s⟩
      cases b
      · exact isClosed_le Complex.continuous_im continuous_const
      · exact isClosed_le continuous_const Complex.continuous_im) y
    (by rintro ⟨b, s⟩; cases b <;> [exact hl s; exact hu s])
    (by
      rintro ⟨b, s⟩ x hx
      cases b
      · exact (zer l x _ (hl' x hx)).2 ⟨s, rfl⟩
      · exact (zer u x _ (hu' x hx)).2 ⟨s, rfl⟩)
    (by
      rintro ⟨x, z⟩ hz
      rcases le_total 0 x.im with hx | hx
      · obtain ⟨s, h1⟩ := (zer u x z (hu' x hx)).1 hz; exact ⟨(true, s), hx, h1⟩
      · obtain ⟨s, h1⟩ := (zer l x z (hl' x hx)).1 hz; exact ⟨(false, s), hx, h1⟩)
    ρ (by fun_prop)
    (by
      rintro ⟨b, s⟩ t x hx
      have ht : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
      cases b
      · show (ρ (t, x)).im ≤ 0
        rw [ρim]; exact mul_nonpos_of_nonneg_of_nonpos ht hx
      · show 0 ≤ (ρ (t, x)).im
        rw [ρim]; exact mul_nonneg ht hx)
    (fun i x _ => Complex.ext (by rw [ρre]) (by rw [ρim]; simp))
    (by
      rintro ⟨b, s⟩ ⟨b', s'⟩ x hx hx' e
      by_cases hx0 : x.im = 0
      · right; intro t; exact Complex.ext (by rw [ρre]) (by rw [ρim]; simp [hx0])
      · left
        have hsep : (P x).Separable := hs x fun d _ e => hx0 (by rw [e]; simp)
        cases b <;> cases b'
        · rw [uni l x hsep (hl' x hx) s s' e]
        · exact absurd (le_antisymm hx hx') hx0
        · exact absurd (le_antisymm hx' hx) hx0
        · rw [uni u x hsep (hu' x hx) s s' e])
    {x | x.im = 0} (fun i x _ => by show (ρ (1, x)).im = 0; rw [ρim]; simp)
    (fun i x _ hx t => Complex.ext (by rw [ρre]) (by rw [ρim]; simp [show x.im = 0 from hx]))
  -- step 2
  have hab : q 0 ≤ q N := hq.monotone (Nat.zero_le N)
  let κ : ℝ → ℝ := fun r => max (q 0) (min r (q N))
  have κfix : ∀ r, r ∈ Icc (q 0) (q N) → κ r = r := fun r hr => by simp only [κ]; rw [min_eq_left hr.2, max_eq_right hr.1]
  have κin : ∀ r, κ r ∈ Icc (q 0) (q N) := fun r => ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  let sg : I × ℂ → ℂ := fun p => (((1 - (p.1 : ℝ)) * p.2.re + (p.1 : ℝ) * κ p.2.re : ℝ) : ℂ)
  have hreal : ∀ x : ℂ, x.im = 0 → 0 ≤ x.im := fun x hx => hx.ge
  have sgfix : ∀ x : ℂ, x.im = 0 → x.re ∈ Icc (q 0) (q N) → ∀ t, sg (t, x) = x := fun x hx hr t => by
    show (((1 - (t : ℝ)) * x.re + (t : ℝ) * κ x.re : ℝ) : ℂ) = x
    rw [κfix _ hr]
    conv_rhs => rw [hre x hx]
    congr 1; ring
  have hDin : ∀ d ∈ D, d ∈ Icc (q 0) (q N) := fun d hd => by
    obtain ⟨i, hi, rfl⟩ := hqD d hd
    exact ⟨hq.monotone (Nat.zero_le i), hq.monotone hi⟩
  obtain ⟨e2⟩ := graph_def (Z := {p : ℂ × ℂ | p ∈ {q : ℂ × ℂ | (P q.1).eval q.2 = 0} ∧ p.1 ∈ {x : ℂ | x.im = 0}}) (fun _ : Fin m => {x : ℂ | x.im = 0})
    (fun _ => isClosed_eq Complex.continuous_im continuous_const) u (fun s => (hu s).mono fun x hx => hreal x hx)
    (fun s x hx => ⟨(zer u x _ (hu' x (hreal x hx))).2 ⟨s, rfl⟩, hx⟩)
    (fun p hp => by
      obtain ⟨s, h1⟩ := (zer u p.1 p.2 (hu' _ (hreal _ hp.2))).1 hp.1
      exact ⟨s, hp.2, h1⟩)
    sg (by fun_prop) (fun _ t x _ => by show (sg (t, x)).im = 0; exact Complex.ofReal_im _)
    (fun _ x hx => by
      show (((1 - ((0 : I) : ℝ)) * x.re + ((0 : I) : ℝ) * κ x.re : ℝ) : ℂ) = x
      conv_rhs => rw [hre x hx]
      congr 1; simp)
    (fun s s' x hx _ e => by
      by_cases hxD : ∃ d ∈ D, x = (d : ℂ)
      · right
        obtain ⟨d, hd, rfl⟩ := hxD
        exact sgfix _ hx (by rw [Complex.ofReal_re]; exact hDin d hd)
      · left
        push Not at hxD
        exact uni u x (hs x hxD) (hu' x (hreal x hx)) s s' e)
    {x | x.re ∈ Icc (q 0) (q N)} (fun _ x _ => by
      show (sg (1, x)).re ∈ Icc (q 0) (q N)
      have : (sg (1, x)).re = κ x.re := by show (((1 - ((1 : I) : ℝ)) * x.re + ((1 : I) : ℝ) * κ x.re : ℝ) : ℂ).re = _; rw [Complex.ofReal_re]; simp
      rw [this]; exact κin _)
    (fun _ x hx hr t => sgfix x hx hr t)
  have e3 := e1.trans e2
  have hc2 := e3.pathConnectedSpace
  obtain ⟨β, ⟨e4⟩⟩ := strip_bouquet hm D hN hq hqD hqq (fun s r => u s (r : ℂ))
    (fun s => continuousOn_univ.1 ((hu s).comp Complex.continuous_ofReal.continuousOn fun r _ => by simp))
    (fun r hr s s' e => uni u r (hs r fun d hd e' => hr (Complex.ofReal_injective e' ▸ hd)) (hu' r (by simp)) s s' e)
    {p : ℂ × ℂ | p ∈ {p : ℂ × ℂ | p ∈ {q : ℂ × ℂ | (P q.1).eval q.2 = 0} ∧ p.1 ∈ {x : ℂ | x.im = 0}} ∧ p.1 ∈ {x : ℂ | x.re ∈ Icc (q 0) (q N)}} (by
      ext p
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have h2' : p.1.im = 0 := h2
        obtain ⟨s, h4⟩ := (zer u p.1 p.2 (hu' _ (hreal _ h2'))).1 h1
        refine ⟨p.1.re, h3, s, Prod.ext (hre _ h2') ?_⟩
        show p.2 = u s (p.1.re : ℂ)
        rw [← hre _ h2']; exact h4
      · rintro ⟨r, hr, s, rfl⟩
        refine ⟨⟨(zer u r _ (hu' r (by simp))).2 ⟨s, rfl⟩, Complex.ofReal_im r⟩, ?_⟩
        show ((r : ℂ)).re ∈ Icc (q 0) (q N)
        rw [Complex.ofReal_re]; exact hr) inferInstance
  exact ⟨β, ⟨e3.trans e4⟩⟩

end WLevel
end
end
