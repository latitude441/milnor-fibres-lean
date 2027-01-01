/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.QfFlip
public import Library.MilnorTools.ShDnM

@[expose] public section

/-!
# The facets round a wall, in the order of the flips

HAND PROOF. `A` is a facet over the belt cluster `J_s`, `i` a node at the time `s`, and `l ≠ i` a node. The theorem follows the flips of `A` at the vertex of `l` while the other vertices stay. (1) The belt chain, on the level of clusters. `unitProof_F5` gives the clusters that
arise when the member of `l` is replaced, step by step, and the numbers of each exchange. If `l` has the other colour than `i`, the first exchange replaces `(s + 1, l)` by `(s - 1, l)`, and its number at `i` is `2 cos(π / m_il)`; the next `m` exchanges go through the shifted copies of
the place `(s + 1, l)`, and their numbers are 0. If `l` has the colour of `i`, the chain starts at `(s, l)`, goes down through `m` shifted copies and closes with the exchange to `(s + 2, l)`; all its numbers at `i` are 0. In both cases the place that leaves at one step is the place that
came in at the step before, up to the period, and the other members of the cluster do not change. The proof goes by these two cases and by the parity of `s`. (2) The lift to facets, by induction on the number `n` of the steps. Suppose that the facet number `n` is `{x_n} ∪ E`, where `E` is
`A` without its vertex `x_0` of `l`, and that its vectors at the unchanged places are the vectors of `A`. By `fct_ex` the next cluster carries exactly one facet with the same data at the place that comes in, and by `wd_core` and `wall1` the two facets have a common wall and differ in one vertex
only. The vertex that leaves is `x_n`, by the last sentence of (1). So the new facet is `{x_(n+1)} ∪ E`. The number at the vertex of `i` is the number of the exchange in (1), because the vector at `(s, i)` did not change. (3) At `n = m + 1` this gives the lists of the claim.

FIDELITY. This is a support file. It states no printed result of the paper.
-/


set_option maxHeartbeats 1000000

namespace MPO

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open FIVEFLIPS PERC

open TUBE (WallF WallC Vx)

attribute [local instance] FUSSLINK.setFin

attribute [local instance high] cdec

theorem unitProof_CHN : WALLN.UNIT_CHN := by
  classical
  intro B W _ _ M _ _ cs hM χ m hm2 st hst s i l hpl hli y f A hA
  have hm : 1 ≤ m := by omega
  have F5 := FNUM.unitProof_F5 B W M cs hM χ m hm st hst s l
  have hsi : (s, i) ∈ Joint χ st m s ∅ := FNUM.place_mem χ hM hst hpl (Or.inl rfl)
  have hjp : jp χ s ∅ l = if χ.colour l ≠ χ.colour i then (s + 1, l) else (s, l) := by
    have hi : χ.colour i = decide (s % 2 = 1) := hpl
    have e : decide ((s + 1) % 2 = 1) = !decide (s % 2 = 1) := by
      rcases Int.emod_two_eq_zero_or_one s with h | h
      · have h' : (s + 1) % 2 = 1 := by omega
        simp [h, h']
      · have h' : (s + 1) % 2 = 0 := by omega
        simp [h, h']
    unfold PERC.jp
    rw [e, ← hi]
    cases h1 : χ.colour l <;> cases h2 : χ.colour i <;> simp
  obtain ⟨K, a, b, cc, hK0, hb0, hW, hglue, hnum, hbJ⟩ : ∃ (K : ℕ → Set (ℤ × B)) (a b : ℕ → ℤ × B) (cc : ℕ → ℤ × B → ℝ), K 0 = Joint χ st m s ∅ ∧ b 0 = jp χ s ∅ l ∧
      (∀ k < m + 1, WallC χ st m (K (k + 1)) (K k) (a k) (b k) (cc k)) ∧ (∀ k < m, SL χ st m (b (k + 1)) (a k)) ∧
      (∀ k < m + 1, cc k (s, i) = if k = 0 ∧ χ.colour l ≠ χ.colour i then 2 * Real.cos (Real.pi / M i l) else 0) ∧ b 0 ∈ Joint χ st m s ∅ := by
    by_cases hcol : χ.colour l ≠ χ.colour i
    · have hl : IsPl χ (s + 1, l) := by
        have hi : χ.colour i = decide (s % 2 = 1) := hpl
        show χ.colour l = decide ((s + 1) % 2 = 1)
        rcases Int.emod_two_eq_zero_or_one s with h | h
        · have h' : (s + 1) % 2 = 1 := by omega
          rw [h] at hi; rw [h']; cases h1 : χ.colour l <;> simp_all
        · have h' : (s + 1) % 2 = 0 := by omega
          rw [h] at hi; rw [h']; cases h1 : χ.colour l <;> simp_all
      obtain ⟨n0, n1, n2, c, n3, n4, -⟩ := F5.2 hl
      refine ⟨fun k => if k = 0 then Joint χ st m s ∅ else FNUM.Rpl χ st m (Joint χ st m s ∅) (s + 1, l) ((FUSSPL.up χ st)^[m + 1 - k] (s + 1, l)),
        fun k => if k = 0 then (s - 1, l) else (FUSSPL.up χ st)^[m - k] (s + 1, l),
        fun k => if k = 0 then (s + 1, l) else (FUSSPL.up χ st)^[m + 1 - k] (s + 1, l),
        fun k => if k = 0 then c else fun _ => 0, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hjp, if_pos hcol]; rfl
      · intro k hk
        by_cases h0 : k = 0
        · subst h0; simpa using n3
        · have h := n2 (m - k) (by omega)
          rw [show m - k + 1 = m + 1 - k by omega] at h
          simpa [h0, show m + 1 - (k + 1) = m - k by omega] using h
      · intro k hk
        by_cases h0 : k = 0
        · subst h0; simpa using n1
        · have e : m + 1 - (k + 1) = m - k := by omega
          simp only [Nat.succ_ne_zero, if_false, h0, e]
          exact ⟨0, (sh_zero' χ _).symm⟩
      · intro k hk
        by_cases h0 : k = 0
        · subst h0
          simp only [if_true, hcol, ne_eq, not_false_eq_true, and_self]
          rw [n4 i hpl, M.symmetric i l]
        · simp [h0]
      · exact FNUM.place_mem χ hM hst hl (Or.inr rfl)
    · have hcol' : χ.colour l = χ.colour i := not_not.1 hcol
      have hl : IsPl χ (s, l) := by
        show χ.colour l = decide (s % 2 = 1)
        rw [hcol']; exact hpl
      obtain ⟨n0, n1, n2, c, n3, n4, -⟩ := F5.1 hl
      have m0 : 0 < m := by omega
      refine ⟨fun k => if k ≤ m then FNUM.Rpl χ st m (Joint χ st m s ∅) (s, l) ((VIII11M.dn χ st)^[k] (s, l)) else Joint χ st m s ∅,
        fun k => if k < m then (VIII11M.dn χ st)^[k + 1] (s, l) else (s, l),
        fun k => if k < m then (VIII11M.dn χ st)^[k] (s, l) else (s + 2, l),
        fun k => if k < m then fun _ => 0 else c, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using n0
      · rw [hjp, if_neg hcol]; simp [m0]
      · intro k hk
        by_cases h : k < m
        · have h1 : k ≤ m := by omega
          have h2 : k + 1 ≤ m := by omega
          simpa [h, h1, h2] using n2 k h
        · have e : k = m := by omega
          subst e
          simp only [lt_irrefl, if_false, le_refl, if_true, show ¬ k + 1 ≤ k by omega]
          rw [n1]; exact n3
      · intro k hk
        simp only [hk, if_true]
        by_cases h : k + 1 < m
        · simp only [h, if_true]; exact ⟨0, (sh_zero' χ _).symm⟩
        · simp only [h, if_false]
          have e : k + 1 = m := by omega
          rw [e]
          exact SL_symm hM χ hst ⟨1, (FNUM.sh_dn_m hM χ hst (m := m) (s, l)).symm⟩
      · intro k hk
        by_cases h : k < m
        · simp [h, hcol']
        · simp only [h, if_false, hcol', ne_eq, not_true_eq_false, and_false]
          exact n4 i hpl (Ne.symm hli)
      · simp only [m0, if_true, Function.iterate_zero_apply]
        exact FNUM.place_mem χ hM hst hl (Or.inl rfl)
  set N : Set (ℤ × B) := Rem χ st m (Joint χ st m s ∅) (b 0) with hN
  have hsiN : (s, i) ∈ N := by
    refine ⟨hsi, fun h => ?_⟩
    have h1 : (b 0).2 = l := by rw [hb0, hjp]; split_ifs <;> rfl
    have h2 : s - 1 ≤ (b 0).1 ∧ (b 0).1 ≤ s + 1 := by rw [hb0, hjp]; split_ifs <;> constructor <;> dsimp only <;> omega
    have h3 := FNUM.bt_ne hM χ hm (s := s) h2 ⟨by dsimp only; omega, by dsimp only; omega⟩ h
    exact hli (by rw [← h1, h3])
  have remSL : ∀ (C : Set (ℤ × B)) (p p' : ℤ × B), SL χ st m p p' → Rem χ st m C p = Rem χ st m C p' := fun C p p' h => by
    ext x
    show x ∈ C ∧ ¬ SL χ st m p x ↔ x ∈ C ∧ ¬ SL χ st m p' x
    refine and_congr_right fun _ => not_congr ⟨fun h1 => SL_trans hM χ hst (SL_symm hM χ hst h) h1, fun h1 => SL_trans hM χ hst h h1⟩
  set x0 : Vx B := cl χ st m (b 0) (y (b 0)) with hx0
  have hx0A : x0 ∈ A := (hA.vec x0).2 ⟨b 0, hbJ, rfl⟩
  set E : Finset (Vx B) := A.erase x0 with hE
  set q : ℕ → ℤ × B := fun k => if k = 0 then b 0 else a (k - 1) with hq
  have main : ∀ n ≤ m + 1, ∃ (Y : ℕ → ℤ × B → B →₀ ℝ) (X : ℕ → Vx B) (c : ℕ → Vx B → ℝ), X 0 = x0 ∧
      (∀ k ≤ n, (∃ g, Fct χ st m (K k) (Y k) g ((insert (X k) E : Finset (Vx B)) : Set (Vx B))) ∧ X k ∉ E ∧ q k ∈ K k ∧ X k = cl χ st m (q k) (Y k (q k)) ∧ Rem χ st m (K k) (q k) = N ∧ ∀ e ∈ N, Y k e = y e) ∧
      ∀ k < n, WallF χ st m ((insert (X (k + 1)) E : Finset (Vx B)) : Set (Vx B)) ((insert (X k) E : Finset (Vx B)) : Set (Vx B)) (X (k + 1)) (X k) (c k) ∧
        c k (cl χ st m (s, i) (y (s, i))) = if k = 0 ∧ χ.colour l ≠ χ.colour i then 2 * Real.cos (Real.pi / M i l) else 0 := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun _ => y, fun _ => x0, fun _ _ => 0, rfl, fun k hk => ?_, fun k hk => absurd hk (by omega)⟩
      have e : k = 0 := by omega
      subst e
      have hq0 : q 0 = b 0 := by simp [hq]
      have hins : insert x0 E = A := Finset.insert_erase hx0A
      refine ⟨⟨f, ?_⟩, Finset.notMem_erase _ _, ?_, ?_, ?_, fun e _ => rfl⟩
      · rw [hK0, hins]; exact hA
      · rw [hq0, hK0]; exact hbJ
      · rw [hq0]
      · rw [hq0, hK0]
    | succ n ih =>
      intro hn
      obtain ⟨Y, X, c, hX0, hinv, hw⟩ := ih (by omega)
      obtain ⟨⟨g, hF⟩, hXE, hqK, hXq, hRem, hYN⟩ := hinv n le_rfl
      have h := hW n (by omega)
      have hSL : SL χ st m (b n) (q n) := by
        rcases n with _ | j
        · simp only [hq, if_true]; exact ⟨0, (sh_zero' χ _).symm⟩
        · simp only [hq, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]; exact hglue j (by omega)
      obtain ⟨-, hbK, hR, -, -⟩ := TUBE.wc_facts hM χ hm hst h
      have hv' : cl χ st m (b n) (Y n (b n)) = X n := by
        obtain ⟨j, hj⟩ := hSL
        have := TUBE.vtx_sh hM χ hst hF hbK j
        rw [← hj] at this
        rw [hXq]; exact this.symm
      obtain ⟨y', g', h1, h2⟩ := fct_ex hM χ hm hst h.clu (g (a n).1) (a n).1
      obtain ⟨c', h3, wd⟩ := TUBE.wd_core hM χ hm hst h h1 hF h2.symm
      obtain ⟨v1, v2, v3, v4, v5⟩ := TUBE.wall1 hM χ hm hst h3
      rw [hv'] at v2 v4 v5 h3
      set v : Vx B := cl χ st m (a n) (y' (a n)) with hv
      have hvE : v ∉ E := fun hm' => v3 (Finset.mem_coe.2 (Finset.mem_insert_of_mem hm'))
      have hset : fac χ st m (K (n + 1)) (g (a n).1) (a n).1 = ((insert v E : Finset (Vx B)) : Set (Vx B)) := by
        ext e
        rw [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe]
        constructor
        · intro he
          by_cases hev : e = v
          · exact Or.inl hev
          · obtain ⟨e1, e2⟩ := (v5 e).1 ⟨he, hev⟩
            rw [Finset.mem_coe, Finset.mem_insert] at e1
            exact Or.inr (e1.resolve_left e2)
        · rintro (rfl | he)
          · exact v1
          · exact ((v5 e).2 ⟨Finset.mem_coe.2 (Finset.mem_insert_of_mem he), fun hc => hXE (hc ▸ he)⟩).1
      rw [hset] at h1 h3
      have hRem' : Rem χ st m (K (n + 1)) (a n) = N := by
        rw [← hR, remSL _ _ _ hSL]; exact hRem
      have hY' : ∀ e ∈ N, y' e = y e := fun e he => by
        have := TUBE.wd_y hM χ hm hst wd (e := e) (by rw [hRem']; exact he)
        rw [← this]; exact hYN e he
      have hnumn : c' (cl χ st m (s, i) (y (s, i))) = if n = 0 ∧ χ.colour l ≠ χ.colour i then 2 * Real.cos (Real.pi / M i l) else 0 := by
        have := wd.hc (s, i) (by rw [hRem']; exact hsiN)
        rw [hY' _ hsiN] at this
        rw [this]; exact hnum n (by omega)
      refine ⟨Function.update Y (n + 1) y', Function.update X (n + 1) v, Function.update c n c', ?_, fun k hk => ?_, fun k hk => ?_⟩
      · rw [Function.update_of_ne (by omega)]; exact hX0
      · by_cases hk' : k = n + 1
        · subst hk'
          have hqn : q (n + 1) = a n := by simp [hq]
          simp only [Function.update_self, hqn]
          exact ⟨⟨g', h1⟩, hvE, h.mem, rfl, hRem', hY'⟩
        · simp only [Function.update_of_ne hk']
          exact hinv k (by omega)
      · by_cases hk' : k = n
        · subst hk'
          simp only [Function.update_self, Function.update_of_ne (show k ≠ k + 1 by omega)]
          exact ⟨h3, hnumn⟩
        · simp only [Function.update_of_ne hk', Function.update_of_ne (show k + 1 ≠ n + 1 by omega), Function.update_of_ne (show k ≠ n + 1 by omega)]
          exact hw k (by omega)
  obtain ⟨Y, X, c, hX0, hinv, hw⟩ := main (m + 1) le_rfl
  refine ⟨X, fun k => insert (X k) (A.erase (X 0)), c, ?_, ?_, fun k hk => ?_, fun k hk => ?_⟩
  · dsimp only; rw [hX0]; convert Finset.insert_erase hx0A
  · rw [hX0, hx0, hb0]
  · dsimp only; rw [hX0]
    refine ⟨?_, ?_⟩
    · convert (hinv k hk).2.1
    · rfl
  · dsimp only; rw [hX0]
    have := hw k hk
    refine ⟨?_, this.2⟩
    convert this.1

end MPO
