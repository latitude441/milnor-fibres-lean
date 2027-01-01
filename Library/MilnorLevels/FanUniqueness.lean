/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevels.RidgeTwoSided
public import Library.MilnorLevels.WeightPairing
public import Library.MilnorTools.SpanNegIm

@[expose] public section

/-!
# Uniqueness of a complete fan with two copies of a complex

HAND PROOF. (1) Parity. A linear subspace of dimension at least `2` in general position meets the boundary of an orthant in an even number of walls (`even_hit`). So, for a finite family of open simplicial cones that closes up at each wall,
the number modulo 2 of the cones that hold a generic point does not depend on the point (`parity`). (2) Let two complete fans have the same rays, a colouring of the rays by two colours, the same faces of each single colour, and ranks
of the two colours that add up to the dimension. Take a maximal cone `F` of the first fan and apply (1) to the cones that join the colour `false` part of a cone of one fan to the colour `true` part of a cone of the other, with the rays
of one colour reversed at the end point. At the start exactly one cone holds the point, so by parity one cone holds the end point. That puts `F` in the second fan (`facets_sub`); by symmetry the fans are equal (`fan_eq`). (3) Let
the rays of two labelled fans of `CPF^(m)(W)` be given. The rays of a vertex differ by a complex multiple that depends only on the node, because `R` and `W` act on both (`Pq_ex`, `node_inv`). Complex conjugation makes it a real sign
(`node_sign`), and a maximal face with all its weights in one chamber makes it the same sign for all nodes (`common_sign`). After a change of scale (2) applies (`ray_fan_eq`). If the common sign is `-1`, use also that the set of the cones is stable under `-1`; so the two fans have the same faces and the same cones (`lab_eq`). (4) `lab_ex`: for `m ≥ 2` the fan of the library is such a labelled fan.

FIDELITY. This is a support file; it states no printed result.
-/

namespace FANUNIQ

open F1 F16 F74 FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

structure LabFan {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
    (r : Cop Bool (FUSS.FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ)) (X : Finset (Finset (Cop Bool (FUSS.FussVtx B)))) : Prop where
  fan : IsCompleteFan ⊤ r X
  cop : ∀ (b : Bool) (s : Finset (FUSS.FussVtx B)), s.image (Cop.mk b) ∈ X ↔ s ∈ P1OF.cpfL cs χ m
  setW : ∀ w : W, ∀ c ∈ X, c.image (lft fun _ => R3EVEN.fuAct cs w) ∈ X
  setZ : ∀ c ∈ X, c.image (FUSSA1.zt χ m) ∈ X
  setC : ∀ c ∈ X, c.image (lft (S12 χ m)) ∈ X
  rayW : ∀ (w : W) (a : Cop Bool (FUSS.FussVtx B)), a.vx ∈ verts (P1OF.cpfL cs χ m) → ∃ k : ℝ, 0 < k ∧ r (lft (fun _ => R3EVEN.fuAct cs w) a) = k • wL cs w (r a)
  rayZ : ∀ a : Cop Bool (FUSS.FussVtx B), a.vx ∈ verts (P1OF.cpfL cs χ m) → ∃ k : ℝ, 0 < k ∧ r (FUSSA1.zt χ m a) = k • ROTCM.rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (r a)
  rayC : ∀ a : Cop Bool (FUSS.FussVtx B), a.vx ∈ verts (P1OF.cpfL cs χ m) → ∃ k : ℝ, 0 < k ∧ r (lft (S12 χ m) a) = k • cj (r a)

end FANUNIQ

namespace FANUNIQ

section Orth

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- `U` has a vector whose coordinate `k` is zero and whose other coordinates are positive -/
def Hit (U : Submodule ℝ (κ → ℝ)) (k : κ) : Prop := ∃ z ∈ U, z k = 0 ∧ ∀ j, j ≠ k → 0 < z j

/-- move from `a` along `b` until the first coordinate is zero -/
theorem exit_move {a b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, b i < 0 → 0 < a i) (hj : ∃ j, b j < 0) :
    ∃ s : ℝ, 0 < s ∧ ∃ j, b j < 0 ∧ a j + s * b j = 0 ∧ ∀ i, 0 ≤ a i + s * b i := by
  classical
  obtain ⟨j1, h1⟩ := hj
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun j => b j < 0) (fun j => a j / (-b j)) ⟨j1, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩⟩
  have hbj : b j < 0 := (Finset.mem_filter.1 hj).2
  refine ⟨a j / (-b j), div_pos (hb j hbj) (by linarith), j, hbj, ?_, fun i => ?_⟩
  · rw [div_neg, neg_mul, div_mul_cancel₀ _ hbj.ne, add_neg_cancel]
  · by_cases hi : b i < 0
    · have h2 := hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
      rw [le_div_iff₀ (by linarith)] at h2
      linarith
    · have h3 : 0 < a j / (-b j) := div_pos (hb j hbj) (by linarith)
      have := mul_nonneg h3.le (not_lt.1 hi)
      linarith [ha i]

variable {U : Submodule ℝ (κ → ℝ)} (hg : ∀ z ∈ U, z ≠ 0 → (∀ i, 0 ≤ z i) → ∀ i j, z i = 0 → z j = 0 → i = j)

include hg

theorem hit_ker {k : κ} {a : κ → ℝ} (ha : a ∈ U) (hak : a k = 0) (hap : ∀ j, j ≠ k → 0 < a j) {b : κ → ℝ} (hb : b ∈ U) (hbk : b k = 0) :
    ∃ c : ℝ, b = c • a := by
  by_contra hno
  push Not at hno
  have ha0 : ∀ i, 0 ≤ a i := fun i => by
    by_cases h : i = k
    · rw [h, hak]
    · exact (hap i h).le
  have key : ∀ b' ∈ U, b' k = 0 → (∀ c : ℝ, b' ≠ c • a) → ¬ ∃ j, b' j < 0 := by
    intro b' hb' hk hn hj
    obtain ⟨s, hs, j, hj1, hj2, hj3⟩ := exit_move ha0 (fun i hi => hap i (fun h => by rw [h, hk] at hi; exact lt_irrefl _ hi)) hj
    have h1 : a + s • b' ∈ U := U.add_mem ha (U.smul_mem s hb')
    have h2 : a + s • b' ≠ 0 := fun h => hn (-s⁻¹) (by
      have h3 : s • b' = -a := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
      rw [neg_smul, ← smul_neg, ← h3, smul_smul, inv_mul_cancel₀ hs.ne', one_smul])
    have h3 := hg _ h1 h2 (fun i => by simpa using hj3 i) j k (by simpa using hj2) (by simp [hak, hk])
    rw [h3, hk] at hj1
    exact lt_irrefl _ hj1
  have h1 := key b hb hbk hno
  have h2 := key (-b) (U.neg_mem hb) (by simp [hbk]) (fun c h => hno (-c) (by rw [neg_smul, ← h, neg_neg]))
  push Not at h1 h2
  refine hno 0 (funext fun i => ?_)
  have e1 := h1 i
  have e2 := h2 i
  simp only [Pi.neg_apply] at e2
  simp only [zero_smul, Pi.zero_apply]
  linarith

theorem hit_next (hd : 2 ≤ Module.finrank ℝ U) {k : κ} (hk : Hit U k) : ∃ j, j ≠ k ∧ Hit U j := by
  classical
  obtain ⟨a, ha, hak, hap⟩ := hk
  obtain ⟨b, hb, hbk⟩ : ∃ b ∈ U, 0 < b k := by
    by_contra hno
    push Not at hno
    have h0 : ∀ b ∈ U, b k = 0 := fun b hb => le_antisymm (hno b hb) (by have := hno (-b) (U.neg_mem hb); simp only [Pi.neg_apply] at this; linarith)
    have h1 : U ≤ Submodule.span ℝ {a} := fun b hb => by
      obtain ⟨c, hc⟩ := hit_ker hg ha hak hap hb (h0 b hb)
      exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
    have h2 := Submodule.finrank_mono h1
    have h3 : Module.finrank ℝ (Submodule.span ℝ {a}) ≤ 1 := (finrank_span_le_card ({a} : Set (κ → ℝ))).trans (by simp)
    omega
  have ha0 : ∀ i, 0 ≤ a i := fun i => by
    by_cases h : i = k
    · rw [h, hak]
    · exact (hap i h).le
  have fin : ∀ w ∈ U, (∀ i, 0 ≤ w i) → 0 < w k → ∀ j, w j = 0 → ∃ j, j ≠ k ∧ Hit U j := by
    intro w hw h0 hwk j hj
    refine ⟨j, fun h => by rw [h] at hj; rw [hj] at hwk; exact lt_irrefl _ hwk, w, hw, hj, fun i hi => lt_of_le_of_ne (h0 i) fun h => hi ?_⟩
    exact hg w hw (fun h' => by rw [h'] at hwk; exact lt_irrefl _ hwk) h0 i j h.symm hj
  by_cases hneg : ∃ j, b j < 0
  · obtain ⟨s, hs, j, hj1, hj2, hj3⟩ := exit_move ha0 (fun i hi => hap i (fun h => by rw [h] at hi; linarith)) hneg
    exact fin (a + s • b) (U.add_mem ha (U.smul_mem s hb)) (fun i => by simpa using hj3 i) (by simp [hak]; positivity) j (by simpa using hj2)
  · push Not at hneg
    have hne : ∃ j, j ≠ k := by
      by_contra hno
      push Not at hno
      have h1 : a = 0 := funext fun i => by rw [hno i, hak]; rfl
      have h2 : U ≤ Submodule.span ℝ {b} := fun c hc => by
        refine Submodule.mem_span_singleton.2 ⟨c k / b k, funext fun i => ?_⟩
        rw [hno i, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hbk.ne']
      have h3 := Submodule.finrank_mono h2
      have h4 : Module.finrank ℝ (Submodule.span ℝ {b}) ≤ 1 := (finrank_span_le_card ({b} : Set (κ → ℝ))).trans (by simp)
      omega
    obtain ⟨j1, hj1⟩ := hne
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun j => j ≠ k) (fun j => b j / a j) ⟨j1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj1⟩⟩
    have hjk : j ≠ k := (Finset.mem_filter.1 hj).2
    refine fin (b - (b j / a j) • a) (U.sub_mem hb (U.smul_mem _ ha)) (fun i => ?_) (by simp [hak, hbk]) j ?_
    · by_cases hi : i = k
      · rw [hi]; simp [hak, hbk.le]
      · have h2 := hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
        rw [le_div_iff₀ (hap i hi)] at h2
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ (hap j hjk).ne', sub_self]

theorem hit_three {k1 k2 k3 : κ} (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3) (h1 : Hit U k1) (h2 : Hit U k2) (h3 : Hit U k3) : False := by
  obtain ⟨a, ha, a0, ap⟩ := h1
  obtain ⟨b, hb, b0, bp⟩ := h2
  obtain ⟨c, hc, c0, cp⟩ := h3
  obtain ⟨r, hr⟩ := hit_ker hg ha a0 ap (b := b k1 • c - c k1 • b) (U.sub_mem (U.smul_mem _ hc) (U.smul_mem _ hb)) (by simp; ring)
  have e2 := congrFun hr k2
  have e3 := congrFun hr k3
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, b0, c0, mul_zero, sub_zero, zero_sub] at e2 e3
  have p1 : 0 < r := by
    have := mul_pos (bp k1 h12) (cp k2 h23)
    rw [e2] at this
    exact pos_of_mul_pos_left this (ap k2 h12.symm).le
  have p2 := mul_pos (cp k1 h13) (bp k3 h23.symm)
  have p3 := mul_pos p1 (ap k3 h13.symm)
  linarith

/-- **the orthant lemma**: an even number of coordinates is hit -/
theorem even_hit (hd : 2 ≤ Module.finrank ℝ U) [DecidablePred (Hit U)] : ∑ k : κ, (if Hit U k then (1 : ZMod 2) else 0) = 0 := by
  classical
  by_cases h : ∃ k, Hit U k
  · obtain ⟨k, hk⟩ := h
    obtain ⟨j, hj, hj'⟩ := hit_next hg hd hk
    have h1 : (Finset.univ.filter fun k => Hit U k) = {k, j} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hi
        by_contra hno
        push Not at hno
        exact hit_three hg hj.symm hno.1.symm hno.2.symm hk hj' hi
      · rintro (rfl | rfl)
        · exact hk
        · exact hj'
    rw [Finset.sum_boole, h1, Finset.card_pair hj.symm]
    decide
  · push Not at h
    exact Finset.sum_eq_zero fun k _ => if_neg (h k)

end Orth

section Deg

variable {U : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] {ι : Type} [DecidableEq ι]

/-- `p` is a combination of the `v a`, `a ∈ c`, with positive coefficients -/
def Pos (v : ι → U) (c : Finset ι) (p : U) : Prop := ∃ l : ι → ℝ, (∀ a ∈ c, 0 < l a) ∧ p = ∑ a ∈ c, l a • v a

/-- the open segment from `p` to `u` (up to positive factors) meets the open cone over `d` -/
def Cross (v : ι → U) (d : Finset ι) (p u : U) : Prop :=
  ∃ (l : ι → ℝ) (x y : ℝ), (∀ a ∈ d, 0 < l a) ∧ 0 < x ∧ 0 < y ∧ ∑ a ∈ d, l a • v a = x • p + y • u

/-- the genericity of `p`, `u` for the cone over `c` -/
structure Gen (v : ι → U) (c : Finset ι) (p u : U) : Prop where
  pt : ∀ l : ι → ℝ, (∀ a ∈ c, 0 ≤ l a) → ∑ a ∈ c, l a • v a = 0 → ∀ a ∈ c, l a = 0
  p1 : ∀ d ⊆ c, d.card < Module.finrank ℝ U → p ∉ Submodule.span ℝ (v '' (d : Set ι))
  u1 : ∀ d ⊆ c, d.card < Module.finrank ℝ U → u ∉ Submodule.span ℝ (v '' (d : Set ι))
  u2 : ∀ d ⊆ c, d.card + 1 < Module.finrank ℝ U → u ∉ Submodule.span ℝ (v '' (d : Set ι)) ⊔ Submodule.span ℝ {p}

/-- the linear map whose kernel is the space of the relations `∑ z_a v_a = z_p p + z_u u` -/
noncomputable def relM (v : ι → U) (c : Finset ι) (p u : U) : ((c ⊕ Bool) → ℝ) →ₗ[ℝ] U where
  toFun z := (∑ a : c, z (Sum.inl a) • v a) - z (Sum.inr true) • p - z (Sum.inr false) • u
  map_add' z z' := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
  map_smul' r z := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_sub, Finset.smul_sum]

theorem relM_apply (v : ι → U) (c : Finset ι) (p u : U) (z : (c ⊕ Bool) → ℝ) :
    relM v c p u z = (∑ a : c, z (Sum.inl a) • v a) - z (Sum.inr true) • p - z (Sum.inr false) • u := rfl

theorem relM_mk (v : ι → U) (c : Finset ι) (p u : U) (l : ι → ℝ) (x y : ℝ) :
    relM v c p u (Sum.elim (fun a : c => l a) fun b => if b then x else y) = (∑ a ∈ c, l a • v a) - x • p - y • u := by
  rw [relM_apply]
  simp only [Sum.elim_inl, Sum.elim_inr, if_true, Bool.false_eq_true, if_false]
  rw [← Finset.sum_coe_sort c (fun a => l a • v a)]

/-- every vector of the kernel in coordinates -/
theorem mem_rel (v : ι → U) (c : Finset ι) (p u : U) {z : (c ⊕ Bool) → ℝ} (hz : z ∈ LinearMap.ker (relM v c p u)) :
    ∃ l : ι → ℝ, (∀ a : c, z (Sum.inl a) = l a) ∧ (∀ a ∉ c, l a = 0) ∧ ∑ a ∈ c, l a • v a = z (Sum.inr true) • p + z (Sum.inr false) • u := by
  refine ⟨fun a => if h : a ∈ c then z (Sum.inl ⟨a, h⟩) else 0, fun a => by simp, fun a ha => by simp [ha], ?_⟩
  rw [LinearMap.mem_ker, relM_apply, sub_sub, sub_eq_zero] at hz
  rw [← hz, ← Finset.sum_coe_sort c]
  exact Finset.sum_congr rfl fun a _ => by simp

theorem rel_generic {v : ι → U} {c : Finset ι} {p u : U} (hG : Gen v c p u) (hc : c.card = Module.finrank ℝ U) :
    ∀ z ∈ LinearMap.ker (relM v c p u), z ≠ 0 → (∀ i, 0 ≤ z i) → ∀ i j, z i = 0 → z j = 0 → i = j := by
  intro z hz hz0 hnn i j hi hj
  obtain ⟨l, hl, hl0, hs⟩ := mem_rel v c p u hz
  have hln : ∀ a ∈ c, 0 ≤ l a := fun a ha => by rw [← hl ⟨a, ha⟩]; exact hnn _
  by_contra hij
  have h00 : ¬ (z (Sum.inr true) = 0 ∧ z (Sum.inr false) = 0) := by
    rintro ⟨h1, h2⟩
    rw [h1, h2, zero_smul, zero_smul, add_zero] at hs
    have h3 := hG.pt l hln hs
    apply hz0
    funext k
    rcases k with a | b
    · rw [hl a, h3 a a.2]; rfl
    · cases b
      · exact h2
      · exact h1
  have sp : ∀ d : Finset ι, d ⊆ c → (∀ a ∈ c, a ∉ d → l a = 0) → ∑ a ∈ c, l a • v a ∈ Submodule.span ℝ (v '' (d : Set ι)) := by
    intro d _ hd'
    refine Submodule.sum_mem _ fun a ha => ?_
    by_cases h : a ∈ d
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, h, rfl⟩)
    · rw [hd' a ha h, zero_smul]; exact Submodule.zero_mem _
  have one : ∀ (a : c) (b : Bool), z (Sum.inl a) = 0 → z (Sum.inr b) = 0 → False := by
    intro a b ha hb
    have h1 := sp (c.erase a) (Finset.erase_subset _ _) (fun a' ha' hn => by
      have : a' = a := by by_contra hne; exact hn (Finset.mem_erase.2 ⟨hne, ha'⟩)
      rw [this, ← hl a, ha])
    have h2 : (c.erase (a : ι)).card < Module.finrank ℝ U := by rw [← hc]; exact Finset.card_erase_lt_of_mem a.2
    rw [hs] at h1
    cases b
    · have h3 : z (Sum.inr true) ≠ 0 := fun h => h00 ⟨h, hb⟩
      rw [hb, zero_smul, add_zero] at h1
      exact hG.p1 _ (Finset.erase_subset _ _) h2 ((Submodule.smul_mem_iff _ h3).1 h1)
    · have h3 : z (Sum.inr false) ≠ 0 := fun h => h00 ⟨hb, h⟩
      rw [hb, zero_smul, zero_add] at h1
      exact hG.u1 _ (Finset.erase_subset _ _) h2 ((Submodule.smul_mem_iff _ h3).1 h1)
  rcases i with a | b <;> rcases j with a' | b'
  · have hne : (a : ι) ≠ a' := fun h => hij (by rw [Subtype.ext h])
    have h1 := sp ((c.erase a).erase a') ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) (fun x hx hn => by
      by_cases h : x = a
      · rw [h, ← hl a, hi]
      · by_cases h' : x = a'
        · rw [h', ← hl a', hj]
        · exact absurd (Finset.mem_erase.2 ⟨h', Finset.mem_erase.2 ⟨h, hx⟩⟩) hn)
    have h2 : ((c.erase (a : ι)).erase a').card + 1 < Module.finrank ℝ U := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, a'.2⟩), Finset.card_erase_of_mem a.2, ← hc]
      have : 1 < c.card := Finset.one_lt_card.2 ⟨a, a.2, a', a'.2, hne⟩
      omega
    rw [hs] at h1
    by_cases h3 : z (Sum.inr false) = 0
    · exact one a false hi h3
    · refine hG.u2 _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) h2 ?_
      refine (Submodule.smul_mem_iff _ h3).1 ?_
      have h4 : z (Sum.inr false) • u = (z (Sum.inr true) • p + z (Sum.inr false) • u) + (-z (Sum.inr true)) • p := by
        rw [neg_smul]; abel
      rw [h4]
      exact Submodule.add_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self p)))
  · exact one a b' hi hj
  · exact one a' b hj hi
  · cases b <;> cases b'
    · exact hij rfl
    · exact h00 ⟨hj, hi⟩
    · exact h00 ⟨hi, hj⟩
    · exact hij rfl

theorem rel_dim (v : ι → U) (c : Finset ι) (p u : U) (hc : c.card = Module.finrank ℝ U) : 2 ≤ Module.finrank ℝ (LinearMap.ker (relM v c p u)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (relM v c p u)
  have h2 : Module.finrank ℝ ((c ⊕ Bool) → ℝ) = c.card + 2 := by simp
  have h3 := Submodule.finrank_le (LinearMap.range (relM v c p u))
  omega

theorem hit_u {v : ι → U} {c : Finset ι} {p u : U} : Hit (LinearMap.ker (relM v c p u)) (Sum.inr false) ↔ Pos v c p := by
  constructor
  · rintro ⟨z, hz, h0, hp⟩
    obtain ⟨l, hl, -, hs⟩ := mem_rel v c p u hz
    have hx : 0 < z (Sum.inr true) := hp _ (by simp)
    refine ⟨fun a => (z (Sum.inr true))⁻¹ * l a, fun a ha => mul_pos (inv_pos.2 hx) (by rw [← hl ⟨a, ha⟩]; exact hp _ (by simp)), ?_⟩
    simp only [mul_smul]
    rw [← Finset.smul_sum, hs, h0, zero_smul, add_zero, smul_smul, inv_mul_cancel₀ hx.ne', one_smul]
  · rintro ⟨l, hl, hs⟩
    refine ⟨Sum.elim (fun a : c => l a) fun b => if b then 1 else 0, ?_, by simp, ?_⟩
    · rw [LinearMap.mem_ker, relM_mk, ← hs]; simp
    · rintro (a | b) hb
      · exact hl a a.2
      · cases b
        · exact absurd rfl hb
        · simp

theorem hit_p {v : ι → U} {c : Finset ι} {p u : U} : Hit (LinearMap.ker (relM v c p u)) (Sum.inr true) ↔ Pos v c u := by
  constructor
  · rintro ⟨z, hz, h0, hp⟩
    obtain ⟨l, hl, -, hs⟩ := mem_rel v c p u hz
    have hx : 0 < z (Sum.inr false) := hp _ (by simp)
    refine ⟨fun a => (z (Sum.inr false))⁻¹ * l a, fun a ha => mul_pos (inv_pos.2 hx) (by rw [← hl ⟨a, ha⟩]; exact hp _ (by simp)), ?_⟩
    simp only [mul_smul]
    rw [← Finset.smul_sum, hs, h0, zero_smul, zero_add, smul_smul, inv_mul_cancel₀ hx.ne', one_smul]
  · rintro ⟨l, hl, hs⟩
    refine ⟨Sum.elim (fun a : c => l a) fun b => if b then 0 else 1, ?_, by simp, ?_⟩
    · rw [LinearMap.mem_ker, relM_mk, ← hs]; simp
    · rintro (a | b) hb
      · exact hl a a.2
      · cases b
        · simp
        · exact absurd rfl hb

theorem hit_a {v : ι → U} {c : Finset ι} {p u : U} (a : c) : Hit (LinearMap.ker (relM v c p u)) (Sum.inl a) ↔ Cross v (c.erase a) p u := by
  constructor
  · rintro ⟨z, hz, h0, hp⟩
    obtain ⟨l, hl, -, hs⟩ := mem_rel v c p u hz
    refine ⟨l, z (Sum.inr true), z (Sum.inr false), fun b hb => ?_, hp _ (by simp), hp _ (by simp), ?_⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hb
      rw [← hl ⟨b, h2⟩]; exact hp _ (fun h => h1 (by simpa using congrArg (Sum.elim (fun a : c => (a : ι)) fun _ => (b : ι)) h))
    · rw [← hs, ← Finset.add_sum_erase c _ a.2, ← hl a, h0, zero_smul, zero_add]
  · rintro ⟨l, x, y, hl, hx, hy, hs⟩
    refine ⟨Sum.elim (fun b : c => (fun b => if b = (a : ι) then 0 else l b) b) fun b => if b then x else y, ?_, by simp, ?_⟩
    · have h0 := relM_mk v c p u (fun b => if b = (a : ι) then 0 else l b) x y
      rw [← Finset.add_sum_erase c _ a.2, if_pos rfl, zero_smul, zero_add,
        Finset.sum_congr rfl fun b hb => by rw [if_neg (Finset.ne_of_mem_erase hb)], hs] at h0
      rw [LinearMap.mem_ker]; refine h0.trans ?_
      abel
    · rintro (b | b) hb
      · have h1 : (b : ι) ≠ a := fun h => hb (by rw [Subtype.ext h])
        simp only [Sum.elim_inl, if_neg h1]
        exact hl b (Finset.mem_erase.2 ⟨h1, b.2⟩)
      · cases b
        · simpa using hy
        · simpa using hx

open Classical in
/-- one cone: the points and the walls together are an even number -/
theorem par_one {v : ι → U} {c : Finset ι} {p u : U} (hG : Gen v c p u) (hc : c.card = Module.finrank ℝ U) :
    (if Pos v c p then (1 : ZMod 2) else 0) + (if Pos v c u then 1 else 0) + ∑ a ∈ c, (if Cross v (c.erase a) p u then (1 : ZMod 2) else 0) = 0 := by
  have h := even_hit (rel_generic hG hc) (rel_dim v c p u hc)
  rw [Fintype.sum_sum_type, Fintype.sum_bool] at h
  simp only [hit_a, hit_p, hit_u] at h
  rw [Finset.sum_coe_sort c (fun a => if Cross v (c.erase a) p u then (1 : ZMod 2) else 0)] at h
  have key : ∀ A B C : ZMod 2, C + (B + A) = 0 → A + B + C = 0 := fun A B C h => by rw [← h]; ring
  exact key _ _ _ h

open Classical in
/-- **the parity does not change**: a family of cones in which each wall is in exactly one other cone -/
theorem parity {σ : Type} (I : Finset σ) (T : σ → Finset ι) {v : ι → U} {p u : U} (hT : ∀ i ∈ I, (T i).card = Module.finrank ℝ U)
    (hG : ∀ i ∈ I, Gen v (T i) p u) (hcl : ∀ i ∈ I, ∀ a ∈ T i, ∃! j, j ∈ I ∧ j ≠ i ∧ (T i).erase a ⊆ T j) :
    ∑ i ∈ I, (if Pos v (T i) p then (1 : ZMod 2) else 0) = ∑ i ∈ I, (if Pos v (T i) u then (1 : ZMod 2) else 0) := by
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  have hw : ∑ i ∈ I, ∑ a ∈ T i, (if Cross v ((T i).erase a) p u then (1 : ZMod 2) else 0) = 0 := by
    rw [Finset.sum_sigma']
    have hnew : ∀ i ∈ I, ∀ a ∈ T i, ∃ x : (_ : σ) × ι, x ∈ I.sigma T ∧ x.1 ≠ i ∧ (T x.1).erase x.2 = (T i).erase a := by
      intro i hi a ha
      obtain ⟨j, ⟨hj, hji, hs⟩, -⟩ := hcl i hi a ha
      have h1 : ((T j) \ (T i).erase a).card = 1 := by
        rw [Finset.card_sdiff_of_subset hs, hT j hj, Finset.card_erase_of_mem ha, hT i hi]
        have : 0 < (T i).card := Finset.card_pos.2 ⟨a, ha⟩
        rw [hT i hi] at this
        omega
      obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h1
      have hb' : b ∈ T j ∧ b ∉ (T i).erase a := Finset.mem_sdiff.1 (hb ▸ Finset.mem_singleton_self b)
      refine ⟨⟨j, b⟩, Finset.mem_sigma.2 ⟨hj, hb'.1⟩, hji, ?_⟩
      ext x
      simp only [Finset.mem_erase]
      constructor
      · rintro ⟨h3, h4⟩
        by_contra h5
        have : x ∈ (T j) \ (T i).erase a := Finset.mem_sdiff.2 ⟨h4, fun h => h5 (Finset.mem_erase.1 h)⟩
        rw [hb, Finset.mem_singleton] at this
        exact h3 this
      · intro h3
        exact ⟨fun h => hb'.2 (h ▸ Finset.mem_erase.2 h3), hs (Finset.mem_erase.2 h3)⟩
    rcases isEmpty_or_nonempty ((_ : σ) × ι) with hE | hE
    · exact Finset.sum_eq_zero fun x _ => hE.elim x
    choose! g hg1 hg2 hg3 using hnew
    have huni : ∀ x ∈ I.sigma T, ∀ y ∈ I.sigma T, y.1 ≠ x.1 → (T y.1).erase y.2 = (T x.1).erase x.2 → y = g x.1 x.2 := by
      rintro ⟨i, a⟩ hx ⟨j, b⟩ hy hne he
      obtain ⟨hi, ha⟩ := Finset.mem_sigma.1 hx
      obtain ⟨hj, hb⟩ := Finset.mem_sigma.1 hy
      dsimp only at hi ha hj hb hne he ⊢
      have e1 := hg1 i hi a ha
      obtain ⟨hk, hc⟩ := Finset.mem_sigma.1 e1
      have e2 := (hcl i hi a ha).unique ⟨hj, hne, he ▸ Finset.erase_subset _ _⟩ ⟨hk, hg2 i hi a ha, hg3 i hi a ha ▸ Finset.erase_subset _ _⟩
      have e3 := hg3 i hi a ha
      rcases hgg : g i a with ⟨k, c⟩
      rw [hgg] at e2 e3 hc
      dsimp only at e2 e3 hc
      subst e2
      have e4 : b = c := by
        by_contra hbc
        have h5 : b ∈ (T j).erase c := Finset.mem_erase.2 ⟨hbc, hb⟩
        rw [e3, ← he] at h5
        exact (Finset.mem_erase.1 h5).1 rfl
      rw [e4]
    refine Finset.sum_involution (fun x _ => g x.1 x.2) ?_ ?_ ?_ ?_
    · rintro ⟨i, a⟩ hx
      obtain ⟨hi, ha⟩ := Finset.mem_sigma.1 hx
      dsimp only at hi ha ⊢
      rw [hg3 i hi a ha]; exact h2 _
    · rintro ⟨i, a⟩ hx _ h
      obtain ⟨hi, ha⟩ := Finset.mem_sigma.1 hx
      exact hg2 i hi a ha (congrArg Sigma.fst h)
    · rintro ⟨i, a⟩ hx
      obtain ⟨hi, ha⟩ := Finset.mem_sigma.1 hx
      exact hg1 i hi a ha
    · rintro ⟨i, a⟩ hx
      obtain ⟨hi, ha⟩ := Finset.mem_sigma.1 hx
      exact (huni _ (hg1 i hi a ha) _ hx (hg2 i hi a ha).symm (hg3 i hi a ha).symm).symm
  have h3 : ∑ i ∈ I, ((if Pos v (T i) p then (1 : ZMod 2) else 0) + (if Pos v (T i) u then 1 else 0) + ∑ a ∈ T i, (if Cross v ((T i).erase a) p u then (1 : ZMod 2) else 0)) = 0 :=
    Finset.sum_eq_zero fun i hi => par_one (hG i hi) (hT i hi)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hw, add_zero] at h3
  have h4 := h2 (∑ i ∈ I, (if Pos v (T i) u then (1 : ZMod 2) else 0))
  exact add_right_cancel (h3.trans h4.symm)

end Deg

end FANUNIQ

namespace FANUNIQ

open F1 F74

section Fan

variable {U : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] {ι : Type} [LinearOrder ι]

/-- the part of colour `b` -/
def col (κ : ι → Bool) (b : Bool) (c : Finset ι) : Finset ι := c.filter fun a => κ a = b

/-- the signed rays: the rays of colour `true` are reversed -/
def sg (κ : ι → Bool) (ρ : ι → U) (a : ι) : U := if κ a then -ρ a else ρ a

omit [LinearOrder ι] in
theorem mem_col {κ : ι → Bool} {b : Bool} {c : Finset ι} {a : ι} : a ∈ col κ b c ↔ a ∈ c ∧ κ a = b := Finset.mem_filter

omit [LinearOrder ι] in
theorem col_sub (κ : ι → Bool) (b : Bool) (c : Finset ι) : col κ b c ⊆ c := Finset.filter_subset _ _

omit [LinearOrder ι] in
theorem col_not (κ : ι → Bool) (b : Bool) (c : Finset ι) : col (fun a => !κ a) b c = col κ (!b) c := by
  ext a; rw [mem_col, mem_col]; cases κ a <;> cases b <;> simp

omit [LinearOrder ι] in
theorem sum_col {E : Type} [AddCommMonoid E] (κ : ι → Bool) (c : Finset ι) (f : ι → E) : ∑ a ∈ c, f a = ∑ a ∈ col κ false c, f a + ∑ a ∈ col κ true c, f a := by
  classical
  unfold col
  rw [← Finset.sum_filter_add_sum_filter_not c (fun a => κ a = false) f]
  congr 1
  exact Finset.sum_congr (Finset.filter_congr fun a _ => by simp) fun _ _ => rfl

omit [LinearOrder ι] in
theorem card_col (κ : ι → Bool) (c : Finset ι) : c.card = (col κ false c).card + (col κ true c).card := by
  have := sum_col κ c (fun _ => 1)
  simpa using this

theorem col_dis (κ : ι → Bool) {B C : Finset ι} (hB : ∀ a ∈ B, κ a = false) : Disjoint B (col κ true C) :=
  Finset.disjoint_left.2 fun a ha h => by have h1 := hB a ha; rw [(mem_col.1 h).2] at h1; exact absurd h1 (by decide)

/-- a sum over a mixed set with the signed rays -/
theorem sum_mix (κ : ι → Bool) (ρ : ι → U) {B C : Finset ι} (hB : ∀ a ∈ B, κ a = false) (l : ι → ℝ) :
    ∑ a ∈ B ∪ col κ true C, l a • sg κ ρ a = ∑ a ∈ B, l a • ρ a - ∑ a ∈ col κ true C, l a • ρ a := by
  rw [Finset.sum_union (col_dis κ hB), sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun a ha => by unfold sg; rw [hB a ha, if_neg (by decide)]
  · exact Finset.sum_congr rfl fun a ha => by unfold sg; rw [(mem_col.1 ha).2, if_pos rfl, smul_neg]

omit [FiniteDimensional ℝ U] [LinearOrder ι] in
theorem ite_f {κ : ι → Bool} (ρ : ι → U) {B : Finset ι} (hB : ∀ a ∈ B, κ a = false) (f g : ι → ℝ) :
    ∑ a ∈ B, (if κ a then f a else g a) • ρ a = ∑ a ∈ B, g a • ρ a :=
  Finset.sum_congr rfl fun a ha => by rw [hB a ha, if_neg (by decide)]

omit [FiniteDimensional ℝ U] [LinearOrder ι] in
theorem ite_t (κ : ι → Bool) (ρ : ι → U) (c : Finset ι) (f g : ι → ℝ) :
    ∑ a ∈ col κ true c, (if κ a then f a else g a) • ρ a = ∑ a ∈ col κ true c, f a • ρ a :=
  Finset.sum_congr rfl fun a ha => by rw [(mem_col.1 ha).2, if_pos rfl]

omit [FiniteDimensional ℝ U] [LinearOrder ι] in
theorem lin (ρ : ι → U) (B : Finset ι) (x y : ℝ) (f : ι → ℝ) :
    ∑ a ∈ B, (x + y * f a) • ρ a = x • ∑ a ∈ B, ρ a + y • ∑ a ∈ B, f a • ρ a := by
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [add_smul, mul_smul]

theorem small_avoid (a d : U) (𝒮 : Finset (Submodule ℝ U)) (hd : ∀ S ∈ 𝒮, d ∉ S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ∀ S ∈ 𝒮, a + ε • d ∉ S := by
  have hfin : {ε : ℝ | ∃ S ∈ 𝒮, a + ε • d ∈ S}.Finite := by
    have h1 : {ε : ℝ | ∃ S ∈ 𝒮, a + ε • d ∈ S} = ⋃ S ∈ 𝒮, {ε : ℝ | a + ε • d ∈ S} := by ext ε; simp
    rw [h1]
    refine Set.Finite.biUnion 𝒮.finite_toSet fun S hS => Set.Subsingleton.finite fun x hx y hy => ?_
    by_contra hne
    have h2 : (x - y) • d ∈ S := by
      have h3 := S.sub_mem hx hy
      rwa [add_sub_add_left_eq_sub, ← sub_smul] at h3
    exact hd S hS ((Submodule.smul_mem_iff _ (sub_ne_zero.2 hne)).1 h2)
  obtain ⟨ε, h1, h2⟩ := (Set.Ioo_infinite hδ).exists_notMem_finite hfin
  exact ⟨ε, h1.1, h1.2, fun S hS h => h2 ⟨S, hS, h⟩⟩

omit [LinearOrder ι] in
theorem small_pos (c : Finset ι) (β : ι → ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → ∀ a ∈ c, 0 < 1 + ε * β a := by
  have h0 : 0 ≤ ∑ a ∈ c, |β a| := Finset.sum_nonneg fun a _ => abs_nonneg _
  refine ⟨(1 + ∑ a ∈ c, |β a|)⁻¹, by positivity, fun ε h1 h2 a ha => ?_⟩
  have h3 : |β a| ≤ ∑ a ∈ c, |β a| := Finset.single_le_sum (f := fun a => |β a|) (fun a _ => abs_nonneg _) ha
  have h4 : ε * (1 + ∑ a ∈ c, |β a|) < 1 := by rwa [lt_inv_comm₀ h1 (by positivity), ← one_div, lt_div_iff₀ h1, mul_comm] at h2
  have h5 := neg_abs_le (β a)
  nlinarith

/-- a point with positive coordinates outside finitely many proper subspaces -/
theorem avoid_pos {ρ : ι → U} {c : Finset ι} (hs : Submodule.span ℝ (ρ '' (c : Set ι)) = ⊤) (𝒮 : Finset (Submodule ℝ U)) (h𝒮 : ∀ S ∈ 𝒮, S ≠ ⊤) :
    ∃ l : ι → ℝ, (∀ a ∈ c, 0 < l a) ∧ ∀ S ∈ 𝒮, ∑ a ∈ c, l a • ρ a ∉ S := by
  obtain ⟨w, hw⟩ : ∃ w : U, ∀ S ∈ 𝒮, w ∉ S := by
    have h1 := Subspace.biUnion_ne_univ_of_top_notMem (k := ℝ) (E := U) (s := 𝒮) (fun h => h𝒮 _ h rfl)
    obtain ⟨w, hw⟩ := (Set.ne_univ_iff_exists_notMem _).1 h1
    exact ⟨w, fun S hS h => hw (Set.mem_biUnion hS h)⟩
  have hwm : w ∈ Submodule.span ℝ (ρ '' (c : Set ι)) := by rw [hs]; exact Submodule.mem_top
  obtain ⟨β, hβ⟩ : ∃ β : ι → ℝ, ∑ a ∈ c, β a • ρ a = w := by
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℝ).1 hwm
    refine ⟨fun a => if h : a ∈ c then β ⟨a, h⟩ else 0, ?_⟩
    rw [← hβ, ← Finset.sum_coe_sort c]
    exact Finset.sum_congr rfl fun a _ => by simp
  obtain ⟨δ, hδ, hp⟩ := small_pos c β
  obtain ⟨ε, h1, h2, h3⟩ := small_avoid (∑ a ∈ c, ρ a) w 𝒮 hw hδ
  refine ⟨fun a => 1 + ε * β a, hp ε h1 h2, fun S hS h => h3 S hS ?_⟩
  have h4 : ∑ a ∈ c, (1 + ε * β a) • ρ a = ∑ a ∈ c, ρ a + ε • w := by
    rw [← hβ, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [add_smul, one_smul, mul_smul]
  rwa [← h4]

omit [FiniteDimensional ℝ U] in
theorem coef_uniq {ρ : ι → U} {Φ : Finset (Finset ι)} {E : Submodule ℝ U} (hF : IsCompleteFan E ρ Φ) {c c' : Finset ι} (hc : c ∈ Φ) (hc' : c' ∈ Φ) {l l' : ι → ℝ}
    (hl : ∀ a ∈ c, 0 ≤ l a) (hl' : ∀ a ∈ c', 0 ≤ l' a) (hs : ∑ a ∈ c, l a • ρ a = ∑ a ∈ c', l' a • ρ a) :
    ∀ a, (if a ∈ c then l a else 0) = if a ∈ c' then l' a else 0 := by
  have h := HXT13.coeff_global_unique hF hc hc' (fun a => if a ∈ c then l a else 0) (fun a => if a ∈ c' then l' a else 0)
    (fun a => by split_ifs with h; exacts [hl a h, le_rfl]) (fun a => by split_ifs with h; exacts [hl' a h, le_rfl])
    (fun a h => if_neg h) (fun a h => if_neg h)
    (by rw [Finset.sum_congr rfl fun a ha => by rw [if_pos ha], hs]; exact Finset.sum_congr rfl fun a ha => by rw [if_pos ha])
  exact fun a => congrFun h a

omit [FiniteDimensional ℝ U] in
theorem supp_uniq {ρ : ι → U} {Φ : Finset (Finset ι)} {E : Submodule ℝ U} (hF : IsCompleteFan E ρ Φ) {c c' : Finset ι} (hc : c ∈ Φ) (hc' : c' ∈ Φ) {l l' : ι → ℝ}
    (hl : ∀ a ∈ c, 0 < l a) (hl' : ∀ a ∈ c', 0 < l' a) (hs : ∑ a ∈ c, l a • ρ a = ∑ a ∈ c', l' a • ρ a) : c = c' := by
  have h := coef_uniq hF hc hc' (fun a ha => (hl a ha).le) (fun a ha => (hl' a ha).le) hs
  ext a
  have h1 := h a
  by_cases h2 : a ∈ c <;> by_cases h3 : a ∈ c'
  · exact iff_of_true h2 h3
  · rw [if_pos h2, if_neg h3] at h1; exact absurd h1 (hl a h2).ne'
  · rw [if_neg h2, if_pos h3] at h1; exact absurd h1.symm (hl' a h3).ne'
  · exact iff_of_false h2 h3

theorem fan_card {ρ : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan ⊤ ρ Φ) {c : Finset ι} (hc : c ∈ facets Φ) : c.card = Module.finrank ℝ U :=
  (HXT6.card_facet hF c hc).trans (finrank_top ℝ U)

/-- **the count near a face**: near the sum of the rays of `A` only the cones over `(A, c₀)` count -/
theorem loc {ρ : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan ⊤ ρ Φ) (κ : ι → Bool) {A : Finset ι} (hA : A ∈ Φ) (hAκ : ∀ a ∈ A, κ a = false)
    (hn : ∀ c ∈ Φ, (col κ false c).card ≤ A.card) (𝒮 : Finset (Submodule ℝ U)) (h𝒮 : ∀ S ∈ 𝒮, S ≠ ⊤)
    (hsp : ∀ c ∈ Φ, ∀ B ∈ Φ, Submodule.span ℝ (sg κ ρ '' ((B ∪ col κ true c : Finset ι) : Set ι)) ≠ ⊤ → Submodule.span ℝ (sg κ ρ '' ((B ∪ col κ true c : Finset ι) : Set ι)) ∈ 𝒮) :
    ∃ c0 ∈ facets Φ, col κ false c0 = A ∧ ∃ p, (∀ S ∈ 𝒮, p ∉ S) ∧ ∀ c ∈ facets Φ, col κ false c = A → ∀ B ∈ Φ, (∀ a ∈ B, κ a = false) → B.card = A.card →
      (Pos (sg κ ρ) (B ∪ col κ true c) p ↔ B = A ∧ c = c0) := by
  classical
  have hsub : ∀ c ∈ facets Φ, c ∈ Φ := fun c hc => (Finset.mem_filter.1 hc).1
  obtain ⟨c0, hc0, hAc⟩ := HXT6.exists_facet_superset hA
  have hc0A : col κ false c0 = A :=
    (Finset.eq_of_subset_of_card_le (fun a ha => mem_col.2 ⟨hAc ha, hAκ a ha⟩) (hn c0 (hsub c0 hc0))).symm
  obtain ⟨l0, hl0, hw⟩ := avoid_pos (HXT6.span_facet hF c0 hc0) 𝒮 h𝒮
  set w := ∑ a ∈ c0, l0 a • ρ a with hwd
  set b := ∑ a ∈ A, ρ a with hbd
  set v := sg κ ρ with hv
  let 𝒟 : Finset (Finset ι) := ((Φ ×ˢ Φ).image fun x => x.1 ∪ col κ true x.2).filter fun D : Finset ι => LinearIndependent ℝ (fun x : D => v (x : ι)) ∧ D.card = Module.finrank ℝ U ∧ b ∉ coneOf v D
  obtain ⟨ε₀, he0, he⟩ := F76.Coord.eps_avoid (ρ := v) (Φ := 𝒟) b (-w) (fun c hc => (Finset.mem_filter.1 hc).2.1) (fun c hc => (Finset.mem_filter.1 hc).2.2.1)
    (fun c hc => (Finset.mem_filter.1 hc).2.2.2)
  obtain ⟨δ, hδ, hδp⟩ := small_pos A (fun a => -l0 a)
  obtain ⟨ε, h1, h2, h3⟩ := small_avoid b (-w) 𝒮 (fun S hS h => hw S hS (by simpa using h)) (lt_min he0 hδ)
  have h2a := h2.trans_le (min_le_left _ _)
  have h2b := h2.trans_le (min_le_right _ _)
  refine ⟨c0, hc0, hc0A, b + ε • (-w), h3, fun c hc hcA B hB hBκ hBc => ⟨?_, ?_⟩⟩
  · rintro ⟨l, hl, hs⟩
    have hs' := hs
    rw [hv, sum_mix κ ρ hBκ] at hs'
    have hBA : B = A := by
      by_contra hne
      have hcard : (B ∪ col κ true c).card = Module.finrank ℝ U := by
        rw [Finset.card_union_of_disjoint (col_dis κ hBκ), hBc, ← hcA, ← card_col, fan_card hF hc]
      have hsm : b + ε • (-w) ∈ Submodule.span ℝ (v '' ((B ∪ col κ true c : Finset ι) : Set ι)) := by
        rw [hs]; exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
      have htop : Submodule.span ℝ (v '' ((B ∪ col κ true c : Finset ι) : Set ι)) = ⊤ := by
        by_contra hno
        exact h3 _ (hsp c (hsub c hc) B hB hno) hsm
      have hind : LinearIndependent ℝ (fun x : (B ∪ col κ true c : Finset ι) => v (x : ι)) := by
        refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by rw [Fintype.card_coe, hcard])
        have h4 : Set.range (fun x : (B ∪ col κ true c : Finset ι) => v (x : ι)) = v '' ((B ∪ col κ true c : Finset ι) : Set ι) := by
          ext y; simp
        rw [h4, htop]
      have hb : b ∉ coneOf v (B ∪ col κ true c) := by
        rintro ⟨l', hl', hs2⟩
        rw [hv, sum_mix κ ρ hBκ] at hs2
        have h5 : ∑ a ∈ c, (if κ a then l' a else 1) • ρ a = ∑ a ∈ B, l' a • ρ a := by
          rw [sum_col κ, hcA, ite_f ρ hAκ, ite_t, Finset.sum_congr (s₁ := A) (g := ρ) rfl fun a _ => one_smul ℝ _, ← hbd, hs2]
          abel
        have h6 := coef_uniq hF (hsub c hc) hB (fun a ha => by
          split_ifs with h
          · exact hl' a (Finset.mem_union_right _ (mem_col.2 ⟨ha, h⟩))
          · exact zero_le_one) (fun a ha => hl' a (Finset.mem_union_left _ ha)) h5
        refine hne (Finset.eq_of_subset_of_card_le (fun a ha => ?_) hBc.le).symm
        have h7 := h6 a
        rw [if_pos (col_sub κ false c (hcA ▸ ha)), hAκ a ha, if_neg (by decide)] at h7
        by_contra h8
        rw [if_neg h8] at h7
        exact one_ne_zero h7
      refine he ε h1 h2a _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(B, c), Finset.mem_product.2 ⟨hB, hsub c hc⟩, rfl⟩, hind, hcard, hb⟩) ?_
      exact ⟨l, fun a ha => (hl a ha).le, hs⟩
    subst hBA
    refine ⟨rfl, ?_⟩
    set K := ∑ a ∈ B, |l a| with hK
    have hKl : ∀ a ∈ B, l a ≤ K := fun a ha => (le_abs_self _).trans (Finset.single_le_sum (f := fun a => |l a|) (fun a _ => abs_nonneg _) ha)
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun a _ => abs_nonneg _
    refine supp_uniq hF (hsub c hc) (hsub c0 hc0) (l := fun a => if κ a then l a else K + 1 - l a) (l' := fun a => if κ a then ε * l0 a else K + ε * l0 a) (fun a ha => ?_) (fun a ha => ?_) ?_
    · split_ifs with h
      · exact hl a (Finset.mem_union_right _ (mem_col.2 ⟨ha, h⟩))
      · have := hKl a (hcA ▸ mem_col.2 ⟨ha, by simpa using h⟩)
        linarith
    · have := mul_pos h1 (hl0 a ha)
      split_ifs <;> linarith
    · have e1 : ∑ a ∈ c, (if κ a then l a else K + 1 - l a) • ρ a = (K + 1) • b - (b + ε • (-w)) := by
        have e3 := lin ρ B (K + 1) (-1) l
        rw [sum_col κ, hcA, hs', ite_f ρ hAκ, ite_t, Finset.sum_congr (s₁ := B) rfl fun a _ => by rw [show K + 1 - l a = K + 1 + -1 * l a by ring], e3, ← hbd]
        module
      have e2 : ∑ a ∈ c0, (if κ a then ε * l0 a else K + ε * l0 a) • ρ a = K • b + ε • w := by
        rw [hwd, sum_col κ c0 (fun a => l0 a • ρ a), sum_col κ, hc0A, ite_f ρ hAκ, ite_t, lin, ← hbd,
          Finset.sum_congr (s₁ := col κ true c0) (g := fun a => ε • (l0 a • ρ a)) rfl fun a _ => mul_smul _ _ _, ← Finset.smul_sum]
        module
      rw [e1, e2]
      module
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun a => if κ a then ε * l0 a else 1 + ε * -l0 a, fun a ha => ?_, ?_⟩
    · dsimp only
      rcases Finset.mem_union.1 ha with h | h
      · rw [hAκ a h, if_neg (by decide)]; exact hδp ε h1 h2b a h
      · rw [(mem_col.1 h).2, if_pos rfl]; exact mul_pos h1 (hl0 a (mem_col.1 h).1)
    · have e3 := lin ρ B 1 (-ε) l0
      have e4 : w = ∑ a ∈ B, l0 a • ρ a + ∑ a ∈ col κ true c, l0 a • ρ a := by rw [hwd, sum_col κ c, hc0A]
      have e5 : ∑ a ∈ B, (1 + ε * -l0 a) • ρ a = ∑ a ∈ B, (1 + -ε * l0 a) • ρ a := Finset.sum_congr rfl fun a _ => by rw [show 1 + ε * -l0 a = 1 + -ε * l0 a by ring]
      have e6 : ∑ a ∈ col κ true c, (ε * l0 a) • ρ a = ε • ∑ a ∈ col κ true c, l0 a • ρ a := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ => mul_smul _ _ _
      rw [hv, sum_mix κ ρ hAκ, ite_f ρ hAκ, ite_t, e5, e3, e6, e4, ← hbd]
      module

end Fan

end FANUNIQ

namespace FANUNIQ

open F1 F74

section Two

variable {U : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] {ι : Type} [LinearOrder ι]

omit [FiniteDimensional ℝ U] [LinearOrder ι] in
theorem span_neg_im (v : ι → U) (d : Set ι) : Submodule.span ℝ ((fun a => -v a) '' d) = Submodule.span ℝ (v '' d) := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨a, ha, rfl⟩
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨a, ha, rfl⟩
    exact (Submodule.neg_mem_iff _).1 (Submodule.subset_span ⟨a, ha, rfl⟩)

omit [FiniteDimensional ℝ U] [LinearOrder ι] in
theorem sg_not (κ : ι → Bool) (ρ : ι → U) : sg (fun a => !κ a) ρ = fun a => -sg κ ρ a := by
  funext a; unfold sg; cases h : κ a <;> simp [h]

omit [FiniteDimensional ℝ U] [LinearOrder ι] in
theorem pos_neg (v : ι → U) (D : Finset ι) (p : U) : Pos (fun a => -v a) D p ↔ Pos v D (-p) := by
  constructor
  · rintro ⟨l, hl, hs⟩
    exact ⟨l, hl, by rw [hs]; simp⟩
  · rintro ⟨l, hl, hs⟩
    exact ⟨l, hl, by rw [← neg_neg p, hs]; simp⟩

theorem span_ne {v : ι → U} {d : Finset ι} (h : d.card < Module.finrank ℝ U) : Submodule.span ℝ (v '' (d : Set ι)) ≠ ⊤ := by
  classical
  intro h1
  have h2 := finrank_span_finset_le_card (R := ℝ) (d.image v)
  unfold Set.finrank at h2
  rw [Finset.coe_image, h1, finrank_top] at h2
  exact absurd (h2.trans Finset.card_image_le) (not_le.2 h)

theorem span_ne2 {v : ι → U} {d : Finset ι} {p : U} (h : d.card + 1 < Module.finrank ℝ U) : Submodule.span ℝ (v '' (d : Set ι)) ⊔ Submodule.span ℝ {p} ≠ ⊤ := by
  classical
  intro h1
  have h2 := finrank_span_finset_le_card (R := ℝ) (insert p (d.image v))
  unfold Set.finrank at h2
  rw [Finset.coe_insert, Finset.coe_image, Submodule.span_insert, sup_comm, h1, finrank_top] at h2
  have h3 := Finset.card_insert_le p (d.image v)
  have h4 := Finset.card_image_le (s := d) (f := v)
  omega

/-- each facet of `Φ` is a facet of `Φ'` -/
theorem facets_sub {ρ : ι → U} {Φ Φ' : Finset (Finset ι)} (hF : IsCompleteFan ⊤ ρ Φ) (hF' : IsCompleteFan ⊤ ρ Φ') (κ : ι → Bool) (n : Bool → ℕ)
    (hn : n false + n true = Module.finrank ℝ U) (hc : ∀ b s, (∀ a ∈ s, κ a = b) → (s ∈ Φ ↔ s ∈ Φ')) (hk : ∀ b, ∀ s ∈ Φ, (∀ a ∈ s, κ a = b) → s.card ≤ n b) :
    facets Φ ⊆ facets Φ' := by
  classical
  intro F hFf
  have hsub : ∀ {Ψ : Finset (Finset ι)}, ∀ c ∈ facets Ψ, c ∈ Ψ := fun c hc => (Finset.mem_filter.1 hc).1
  have hcm : ∀ (b : Bool) (c : Finset ι), ∀ a ∈ col κ b c, κ a = b := fun b c a ha => (mem_col.1 ha).2
  have p1 : ∀ c ∈ Φ, ∀ b, col κ b c ∈ Φ := fun c h b => hF.1.2 c h _ (col_sub κ b c)
  have p2 : ∀ c ∈ Φ', ∀ b, col κ b c ∈ Φ' := fun c h b => hF'.1.2 c h _ (col_sub κ b c)
  have q1 : ∀ c ∈ Φ, ∀ b, col κ b c ∈ Φ' := fun c h b => (hc b _ (hcm b c)).1 (p1 c h b)
  have q2 : ∀ c ∈ Φ', ∀ b, col κ b c ∈ Φ := fun c h b => (hc b _ (hcm b c)).2 (p2 c h b)
  have k1 : ∀ c ∈ Φ, ∀ b, (col κ b c).card ≤ n b := fun c h b => hk b _ (p1 c h b) (hcm b c)
  have k2 : ∀ c ∈ Φ', ∀ b, (col κ b c).card ≤ n b := fun c h b => hk b _ (q2 c h b) (hcm b c)
  have e1 : ∀ c ∈ facets Φ, ∀ b, (col κ b c).card = n b := fun c h b => by
    have h1 := card_col κ c
    have h2 := fan_card hF h
    have h3 := k1 c (hsub c h) false
    have h4 := k1 c (hsub c h) true
    cases b <;> omega
  have e2 : ∀ c ∈ facets Φ', ∀ b, (col κ b c).card = n b := fun c h b => by
    have h1 := card_col κ c
    have h2 := fan_card hF' h
    have h3 := k2 c (hsub c h) false
    have h4 := k2 c (hsub c h) true
    cases b <;> omega
  set A := col κ false F with hA
  set A' := col κ true F with hA'
  have hAc : A.card = n false := e1 F hFf false
  have hA'c : A'.card = n true := e1 F hFf true
  set v := sg κ ρ with hv
  let Vt : Finset ι := (Φ ∪ Φ').biUnion id
  have hVt : ∀ c, c ∈ Φ ∨ c ∈ Φ' → c ⊆ Vt := fun c h a ha => Finset.mem_biUnion.2 ⟨c, Finset.mem_union.2 h, ha⟩
  let 𝒮 : Finset (Submodule ℝ U) := (Vt.powerset.image fun d : Finset ι => Submodule.span ℝ (v '' (d : Set ι))).filter fun S => S ≠ ⊤
  have m1 : ∀ d ⊆ Vt, Submodule.span ℝ (v '' (d : Set ι)) ≠ ⊤ → Submodule.span ℝ (v '' (d : Set ι)) ∈ 𝒮 := fun d hd h =>
    Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨d, Finset.mem_powerset.2 hd, rfl⟩, h⟩
  obtain ⟨c0, hc0, hc0A, p, hp, hpc⟩ := loc hF' κ (q1 F (hsub F hFf) false) (hcm false F) (fun c h => (k2 c h false).trans hAc.ge) 𝒮
    (fun S h => (Finset.mem_filter.1 h).2)
    (fun c h B hB h' => m1 _ (Finset.union_subset (hVt B (Or.inr hB)) ((col_sub κ true c).trans (hVt c (Or.inr h)))) h')
  let 𝒮' : Finset (Submodule ℝ U) := 𝒮 ∪ (Vt.powerset.image fun d : Finset ι => Submodule.span ℝ (v '' (d : Set ι)) ⊔ Submodule.span ℝ {p}).filter fun S => S ≠ ⊤
  have m2 : ∀ d ⊆ Vt, Submodule.span ℝ (v '' (d : Set ι)) ⊔ Submodule.span ℝ {p} ≠ ⊤ → Submodule.span ℝ (v '' (d : Set ι)) ⊔ Submodule.span ℝ {p} ∈ 𝒮' := fun d hd h =>
    Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨d, Finset.mem_powerset.2 hd, rfl⟩, h⟩)
  have hnt : ∀ a ∈ A', (!κ a) = false := fun a ha => by rw [hcm true F a ha]; rfl
  obtain ⟨c1, hc1, hc1A, q, hq, hqc⟩ := loc hF (fun a => !κ a) (p1 F (hsub F hFf) true) hnt (fun c h => by rw [col_not]; exact (k1 c h true).trans hA'c.ge) 𝒮'
    (fun S h => by
      rcases Finset.mem_union.1 h with h | h
      · exact (Finset.mem_filter.1 h).2
      · exact (Finset.mem_filter.1 h).2)
    (fun c h B hB h' => by
      rw [sg_not, col_not, span_neg_im] at h' ⊢
      exact Finset.mem_union_left _ (m1 _ (Finset.union_subset (hVt B (Or.inl hB)) ((col_sub κ _ c).trans (hVt c (Or.inl h)))) h'))
  rw [col_not] at hc1A
  simp only [col_not, Bool.not_false, Bool.not_true] at hc1A hqc
  let C1 := (facets Φ).filter fun c => col κ true c = A'
  let C2 := (facets Φ').filter fun c => col κ false c = A
  let T : Finset ι × Finset ι → Finset ι := fun x => col κ false x.1 ∪ col κ true x.2
  have tI : ∀ x ∈ C1 ×ˢ C2, (x.1 ∈ facets Φ ∧ col κ true x.1 = A') ∧ (x.2 ∈ facets Φ' ∧ col κ false x.2 = A) := fun x hx =>
    ⟨Finset.mem_filter.1 (Finset.mem_product.1 hx).1, Finset.mem_filter.1 (Finset.mem_product.1 hx).2⟩
  have tV : ∀ x ∈ C1 ×ˢ C2, T x ⊆ Vt := fun x hx => Finset.union_subset ((col_sub κ false x.1).trans (hVt _ (Or.inl (hsub _ (tI x hx).1.1))))
    ((col_sub κ true x.2).trans (hVt _ (Or.inr (hsub _ (tI x hx).2.1))))
  have hpar := parity (C1 ×ˢ C2) T (v := v) (p := p) (u := -q) ?_ ?_ ?_
  · have s1 : ∑ x ∈ C1 ×ˢ C2, (if Pos v (T x) p then (1 : ZMod 2) else 0) = 1 := by
      have hm : (F, c0) ∈ C1 ×ˢ C2 := Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hFf, rfl⟩, Finset.mem_filter.2 ⟨hc0, hc0A⟩⟩
      rw [Finset.sum_eq_single (F, c0)]
      · rw [if_pos]
        exact (hpc c0 hc0 hc0A A (q1 F (hsub F hFf) false) (hcm false F) rfl).2 ⟨rfl, rfl⟩
      · rintro ⟨c, c'⟩ hx hne
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := tI _ hx
        rw [if_neg]
        intro h
        obtain ⟨h5, h6⟩ := (hpc c' h3 h4 (col κ false c) (q1 c (hsub c h1) false) (hcm false c) ((e1 c h1 false).trans hAc.symm)).1 h
        apply hne
        have h7 : c = F := by
          ext a
          have g1 : a ∈ col κ false c ↔ a ∈ col κ false F := by rw [h5]
          have g2 : a ∈ col κ true c ↔ a ∈ col κ true F := by dsimp only at h2; rw [h2]
          rw [mem_col, mem_col] at g1 g2
          cases hκ : κ a
          · simpa [hκ] using g1
          · simpa [hκ] using g2
        rw [h7, h6]
      · exact fun h => absurd hm h
    rw [s1] at hpar
    obtain ⟨⟨c, c'⟩, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hpar ▸ one_ne_zero)
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := tI _ hx
    have h5 : Pos v (T (c, c')) (-q) := by
      by_contra h
      exact hne (if_neg h)
    have h6 : Pos (sg (fun a => !κ a) ρ) (col κ true c' ∪ col κ false c) q := by
      rw [sg_not, pos_neg, Finset.union_comm]; exact h5
    obtain ⟨h7, -⟩ := (hqc c h1 h2 (col κ true c') (q2 c' (hsub c' h3) true) (fun a ha => by rw [hcm true c' a ha]; rfl) ((e2 c' h3 true).trans hA'c.symm)).1 h6
    have h8 : c' = F := by
      ext a
      have g1 : a ∈ col κ false c' ↔ a ∈ col κ false F := by dsimp only at h4; rw [h4]
      have g2 : a ∈ col κ true c' ↔ a ∈ col κ true F := by rw [h7]
      rw [mem_col, mem_col] at g1 g2
      cases hκ : κ a
      · simpa [hκ] using g1
      · simpa [hκ] using g2
    exact h8 ▸ h3
  · rintro ⟨c, c'⟩ hx
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := tI _ hx
    change (col κ false c ∪ col κ true c').card = _
    rw [Finset.card_union_of_disjoint (col_dis κ (hcm false c)), e1 c h1, e2 c' h3, hn]
  · rintro ⟨c, c'⟩ hx
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := tI _ hx
    have hV := tV _ hx
    refine ⟨fun l hl hs a ha => ?_, fun d hd hdc h => hp _ (m1 d (hd.trans hV) (span_ne hdc)) h, fun d hd hdc h => ?_, fun d hd hdc h => ?_⟩
    · have hs' := hs
      change ∑ a ∈ col κ false c ∪ col κ true c', l a • v a = 0 at hs'
      rw [hv, sum_mix κ ρ (hcm false c), sub_eq_zero] at hs'
      have h5 := coef_uniq hF (p1 c (hsub c h1) false) (q2 c' (hsub c' h3) true) (fun a ha => hl a (Finset.mem_union_left _ ha)) (fun a ha => hl a (Finset.mem_union_right _ ha)) hs' a
      rcases Finset.mem_union.1 ha with h | h
      · rw [if_pos h, if_neg (Finset.disjoint_left.1 (col_dis κ (hcm false c)) h)] at h5
        exact h5
      · rw [if_pos h, if_neg (Finset.disjoint_right.1 (col_dis κ (hcm false c)) h)] at h5
        exact h5.symm
    · exact hq _ (Finset.mem_union_left _ (m1 d (hd.trans hV) (span_ne hdc))) ((Submodule.neg_mem_iff _).1 h)
    · exact hq _ (m2 d (hd.trans hV) (span_ne2 hdc)) ((Submodule.neg_mem_iff _).1 h)
  · rintro ⟨c, c'⟩ hx a ha
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := tI _ hx
    dsimp only at h1 h2 h3 h4
    have split : ∀ {D D' : Finset ι}, D ⊆ D' → ∀ b, col κ b D ⊆ col κ b D' := fun h b x hx => mem_col.2 ⟨h (mem_col.1 hx).1, (mem_col.1 hx).2⟩
    have cT : ∀ (x : Finset ι × Finset ι) (b : Bool), col κ b (T x) = if b then col κ true x.2 else col κ false x.1 := fun x b => by
      ext y
      change y ∈ col κ b (col κ false x.1 ∪ col κ true x.2) ↔ _
      rw [mem_col, Finset.mem_union, mem_col, mem_col]
      cases b <;> cases hκ : κ y <;> simp [mem_col, hκ]
    have cE : ∀ (D : Finset ι) (b : Bool), col κ b (D.erase a) = if κ a = b then (col κ b D).erase a else col κ b D := fun D b => by
      ext y
      rw [mem_col, Finset.mem_erase]
      split_ifs with h
      · rw [Finset.mem_erase, mem_col]; tauto
      · rw [mem_col]; constructor
        · tauto
        · rintro ⟨h5, h6⟩; exact ⟨⟨fun h7 => h (by rw [← h7]; exact h6), h5⟩, h6⟩
    have glue : ∀ {D D' : Finset ι}, (∀ b, col κ b D ⊆ col κ b D') → D ⊆ D' := fun h y hy => (mem_col.1 (h (κ y) (mem_col.2 ⟨hy, rfl⟩))).1
    cases hκa : κ a
    ·
      have hac : a ∈ c := by
        rcases Finset.mem_union.1 ha with h | h
        · exact (mem_col.1 h).1
        · rw [(mem_col.1 h).2] at hκa; exact absurd hκa (by decide)
      obtain ⟨d, ⟨hd, hdc, hds⟩, hdu⟩ := L88E.closed_of_fan hF c h1 a hac
      have hdA : col κ true d = A' := by
        have h5 := split hds true
        rw [cE, hκa, if_neg (by decide), h2] at h5
        exact (Finset.eq_of_subset_of_card_le h5 (by rw [e1 d hd, hA'c])).symm
      refine ⟨(d, c'), ⟨Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hd, hdA⟩, (Finset.mem_product.1 hx).2⟩, fun h => hdc (congrArg Prod.fst h), glue fun b => ?_⟩, ?_⟩
      · rw [cE, cT, cT]
        cases b
        · rw [hκa, if_pos rfl]
          have h5 := split hds false
          rw [cE, hκa, if_pos rfl] at h5
          simpa using h5
        · rw [hκa, if_neg (by decide)]; simp
      · rintro ⟨e, e'⟩ ⟨hy, hne, hs⟩
        obtain ⟨⟨g1, g2⟩, g3, g4⟩ := tI _ hy
        dsimp only at g1 g2 g3 g4
        have h5 := split hs true
        rw [cE, cT, cT, hκa, if_neg (by decide), if_pos rfl, if_pos rfl] at h5
        dsimp only at h5
        have h6 : c' = e' := by
          have h7 := Finset.eq_of_subset_of_card_le h5 (by rw [e2 _ g3, e2 _ h3])
          exact Finset.Subset.antisymm (glue fun b => by cases b; exacts [(h4.trans g4.symm).le, h7.le]) (glue fun b => by cases b; exacts [(g4.trans h4.symm).le, h7.ge])
        have h8 := split hs false
        rw [cE, cT, cT, hκa, if_pos rfl, if_neg (by decide), if_neg (by decide)] at h8
        dsimp only at h8
        have h9 : e = d := hdu e ⟨g1, fun h => hne (by rw [h, h6]), glue fun b => by
          rw [cE, hκa]
          cases b
          · rw [if_pos rfl]; exact h8
          · rw [if_neg (by decide), h2, g2]⟩
        rw [h9, ← h6]
    ·
      have hac : a ∈ c' := by
        rcases Finset.mem_union.1 ha with h | h
        · rw [(mem_col.1 h).2] at hκa; exact absurd hκa (by decide)
        · exact (mem_col.1 h).1
      obtain ⟨d, ⟨hd, hdc, hds⟩, hdu⟩ := L88E.closed_of_fan hF' c' h3 a hac
      have hdA : col κ false d = A := by
        have h5 := split hds false
        rw [cE, hκa, if_neg (by decide), h4] at h5
        exact (Finset.eq_of_subset_of_card_le h5 (by rw [e2 d hd, hAc])).symm
      refine ⟨(c, d), ⟨Finset.mem_product.2 ⟨(Finset.mem_product.1 hx).1, Finset.mem_filter.2 ⟨hd, hdA⟩⟩, fun h => hdc (congrArg Prod.snd h), glue fun b => ?_⟩, ?_⟩
      · rw [cE, cT, cT]
        cases b
        · rw [hκa, if_neg (by decide)]; simp
        · rw [hκa, if_pos rfl]
          have h5 := split hds true
          rw [cE, hκa, if_pos rfl] at h5
          simpa using h5
      · rintro ⟨e, e'⟩ ⟨hy, hne, hs⟩
        obtain ⟨⟨g1, g2⟩, g3, g4⟩ := tI _ hy
        dsimp only at g1 g2 g3 g4
        have h5 := split hs false
        rw [cE, cT, cT, hκa, if_neg (by decide), if_neg (by decide), if_neg (by decide)] at h5
        dsimp only at h5
        have h6 : c = e := by
          have h7 := Finset.eq_of_subset_of_card_le h5 (by rw [e1 _ g1, e1 _ h1])
          exact Finset.Subset.antisymm (glue fun b => by cases b; exacts [h7.le, (h2.trans g2.symm).le]) (glue fun b => by cases b; exacts [h7.ge, (g2.trans h2.symm).le])
        have h8 := split hs true
        rw [cE, cT, cT, hκa, if_pos rfl, if_pos rfl, if_pos rfl] at h8
        dsimp only at h8
        have h9 : e' = d := hdu e' ⟨g3, fun h => hne (by rw [h, h6]), glue fun b => by
          rw [cE, hκa]
          cases b
          · rw [if_neg (by decide), h4, g4]
          · rw [if_pos rfl]; exact h8⟩
        rw [h9, ← h6]

/-- **Theorem 1, with colour classes.** -/
theorem fan_eq {ρ : ι → U} {Φ Φ' : Finset (Finset ι)} (hF : IsCompleteFan ⊤ ρ Φ) (hF' : IsCompleteFan ⊤ ρ Φ') (κ : ι → Bool) (n : Bool → ℕ)
    (hn : n false + n true = Module.finrank ℝ U) (hc : ∀ b s, (∀ a ∈ s, κ a = b) → (s ∈ Φ ↔ s ∈ Φ')) (hk : ∀ b, ∀ s ∈ Φ, (∀ a ∈ s, κ a = b) → s.card ≤ n b) : Φ = Φ' := by
  have sub : ∀ {Φ Φ' : Finset (Finset ι)}, IsCompleteFan ⊤ ρ Φ' → facets Φ ⊆ facets Φ' → Φ ⊆ Φ' := fun h h1 c hc => by
    obtain ⟨f, hf, hcf⟩ := HXT6.exists_facet_superset hc
    exact h.1.2 f (Finset.mem_filter.1 (h1 hf)).1 c hcf
  exact Finset.Subset.antisymm (sub hF' (facets_sub hF hF' κ n hn hc hk))
    (sub hF (facets_sub hF' hF κ n hn (fun b s h => (hc b s h).symm) fun b s hs h => hk b s ((hc b s h).2 hs) h))

end Two

end FANUNIQ

namespace FANUNIQ

open F1 F16 F74 FUSSP1 FUSSRAY FUSSRED FUSSFAN

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Wt

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "V" => (B →₀ ℝ)

local notation "ρ" => CoxeterSystem.geometricRepresentation

theorem frm (w : W) (u v : V) : M.geometricForm (ρ cs w u) (ρ cs w v) = M.geometricForm u v := F16.Glue.geometricForm_geometricRepresentation cs w u v

/-- the simple roots of the chamber of the weights `w0` -/
noncomputable def bt (i : B) : V := ρ cs (w0_dual cs χ hM).choose (simpleRoot i)

theorem bt_w0 (i j : B) : 2 * M.geometricForm (bt cs χ hM i) (w0 cs χ j) = if i = j then 1 else 0 := (w0_dual cs χ hM).choose_spec i j

theorem bt_ref (i : B) : ∃ s : W, (∀ v, ρ cs s v = v - (2 * M.geometricForm (bt cs χ hM i) v) • bt cs χ hM i) ∧ ∀ v, ρ cs s (ρ cs s v) = v := by
  set c := (w0_dual cs χ hM).choose
  refine ⟨c * cs.simple i * c⁻¹, fun v => ?_, fun v => ?_⟩
  · rw [rmul, rmul, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, rinv']
    congr 3
    rw [← frm cs c, rinv']; rfl
  · rw [← rmul, show c * cs.simple i * c⁻¹ * (c * cs.simple i * c⁻¹) = c * (cs.simple i * cs.simple i) * c⁻¹ by group, cs.simple_mul_simple_self, mul_one, mul_inv_cancel, rone]

theorem bt_sep {v : V} (h : ∀ i, M.geometricForm (bt cs χ hM i) v = 0) : v = 0 := by
  set c := (w0_dual cs χ hM).choose
  have h1 : ∀ i, M.geometricForm (simpleRoot i) (ρ cs c⁻¹ v) = 0 := fun i => by
    rw [← frm cs c, rinv']; exact h i
  have h2 : ρ cs c⁻¹ v = 0 := by
    by_contra hne
    have h3 := F16.Glue.geometricForm_pos cs _ hne
    have h4 : ρ cs c⁻¹ v = ∑ j, (ρ cs c⁻¹ v) j • simpleRoot j := by ext l; simp [simpleRoot, Finsupp.single_apply]
    have h5 : M.geometricForm (ρ cs c⁻¹ v) (ρ cs c⁻¹ v) = 0 := by
      have h5 : ∀ u : V, M.geometricForm (∑ j, (ρ cs c⁻¹ v) j • simpleRoot j) u = ∑ j, (ρ cs c⁻¹ v) j * M.geometricForm (simpleRoot j) u := fun u => by
        rw [map_sum, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have h6 := h5 (ρ cs c⁻¹ v)
      rw [← h4] at h6
      rw [h6]
      exact Finset.sum_eq_zero fun j _ => by rw [h1, mul_zero]
    linarith
  rw [← rinv' cs c v, h2, map_zero]

theorem w0_exp (v : V) : v = ∑ i, (2 * M.geometricForm (bt cs χ hM i) v) • w0 cs χ i := by
  rw [← sub_eq_zero]
  refine bt_sep cs χ hM fun i => ?_
  rw [map_sub, map_sum, Finset.sum_eq_single i]
  · have := bt_w0 cs χ hM i i
    rw [if_pos rfl] at this
    rw [map_smul, smul_eq_mul]
    linear_combination (-(M.geometricForm (bt cs χ hM i) v)) * this
  · intro j _ hj
    have := bt_w0 cs χ hM i j
    rw [if_neg (Ne.symm hj)] at this
    rw [map_smul, smul_eq_mul]
    linear_combination (M.geometricForm (bt cs χ hM j) v) * this
  · exact fun h => absurd (Finset.mem_univ i) h

include hM in
theorem w0_ne (i : B) : w0 cs χ i ≠ 0 := fun h => by
  have := bt_w0 cs χ hM i i
  rw [if_pos rfl, h, map_zero] at this
  norm_num at this

include hM in
theorem w0_pos (i j : B) : 0 < M.geometricForm (w0 cs χ i) (w0 cs χ j) := by
  set c := (w0_dual cs χ hM).choose with hc
  have h := F24.geometricForm_fundamentalWeights_pos cs hM (ω := fun i => (2 : ℝ) • ρ cs c⁻¹ (w0 cs χ i)) (fun i j => by
    change M.geometricForm (simpleRoot j) ((2 : ℝ) • ρ cs c⁻¹ (w0 cs χ i)) = _
    rw [map_smul, smul_eq_mul, ← frm cs c, rinv']
    exact bt_w0 cs χ hM j i) i j
  change 0 < M.geometricForm ((2 : ℝ) • ρ cs c⁻¹ (w0 cs χ i)) ((2 : ℝ) • ρ cs c⁻¹ (w0 cs χ j)) at h
  rw [map_smul, map_smul, LinearMap.smul_apply, frm, smul_eq_mul, smul_eq_mul] at h
  linarith

theorem w0_dom {g : W} {j : B} (h : ∀ i, 0 ≤ M.geometricForm (bt cs χ hM i) (ρ cs g (w0 cs χ j))) : ρ cs g (w0 cs χ j) = w0 cs χ j := by
  set c := (w0_dual cs χ hM).choose with hc
  have h1 : ρ cs (c⁻¹ * g * c) (ρ cs c⁻¹ (w0 cs χ j)) = ρ cs c⁻¹ (w0 cs χ j) := by
    refine F8.eq_of_mem_closedChamber cs (fun i => ?_) fun i => ?_
    · change 0 ≤ M.geometricForm (simpleRoot i) (ρ cs c⁻¹ (w0 cs χ j))
      rw [← frm cs c, rinv']
      have := bt_w0 cs χ hM i j
      change 0 ≤ M.geometricForm (bt cs χ hM i) _
      split_ifs at this <;> linarith
    · change 0 ≤ M.geometricForm (simpleRoot i) (ρ cs (c⁻¹ * g * c) (ρ cs c⁻¹ (w0 cs χ j)))
      rw [rmul, rmul, rinv', ← frm cs c, rinv']
      exact h i
  rw [rmul, rmul, rinv'] at h1
  rw [← rinv' cs c (ρ cs g (w0 cs χ j)), h1, rinv']

include hM in
theorem w0_orb {g g' : W} {i j : B} {a : ℝ} (ha : 0 < a) (h : ρ cs g (w0 cs χ i) = a • ρ cs g' (w0 cs χ j)) : i = j := by
  have h1 : ρ cs (g'⁻¹ * g) (w0 cs χ i) = a • w0 cs χ j := by rw [rmul, h, map_smul, rinv]
  have h2 := w0_dom cs χ hM (g := g'⁻¹ * g) (j := i) fun k => by
    rw [h1, map_smul, smul_eq_mul]
    have := bt_w0 cs χ hM k j
    refine mul_nonneg ha.le ?_
    split_ifs at this <;> linarith
  rw [h1] at h2
  by_contra hij
  have h3 := bt_w0 cs χ hM i i
  rw [← h2, map_smul, smul_eq_mul] at h3
  have h4 := bt_w0 cs χ hM i j
  rw [if_neg hij] at h4
  rw [if_pos rfl] at h3
  nlinarith

include hM in
/-- a vector that is fixed with a weight is on the line of the weight -/
theorem w0_line {g : W} {i : B} {z : V} (h : ∀ w : W, (∀ v, ρ cs w (ρ cs w v) = v) → ρ cs w (ρ cs g (w0 cs χ i)) = ρ cs g (w0 cs χ i) → ρ cs w z = z) :
    ∃ c : ℝ, z = c • ρ cs g (w0 cs χ i) := by
  have h1 : ∀ j, j ≠ i → M.geometricForm (bt cs χ hM j) (ρ cs g⁻¹ z) = 0 := fun j hj => by
    obtain ⟨s, hs, hs2⟩ := bt_ref cs χ hM j
    have h2 := h (g * s * g⁻¹) (fun v => by rw [← rmul, show g * s * g⁻¹ * (g * s * g⁻¹) = g * s * s * g⁻¹ by group, rmul, rmul, rmul, hs2, rinv'])
      (by rw [rmul, rmul, rinv, hs, bt_w0, if_neg hj, zero_smul, sub_zero])
    rw [rmul, rmul] at h2
    have h3 : ρ cs s (ρ cs g⁻¹ z) = ρ cs g⁻¹ z := by
      have := congrArg (ρ cs g⁻¹) h2
      rwa [rinv] at this
    rw [hs, sub_eq_self] at h3
    rcases smul_eq_zero.1 h3 with h4 | h4
    · linarith
    · exfalso
      have := bt_w0 cs χ hM j j
      rw [h4, map_zero, LinearMap.zero_apply, if_pos rfl] at this
      norm_num at this
  refine ⟨2 * M.geometricForm (bt cs χ hM i) (ρ cs g⁻¹ z), ?_⟩
  have h2 := w0_exp cs χ hM (ρ cs g⁻¹ z)
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [h1 j hj, mul_zero, zero_smul]) fun h => absurd (Finset.mem_univ i) h] at h2
  rw [← map_smul, ← h2, rinv']

end Wt

section Rot

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]

local notation "V" => (B →₀ ℝ)

local notation "ρ" => CoxeterSystem.geometricRepresentation

omit [Fintype B] [DecidableEq B] in
theorem rot_neg (θ : ℝ) (z : V × V) : ROTCM.rotL B (-θ) (ROTCM.rotL B θ z) = z := by
  rw [← ROTCM.rotL_add, neg_add_cancel, ROTCM.rotL_apply]; simp

omit [Fintype B] [DecidableEq B] in
theorem rot_pi (z : V × V) : ROTCM.rotL B Real.pi z = -z := by
  rw [ROTCM.rotL_apply, Real.cos_pi, Real.sin_pi]; ext <;> simp

omit [Fintype B] [DecidableEq B] in
theorem cj_rot (θ : ℝ) (z : V × V) : cj (ROTCM.rotL B θ z) = ROTCM.rotL B (-θ) (cj z) := by
  unfold cj; rw [ROTCM.rotL_apply, ROTCM.rotL_apply, Real.cos_neg, Real.sin_neg]; ext <;> simp [add_comm]

omit [Fintype B] [DecidableEq B] in
theorem cj_add (z z' : V × V) : cj (z + z') = cj z + cj z' := by unfold cj; ext <;> simp [add_comm]

omit [Fintype B] [DecidableEq B] in
theorem cj_smul (c : ℝ) (z : V × V) : cj (c • z) = c • cj z := by unfold cj; ext <;> simp

omit [Fintype B] [DecidableEq B] in
/-- conjugation as a linear map -/
noncomputable def cjL (B : Type) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) where
  toFun := cj
  map_add' := cj_add
  map_smul' := cj_smul

theorem wL_rot (cs : CoxeterSystem M W) (w : W) (θ : ℝ) (z : V × V) : wL cs w (ROTCM.rotL B θ z) = ROTCM.rotL B θ (wL cs w z) := by
  unfold wL; rw [ROTCM.rotL_apply, ROTCM.rotL_apply]; simp

omit [Fintype B] [DecidableEq B] in
/-- the complex number `p + q i` times `z` -/
theorem cm_uniq {z : V × V} (hz : z ≠ 0) {p q p' q' : ℝ} (h : p • z + q • ROTCM.rotL B (Real.pi / 2) z = p' • z + q' • ROTCM.rotL B (Real.pi / 2) z) : p = p' ∧ q = q' := by
  have key : ∀ a b : ℝ, a • z + b • ROTCM.rotL B (Real.pi / 2) z = 0 → a = 0 ∧ b = 0 := by
    intro a b h
    rw [ROTCM.rotL_apply, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp at h1 h2
    have h3 : (a ^ 2 + b ^ 2) • z.1 = 0 := by
      have : (a ^ 2 + b ^ 2) • z.1 = a • (a • z.1 + -(b • z.2)) + b • (a • z.2 + b • z.1) := by module
      rw [this, h1, h2]; simp
    have h4 : (a ^ 2 + b ^ 2) • z.2 = 0 := by
      have : (a ^ 2 + b ^ 2) • z.2 = a • (a • z.2 + b • z.1) - b • (a • z.1 + -(b • z.2)) := by module
      rw [this, h1, h2]; simp
    have h5 : a ^ 2 + b ^ 2 = 0 := by
      by_contra hne
      exact hz (Prod.ext ((smul_eq_zero.1 h3).resolve_left hne) ((smul_eq_zero.1 h4).resolve_left hne))
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
  have h1 := key (p - p') (q - q') (by
    have : (p - p') • z + (q - q') • ROTCM.rotL B (Real.pi / 2) z = (p • z + q • ROTCM.rotL B (Real.pi / 2) z) - (p' • z + q' • ROTCM.rotL B (Real.pi / 2) z) := by module
    rw [this, h, sub_self])
  exact ⟨sub_eq_zero.1 h1.1, sub_eq_zero.1 h1.2⟩

end Rot

end FANUNIQ

namespace FANUNIQ

open F1 F16 F74 FUSSP1 FUSSRAY FUSSRED FUSSFAN

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Pl

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B}

local notation "V" => (B →₀ ℝ)

local notation "ρ" => CoxeterSystem.geometricRepresentation

local notation "gg" => SGINST.cox cs χ

local notation "Vx" => FUSS.FussVtx B

/-- the place of the node `i` at the time `t₀(i) + 2k` -/
noncomputable def tp (k : ℤ) (i : B) : ℤ × V := sh cs χ 0 k (x0 cs χ i)

include hM in
theorem x0_pl (i : B) : IsPl cs χ (x0 cs χ i) := ((lst_x0 cs χ hM 1 le_rfl).lbl i).1

include hM in
theorem tp_pl (k : ℤ) (i : B) : IsPl cs χ (tp cs χ k i) := sh_pl cs χ hM (x0_pl cs χ hM i) k

include hM in
theorem tp_lw (k : ℤ) (i : B) : lw χ (tp cs χ k i) = ρ cs (gg ^ k) (w0 cs χ i) := by
  unfold tp; rw [lw_sh cs χ hM, pow_zero, one_zpow, one_smul]; rfl

theorem tp_ex {x : ℤ × V} (hx : IsPl cs χ x) : ∃ k i, x = tp cs χ k i := by
  obtain ⟨i, h1, h2⟩ := hx
  have h3 := col_t0 cs χ i
  rw [h1] at h3
  unfold SGINST.tc at h3
  have h4 : x.1 % 2 = 1 ↔ t0 cs χ i % 2 = 1 := by simpa using h3
  refine ⟨(x.1 - t0 cs χ i) / 2, i, ?_⟩
  have h5 : x.1 = t0 cs χ i + 2 * ((x.1 - t0 cs χ i) / 2) := by omega
  unfold tp sh per x0
  refine Prod.ext ?_ ?_
  · dsimp only; push_cast; rw [zero_mul, zero_add]; linarith
  · dsimp only
    rw [h2, pow_zero, one_zpow, one_smul]
    conv_lhs => rw [h5]
    unfold SGINST.rt
    rw [SGINST.gT_shift, rmul]

variable (hV : Mdl cs χ m vt)

include hM hV

theorem pl_vert {x : ℤ × V} (hx : IsPl cs χ x) (g : W) : vt x (ρ cs g (lw χ x)) ∈ verts (P1OF.cpfL cs χ m) := by
  have hp := per_pos cs χ m
  refine (hV.vert _).2 ⟨sh cs χ m (-(x.1 / per χ m)) x, g * gg ^ (x.1 / per χ m), ⟨sh_pl cs χ hM hx _, ?_, ?_⟩, vt_sh cs χ hM hV hx g _ _ ?_⟩
  · change 0 ≤ x.1 + -(x.1 / per χ m) * per χ m
    have := Int.emod_nonneg x.1 hp.ne'
    have h2 := Int.emod_add_mul_ediv x.1 (per χ m)
    nlinarith
  · change x.1 + -(x.1 / per χ m) * per χ m < _
    have := Int.emod_lt_of_pos x.1 hp
    have h2 := Int.emod_add_mul_ediv x.1 (per χ m)
    nlinarith
  · rw [← rmul, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]

theorem Rpow {x : ℤ × V} (hx : IsPl cs χ x) (g : W) (k : ℕ) : (R3EVEN.fuR χ m)^[k] (vt x (ρ cs g (lw χ x))) =
    vt (x.1 + (k : ℤ) * χ.order, ((-1 : ℝ) ^ k) • x.2) (ρ cs g (lw χ (x.1 + (k : ℤ) * χ.order, ((-1 : ℝ) ^ k) • x.2))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, hV.rot _ (upk cs χ hM hx k)]
    have : (((x.1 + (k : ℤ) * χ.order, ((-1 : ℝ) ^ k) • x.2) : ℤ × V).1 + (χ.order : ℤ), -((x.1 + (k : ℤ) * χ.order, ((-1 : ℝ) ^ k) • x.2) : ℤ × V).2) =
        (x.1 + ((k + 1 : ℕ) : ℤ) * χ.order, ((-1 : ℝ) ^ (k + 1)) • x.2) := by
      refine Prod.ext ?_ ?_
      · dsimp only; push_cast; ring
      · dsimp only; rw [pow_succ, mul_neg_one, neg_smul]
    rw [this]

/-- the move of the time by `2` is `R^(-m)` -/
theorem Rm {x : ℤ × V} (hx : IsPl cs χ x) (g : W) : (R3EVEN.fuR χ m)^[m] (vt (sh cs χ 0 1 x) (ρ cs g (lw χ (sh cs χ 0 1 x)))) = vt x (ρ cs (g * gg) (lw χ x)) := by
  rw [Rpow cs χ hM hV (sh_pl cs χ hM hx 1)]
  have h1 : ((sh cs χ 0 1 x).1 + (m : ℤ) * χ.order, ((-1 : ℝ) ^ m) • (sh cs χ 0 1 x).2) = sh cs χ m 1 x := by
    unfold sh per
    refine Prod.ext ?_ ?_
    · dsimp only; push_cast; ring
    · dsimp only; simp
  rw [h1]
  refine (vt_sh cs χ hM hV hx (g * gg) g 1 ?_).symm
  rw [zpow_one, rmul]

/-- a property of vertices that is invariant under `R` and `W` depends only on the node -/
theorem node_inv (hm : 1 ≤ m) (P : Vx → Prop) (hR : ∀ v ∈ verts (P1OF.cpfL cs χ m), (P (R3EVEN.fuR χ m v) ↔ P v))
    (hW : ∀ v ∈ verts (P1OF.cpfL cs χ m), ∀ w : W, (P (R3EVEN.fuAct cs w v) ↔ P v)) (i : B) (k : ℤ) (g : W) :
    P (vt (tp cs χ k i) (ρ cs g (lw χ (tp cs χ k i)))) ↔ P (vt (x0 cs χ i) (ρ cs 1 (w0 cs χ i))) := by
  have hR' : ∀ (n : ℕ) v, v ∈ verts (P1OF.cpfL cs χ m) → (R3EVEN.fuR χ m)^[n] v ∈ verts (P1OF.cpfL cs χ m) ∧ (P ((R3EVEN.fuR χ m)^[n] v) ↔ P v) := by
    intro n
    induction n with
    | zero => exact fun v hv => ⟨hv, Iff.rfl⟩
    | succ n ih =>
      intro v hv
      obtain ⟨h1, h2⟩ := ih v hv
      rw [Function.iterate_succ_apply']
      exact ⟨(vfacts cs χ hM hV hm h1).1, (hR _ h1).trans h2⟩
  have hg : ∀ {x : ℤ × V}, IsPl cs χ x → ∀ g g' : W, P (vt x (ρ cs g (lw χ x))) ↔ P (vt x (ρ cs g' (lw χ x))) := fun {x} hx g g' => by
    have h1 := hW _ (pl_vert cs χ hM hV hx g') (g * g'⁻¹)
    rw [hV.act x hx, inv_mul_cancel_right] at h1
    exact h1
  have h2 : ∀ {x : ℤ × V}, IsPl cs χ x → (P (vt (sh cs χ 0 1 x) (ρ cs 1 (lw χ (sh cs χ 0 1 x)))) ↔ P (vt x (ρ cs 1 (lw χ x)))) := fun {x} hx => by
    have h1 := (hR' m _ (pl_vert cs χ hM hV (sh_pl cs χ hM (m := 0) hx 1) 1)).2
    rw [Rm cs χ hM hV hx] at h1
    exact h1.symm.trans (hg hx _ _)
  have h3 : ∀ k : ℤ, tp cs χ (k + 1) i = sh cs χ 0 1 (tp cs χ k i) := fun k => by
    unfold tp sh
    refine Prod.ext ?_ ?_
    · dsimp only; ring
    · dsimp only; simp only [pow_zero, one_zpow, one_smul, zpow_one]; rw [← rmul, add_comm k 1, zpow_add, zpow_one]
  have h4 : ∀ k : ℤ, P (vt (tp cs χ (k + 1) i) (ρ cs 1 (lw χ (tp cs χ (k + 1) i)))) ↔ P (vt (tp cs χ k i) (ρ cs 1 (lw χ (tp cs χ k i)))) := fun k => by
    rw [h3]; exact h2 (tp_pl cs χ hM k i)
  have h5 : P (vt (tp cs χ 0 i) (ρ cs 1 (lw χ (tp cs χ 0 i)))) ↔ P (vt (x0 cs χ i) (ρ cs 1 (w0 cs χ i))) := by
    have : tp cs χ 0 i = x0 cs χ i := by unfold tp sh; refine Prod.ext ?_ ?_ <;> simp
    rw [this]; rfl
  refine (hg (tp_pl cs χ hM k i) g 1).trans ?_
  induction k with
  | zero => exact h5
  | succ n ih => exact (h4 _).trans ih
  | pred n ih => rw [← h4, sub_add_cancel]; exact ih

end Pl

section Sig

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B}

local notation "V" => (B →₀ ℝ)

local notation "ρ" => CoxeterSystem.geometricRepresentation

local notation "gg" => SGINST.cox cs χ

local notation "Vx" => FUSS.FussVtx B

variable {r : Cop Bool (FUSS.FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ)} {X : Finset (Finset (Cop Bool (FUSS.FussVtx B)))}

/-- the ray of `v` in the first copy is the ray of `(p + q i) ray(v)` -/
def Pq (χ : Bicolouring cs) (m : ℕ) (r : Cop Bool (FUSS.FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ)) (p q : ℝ) (v : Vx) : Prop :=
  ∃ k : ℝ, 0 < k ∧ r ⟨false, v⟩ = k • (p • ray χ m false v + q • ROTCM.rotL B (Real.pi / 2) (ray χ m false v))

variable (hX : LabFan cs χ m r X)

include hX

omit [DecidableEq B] in
theorem r_ne {a : Cop Bool Vx} (ha : a.vx ∈ verts (P1OF.cpfL cs χ m)) : r a ≠ 0 := by
  have h1 : ({a.vx} : Finset Vx) ∈ P1OF.cpfL cs χ m := by
    obtain ⟨b, v⟩ := a
    change v ∈ verts (P1OF.cpfL cs χ m) at ha
    unfold verts at ha
    exact (Finset.mem_filter.1 ha).2
  have h2 := (hX.cop a.cp {a.vx}).2 h1
  rw [Finset.image_singleton] at h2
  exact (hX.fan.2.2.1 _ h2).ne_zero ⟨a, Finset.mem_singleton_self a⟩

variable (hm : 1 ≤ m)

include hM hm

omit hX in
theorem ray_nz {v : Vx} (hv : v ∈ verts (P1OF.cpfL cs χ m)) (b : Bool) : ray χ m b v ≠ 0 := ((unitProof_FUSSRAY B W M cs hM χ m hm).2.1 v hv b).1

variable (hV : Mdl cs χ m vt)

include hV

theorem two_ray {v : Vx} (hv : v ∈ verts (P1OF.cpfL cs χ m)) : ∃ k : ℝ, 0 < k ∧
    r ⟨false, v⟩ = k • ROTCM.rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2) + Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (r ⟨false, R3EVEN.fuR χ m v⟩) := by
  obtain ⟨h1, h2, h3, h4⟩ := vfacts cs χ hM hV hm hv
  obtain ⟨k, hk, e⟩ := hX.rayZ ⟨false, R3EVEN.fuR χ m v⟩ h1
  obtain ⟨k', hk', e'⟩ := hX.rayZ ⟨true, R3EVEN.fuR χ m v⟩ h1
  refine ⟨k' * k, mul_pos hk' hk, ?_⟩
  have h5 : FUSSA1.zt χ m ⟨true, R3EVEN.fuR χ m v⟩ = ⟨false, v⟩ := by
    change (⟨false, _⟩ : Cop Bool Vx) = _
    rw [← Function.iterate_succ_apply, h2]
  have h6 : FUSSA1.zt χ m ⟨false, R3EVEN.fuR χ m v⟩ = ⟨true, R3EVEN.fuR χ m v⟩ := rfl
  rw [h5] at e'
  rw [h6] at e
  rw [e', e, map_smul, smul_smul, ROTCM.rotL_add]

omit hX in
theorem two_ray0 {v : Vx} (hv : v ∈ verts (P1OF.cpfL cs χ m)) :
    ray χ m false v = ROTCM.rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2) + Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ray χ m false (R3EVEN.fuR χ m v)) := by
  obtain ⟨h1, h2, h3, h4⟩ := vfacts cs χ hM hV hm hv
  rw [ROTCM.rotL_add, (vfacts cs χ hM hV hm h1).2.2.1, h4]

theorem Pq_R (p q : ℝ) {v : Vx} (hv : v ∈ verts (P1OF.cpfL cs χ m)) : Pq cs χ m r p q (R3EVEN.fuR χ m v) ↔ Pq cs χ m r p q v := by
  obtain ⟨k, hk, e⟩ := two_ray cs χ hM hX hm hV hv
  have e0 := two_ray0 cs χ hM hm hV hv
  set θ := Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2) + Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)
  constructor
  · rintro ⟨l, hl, h⟩
    refine ⟨k * l, mul_pos hk hl, ?_⟩
    rw [e, h, e0, map_smul, map_add, map_smul, map_smul, smul_smul, ROTCM.rotL_comm θ]
  · rintro ⟨l, hl, h⟩
    refine ⟨k⁻¹ * l, mul_pos (inv_pos.2 hk) hl, ?_⟩
    have h1 : ROTCM.rotL B θ (r ⟨false, R3EVEN.fuR χ m v⟩) = k⁻¹ • r ⟨false, v⟩ := by rw [e, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
    rw [← rot_neg θ (r ⟨false, R3EVEN.fuR χ m v⟩), h1, h, map_smul, map_smul, map_add, map_smul, map_smul, smul_smul, ROTCM.rotL_comm (-θ), e0, rot_neg]

theorem Pq_W (p q : ℝ) {v : Vx} (hv : v ∈ verts (P1OF.cpfL cs χ m)) (w : W) : Pq cs χ m r p q (R3EVEN.fuAct cs w v) ↔ Pq cs χ m r p q v := by
  have key : ∀ (w : W) (v : Vx), v ∈ verts (P1OF.cpfL cs χ m) → Pq cs χ m r p q v → Pq cs χ m r p q (R3EVEN.fuAct cs w v) := by
    rintro w v hv ⟨l, hl, h⟩
    obtain ⟨k, hk, e⟩ := hX.rayW w ⟨false, v⟩ hv
    refine ⟨k * l, mul_pos hk hl, ?_⟩
    have e0 := (((unitProof_FUSSRAY B W M cs hM χ m hm).1 v hv).1 w).2 false
    change r ⟨false, R3EVEN.fuAct cs w v⟩ = _ at e
    rw [e, h, e0, map_smul, map_add, map_smul, map_smul, smul_smul, wL_rot]
  refine ⟨fun h => ?_, key w v hv⟩
  have h1 := key w⁻¹ _ (((unitProof_FUSSRAY B W M cs hM χ m hm).1 v hv).1 w).1 h
  have h2 : R3EVEN.fuAct cs w⁻¹ (R3EVEN.fuAct cs w v) = v := by unfold R3EVEN.fuAct; dsimp only; rw [rinv]
  rwa [h2] at h1

omit hV in
theorem Pq_S {p q : ℝ} {v : Vx} (hv : v ∈ verts (P1OF.cpfL cs χ m)) (h : Pq cs χ m r p q v) : Pq cs χ m r p (-q) (S12 χ m false v) := by
  obtain ⟨l, hl, h⟩ := h
  obtain ⟨k, hk, e⟩ := hX.rayC ⟨false, v⟩ hv
  refine ⟨k * l, mul_pos hk hl, ?_⟩
  have e0 : cj (ray χ m false v) = ray χ m false (S12 χ m false v) := ((unitProof_FUSSRAY B W M cs hM χ m hm).1 v hv).2.2.2.2.2.1
  change r ⟨false, S12 χ m false v⟩ = _ at e
  rw [e, h, ← e0, cj_smul, cj_add, cj_smul, cj_smul, smul_smul, cj_rot]
  congr 2
  rw [ROTCM.rotL_apply, ROTCM.rotL_apply, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ext <;> simp

omit hX hV in
theorem Pq_uniq {p q p' q' : ℝ} {v : Vx} (hv : v ∈ verts (P1OF.cpfL cs χ m)) (h : Pq cs χ m r p q v) (h' : Pq cs χ m r p' q' v) : ∃ k : ℝ, 0 < k ∧ p' = k * p ∧ q' = k * q := by
  obtain ⟨l, hl, h⟩ := h
  obtain ⟨l', hl', h'⟩ := h'
  rw [h, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul] at h'
  obtain ⟨h1, h2⟩ := cm_uniq (ray_nz cs χ hM hm hv false) h'
  refine ⟨l'⁻¹ * l, mul_pos (inv_pos.2 hl') hl, ?_, ?_⟩
  · rw [mul_assoc, h1, inv_mul_cancel_left₀ hl'.ne']
  · rw [mul_assoc, h2, inv_mul_cancel_left₀ hl'.ne']

/-- the ray of a vertex `[x; y]` is on the complex line of `y` -/
theorem Pq_ex (i : B) : ∃ p q, Pq cs χ m r p q (vt (x0 cs χ i) (ρ cs 1 (w0 cs χ i))) := by
  have hx := x0_pl cs χ hM i
  set v := vt (x0 cs χ i) (ρ cs 1 (w0 cs χ i)) with hv
  have hvv : v ∈ verts (P1OF.cpfL cs χ m) := pl_vert cs χ hM hV hx 1
  have fx : ∀ w : W, (∀ z, ρ cs w (ρ cs w z) = z) → ρ cs w (ρ cs 1 (w0 cs χ i)) = ρ cs 1 (w0 cs χ i) → wL cs w (r ⟨false, v⟩) = r ⟨false, v⟩ := by
    intro w hw h1
    obtain ⟨k, hk, e⟩ := hX.rayW w ⟨false, v⟩ hvv
    have h2 : R3EVEN.fuAct cs w v = v := by
      have h3 := hV.act _ hx 1 w
      change R3EVEN.fuAct cs w v = _ at h3
      rw [h3, rmul]
      change vt _ (ρ cs w (ρ cs 1 (w0 cs χ i))) = _
      rw [h1]
    change r ⟨false, R3EVEN.fuAct cs w v⟩ = k • wL cs w (r ⟨false, v⟩) at e
    rw [h2] at e
    have h4 : wL cs w (wL cs w (r ⟨false, v⟩)) = r ⟨false, v⟩ := by unfold wL; exact Prod.ext (hw _) (hw _)
    have h5 : wL cs w (r ⟨false, v⟩) = k • r ⟨false, v⟩ := by conv_lhs => rw [e, map_smul, h4]
    have h6 : r ⟨false, v⟩ = (k * k) • r ⟨false, v⟩ := by
      conv_lhs => rw [e, h5, smul_smul]
    have h7 : k * k = 1 := by
      by_contra hne
      have : (1 - k * k) • r ⟨false, v⟩ = 0 := (sub_smul (1 : ℝ) (k * k) (r ⟨false, v⟩)).trans (by rw [one_smul, ← h6, sub_self])
      have h' : 1 - k * k ≠ 0 := fun h => hne (by linarith)
      refine r_ne cs χ hX (a := ⟨false, v⟩) hvv ?_
      rw [← one_smul ℝ (r ⟨false, v⟩), ← inv_mul_cancel₀ h', mul_smul, this, smul_zero]
    have h8 : k = 1 := by nlinarith
    rw [h5, h8, one_smul]
  obtain ⟨a, ha⟩ := w0_line cs χ hM (g := 1) (i := i) (z := (r ⟨false, v⟩).1) fun w h1 h2 => congrArg Prod.fst (fx w h1 h2)
  obtain ⟨b, hb⟩ := w0_line cs χ hM (g := 1) (i := i) (z := (r ⟨false, v⟩).2) fun w h1 h2 => congrArg Prod.snd (fx w h1 h2)
  have hr := hV.ray _ hx 1 false
  change ray χ m false v = ROTCM.rotL B _ (ρ cs 1 (w0 cs χ i), 0) at hr
  set θ := Real.pi * ((m : ℝ) * (((x0 cs χ i).1 : ℤ) : ℝ) + if false then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2)
  refine ⟨a * Real.cos θ + b * Real.sin θ, b * Real.cos θ - a * Real.sin θ, 1, one_pos, ?_⟩
  have h1 : r ⟨false, v⟩ = (a • ρ cs 1 (w0 cs χ i), b • ρ cs 1 (w0 cs χ i)) := Prod.ext ha hb
  rw [h1, hr, one_smul, ROTCM.rotL_apply, ROTCM.rotL_apply, Real.cos_pi_div_two, Real.sin_pi_div_two]
  dsimp only
  have hs := Real.sin_sq_add_cos_sq θ
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_zero, zero_smul, sub_zero, add_zero, zero_add, one_smul, zero_sub]
    rw [smul_smul, ← neg_smul, smul_smul, ← add_smul]
    congr 1; linear_combination (-a) * hs
  · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_smul, sub_zero, add_zero, zero_add, one_smul, zero_sub]
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1; linear_combination (-b) * hs

/-- **one sign for each node** -/
theorem node_sign : ∃ e : B → ℝ, (∀ i, e i = 1 ∨ e i = -1) ∧ ∀ i k (g : W), Pq cs χ m r (e i) 0 (vt (tp cs χ k i) (ρ cs g (lw χ (tp cs χ k i)))) := by
  have nd := fun p q => node_inv cs χ hM hV hm (Pq cs χ m r p q) (fun v hv => Pq_R cs χ hM hX hm hV p q hv) (fun v hv w => Pq_W cs χ hM hX hm hV p q hv w)
  have key : ∀ i, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ Pq cs χ m r e 0 (vt (x0 cs χ i) (ρ cs 1 (w0 cs χ i))) := by
    intro i
    obtain ⟨p, q, h⟩ := Pq_ex cs χ hM hX hm hV i
    have hx := x0_pl cs χ hM i
    have hvv := pl_vert cs χ hM hV hx 1
    change vt (x0 cs χ i) (ρ cs 1 (w0 cs χ i)) ∈ _ at hvv
    have h1 := Pq_S cs χ hM hX hm hvv h
    have h2 := hV.con _ hx 1
    change S12 χ m false (vt (x0 cs χ i) (ρ cs 1 (w0 cs χ i))) = vt (cnj cs χ (x0 cs χ i)) (ρ cs 1 (w0 cs χ i)) at h2
    obtain ⟨h3, h4⟩ := hV.cpl _ hx
    obtain ⟨k, j, h5⟩ := tp_ex cs χ h3
    set J := χ.prod false * χ.prod true * χ.prod false
    change lw χ (cnj cs χ (x0 cs χ i)) = ρ cs J (w0 cs χ i) at h4
    have h6 : ρ cs 1 (w0 cs χ i) = ρ cs J⁻¹ (lw χ (tp cs χ k j)) := by rw [← h5, h4, rinv, rone]
    have h7 : i = j := by
      refine w0_orb cs χ hM (g := 1) (g' := J⁻¹ * gg ^ k) one_pos ?_
      rw [one_smul, rmul, ← tp_lw cs χ hM, h6]
    subst h7
    rw [h2, h5, h6, nd] at h1
    obtain ⟨l, hl, -, h8⟩ := Pq_uniq cs χ hM hm hvv h h1
    have hq : q = 0 := by
      have : (l + 1) * q = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    subst hq
    obtain ⟨a, ha, h9⟩ := h
    have hp : p ≠ 0 := fun hp => r_ne cs χ hX (a := ⟨false, _⟩) hvv (by rw [h9, hp]; simp)
    rcases lt_or_gt_of_ne hp with h | h
    · refine ⟨-1, Or.inr rfl, a * -p, mul_pos ha (by linarith), ?_⟩
      rw [h9]; module
    · refine ⟨1, Or.inl rfl, a * p, mul_pos ha h, ?_⟩
      rw [h9]; module
  choose e he h using key
  exact ⟨e, he, fun i k g => (nd _ _ i k g).2 (h i)⟩

end Sig

end FANUNIQ

namespace FANUNIQ

open F1 F16 F74 FUSSP1 FUSSRAY FUSSRED FUSSFAN

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Car

variable {U : Type} [AddCommGroup U] [Module ℝ U]

theorem sum_im {α β : Type} [DecidableEq β] (c : Finset α) (φ : α → β) (f : α → ℝ) (hf : ∀ a ∈ c, 0 < f a) (ψ : β → U) :
    ∃ g : β → ℝ, (∀ b ∈ c.image φ, 0 < g b) ∧ ∑ a ∈ c, f a • ψ (φ a) = ∑ b ∈ c.image φ, g b • ψ b := by
  classical
  refine ⟨fun b => ∑ a ∈ c.filter (φ · = b), f a, fun b hb => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact Finset.sum_pos (fun x hx => hf x (Finset.mem_filter.1 hx).1) ⟨a, Finset.mem_filter.2 ⟨ha, rfl⟩⟩
  · rw [← Finset.sum_fiberwise_of_maps_to (t := c.image φ) (g := φ) fun a ha => Finset.mem_image_of_mem φ ha]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]

variable {ι : Type} [LinearOrder ι]

/-- each point has a cone that contains it in its relative interior -/
theorem carrier {ρ : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan ⊤ ρ Φ) (x : U) : ∃ c ∈ Φ, ∃ l : ι → ℝ, (∀ a ∈ c, 0 < l a) ∧ x = ∑ a ∈ c, l a • ρ a := by
  classical
  obtain ⟨c, hc, l, hl, hx⟩ := hF.2.2.2.2 x trivial
  refine ⟨c.filter (0 < l ·), hF.1.2 c hc _ (Finset.filter_subset _ _), l, fun a ha => (Finset.mem_filter.1 ha).2, ?_⟩
  rw [hx, Finset.sum_filter_of_ne]
  intro a ha hne
  refine lt_of_le_of_ne (hl a ha) fun h => hne ?_
  rw [← h, zero_smul]

/-- a linear map that keeps the fan and a point keeps the cone of the point -/
theorem inv_carrier {ρ : ι → U} {Φ : Finset (Finset ι)} {E : Submodule ℝ U} (hF : IsCompleteFan E ρ Φ) (T : ι → ι) (G : U →ₗ[ℝ] U) {c : Finset ι} (hc : c ∈ Φ) (hT : c.image T ∈ Φ)
    {l : ι → ℝ} (hl : ∀ a ∈ c, 0 < l a) (hp : G (∑ a ∈ c, l a • ρ a) = ∑ a ∈ c, l a • ρ a) (hG : ∀ a ∈ c, ∃ k : ℝ, 0 < k ∧ ρ (T a) = k • G (ρ a)) : c.image T = c := by
  classical
  have h1 : ∀ a, ∃ k : ℝ, a ∈ c → 0 < k ∧ ρ (T a) = k • G (ρ a) := fun a => by
    by_cases ha : a ∈ c
    · obtain ⟨k, hk⟩ := hG a ha; exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose k hk using h1
  obtain ⟨g, hg, hs⟩ := sum_im c T (fun a => l a * (k a)⁻¹) (fun a ha => mul_pos (hl a ha) (inv_pos.2 (hk a ha).1)) ρ
  refine supp_uniq hF hT hc hg hl ?_
  rw [← hs, ← hp, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [(hk a ha).2, smul_smul, mul_assoc, inv_mul_cancel₀ (hk a ha).1.ne', mul_one, map_smul]

end Car

section Jm

variable {B : Type}

local notation "V" => (B →₀ ℝ)

/-- `x ↦ ζ^(-1/2) x`, with `ζ = exp(iθ)` -/
noncomputable def pt (B : Type) (θ : ℝ) : (B →₀ ℝ) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) := (ROTCM.rotL B (-(θ / 2))).comp (LinearMap.inl ℝ _ _)

/-- `z ↦ conj (ζ z)` -/
noncomputable def JL (B : Type) (θ : ℝ) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) := (cjL B).comp (ROTCM.rotL B θ)

theorem pt_ap (θ : ℝ) (x : V) : pt B θ x = ROTCM.rotL B (-(θ / 2)) (x, 0) := rfl

theorem JL_ap (θ : ℝ) (z : V × V) : JL B θ z = cj (ROTCM.rotL B θ z) := rfl

theorem cj_re (x : V) : cj ((x, 0) : V × V) = (x, 0) := by unfold cj; simp

theorem JJ (θ : ℝ) (z : V × V) : JL B θ (JL B θ z) = z := by
  have h : ∀ z : V × V, cj (cj z) = z := fun z => by unfold cj; simp
  rw [JL_ap, JL_ap, cj_rot, h, rot_neg]

theorem J_pt (θ : ℝ) (x : V) : JL B θ (pt B θ x) = pt B θ x := by
  rw [JL_ap, pt_ap, ← ROTCM.rotL_add, cj_rot, cj_re]; congr 1; ring_nf

theorem pt_inj (θ : ℝ) {x y : V} (h : pt B θ x = pt B θ y) : x = y := by
  rw [pt_ap, pt_ap] at h
  have := congrArg (ROTCM.rotL B (-(-(θ / 2)))) h
  rw [rot_neg, rot_neg] at this
  exact congrArg Prod.fst this

/-- a vector `ζ^a y` and its image under `J` have the sum `2 cos(aθ + θ/2) ζ^(-1/2) y` -/
theorem add_J (θ φ : ℝ) (y : V) : ROTCM.rotL B φ (y, 0) + JL B θ (ROTCM.rotL B φ (y, 0)) = pt B θ ((2 * Real.cos (φ + θ / 2)) • y) := by
  have h1 : Real.cos φ = Real.cos (φ + θ / 2) * Real.cos (θ / 2) + Real.sin (φ + θ / 2) * Real.sin (θ / 2) := by rw [← Real.cos_sub]; ring_nf
  have h2 : Real.sin φ = Real.sin (φ + θ / 2) * Real.cos (θ / 2) - Real.cos (φ + θ / 2) * Real.sin (θ / 2) := by rw [← Real.sin_sub]; ring_nf
  have h3 : Real.cos (θ + φ) = Real.cos (φ + θ / 2) * Real.cos (θ / 2) - Real.sin (φ + θ / 2) * Real.sin (θ / 2) := by rw [← Real.cos_add]; ring_nf
  have h4 : Real.sin (θ + φ) = Real.sin (φ + θ / 2) * Real.cos (θ / 2) + Real.cos (φ + θ / 2) * Real.sin (θ / 2) := by rw [← Real.sin_add]; ring_nf
  rw [JL_ap, ← ROTCM.rotL_add, pt_ap]
  unfold cj
  rw [ROTCM.rotL_apply, ROTCM.rotL_apply, ROTCM.rotL_apply, h1, h2, h3, h4, Real.cos_neg, Real.sin_neg]
  refine Prod.ext ?_ ?_
  · dsimp only [Prod.fst_add]
    module
  · dsimp only [Prod.snd_add]
    module

theorem wL_pt {W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) (θ : ℝ) (x : V) :
    wL cs w (pt B θ x) = pt B θ (CoxeterSystem.geometricRepresentation cs w x) := by
  rw [pt_ap, pt_ap]; unfold wL; rw [ROTCM.rotL_apply, ROTCM.rotL_apply]; simp

end Jm

section Cell

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B}

local notation "V" => (B →₀ ℝ)

local notation "ρ" => CoxeterSystem.geometricRepresentation

local notation "gg" => SGINST.cox cs χ

local notation "Vx" => FUSS.FussVtx B

variable {r : Cop Bool (FUSS.FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ)} {X : Finset (Finset (Cop Bool (FUSS.FussVtx B)))}

/-- the label map of `J` -/
noncomputable def Tj (χ : Bicolouring cs) (m : ℕ) (a : Cop Bool Vx) : Cop Bool Vx := lft (S12 χ m) (FUSSA1.zt χ m a)

omit [DecidableEq B] [Finite W] in
theorem Tj_cp (v : Vx) : (Tj cs χ m ⟨false, v⟩).cp = true := rfl

variable (hX : LabFan cs χ m r X) (hm : 1 ≤ m) (hV : Mdl cs χ m vt)

include hM hX hm hV

omit hX in
theorem zt_vert {a : Cop Bool Vx} (ha : a.vx ∈ verts (P1OF.cpfL cs χ m)) : (FUSSA1.zt χ m a).vx ∈ verts (P1OF.cpfL cs χ m) := by
  have hR : ∀ n : ℕ, ∀ v ∈ verts (P1OF.cpfL cs χ m), (R3EVEN.fuR χ m)^[n] v ∈ verts (P1OF.cpfL cs χ m) := by
    intro n
    induction n with
    | zero => exact fun v hv => hv
    | succ n ih => intro v hv; rw [Function.iterate_succ_apply']; exact (vfacts cs χ hM hV hm (ih v hv)).1
  obtain ⟨b, v⟩ := a
  cases b
  · exact ha
  · exact hR _ _ ha

theorem Tj_ray {a : Cop Bool Vx} (ha : a.vx ∈ verts (P1OF.cpfL cs χ m)) : ∃ k : ℝ, 0 < k ∧ r (Tj cs χ m a) = k • JL B (th cs χ m) (r a) := by
  obtain ⟨k, hk, e⟩ := hX.rayZ a ha
  obtain ⟨k', hk', e'⟩ := hX.rayC _ (zt_vert cs χ hM hm hV ha)
  refine ⟨k' * k, mul_pos hk' hk, ?_⟩
  unfold Tj
  rw [e', e, cj_smul, smul_smul]; rfl

omit hm hV hM in
theorem vx_vert {c : Finset (Cop Bool Vx)} (hc : c ∈ X) {a : Cop Bool Vx} (ha : a ∈ c) : a.vx ∈ verts (P1OF.cpfL cs χ m) := by
  have h1 : ({a.vx} : Finset Vx).image (Cop.mk a.cp) ∈ X := by
    rw [Finset.image_singleton]
    exact hX.fan.1.2 c hc _ (Finset.singleton_subset_iff.2 ha)
  have h2 := (hX.cop a.cp {a.vx}).1 h1
  exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨_, h2, Finset.mem_singleton_self _⟩, h2⟩

/-- the first part of a cone -/
noncomputable def Fz (c : Finset (Cop Bool Vx)) : Finset Vx := (c.filter fun a => a.cp = false).image Cop.vx

omit [Fintype B] [DecidableEq B] [Finite W] hM hX hm hV in
theorem mem_Fz {c : Finset (Cop Bool Vx)} {v : Vx} : v ∈ Fz c ↔ (⟨false, v⟩ : Cop Bool Vx) ∈ c := by
  unfold Fz
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨b, w⟩, h1, rfl⟩
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 h1
    dsimp only at h3; subst h3; exact h2
  · exact fun h => ⟨_, Finset.mem_filter.2 ⟨h, rfl⟩, rfl⟩

omit [DecidableEq B] hm hV hM in
theorem Fz_face {c : Finset (Cop Bool Vx)} (hc : c ∈ X) : Fz c ∈ P1OF.cpfL cs χ m := by
  refine (hX.cop false _).1 (hX.fan.1.2 c hc _ fun a ha => ?_)
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
  exact mem_Fz.1 hv

/-- the cone of a point `ζ^(-1/2) ω`: the point is a positive combination of the vectors `q_v = r(v) + J r(v)`, and each positive combination of these is in the interior of this cone -/
theorem mid (ω : V) : ∃ c ∈ X, (∀ v ∈ Fz c, Tj cs χ m ⟨false, v⟩ ∈ c) ∧
    (∃ κ : Vx → ℝ, (∀ v ∈ Fz c, 0 < κ v) ∧ pt B (th cs χ m) ω = ∑ v ∈ Fz c, κ v • (r ⟨false, v⟩ + JL B (th cs χ m) (r ⟨false, v⟩))) ∧
    ∀ ν : Vx → ℝ, (∀ v ∈ Fz c, 0 < ν v) → ∃ l : Cop Bool Vx → ℝ, (∀ a ∈ c, 0 < l a) ∧
      ∑ v ∈ Fz c, ν v • (r ⟨false, v⟩ + JL B (th cs χ m) (r ⟨false, v⟩)) = ∑ a ∈ c, l a • r a := by
  classical
  obtain ⟨c, hc, l, hl, hp⟩ := carrier hX.fan (pt B (th cs χ m) ω)
  have hi : c.image (Tj cs χ m) = c := by
    refine inv_carrier hX.fan _ (JL B (th cs χ m)) hc ?_ hl (by rw [← hp, J_pt]) fun a ha => Tj_ray cs χ hM hX hm hV (vx_vert cs χ hX hc ha)
    have := hX.setC _ (hX.setZ c hc)
    rwa [Finset.image_image] at this
  have hTc : ∀ v ∈ Fz c, Tj cs χ m ⟨false, v⟩ ∈ c := fun v hv => by
    rw [← hi]; exact Finset.mem_image_of_mem _ (mem_Fz.1 hv)
  have htr : ∀ a ∈ c, a.cp = true → ∃ v ∈ Fz c, a = Tj cs χ m ⟨false, v⟩ := fun a ha hb => by
    rw [← hi] at ha
    obtain ⟨⟨b, v⟩, h1, rfl⟩ := Finset.mem_image.1 ha
    cases b
    · exact ⟨v, mem_Fz.2 h1, rfl⟩
    · exact absurd hb (by change ¬ (false = true); decide)
  refine ⟨c, hc, hTc, ?_, fun ν hν => ?_⟩
  · have h1 : ∀ a : Cop Bool Vx, ∃ (v : Vx) (k : ℝ), a ∈ c → v ∈ Fz c ∧ 0 < k ∧ r a + JL B (th cs χ m) (r a) = k • (r ⟨false, v⟩ + JL B (th cs χ m) (r ⟨false, v⟩)) ∧ (a.cp = false → v = a.vx) := by
      intro a
      by_cases ha : a ∈ c
      · cases hb : a.cp
        · have h2 : a = ⟨false, a.vx⟩ := by rw [← hb]
          exact ⟨a.vx, 1, fun _ => ⟨mem_Fz.2 (h2 ▸ ha), one_pos, by rw [one_smul, ← h2], fun _ => rfl⟩⟩
        · obtain ⟨v, hv, h2⟩ := htr a ha hb
          obtain ⟨k, hk, e⟩ := Tj_ray cs χ hM hX hm hV (a := ⟨false, v⟩) (vx_vert cs χ hX hc (mem_Fz.1 hv))
          refine ⟨v, k, fun _ => ⟨hv, hk, ?_, fun h => absurd h (by decide)⟩⟩
          rw [h2, e, map_smul, JJ, smul_add, add_comm]
      · exact ⟨a.vx, 0, fun h => absurd h ha⟩
    choose u k h1 using h1
    have hu : c.image u = Fz c := by
      ext v
      rw [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact (h1 a ha).1
      · intro hv
        have h2 := mem_Fz.1 hv
        exact ⟨_, h2, (h1 _ h2).2.2.2 rfl⟩
    obtain ⟨g, hg, hs⟩ := sum_im c u (fun a => l a * k a / 2) (fun a ha => half_pos (mul_pos (hl a ha) (h1 a ha).2.1)) fun v => r ⟨false, v⟩ + JL B (th cs χ m) (r ⟨false, v⟩)
    rw [hu] at hg hs
    refine ⟨g, hg, ?_⟩
    rw [← hs]
    have h3 : pt B (th cs χ m) ω = (1 / 2 : ℝ) • (pt B (th cs χ m) ω + JL B (th cs χ m) (pt B (th cs χ m) ω)) := by rw [J_pt]; module
    rw [h3, hp, map_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_smul, ← smul_add, (h1 a ha).2.2.1]
    module
  · have h1 : ∀ v : Vx, ∃ k : ℝ, v ∈ Fz c → 0 < k ∧ r (Tj cs χ m ⟨false, v⟩) = k • JL B (th cs χ m) (r ⟨false, v⟩) := fun v => by
      by_cases hv : v ∈ Fz c
      · obtain ⟨k, hk⟩ := Tj_ray cs χ hM hX hm hV (a := ⟨false, v⟩) (vx_vert cs χ hX hc (mem_Fz.1 hv))
        exact ⟨k, fun _ => hk⟩
      · exact ⟨0, fun h => absurd h hv⟩
    choose k h1 using h1
    obtain ⟨g, hg, hs⟩ := sum_im (Fz c) (fun v => Tj cs χ m ⟨false, v⟩) (fun v => ν v * (k v)⁻¹) (fun v hv => mul_pos (hν v hv) (inv_pos.2 (h1 v hv).1)) r
    have hc2 : c = (Fz c).image (Cop.mk false) ∪ (Fz c).image fun v => Tj cs χ m ⟨false, v⟩ := by
      ext a
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      constructor
      · intro ha
        cases hb : a.cp
        · left
          have h2 : a = ⟨false, a.vx⟩ := by rw [← hb]
          exact ⟨a.vx, mem_Fz.2 (h2 ▸ ha), h2.symm⟩
        · obtain ⟨v, hv, h2⟩ := htr a ha hb
          exact Or.inr ⟨v, hv, h2.symm⟩
      · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
        · exact mem_Fz.1 hv
        · exact hTc v hv
    have hd : Disjoint ((Fz c).image (Cop.mk false)) ((Fz c).image fun v => Tj cs χ m ⟨false, v⟩) := by
      rw [Finset.disjoint_left]
      rintro a h2 h3
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h2
      obtain ⟨w, -, h4⟩ := Finset.mem_image.1 h3
      exact absurd (congrArg Cop.cp h4) (by change ¬ (true = false); decide)
    refine ⟨fun a => if a.cp then g a else ν a.vx, fun a ha => ?_, ?_⟩
    · dsimp only
      cases hb : a.cp
      · have h2 : a = ⟨false, a.vx⟩ := by rw [← hb]
        rw [if_neg (by decide)]; exact hν _ (mem_Fz.2 (h2 ▸ ha))
      · obtain ⟨v, hv, h2⟩ := htr a ha hb
        rw [if_pos rfl]; exact hg a (Finset.mem_image.2 ⟨v, hv, h2.symm⟩)
    · conv_rhs => rw [hc2]
      rw [Finset.sum_union hd]
      have e1 : ∑ a ∈ (Fz c).image (Cop.mk false), (if a.cp then g a else ν a.vx) • r a = ∑ v ∈ Fz c, ν v • r ⟨false, v⟩ := by
        rw [Finset.sum_image fun v _ w _ h => congrArg Cop.vx h]
        exact Finset.sum_congr rfl fun v _ => by simp
      have e2 : ∑ a ∈ (Fz c).image (fun v => Tj cs χ m ⟨false, v⟩), (if a.cp then g a else ν a.vx) • r a = ∑ v ∈ Fz c, ν v • JL B (th cs χ m) (r ⟨false, v⟩) := by
        refine Eq.trans (Finset.sum_congr rfl fun a ha => ?_) (hs.symm.trans (Finset.sum_congr rfl fun v hv => ?_))
        · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 ha
          rw [Tj_cp, if_pos rfl]
        · rw [(h1 v hv).2, smul_smul, mul_assoc, inv_mul_cancel₀ (h1 v hv).1.ne', mul_one]
      rw [e1, e2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => smul_add _ _ _

end Cell

end FANUNIQ

namespace FANUNIQ

open F1 F16 F74 FUSSP1 FUSSRAY FUSSRED FUSSFAN

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Ang

/-- the point `1` is a positive combination of `exp(iA)` and `exp(-iB)` -/
theorem ang_pos {t : ℝ} (ht : 0 < t) (ht2 : t < Real.pi) {N : ℤ} (h1 : -Real.pi ≤ t * N) (h2 : t * N < Real.pi) (hc : 0 < Real.cos (t * N + t / 2)) (h0 : N ≠ 0) (h0' : N ≠ -1) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α * Real.cos (t * N) + β * Real.cos (t + t * N) = 1 ∧ α * Real.sin (t * N) - β * Real.sin (t + t * N) = 0 := by
  have hp := Real.pi_pos
  have b1 : t * N + t / 2 < Real.pi / 2 := by
    by_contra h
    exact absurd hc (not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 h) (by linarith)))
  have b2 : -(Real.pi / 2) < t * N + t / 2 := by
    by_contra h
    rw [← Real.cos_neg] at hc
    exact absurd hc (not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [not_lt.1 h]) (by linarith)))
  have hs := Real.sin_add (t * N) (t + t * N)
  have hN : 1 ≤ N ∨ N ≤ -2 := by omega
  rcases hN with hN | hN
  · have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h3 : t ≤ t * N := by nlinarith
    have s1 : 0 < Real.sin (t * N) := Real.sin_pos_of_pos_of_lt_pi (by linarith) h2
    have s2 : 0 < Real.sin (t + t * N) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have s3 : 0 < Real.sin (t * N + (t + t * N)) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    refine ⟨_, _, div_pos s2 s3, div_pos s1 s3, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq s3.ne', hs]; ring
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div]; rw [show Real.sin (t + t * N) * Real.sin (t * N) - Real.sin (t * N) * Real.sin (t + t * N) = 0 by ring, zero_div]
  · have hN' : (N : ℝ) ≤ -2 := by exact_mod_cast hN
    have h3 : t * N ≤ -2 * t := by nlinarith
    have s1 : Real.sin (t * N) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    have s2 : Real.sin (t + t * N) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    have s3 : Real.sin (t * N + (t + t * N)) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    refine ⟨_, _, div_pos_of_neg_of_neg s2 s3, div_pos_of_neg_of_neg s1 s3, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq s3.ne, hs]; ring
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div]; rw [show Real.sin (t + t * N) * Real.sin (t * N) - Real.sin (t * N) * Real.sin (t + t * N) = 0 by ring, zero_div]

end Ang

section Real1

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B}

local notation "V" => (B →₀ ℝ)

local notation "ρ" => CoxeterSystem.geometricRepresentation

local notation "gg" => SGINST.cox cs χ

local notation "Vx" => FUSS.FussVtx B

variable {r : Cop Bool (FUSS.FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ)} {X : Finset (Finset (Cop Bool (FUSS.FussVtx B)))}

include hM in
/-- `FUSSFAN.real_t` for `m ≥ 1` -/
theorem real_t1 (hm : 1 ≤ m) {t : ℤ} (h0 : 0 ≤ t) (h1 : t < per χ m) (b : Bool) (h : Real.sin (ang cs χ m b t) = 0) :
    (t = 0 ∧ b = false) ∨ (t = 1 + (k0 m : ℤ) * χ.order ∧ b = decide (m % 2 = 1)) := by
  rcases Nat.lt_or_ge 1 m with h2 | h2
  · exact real_t cs χ hM h2 h0 h1 b h
  obtain rfl : m = 1 := le_antisymm h2 hm
  have ho : (2 : ℤ) ≤ χ.order := by exact_mod_cast two_le_ord cs χ hM
  rw [Real.sin_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  have hp : (0 : ℝ) < ((1 : ℕ) : ℝ) * (χ.order : ℝ) + 2 := by positivity
  unfold FUSSFAN.ang at hn
  rw [eq_div_iff hp.ne'] at hn
  have h2 : (n : ℝ) * (((1 : ℕ) : ℝ) * (χ.order : ℝ) + 2) = ((1 : ℕ) : ℝ) * (t : ℝ) + if b then 1 else 0 := by
    apply mul_left_cancel₀ Real.pi_pos.ne'
    linarith
  have h3 : n * ((χ.order : ℤ) + 2) = t + if b then 1 else 0 := by
    have : ((n * ((χ.order : ℤ) + 2) : ℤ) : ℝ) = ((t + if b then 1 else 0 : ℤ) : ℝ) := by
      push_cast at h2 ⊢; linarith
    exact_mod_cast this
  unfold per at h1
  push_cast at h1
  have hb : (0 : ℤ) ≤ (if b then 1 else 0) ∧ (if b then (1 : ℤ) else 0) ≤ 1 := by cases b <;> simp
  have n0 : 0 ≤ n := by by_contra hh; push Not at hh; nlinarith
  have n1 : n ≤ 1 := by by_contra hh; push Not at hh; nlinarith
  have hk : (k0 1 : ℤ) = 1 := by unfold k0; norm_num
  rw [hk]
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · left
    cases b
    · exact ⟨by simpa using h3.symm, rfl⟩
    · simp at h3; omega
  · right
    cases b
    · simp at h3; omega
    · simp at h3; exact ⟨by omega, by decide⟩

variable (hX : LabFan cs χ m r X) (hm : 1 ≤ m) (hV : Mdl cs χ m vt)

include hM hm

theorem lbl_re1 {a : ℤ × V} (ha : IsLbl cs χ m a) {b : Bool} (h : Real.sin (ang cs χ m b a.1) = 0) : ∃ i, a = a0 cs χ m i ∧ b = ka cs χ m i := by
  rcases real_t1 cs χ hM hm ha.2.1 ha.2.2 b h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨i, h3, h4⟩ := (ex_a0 (m := m) cs χ hM ha.1).1 h1
    exact ⟨i, h3, by unfold ka; rw [h2, h4]; rfl⟩
  · obtain ⟨i, h3, h4⟩ := (ex_a0 (m := m) cs χ hM ha.1).2 h1
    exact ⟨i, h3, by unfold ka; rw [h2, h4, Bool.true_and]⟩

include hV

/-- `FUSSFAN.ray_re` for `m ≥ 1` -/
theorem ray_re1 (i : B) (G : W) : ray χ m (ka cs χ m i) (vt (a0 cs χ m i) (ρ cs G (lw χ (a0 cs χ m i)))) = (ρ cs G (w0 cs χ i), 0) := by
  have h1 := hV.ray (a0 cs χ m i) ((lst_a0 cs χ hM hm).lbl i).1 G (ka cs χ m i)
  rw [h1, ROTCM.rotL_apply, lw_a0 cs χ hM]
  dsimp only
  have hp : (0 : ℝ) < (m : ℝ) * (χ.order : ℝ) + 2 := by positivity
  by_cases h : χ.colour i
  · have h2 : Real.pi * ((m : ℝ) * (((a0 cs χ m i).1 : ℤ) : ℝ) + if ka cs χ m i then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2) = (k0 m : ℕ) * Real.pi := by
      rw [div_eq_iff hp.ne', a0_t cs χ hM, if_pos h]
      have h3 : ((m : ℤ) + if ka cs χ m i then 1 else 0) = 2 * (k0 m : ℤ) := by
        unfold ka k0; rw [h, Bool.true_and]
        by_cases h4 : m % 2 = 1
        · rw [decide_eq_true h4, if_pos rfl]; push_cast; omega
        · rw [decide_eq_false h4, if_neg (by simp)]; push_cast; omega
      have h4 : (m : ℝ) + (if ka cs χ m i then 1 else 0) = 2 * (k0 m : ℝ) := by
        have := congrArg (Int.cast (R := ℝ)) h3
        push_cast at this
        exact this
      push_cast
      linear_combination Real.pi * h4
    rw [h2, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, if_pos h, map_smul, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    simp
  · have h2 : ka cs χ m i = false := by unfold ka; simp [h]
    rw [h2, a0_t cs χ hM, if_neg h, if_neg h, one_smul]
    simp

include hX

omit hX in
theorem half_turn_pos : 0 < th cs χ m := div_pos Real.pi_pos (by positivity)

omit hX in
theorem half_turn : th cs χ m * ((m : ℝ) * (χ.order : ℝ) + 2) = Real.pi := div_mul_cancel₀ _ (by positivity)

theorem zt_pow {a : Cop Bool Vx} (ha : a.vx ∈ verts (P1OF.cpfL cs χ m)) (n : ℕ) :
    ((FUSSA1.zt χ m)^[n] a).vx ∈ verts (P1OF.cpfL cs χ m) ∧ ∃ k : ℝ, 0 < k ∧ r ((FUSSA1.zt χ m)^[n] a) = k • ROTCM.rotL B (th cs χ m * n) (r a) := by
  induction n with
  | zero => exact ⟨ha, 1, one_pos, by rw [ROTCM.rotL_apply]; simp⟩
  | succ n ih =>
    obtain ⟨h1, k, hk, e⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨zt_vert cs χ hM hm hV h1, ?_⟩
    obtain ⟨k', hk', e'⟩ := hX.rayZ _ h1
    refine ⟨k' * k, mul_pos hk' hk, ?_⟩
    change _ = k' • ROTCM.rotL B (th cs χ m) _ at e'
    rw [e', e, map_smul, smul_smul, ← ROTCM.rotL_add]
    congr 3; push_cast; ring

omit hM hm hV in
theorem sing_mem {a : Cop Bool Vx} (ha : a.vx ∈ verts (P1OF.cpfL cs χ m)) : ({a} : Finset (Cop Bool Vx)) ∈ X := by
  have := (hX.cop a.cp {a.vx}).2 (Finset.mem_filter.1 ha).2
  rwa [Finset.image_singleton] at this

/-- the rays `r(v)` and `J r(v)` of one cone are neighbours -/
theorem near0 {c : Finset (Cop Bool Vx)} (hc : c ∈ X) {v : Vx} (hv : (⟨false, v⟩ : Cop Bool Vx) ∈ c) (hT : Tj cs χ m ⟨false, v⟩ ∈ c) {w : V} {N : ℤ} {k : ℝ} (hk : 0 < k)
    (h : r ⟨false, v⟩ = k • ROTCM.rotL B (th cs χ m * N) (w, 0)) (h1 : -Real.pi ≤ th cs χ m * N) (h2 : th cs χ m * N < Real.pi) (hcos : 0 < Real.cos (th cs χ m * N + th cs χ m / 2)) :
    ∃ (b : Bool) (k' : ℝ), 0 < k' ∧ r ⟨b, v⟩ = k' • (w, 0) := by
  classical
  have hvv := vx_vert cs χ hX hc hv
  have t0 := half_turn_pos cs χ hM hm hV
  have tL := half_turn cs χ hM hm hV
  have ho : (2 : ℝ) ≤ χ.order := by exact_mod_cast two_le_ord cs χ hM
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have t2 : (2 : ℝ) ≤ (m : ℝ) * χ.order := by nlinarith
  have t1 : th cs χ m < Real.pi := by nlinarith
  by_cases n0 : N = 0
  · refine ⟨false, k, hk, ?_⟩
    rw [h, n0, Int.cast_zero, mul_zero, ROTCM.rotL_apply]; simp
  by_cases n1 : N = -1
  · obtain ⟨k', hk', e'⟩ := hX.rayZ _ hvv
    refine ⟨true, k' * k, mul_pos hk' hk, ?_⟩
    change r ⟨true, v⟩ = k' • ROTCM.rotL B (th cs χ m) _ at e'
    rw [e', h, map_smul, smul_smul, ← ROTCM.rotL_add, n1, show th cs χ m + th cs χ m * ((-1 : ℤ) : ℝ) = 0 by push_cast; ring, ROTCM.rotL_apply]
    simp
  exfalso
  obtain ⟨α, β, hα, hβ, e1, e2⟩ := ang_pos t0 t1 h1 h2 hcos n0 n1
  obtain ⟨k2, hk2, e3⟩ := Tj_ray cs χ hM hX hm hV hvv
  have h3 : ((w, 0) : V × V) = α • ROTCM.rotL B (th cs χ m * N) (w, 0) + β • JL B (th cs χ m) (ROTCM.rotL B (th cs χ m * N) (w, 0)) := by
    rw [JL_ap, ← ROTCM.rotL_add]
    unfold cj
    rw [ROTCM.rotL_apply, ROTCM.rotL_apply]
    refine Prod.ext ?_ ?_
    · dsimp only [Prod.fst_add, Prod.smul_fst]
      rw [smul_zero, sub_zero, smul_zero, sub_zero, smul_smul, smul_smul, ← add_smul, e1, one_smul]
    · dsimp only [Prod.snd_add, Prod.smul_snd]
      rw [smul_zero, add_zero, smul_zero, add_zero, smul_neg, smul_smul, smul_smul, ← sub_eq_add_neg, ← sub_smul, e2, zero_smul]
  have hN : (0 : ℤ) ≤ 2 * ((m : ℤ) * χ.order + 2) - N := by
    have : (N : ℝ) < (m : ℝ) * χ.order + 2 := by
      by_contra hh
      have := mul_le_mul_of_nonneg_left (not_lt.1 hh) t0.le
      linarith
    have h5 : N < (m : ℤ) * χ.order + 2 := by exact_mod_cast this
    have h6 : (0 : ℤ) ≤ (m : ℤ) * χ.order := by positivity
    linarith
  obtain ⟨h4, k3, hk3, e4⟩ := zt_pow cs χ hM hX hm hV hvv (2 * ((m : ℤ) * χ.order + 2) - N).toNat
  set a := (FUSSA1.zt χ m)^[(2 * ((m : ℤ) * χ.order + 2) - N).toNat] ⟨false, v⟩ with ha
  have e5 : r a = (k3 * k) • ((w, 0) : V × V) := by
    have h5 : (((2 * ((m : ℤ) * χ.order + 2) - N).toNat : ℕ) : ℝ) = 2 * ((m : ℝ) * χ.order + 2) - N := by
      have := congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg hN)
      push_cast at this
      exact this
    rw [e4, h, map_smul, smul_smul, ← ROTCM.rotL_add, h5, show th cs χ m * (2 * ((m : ℝ) * χ.order + 2) - N) + th cs χ m * N = 2 * Real.pi by rw [← tL]; ring, ROTCM.rotL_apply, Real.cos_two_pi, Real.sin_two_pi]
    simp
  have hne : (⟨false, v⟩ : Cop Bool Vx) ≠ Tj cs χ m ⟨false, v⟩ := fun h => absurd (congrArg Cop.cp h) Bool.false_ne_true
  have h5 := supp_uniq hX.fan (hX.fan.1.2 c hc {⟨false, v⟩, Tj cs χ m ⟨false, v⟩} (by
      intro z hz; rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hv
      · rw [Finset.mem_singleton.1 hz]; exact hT)) (sing_mem cs χ hX h4)
    (l := fun z => if z = ⟨false, v⟩ then α / k else β / (k * k2)) (l' := fun _ => (k3 * k)⁻¹)
    (fun z _ => by split_ifs; exacts [div_pos hα hk, div_pos hβ (mul_pos hk hk2)]) (fun z _ => inv_pos.2 (mul_pos hk3 hk)) (by
      rw [Finset.sum_pair hne, Finset.sum_singleton, if_pos rfl, if_neg hne.symm, e5, smul_smul, inv_mul_cancel₀ (mul_pos hk3 hk).ne', one_smul, e3, h, map_smul]
      conv_rhs => rw [h3]
      rw [smul_smul, smul_smul, smul_smul, div_mul_cancel₀ _ hk.ne']
      congr 2
      field_simp)
  have h6 : (⟨false, v⟩ : Cop Bool Vx) = a := Finset.mem_singleton.1 (h5 ▸ Finset.mem_insert_self _ _)
  have h7 : Tj cs χ m ⟨false, v⟩ = a := Finset.mem_singleton.1 (h5 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  exact hne (h6.trans h7.symm)

theorem near {c : Finset (Cop Bool Vx)} (hc : c ∈ X) {v : Vx} (hv : (⟨false, v⟩ : Cop Bool Vx) ∈ c) (hT : Tj cs χ m ⟨false, v⟩ ∈ c) {w : V} {N : ℤ} {k : ℝ} (hk : 0 < k)
    (h : r ⟨false, v⟩ = k • ROTCM.rotL B (th cs χ m * N) (w, 0)) (hcos : 0 < Real.cos (th cs χ m * N + th cs χ m / 2)) : ∃ (b : Bool) (k' : ℝ), 0 < k' ∧ r ⟨b, v⟩ = k' • (w, 0) := by
  have t0 := half_turn_pos cs χ hM hm hV
  have tL := half_turn cs χ hM hm hV
  set L : ℤ := (m : ℤ) * χ.order + 2 with hL
  have hLp : 0 < L := by positivity
  have hLr : (L : ℝ) = (m : ℝ) * χ.order + 2 := by rw [hL]; push_cast; ring
  set N0 : ℤ := (N + L) % (2 * L) - L with hN0
  have b1 : 0 ≤ (N + L) % (2 * L) := Int.emod_nonneg _ (by omega)
  have b2 : (N + L) % (2 * L) < 2 * L := Int.emod_lt_of_pos _ (by omega)
  obtain ⟨q, hq⟩ : ∃ q : ℤ, N = N0 + q * (2 * L) := ⟨(N + L) / (2 * L), by
    have := Int.emod_add_mul_ediv (N + L) (2 * L)
    rw [hN0]; linarith [mul_comm (2 * L) ((N + L) / (2 * L))]⟩
  have hA : th cs χ m * N = th cs χ m * N0 + q * (2 * Real.pi) := by
    rw [hq, ← tL, ← hLr]; push_cast; ring
  have hrot : ROTCM.rotL B (th cs χ m * N) ((w, 0) : V × V) = ROTCM.rotL B (th cs χ m * N0) (w, 0) := by
    rw [ROTCM.rotL_apply, ROTCM.rotL_apply, hA, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  refine near0 cs χ hM hX hm hV hc hv hT hk (hrot ▸ h) ?_ ?_ ?_
  · have : (-L : ℝ) ≤ N0 := by exact_mod_cast (by omega : -L ≤ N0)
    have := mul_le_mul_of_nonneg_left this t0.le
    rw [mul_neg, hLr, tL] at this
    exact this
  · have : (N0 : ℝ) < L := by exact_mod_cast (by omega : N0 < L)
    have := mul_lt_mul_of_pos_left this t0
    rwa [hLr, tL] at this
  · rw [hA, show th cs χ m * N0 + q * (2 * Real.pi) + th cs χ m / 2 = th cs χ m * N0 + th cs χ m / 2 + q * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi] at hcos
    exact hcos

end Real1

end FANUNIQ

namespace FANUNIQ

open F1 F16 F74 FUSSP1 FUSSRAY FUSSRED FUSSFAN

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

theorem pzero {B : Type} (z : (B →₀ ℝ) × (B →₀ ℝ)) : (0 : ℝ) • z = 0 := by ext <;> simp

theorem pneg {B : Type} (z : (B →₀ ℝ) × (B →₀ ℝ)) : (-1 : ℝ) • z = -z := by ext <;> simp

theorem padd {B : Type} (a b : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : (a + b) • z = a • z + b • z := by ext <;> simp [add_mul]

section Cel

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B}

local notation "V" => (B →₀ ℝ)

local notation "ρ" => CoxeterSystem.geometricRepresentation

local notation "gg" => SGINST.cox cs χ

local notation "Vx" => FUSS.FussVtx B

variable {r : Cop Bool (FUSS.FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ)} {X : Finset (Finset (Cop Bool (FUSS.FussVtx B)))}

variable (hX : LabFan cs χ m r X) (hm : 1 ≤ m) (hV : Mdl cs χ m vt)

include hM hX hm hV

/-- **one maximal face of `CPF^(m)(W)` has all weights of one chamber among its rays** -/
theorem cell : ∃ (u : W) (x : B → ℤ × V), Lst cs χ m x ∧ ∀ j, ∃ (i : B) (b : Bool) (k : ℝ), 0 < k ∧ r ⟨b, vl cs χ vt u x i⟩ = k • (w0 cs χ j, 0) := by
  classical
  obtain ⟨e, he, hE⟩ := node_sign cs χ hM hX hm hV
  obtain ⟨c, hc, hTc, ⟨κ, hκ, hω⟩, hint⟩ := mid cs χ hM hX hm hV (∑ j, w0 cs χ j)
  obtain ⟨F', hF', hsub, hcard⟩ := hV.pure _ (Fz_face cs χ hX hc)
  obtain ⟨x, u, hx, hF''⟩ := (hV.full F').1 ⟨hF', hcard⟩
  refine ⟨u, x, hx, ?_⟩
  have hix0 : ∀ v ∈ Fz c, ∃ i, vl cs χ vt u x i = v := fun v hv => by
    have h1 := hsub hv
    rw [hF''] at h1
    obtain ⟨i, -, h2⟩ := Finset.mem_image.1 h1
    exact ⟨i, h2⟩
  have hix1 : ∀ v, ∃ i, v ∈ Fz c → vl cs χ vt u x i = v := fun v => by
    by_cases hv : v ∈ Fz c
    · obtain ⟨i, hi⟩ := hix0 v hv; exact ⟨i, fun _ => hi⟩
    · exact ⟨Classical.choice hM.1, fun h => absurd h hv⟩
  choose ix hix using hix1
  have hsg : ∀ i, ∃ s k : ℝ, (s = 1 ∨ s = -1) ∧ 0 < k ∧ r ⟨false, vl cs χ vt u x i⟩ = (k * s) • ROTCM.rotL B (th cs χ m * ((m : ℤ) * (x i).1 : ℤ)) (ρ cs u (lw χ (x i)), 0) := by
    intro i
    obtain ⟨k0, j, h⟩ := tp_ex cs χ (hx.lbl i).1
    have h1 := hE j k0 u
    rw [← h] at h1
    obtain ⟨k, hk, h1⟩ := h1
    refine ⟨e j, k, he j, hk, ?_⟩
    change r ⟨false, vt (x i) (ρ cs u (lw χ (x i)))⟩ = _
    rw [h1, zero_smul, add_zero, hV.ray _ (hx.lbl i).1, smul_smul]
    congr 3
    unfold th; push_cast; simp; ring
  choose s k hs hk hr using hsg
  set φ : B → ℝ := fun i => th cs χ m * ((m : ℤ) * (x i).1 : ℤ) with hφ
  set a : B → ℝ := fun i => k i * s i * (2 * Real.cos (φ i + th cs χ m / 2)) with ha
  set Y : Vx → V := fun v => a (ix v) • ρ cs u (lw χ (x (ix v))) with hY
  have hq : ∀ v ∈ Fz c, r ⟨false, v⟩ + JL B (th cs χ m) (r ⟨false, v⟩) = pt B (th cs χ m) (Y v) := fun v hv => by
    have h1 := hr (ix v)
    rw [hix v hv] at h1
    rw [h1, map_smul]
    refine (smul_add _ _ _).symm.trans ?_
    rw [add_J, ← map_smul, smul_smul]
  have hω' : ∑ j, w0 cs χ j = ∑ v ∈ Fz c, κ v • Y v := pt_inj (th cs χ m) (by
    rw [hω, map_sum]
    exact Finset.sum_congr rfl fun v hv => by rw [hq v hv]; exact (map_smul _ _ _).symm)
  have hω1 : ∀ i, M.geometricForm (bt cs χ hM i) (∑ j, w0 cs χ j) = 1 / 2 := fun i => by
    rw [map_sum, Finset.sum_eq_single i]
    · have := bt_w0 cs χ hM i i; rw [if_pos rfl] at this; linarith
    · intro j _ hj; have := bt_w0 cs χ hM i j; rw [if_neg (Ne.symm hj)] at this; linarith
    · exact fun h => absurd (Finset.mem_univ i) h
  have hdom : ∀ v ∈ Fz c, ∀ i, 0 ≤ M.geometricForm (bt cs χ hM i) (Y v) := by
    intro v hv i
    by_contra hneg
    push Not at hneg
    set τ : ℝ := -(1 / 2) / M.geometricForm (bt cs χ hM i) (Y v) with hτ
    have hτ0 : 0 < τ := div_pos_of_neg_of_neg (by norm_num) hneg
    obtain ⟨l, hl, hl2⟩ := hint (fun v' => κ v' + if v' = v then τ else 0) (fun v' hv' => by
      have := hκ v' hv'
      split_ifs <;> linarith)
    obtain ⟨s', hs1, hs2⟩ := bt_ref cs χ hM i
    have hx' : ∑ v' ∈ Fz c, (κ v' + if v' = v then τ else 0) • (r ⟨false, v'⟩ + JL B (th cs χ m) (r ⟨false, v'⟩)) = pt B (th cs χ m) (∑ j, w0 cs χ j + τ • Y v) := by
      rw [map_add, hω, map_smul, ← hq v hv, ← Finset.sum_ite_eq' (Fz c) v (fun v' => τ • (r ⟨false, v'⟩ + JL B (th cs χ m) (r ⟨false, v'⟩))) |>.trans (if_pos hv), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v' _ => ?_
      refine (padd _ _ _).trans ?_
      congr 1; split_ifs
      · rfl
      · exact pzero _
    have hfix : ρ cs s' (∑ j, w0 cs χ j + τ • Y v) = ∑ j, w0 cs χ j + τ • Y v := by
      rw [hs1, map_add, hω1, map_smul, smul_eq_mul, hτ, div_mul_cancel₀ _ hneg.ne]; simp
    have hinv := inv_carrier hX.fan (lft fun _ => R3EVEN.fuAct cs s') (wL cs s') hc (hX.setW s' c hc) hl (by rw [← hl2, hx', wL_pt, hfix]) fun b hb => hX.rayW s' b (vx_vert cs χ hX hc hb)
    have h1 : (⟨false, R3EVEN.fuAct cs s' v⟩ : Cop Bool Vx) ∈ c := by
      rw [← hinv]; exact Finset.mem_image_of_mem (lft fun _ => R3EVEN.fuAct cs s') (mem_Fz.1 hv)
    obtain ⟨j, hj⟩ := hix0 _ (mem_Fz.2 h1)
    have h2 : R3EVEN.fuAct cs s' v = vl cs χ vt (s' * u) x (ix v) := by
      conv_lhs => rw [← hix v hv]
      exact hV.act _ (hx.lbl _).1 u s'
    obtain ⟨-, h3⟩ := vl_eq cs χ hV hx hx (h2.symm.trans hj.symm)
    obtain ⟨h4, -⟩ := vl_eq cs χ hV hx hx (h2.symm.trans hj.symm)
    rw [h4, rmul, hs1, eq_comm, sub_eq_self] at h3
    have h5 : M.geometricForm (bt cs χ hM i) (ρ cs u (lw χ (x (ix v)))) = 0 := by
      rcases smul_eq_zero.1 h3 with h | h
      · linarith
      · rw [h, map_zero, LinearMap.zero_apply]
    have h6 : M.geometricForm (bt cs χ hM i) (Y v) = 0 := by
      change M.geometricForm (bt cs χ hM i) (a (ix v) • ρ cs u (lw χ (x (ix v)))) = 0
      rw [map_smul, h5, smul_zero]
    linarith
  have hform : ∀ v ∈ Fz c, Y v = 0 ∨ ∃ (j : B) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ 0 < a (ix v) * σ ∧ ρ cs u (lw χ (x (ix v))) = σ • w0 cs χ j := by
    intro v hv
    have hd := hdom v hv
    change ∀ i, 0 ≤ M.geometricForm (bt cs χ hM i) (a (ix v) • ρ cs u (lw χ (x (ix v)))) at hd
    rcases lt_trichotomy (a (ix v)) 0 with h | h | h
    · right
      obtain ⟨k0, j, h1⟩ := tp_ex cs χ (up_pl cs χ hM (hx.lbl (ix v)).1)
      have h2 : -lw χ (x (ix v)) = ρ cs (gg ^ k0) (w0 cs χ j) := by rw [← tp_lw cs χ hM, ← h1, lw_up cs χ hM]
      have h3 : -ρ cs u (lw χ (x (ix v))) = ρ cs (u * gg ^ k0) (w0 cs χ j) := by rw [rmul, ← h2, map_neg]
      have h4 := w0_dom cs χ hM (g := u * gg ^ k0) (j := j) fun i => by
        have := hd i
        rw [map_smul, smul_eq_mul] at this
        rw [← h3, map_neg]
        by_contra hh; push Not at hh
        nlinarith
      exact ⟨j, -1, Or.inr rfl, by linarith, by rw [← h4, ← h3]; simp⟩
    · left; change a (ix v) • _ = _; rw [h, zero_smul]
    · right
      obtain ⟨k0, j, h1⟩ := tp_ex cs χ (hx.lbl (ix v)).1
      have h3 : ρ cs u (lw χ (x (ix v))) = ρ cs (u * gg ^ k0) (w0 cs χ j) := by rw [rmul, ← tp_lw cs χ hM, ← h1]
      have h4 := w0_dom cs χ hM (g := u * gg ^ k0) (j := j) fun i => by
        have := hd i
        rw [map_smul, smul_eq_mul] at this
        rw [← h3]
        by_contra hh; push Not at hh
        nlinarith
      exact ⟨j, 1, Or.inl rfl, by linarith, by rw [h3, h4, one_smul]⟩
  intro j
  have h1 : ∑ v ∈ Fz c, κ v * M.geometricForm (bt cs χ hM j) (Y v) ≠ 0 := by
    have := hω1 j
    rw [hω', map_sum] at this
    rw [show ∑ v ∈ Fz c, κ v * M.geometricForm (bt cs χ hM j) (Y v) = 1 / 2 by rw [← this]; exact Finset.sum_congr rfl fun v _ => ((M.geometricForm (bt cs χ hM j)).map_smul (κ v) (Y v)).symm]
    norm_num
  obtain ⟨v, hv, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have h3 := right_ne_zero_of_mul h2
  rcases hform v hv with h4 | ⟨j', σ, hσ, h4, h5⟩
  · exact absurd (by rw [h4, map_zero]) h3
  have h6 : j = j' := by
    by_contra hne
    apply h3
    change M.geometricForm (bt cs χ hM j) (a (ix v) • ρ cs u (lw χ (x (ix v)))) = 0
    have := bt_w0 cs χ hM j j'
    rw [if_neg hne] at this
    rw [h5, map_smul, map_smul, show M.geometricForm (bt cs χ hM j) (w0 cs χ j') = 0 by linarith, smul_zero, smul_zero]
  subst h6
  refine ⟨ix v, ?_⟩
  have h7 := hr (ix v)
  rw [h5] at h7
  rw [hix v hv] at h7 ⊢
  have hkv := hk (ix v)
  have h8 : 0 < s (ix v) * σ * Real.cos (φ (ix v) + th cs χ m / 2) := by
    have : a (ix v) * σ = (2 * k (ix v)) * (s (ix v) * σ * Real.cos (φ (ix v) + th cs χ m / 2)) := by rw [ha]; ring
    rw [this] at h4
    exact pos_of_mul_pos_right h4 (by linarith)
  have hsσ : s (ix v) * σ = 1 ∨ s (ix v) * σ = -1 := by
    rcases hs (ix v) with h | h <;> rcases hσ with h' | h' <;> rw [h, h'] <;> norm_num
  have h9 : r ⟨false, v⟩ = k (ix v) • (s (ix v) * σ) • ROTCM.rotL B (φ (ix v)) (w0 cs χ j, 0) := by
    rw [h7, show ((σ • w0 cs χ j, 0) : V × V) = σ • (w0 cs χ j, 0) by simp, map_smul, smul_smul, smul_smul, mul_assoc]
  have hcv := mem_Fz.1 hv
  rcases hsσ with h | h
  · rw [h, one_smul] at h9
    rw [h, one_mul] at h8
    exact near cs χ hM hX hm hV hc hcv (hTc v hv) hkv h9 h8
  · rw [h] at h9 h8
    have tL := half_turn cs χ hM hm hV
    have h10 : th cs χ m * (((m : ℤ) * (x (ix v)).1 + ((m : ℤ) * χ.order + 2) : ℤ) : ℝ) = Real.pi + φ (ix v) := by
      rw [← tL, hφ]; push_cast; ring
    refine near cs χ hM hX hm hV hc hcv (hTc v hv) (N := (m : ℤ) * (x (ix v)).1 + ((m : ℤ) * χ.order + 2)) hkv ?_ ?_
    · rw [h10, ROTCM.rotL_add, rot_pi, h9]
      exact congrArg (k (ix v) • ·) (pneg _)
    · rw [h10, show Real.pi + φ (ix v) + th cs χ m / 2 = φ (ix v) + th cs χ m / 2 + Real.pi by ring, Real.cos_add_pi]; linarith

/-- **Theorem 3**: the rays of a labelled fan are the rays `e r_k(v)` with one sign `e` -/
theorem common_sign : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ v ∈ verts (P1OF.cpfL cs χ m), ∀ b : Bool, ∃ k : ℝ, 0 < k ∧ r ⟨b, v⟩ = k • (e • ray χ m b v) := by
  classical
  obtain ⟨e, he, hE⟩ := node_sign cs χ hM hX hm hV
  obtain ⟨u, x, hx, hc⟩ := cell cs χ hM hX hm hV
  have lift : ∀ (s : ℝ) (v : Vx), v ∈ verts (P1OF.cpfL cs χ m) → Pq cs χ m r s 0 v → ∀ b : Bool, ∃ k : ℝ, 0 < k ∧ r ⟨b, v⟩ = k • (s • ray χ m b v) := by
    rintro s v hv ⟨k, hk, h⟩ b
    rw [zero_smul, add_zero] at h
    cases b
    · exact ⟨k, hk, h⟩
    · obtain ⟨k', hk', h'⟩ := hX.rayZ ⟨false, v⟩ hv
      refine ⟨k' * k, mul_pos hk' hk, ?_⟩
      change r ⟨true, v⟩ = _ at h'
      rw [h', h, map_smul, map_smul, (vfacts cs χ hM hV hm hv).2.2.1, smul_smul]
  have ha : ∀ (i : B) (g : W), Pq cs χ m r (e i) 0 (vt (a0 cs χ m i) (ρ cs g (lw χ (a0 cs χ m i)))) := by
    intro i g
    have h0 : tp cs χ 0 i = x0 cs χ i := by unfold tp sh; refine Prod.ext ?_ ?_ <;> simp
    have h1 := hE i 0 g
    rw [h0] at h1
    by_cases hi : χ.colour i
    · have hRn : ∀ n : ℕ, (R3EVEN.fuR χ m)^[n] (vt (x0 cs χ i) (ρ cs g (lw χ (x0 cs χ i)))) ∈ verts (P1OF.cpfL cs χ m) ∧
          Pq cs χ m r (e i) 0 ((R3EVEN.fuR χ m)^[n] (vt (x0 cs χ i) (ρ cs g (lw χ (x0 cs χ i))))) := by
        intro n
        induction n with
        | zero => exact ⟨pl_vert cs χ hM hV (x0_pl cs χ hM i) g, h1⟩
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          exact ⟨(vfacts cs χ hM hV hm ih.1).1, (Pq_R cs χ hM hX hm hV _ _ ih.1).2 ih.2⟩
      have h2 := (hRn (k0 m)).2
      rw [Rpow cs χ hM hV (x0_pl cs χ hM i)] at h2
      have h3 : a0 cs χ m i = ((x0 cs χ i).1 + (k0 m : ℤ) * χ.order, ((-1 : ℝ) ^ k0 m) • (x0 cs χ i).2) := by
        unfold a0; rw [if_pos hi, x0_t, if_pos hi]
      rw [h3]; exact h2
    · have h3 : a0 cs χ m i = x0 cs χ i := by unfold a0; rw [if_neg hi]
      rw [h3]; exact h1
  have key : ∀ j, ∃ (i' : B) (k : ℝ), 0 < k ∧ e i' • ρ cs u (w0 cs χ i') = k • w0 cs χ j := by
    intro j
    obtain ⟨i, b, k, hk, h⟩ := hc j
    have hl := hx.lbl i
    have hvv := pl_vert cs χ hM hV hl.1 u
    obtain ⟨k0, j0, h1⟩ := tp_ex cs χ hl.1
    have h2 := hE j0 k0 u
    rw [← h1] at h2
    obtain ⟨k1, hk1, h3⟩ := lift _ _ hvv h2 b
    change r ⟨b, vt (x i) (ρ cs u (lw χ (x i)))⟩ = _ at h
    have h4 : Real.sin (FUSSFAN.ang cs χ m b (x i).1) = 0 := by
      have h5 := hV.ray _ hl.1 u b
      change _ = ROTCM.rotL B (FUSSFAN.ang cs χ m b (x i).1) _ at h5
      rw [h, h5, ROTCM.rotL_apply] at h3
      have h6 := congrArg Prod.snd h3
      simp only [Prod.smul_snd, smul_zero, add_zero] at h6
      rcases smul_eq_zero.1 h6.symm with h7 | h7
      · exact absurd h7 hk1.ne'
      rcases smul_eq_zero.1 h7 with h7 | h7
      · rcases he j0 with h8 | h8 <;> rw [h8] at h7 <;> norm_num at h7
      rcases smul_eq_zero.1 h7 with h7 | h7
      · exact h7
      · exfalso
        rw [h1, tp_lw cs χ hM, ← rmul] at h7
        have := congrArg (ρ cs (u * gg ^ k0)⁻¹) h7
        rw [rinv, map_zero] at this
        exact w0_ne cs χ hM j0 this
    obtain ⟨i', h5, h6⟩ := lbl_re1 cs χ hM hm hl h4
    obtain ⟨k2, hk2, h7⟩ := lift _ _ (h5 ▸ hvv) (ha i' u) b
    refine ⟨i', k2⁻¹ * k, mul_pos (inv_pos.2 hk2) hk, ?_⟩
    rw [← h5, h, h5, h6, ray_re1 cs χ hM hm hV] at h7
    have h8 := congrArg Prod.fst h7
    simp only [Prod.smul_fst] at h8
    rw [mul_smul, h8, smul_smul, inv_mul_cancel₀ hk2.ne', one_smul]
  choose π k hk hπ using key
  have hinj : Function.Injective π := fun j j' h => by
    have h1 := hπ j
    rw [h, hπ j'] at h1
    refine w0_orb cs χ hM (g := 1) (g' := 1) (a := (k j)⁻¹ * k j') (mul_pos (inv_pos.2 (hk j)) (hk j')) ?_
    rw [rone, rone, mul_smul, h1, smul_smul, inv_mul_cancel₀ (hk j).ne', one_smul]
  have hsur := Finite.surjective_of_injective hinj
  have hsame : ∀ i i', e i = e i' := by
    intro i i'
    obtain ⟨j, rfl⟩ := hsur i
    obtain ⟨j', rfl⟩ := hsur i'
    have h1 : M.geometricForm (e (π j) • ρ cs u (w0 cs χ (π j))) (e (π j') • ρ cs u (w0 cs χ (π j'))) = M.geometricForm (k j • w0 cs χ j) (k j' • w0 cs χ j') := by rw [hπ, hπ]
    rw [map_smul, map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, frm, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h1
    have p1 := w0_pos cs χ hM (π j) (π j')
    have p2 : 0 < k j' * (k j * M.geometricForm (w0 cs χ j) (w0 cs χ j')) := mul_pos (hk j') (mul_pos (hk j) (w0_pos cs χ hM j j'))
    rw [← h1] at p2
    rcases he (π j) with h | h <;> rcases he (π j') with h' | h' <;> rw [h, h'] at p2 ⊢ <;> linarith
  obtain ⟨i0⟩ := hM.1
  refine ⟨e i0, he i0, fun v hv => lift _ v hv ?_⟩
  obtain ⟨z, g, hz, rfl⟩ := (hV.vert v).1 hv
  obtain ⟨k0, j, h1⟩ := tp_ex cs χ hz.1
  rw [hsame i0 j, h1]
  exact hE j k0 g

end Cel

end FANUNIQ

namespace FANUNIQ

open F1 F16 F74 FUSSP1 FUSSRAY FUSSRED FUSSFAN

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Sc

variable {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι]

/-- a nonnegative combination of rays of a cone is in the cone -/
theorem cone_sum {β : Type} (r : ι → U) (c : Finset ι) (S : Finset β) (g : β → ι) (hg : ∀ b ∈ S, g b ∈ c) (f : β → ℝ) (hf : ∀ b ∈ S, 0 ≤ f b) : ∑ b ∈ S, f b • r (g b) ∈ coneOf r c := by
  classical
  refine ⟨fun a => ∑ b ∈ S.filter (g · = a), f b, fun a _ => Finset.sum_nonneg fun b hb => hf b (Finset.mem_filter.1 hb).1, ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (t := c) (g := g) hg]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.1 hb).2]

/-- the cones on rays with one common sign -/
theorem cone_sc {r r0 : ι → U} {s : ℝ} (hs : s = 1 ∨ s = -1) {c : Finset ι} (h : ∀ a ∈ c, ∃ k : ℝ, 0 < k ∧ r a = k • (s • r0 a)) (x : U) : x ∈ coneOf r0 c ↔ s • x ∈ coneOf r c := by
  classical
  have h1 : ∀ a, ∃ k : ℝ, a ∈ c → 0 < k ∧ r a = k • (s • r0 a) := fun a => by
    by_cases ha : a ∈ c
    · obtain ⟨k, hk⟩ := h a ha; exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose k hk using h1
  have hss : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨fun a => l a * (k a)⁻¹, fun a ha => mul_nonneg (hl a ha) (inv_pos.2 (hk a ha).1).le, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(hk a ha).2, smul_smul, smul_smul, smul_smul]
    congr 1
    have := (hk a ha).1.ne'
    field_simp
  · rintro ⟨l, hl, hx⟩
    refine ⟨fun a => l a * k a, fun a ha => mul_nonneg (hl a ha) (hk a ha).1.le, ?_⟩
    have : x = s • (s • x) := by rw [smul_smul, hss, one_smul]
    rw [this, hx, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(hk a ha).2, smul_smul, smul_smul, smul_smul]
    congr 1
    linear_combination (l a * k a) * hss

/-- positive factors and one common sign do not change the property to be a complete fan -/
theorem rescale {r r0 : ι → U} {X : Finset (Finset ι)} (hF : IsCompleteFan ⊤ r X) {s : ℝ} (hs : s = 1 ∨ s = -1) (h : ∀ c ∈ X, ∀ a ∈ c, ∃ k : ℝ, 0 < k ∧ r a = k • (s • r0 a)) :
    IsCompleteFan ⊤ r0 X := by
  have hs0 : s ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hss : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  refine ⟨hF.1, fun _ _ _ _ => trivial, fun c hc => ?_, fun c hc c' hc' => ?_, fun x _ => ?_⟩
  · have h1 : ∀ a : c, ∃ k : ℝ, 0 < k ∧ r (a : ι) = k • (s • r0 (a : ι)) := fun a => h c hc a a.2
    choose k hk h1 using h1
    have h2 := (hF.2.2.1 c hc).units_smul fun a => Units.mk0 (s * (k a)⁻¹) (mul_ne_zero hs0 (inv_ne_zero (hk a).ne'))
    convert h2 using 1
    funext a
    change _ = (s * (k a)⁻¹) • r (a : ι)
    rw [h1, smul_smul, smul_smul]
    have := (hk a).ne'
    rw [show s * (k a)⁻¹ * k a * s = 1 by rw [inv_mul_cancel_right₀ this, hss], one_smul]
  · ext x
    rw [Set.mem_inter_iff, cone_sc hs (h c hc), cone_sc hs (h c' hc'), cone_sc hs (h (c ∩ c') (hF.1.2 c hc _ Finset.inter_subset_left)), ← hF.2.2.2.1 c hc c' hc', Set.mem_inter_iff]
  · obtain ⟨c, hc, hx⟩ := hF.2.2.2.2 (s • x) trivial
    exact ⟨c, hc, (cone_sc hs (h c hc) x).2 hx⟩

end Sc

section Uq

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) {m : ℕ}

local notation "V" => (B →₀ ℝ)

local notation "Vx" => FUSS.FussVtx B

include hM in
/-- two fans on the rays `r_k(v)` such that each copy induces `CPF^(m)(W)` are equal -/
theorem ray_fan_eq (hm : 1 ≤ m) {ρ : Cop Bool Vx → V × V} {Φ Φ' : Finset (Finset (Cop Bool Vx))} (h : IsCompleteFan ⊤ ρ Φ) (h' : IsCompleteFan ⊤ ρ Φ')
    (hc : ∀ (b : Bool) (s : Finset Vx), s.image (Cop.mk b) ∈ Φ ↔ s ∈ P1OF.cpfL cs χ m) (hc' : ∀ (b : Bool) (s : Finset Vx), s.image (Cop.mk b) ∈ Φ' ↔ s ∈ P1OF.cpfL cs χ m) : Φ = Φ' := by
  classical
  obtain ⟨vt, hV⟩ := mdl_ex cs hM χ hm
  have h1 : ∀ (b : Bool) (s : Finset (Cop Bool Vx)), (∀ a ∈ s, a.cp = b) → s = (s.image Cop.vx).image (Cop.mk b) := by
    intro b s hs
    rw [Finset.image_image]
    ext a
    rw [Finset.mem_image]
    constructor
    · exact fun ha => ⟨a, ha, by rw [Function.comp, ← hs a ha]⟩
    · rintro ⟨a', ha', rfl⟩
      rw [Function.comp, ← hs a' ha']; exact ha'
  refine fan_eq h h' Cop.cp (fun _ => Fintype.card B) (by rw [Module.finrank_prod, Module.finrank_finsupp_self]) (fun b s hs => ?_) fun b s hs hb => ?_
  · rw [h1 b s hs, hc, hc']
  · rw [h1 b s hb, hc] at hs
    obtain ⟨f, -, h2, h3⟩ := hV.pure _ hs
    rw [h1 b s hb]
    exact Finset.card_image_le.trans ((Finset.card_le_card h2).trans h3.le)

variable {r r' : Cop Bool (FUSS.FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ)} {X X' : Finset (Finset (Cop Bool (FUSS.FussVtx B)))}

include hM in
/-- multiplication by `-1` keeps the set of cones -/
theorem neg_cones (hm : 1 ≤ m) (h : LabFan cs χ m r X) {c : Finset (Cop Bool Vx)} (hc : c ∈ X) : ∃ c' ∈ X, ∀ x, x ∈ coneOf r c' ↔ -x ∈ coneOf r c := by
  classical
  obtain ⟨vt, hV⟩ := mdl_ex cs hM χ hm
  set T := (FUSSA1.zt χ m)^[m * χ.order + 2] with hT
  have h1 : ∀ n : ℕ, c.image (FUSSA1.zt χ m)^[n] ∈ X := by
    intro n
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      have := h.setZ _ ih
      rwa [Finset.image_image, ← Function.iterate_succ'] at this
  have h2 : ∀ a, ∃ k : ℝ, a ∈ c → 0 < k ∧ r (T a) = k • -r a := fun a => by
    by_cases ha : a ∈ c
    · obtain ⟨-, k, hk, e⟩ := zt_pow cs χ hM h hm hV (vx_vert cs χ h hc ha) (m * χ.order + 2)
      refine ⟨k, fun _ => ⟨hk, ?_⟩⟩
      rw [hT, e, show th cs χ m * ((m * χ.order + 2 : ℕ) : ℝ) = Real.pi by rw [← half_turn cs χ hM hm hV]; push_cast; ring, rot_pi]
    · exact ⟨0, fun h => absurd h ha⟩
  choose k hk using h2
  refine ⟨c.image T, h1 _, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨l, hl, rfl⟩
    have h3 : ∀ b, ∃ a, b ∈ c.image T → a ∈ c ∧ T a = b := fun b => by
      by_cases hb : b ∈ c.image T
      · obtain ⟨a, ha⟩ := Finset.mem_image.1 hb; exact ⟨a, fun _ => ha⟩
      · exact ⟨b, fun h => absurd h hb⟩
    choose g hg using h3
    have h4 := cone_sum r c (c.image T) g (fun b hb => (hg b hb).1) (fun b => l b * k (g b)) fun b hb => mul_nonneg (hl b hb) (hk _ (hg b hb).1).1.le
    convert h4 using 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have h5 := (hk _ (hg b hb).1).2
    rw [(hg b hb).2] at h5
    rw [h5, smul_smul, smul_neg, neg_neg]
  · rintro ⟨l, hl, hx⟩
    have h4 := cone_sum r (c.image T) c T (fun a ha => Finset.mem_image_of_mem T ha) (fun a => l a * (k a)⁻¹) fun a ha => mul_nonneg (hl a ha) (inv_pos.2 (hk a ha).1).le
    convert h4 using 1
    rw [← neg_neg x, hx, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(hk a ha).2, smul_smul, mul_assoc, inv_mul_cancel₀ (hk a ha).1.ne', mul_one, smul_neg]

include hM in
/-- **Theorem 4**: two labelled fans are equal -/
theorem lab_eq (hm : 1 ≤ m) (h : LabFan cs χ m r X) (h' : LabFan cs χ m r' X') : X = X' ∧
    (∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ v ∈ verts (P1OF.cpfL cs χ m), ∀ b : Bool, ∃ k : ℝ, 0 < k ∧ r' ⟨b, v⟩ = k • (e • r ⟨b, v⟩)) ∧
    {C | ∃ c ∈ X, C = coneOf r c} = {C | ∃ c ∈ X', C = coneOf r' c} := by
  obtain ⟨vt, hV⟩ := mdl_ex cs hM χ hm
  obtain ⟨e, he, h1⟩ := common_sign cs χ hM h hm hV
  obtain ⟨e', he', h1'⟩ := common_sign cs χ hM h' hm hV
  have f := rescale h.fan (r0 := fun a : Cop Bool Vx => ray χ m a.cp a.vx) he fun c hc a ha => h1 a.vx (vx_vert cs χ h hc ha) a.cp
  have f' := rescale h'.fan (r0 := fun a : Cop Bool Vx => ray χ m a.cp a.vx) he' fun c hc a ha => h1' a.vx (vx_vert cs χ h' hc ha) a.cp
  have hXX : X = X' := ray_fan_eq cs χ hM hm f f' h.cop h'.cop
  subst hXX
  have hee : e' * e = 1 ∨ e' * e = -1 := by rcases he with h | h <;> rcases he' with h' | h' <;> rw [h, h'] <;> norm_num
  have h2 : ∀ v ∈ verts (P1OF.cpfL cs χ m), ∀ b : Bool, ∃ k : ℝ, 0 < k ∧ r' ⟨b, v⟩ = k • ((e' * e) • r ⟨b, v⟩) := fun v hv b => by
    obtain ⟨k, hk, e1⟩ := h1 v hv b
    obtain ⟨k', hk', e2⟩ := h1' v hv b
    refine ⟨k' * k⁻¹, mul_pos hk' (inv_pos.2 hk), ?_⟩
    have hE : e * e = 1 := by rcases he with h | h <;> rw [h] <;> norm_num
    rw [e1, e2, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    have := hk.ne'
    field_simp
    linear_combination (-e') * hE
  refine ⟨rfl, ⟨_, hee, h2⟩, ?_⟩
  have h3 : ∀ c ∈ X, ∀ x, x ∈ coneOf r c ↔ (e' * e) • x ∈ coneOf r' c := fun c hc => cone_sc hee fun a ha => h2 a.vx (vx_vert cs χ h hc ha) a.cp
  rcases hee with hs | hs
  · have h4 : ∀ c ∈ X, coneOf r c = coneOf r' c := fun c hc => by ext x; rw [h3 c hc, hs, one_smul]
    ext C
    exact ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, h.trans (h4 c hc)⟩, fun ⟨c, hc, h⟩ => ⟨c, hc, h.trans (h4 c hc).symm⟩⟩
  · have h4 : ∀ c ∈ X, ∀ x, x ∈ coneOf r c ↔ -x ∈ coneOf r' c := fun c hc x => by rw [h3 c hc, hs, pneg]
    ext C
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨c', hc', h5⟩ := neg_cones cs χ hM hm h' hc
      exact ⟨c', hc', by ext x; rw [h4 c hc, h5]⟩
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨c', hc', h5⟩ := neg_cones cs χ hM hm h hc
      exact ⟨c', hc', by ext x; rw [h5, h4 c hc, neg_neg]⟩

include hM in
theorem lab_ex (hm : 2 ≤ m) : ∃ Φ, LabFan cs χ m (fun a : Cop Bool Vx => ray χ m a.cp a.vx) Φ := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨Φ, h1, h2, h3, -⟩ := p_fan B W M cs hM χ m hm
  have hR := (unitProof_FUSSRAY B W M cs hM χ m hm1).1
  obtain ⟨vt, hV⟩ := mdl_ex cs hM χ hm1
  refine ⟨Φ, h1.1, h1.2.1, h1.2.2.1, h3, h2, fun w a ha => ⟨1, one_pos, ?_⟩, fun a ha => ⟨1, one_pos, ?_⟩, fun a ha => ⟨1, one_pos, ?_⟩⟩
  · rw [one_smul]; exact ((hR a.vx ha).1 w).2 a.cp
  · rw [one_smul]
    obtain ⟨b, v⟩ := a
    cases b
    · exact (hR v ha).2.2.2.1.symm
    · have h4 := zt_vert cs χ hM hm1 hV (a := ⟨true, v⟩) ha
      change (R3EVEN.fuR χ m)^[m * χ.order + 1] v ∈ _ at h4
      have h5 := (hR _ h4).2.2.2.2.1
      rw [← Function.iterate_succ_apply' (R3EVEN.fuR χ m), show (m * χ.order + 1).succ = m * χ.order + 2 from rfl, (vfacts cs χ hM hV hm1 ha).2.1] at h5
      exact h5.symm
  · rw [one_smul]
    obtain ⟨b, v⟩ := a
    cases b
    · exact (hR v ha).2.2.2.2.2.1.symm
    · exact (hR v ha).2.2.2.2.2.2.symm

end Uq

end FANUNIQ
