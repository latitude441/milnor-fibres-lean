/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# An injective loop in a finite graph is a closed walk

Lemmas for `EvenDiscFaces.lean`; nothing here is a sentence of the paper.

HAND PROOF. `X` is a finite graph in a Hausdorff space: finitely many vertices, and edges that are
continuous images of `[-1, 1]`, injective and disjoint on the open intervals, with the ends at
vertices.

(1) `Gr.edge`: let a curve on a connected set of parameters stay in `X` and not meet a vertex. For
each edge the set of the parameters whose point is on this edge is closed, as the edge is compact.
There are finitely many edges and the open edges are disjoint, so each of these sets is also open.
So the curve stays in one edge. Its parameter `φ` in this edge is continuous, because preimages of
closed sets are closed, again by compactness.

(2) `Gr.arc`: let the curve be injective between two consecutive vertices. Then `φ` is continuous
and injective on an open interval, so it is strictly monotone. It has limits at the two ends
(`arc_mono`). The edge at these limits is at a vertex, so the limits are `-1` and `1`. The extension
of `φ` to the closed interval is a bijection to `[-1, 1]`, by the intermediate value theorem. In the
decreasing case reverse the edge.

(3) `Gr.vertex`: an injective loop meets a vertex. If not, by (1) it stays in one edge with a
continuous parameter `φ`, and `φ(0) = φ(c)`. The number halfway between `φ(0)` and `φ(c/2)` is a
value of `φ` on both halves of the loop, which contradicts the injectivity.

(4) `Gr.walk`: let the loop start at a vertex. The set of the parameters at vertices is finite, by
the injectivity. Put it in its order (`steps`). Between two consecutive parameters (2) applies: the
loop runs once through one edge.

FIDELITY. This is a support file. It states no printed result.
-/

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace DISCTOP
open Topology Set Metric Filter Function

variable {T : Type} [TopologicalSpace T] [T2Space T] {X : Set T} {v e : ℕ} {a : Fin v → T} {b : Fin e → ℝ → T}

/-- `X` is the finite graph with the vertices `a` and the edges `b` -/
def Gr (X : Set T) {v e : ℕ} (a : Fin v → T) (b : Fin e → ℝ → T) : Prop :=
  Injective a ∧ (∀ j, ContinuousOn (b j) (Icc (-1) 1)) ∧
    (∀ j, ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ j', ∀ t' ∈ Ioo (-1 : ℝ) 1, b j t = b j' t' → j = j' ∧ t = t') ∧
    (∀ i j, ∀ t ∈ Ioo (-1 : ℝ) 1, a i ≠ b j t) ∧ (∀ j, b j (-1) ∈ range a ∧ b j 1 ∈ range a) ∧
    X = range a ∪ ⋃ j, b j '' Icc (-1) 1

theorem Gr.ioo (h : Gr X a b) {j : Fin e} {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (hv : b j t ∉ range a) : t ∈ Ioo (-1 : ℝ) 1 := by
  refine ⟨lt_of_le_of_ne ht.1 fun e => hv ?_, lt_of_le_of_ne ht.2 fun e => hv ?_⟩
  · rw [← e]; exact (h.2.2.2.2.1 j).1
  · rw [e]; exact (h.2.2.2.2.1 j).2

/-- a connected piece of the curve off the vertices is in one edge -/
theorem Gr.edge (h : Gr X a b) {J : Set ℝ} (hJ : IsPreconnected J) (hne : J.Nonempty) {γ : ℝ → T} (hγ : ContinuousOn γ J) (hX : ∀ s ∈ J, γ s ∈ X ∧ γ s ∉ range a) :
    ∃ (j : Fin e) (φ : ℝ → ℝ), ContinuousOn φ J ∧ ∀ s ∈ J, φ s ∈ Ioo (-1 : ℝ) 1 ∧ b j (φ s) = γ s := by
  classical
  have cK : ∀ (j : Fin e) (C : Set ℝ), IsClosed C → IsClosed (b j '' (C ∩ Icc (-1) 1)) := fun j C hC =>
    ((isCompact_Icc.inter_left hC).image_of_continuousOn ((h.2.1 j).mono inter_subset_right)).isClosed
  have pt : ∀ s ∈ J, ∃ j, ∃ t ∈ Ioo (-1 : ℝ) 1, b j t = γ s := fun s hs => by
    obtain ⟨h1, h2⟩ := hX s hs
    rw [h.2.2.2.2.2] at h1
    rcases h1 with h1 | h1
    · exact (h2 h1).elim
    · obtain ⟨j, t, ht, e1⟩ := mem_iUnion.1 h1
      exact ⟨j, t, h.ioo ht (by rw [e1]; exact h2), e1⟩
  have cγ : Continuous fun s : J => γ s.1 := continuousOn_iff_continuous_restrict.1 hγ
  haveI : PreconnectedSpace J := Subtype.preconnectedSpace hJ
  obtain ⟨c, hc⟩ := hne
  obtain ⟨j, t0, ht0, e0⟩ := pt c hc
  have cJ : ∀ (j : Fin e), IsClosed {s : J | ∃ t ∈ Ioo (-1 : ℝ) 1, b j t = γ s.1} := fun j => by
    have : {s : J | ∃ t ∈ Ioo (-1 : ℝ) 1, b j t = γ s.1} = (fun s : J => γ s.1) ⁻¹' (b j '' (univ ∩ Icc (-1) 1)) := by
      ext s; constructor
      · rintro ⟨t, ht, e1⟩; exact ⟨t, ⟨trivial, Ioo_subset_Icc_self ht⟩, e1⟩
      · rintro ⟨t, ht, e1⟩; exact ⟨t, h.ioo ht.2 (by rw [e1]; exact (hX s.1 s.2).2), e1⟩
    rw [this]; exact (cK j univ isClosed_univ).preimage cγ
  have cl : IsClopen {s : J | ∃ t ∈ Ioo (-1 : ℝ) 1, b j t = γ s.1} := by
    refine ⟨cJ j, ?_⟩
    have : {s : J | ∃ t ∈ Ioo (-1 : ℝ) 1, b j t = γ s.1}ᶜ = ⋃ j' ∈ {j' : Fin e | j' ≠ j}, {s : J | ∃ t ∈ Ioo (-1 : ℝ) 1, b j' t = γ s.1} := by
      ext s; simp only [mem_iUnion, mem_compl_iff]; constructor
      · intro hs
        obtain ⟨j', t, ht, e1⟩ := pt s.1 s.2
        exact ⟨j', fun e2 => hs (by rw [e2] at e1; exact ⟨t, ht, e1⟩), t, ht, e1⟩
      · rintro ⟨j', hj', t', ht', e2⟩ ⟨t, ht, e1⟩
        exact hj' (h.2.2.1 j' t' ht' j t ht (e2.trans e1.symm)).1
    rw [← isClosed_compl_iff, this]
    exact (Set.toFinite _).isClosed_biUnion fun j' _ => cJ j'
  have un := cl.eq_univ ⟨⟨c, hc⟩, t0, ht0, e0⟩
  have ex : ∀ s : ℝ, ∃ t : ℝ, s ∈ J → t ∈ Ioo (-1 : ℝ) 1 ∧ b j t = γ s := fun s => by
    by_cases hs : s ∈ J
    · have : (⟨s, hs⟩ : J) ∈ {s : J | ∃ t ∈ Ioo (-1 : ℝ) 1, b j t = γ s.1} := by rw [un]; trivial
      obtain ⟨t, h1, h2⟩ := this
      exact ⟨t, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose φ hφ using ex
  refine ⟨j, φ, ?_, hφ⟩
  rw [continuousOn_iff_continuous_restrict]
  refine continuous_iff_isClosed.2 fun C hC => ?_
  have : J.domRestrict φ ⁻¹' C = (fun s : J => γ s.1) ⁻¹' (b j '' (C ∩ Icc (-1) 1)) := by
    ext s; constructor
    · intro hs; exact ⟨φ s.1, ⟨hs, Ioo_subset_Icc_self (hφ s.1 s.2).1⟩, (hφ s.1 s.2).2⟩
    · rintro ⟨t, ht, e1⟩
      have e1 : b j t = γ s.1 := e1
      have h1 := h.ioo ht.2 (by rw [e1]; exact (hX s.1 s.2).2)
      have h2 := (h.2.2.1 j t h1 j (φ s.1) (hφ s.1 s.2).1 (e1.trans (hφ s.1 s.2).2.symm)).2
      show φ s.1 ∈ C
      rw [← h2]; exact ht.1
  rw [this]; exact (cK j C hC).preimage cγ

/-- the case of an increasing parameter -/
theorem arc_mono {b0 : ℝ → T} (hb : ContinuousOn b0 (Icc (-1) 1)) {Y : Set T} (hY : ∀ t ∈ Ioo (-1 : ℝ) 1, b0 t ∉ Y) {α β : ℝ} (hab : α < β) {γ : ℝ → T} (hγ : ContinuousOn γ (Icc α β)) (h1 : γ α ∈ Y) (h2 : γ β ∈ Y)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ioo α β)) (hm : StrictMonoOn φ (Ioo α β)) (hφ' : ∀ s ∈ Ioo α β, φ s ∈ Ioo (-1 : ℝ) 1 ∧ b0 (φ s) = γ s) :
    ∃ ψ : ℝ → ℝ, ContinuousOn ψ (Icc α β) ∧ BijOn ψ (Icc α β) (Icc (-1) 1) ∧ ∀ s ∈ Icc α β, γ s = b0 (ψ s) := by
  have ne : (Ioo α β).Nonempty := nonempty_Ioo.2 hab
  have im : φ '' Ioo α β ⊆ Icc (-1) 1 := by rintro _ ⟨s, hs, rfl⟩; exact Ioo_subset_Icc_self (hφ' s hs).1
  have bb : BddBelow (φ '' Ioo α β) := bddBelow_Icc.mono im
  have ba : BddAbove (φ '' Ioo α β) := bddAbove_Icc.mono im
  have la := hm.monotoneOn.tendsto_nhdsWithin_Ioo_right ne bb
  have lb := hm.monotoneOn.tendsto_nhdsWithin_Ioo_left ne ba
  set La := sInf (φ '' Ioo α β)
  set Lb := sSup (φ '' Ioo α β)
  obtain ⟨c, hc⟩ := ne
  have ia : La ∈ Icc (-1 : ℝ) 1 := ⟨le_csInf ⟨_, c, hc, rfl⟩ (fun x hx => (im hx).1), (csInf_le bb ⟨c, hc, rfl⟩).trans (im ⟨c, hc, rfl⟩).2⟩
  have ib : Lb ∈ Icc (-1 : ℝ) 1 := ⟨(im ⟨c, hc, rfl⟩).1.trans (le_csSup ba ⟨c, hc, rfl⟩), csSup_le ⟨_, c, hc, rfl⟩ (fun x hx => (im hx).2)⟩
  have ga : b0 La = γ α := by
    have t1 : Tendsto (fun s => b0 (φ s)) (𝓝[>] α) (𝓝 (b0 La)) := by
      refine (hb La ia).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨la, ?_⟩)
      filter_upwards [Ioo_mem_nhdsGT hab] with s hs using im ⟨s, hs, rfl⟩
    have t2 : Tendsto (fun s => b0 (φ s)) (𝓝[>] α) (𝓝 (γ α)) := by
      refine ((hγ α ⟨le_rfl, hab.le⟩).tendsto.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self))).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hab] with s hs using (hφ' s hs).2.symm
    exact tendsto_nhds_unique t1 t2
  have gb : b0 Lb = γ β := by
    have t1 : Tendsto (fun s => b0 (φ s)) (𝓝[<] β) (𝓝 (b0 Lb)) := by
      refine (hb Lb ib).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨lb, ?_⟩)
      filter_upwards [Ioo_mem_nhdsLT hab] with s hs using im ⟨s, hs, rfl⟩
    have t2 : Tendsto (fun s => b0 (φ s)) (𝓝[<] β) (𝓝 (γ β)) := by
      refine ((hγ β ⟨hab.le, le_rfl⟩).tendsto.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hab) Ioo_subset_Icc_self))).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hab] with s hs using (hφ' s hs).2.symm
    exact tendsto_nhds_unique t1 t2
  have ea : La = -1 := by
    by_contra h
    refine hY La ⟨lt_of_le_of_ne ia.1 (Ne.symm h), (csInf_le bb ⟨c, hc, rfl⟩).trans_lt (hφ' c hc).1.2⟩ ?_
    rw [ga]; exact h1
  have eb : Lb = 1 := by
    by_contra h
    refine hY Lb ⟨(hφ' c hc).1.1.trans_le (le_csSup ba ⟨c, hc, rfl⟩), lt_of_le_of_ne ib.2 h⟩ ?_
    rw [gb]; exact h2
  let ψ := extendFrom (Ioo α β) φ
  have cψ : ContinuousOn ψ (Icc α β) := continuousOn_Icc_extendFrom_Ioo hφ la lb
  have e1 : ψ α = -1 := (eq_lim_at_left_extendFrom_Ioo hab la).trans ea
  have e2 : ψ β = 1 := (eq_lim_at_right_extendFrom_Ioo hab lb).trans eb
  have e3 : ∀ s ∈ Ioo α β, ψ s = φ s := fun s hs => extendFrom_extends hφ s hs
  have cs : ∀ s ∈ Icc α β, s = α ∨ s = β ∨ s ∈ Ioo α β := fun s hs => by
    rcases hs.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · rcases hs.2.eq_or_lt with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨h, h'⟩)
  refine ⟨ψ, cψ, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro s hs
    rcases cs s hs with rfl | rfl | h
    · rw [e1]; norm_num
    · rw [e2]; norm_num
    · rw [e3 s h]; exact Ioo_subset_Icc_self (hφ' s h).1
  · intro s hs s' hs' he
    rcases cs s hs with rfl | rfl | h <;> rcases cs s' hs' with rfl | rfl | h'
    · rfl
    · rw [e1, e2] at he; norm_num at he
    · rw [e1, e3 _ h'] at he; exact absurd he (hφ' _ h').1.1.ne
    · rw [e1, e2] at he; norm_num at he
    · rfl
    · rw [e2, e3 _ h'] at he; exact absurd he (hφ' _ h').1.2.ne'
    · rw [e1, e3 _ h] at he; exact absurd he (hφ' _ h).1.1.ne'
    · rw [e2, e3 _ h] at he; exact absurd he (hφ' _ h).1.2.ne
    · rw [e3 _ h, e3 _ h'] at he; exact hm.injOn h h' he
  · have := intermediate_value_Icc hab.le cψ
    rwa [e1, e2] at this
  · intro s hs
    rcases cs s hs with rfl | rfl | h
    · rw [e1, ← ea]; exact ga.symm
    · rw [e2, ← eb]; exact gb.symm
    · rw [e3 s h]; exact (hφ' s h).2.symm

/-- a piece of the curve between two vertices runs once through one edge -/
theorem Gr.arc (h : Gr X a b) {α β : ℝ} (hab : α < β) {γ : ℝ → T} (hγ : ContinuousOn γ (Icc α β)) (hi : InjOn γ (Ioo α β)) (h1 : γ α ∈ range a) (h2 : γ β ∈ range a) (hX : ∀ s ∈ Ioo α β, γ s ∈ X ∧ γ s ∉ range a) :
    ∃ (j : Fin e) (φ : ℝ → ℝ), ContinuousOn φ (Icc α β) ∧ BijOn φ (Icc α β) (Icc (-1) 1) ∧ ∀ s ∈ Icc α β, γ s = b j (φ s) := by
  obtain ⟨j, φ, c, hφ⟩ := h.edge isPreconnected_Ioo (nonempty_Ioo.2 hab) (hγ.mono Ioo_subset_Icc_self) hX
  have inj : InjOn φ (Ioo α β) := fun s hs s' hs' e => hi hs hs' (by rw [← (hφ s hs).2, ← (hφ s' hs').2, e])
  have hY : ∀ t ∈ Ioo (-1 : ℝ) 1, b j t ∉ range a := by rintro t ht ⟨i, hi⟩; exact h.2.2.2.1 i j t ht hi
  rcases c.strictMonoOn_of_injOn_Ioo hab inj with hm | hm
  · exact ⟨j, arc_mono (h.2.1 j) hY hab hγ h1 h2 c hm hφ⟩
  · obtain ⟨ψ, p1, p2, p3⟩ := arc_mono (b0 := fun t => b j (-t)) (Y := range a) (φ := fun s => -φ s)
      ((h.2.1 j).comp continuousOn_neg fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩) (fun t ht => hY _ ⟨by linarith [ht.2], by linarith [ht.1]⟩) hab hγ h1 h2 c.neg
      (fun s hs s' hs' l => neg_lt_neg (hm hs hs' l)) (fun s hs => ⟨⟨by linarith [(hφ s hs).1.2], by linarith [(hφ s hs).1.1]⟩, by simpa using (hφ s hs).2⟩)
    refine ⟨j, fun s => -ψ s, p1.neg, ⟨fun s hs => ?_, fun s hs s' hs' he => p2.2.1 hs hs' (neg_injective he), fun t ht => ?_⟩, p3⟩
    · have := p2.1 hs; exact ⟨by linarith [this.2], by linarith [this.1]⟩
    · obtain ⟨s, hs, e1⟩ := p2.2.2 (show -t ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      exact ⟨s, hs, by simp only [e1, neg_neg]⟩

/-- the points of a finite set in their order -/
theorem steps (Z : Set ℝ) (hZ : Z.Finite) {c : ℝ} (hc : 0 < c) (h0 : (0 : ℝ) ∈ Z) (h1 : c ∈ Z) (hb : Z ⊆ Icc 0 c) :
    ∃ (n : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t n = c ∧ ∀ k < n, t k < t (k + 1) ∧ t k ∈ Z ∧ t (k + 1) ∈ Z ∧ ∀ s ∈ Ioo (t k) (t (k + 1)), s ∉ Z := by
  classical
  let F := hZ.toFinset
  have mF : ∀ s, s ∈ F ↔ s ∈ Z := fun s => hZ.mem_toFinset
  have hne : F.Nonempty := ⟨0, (mF 0).2 h0⟩
  have hp : 0 < F.card := hne.card_pos
  let E := F.orderEmbOfFin rfl
  have mE : ∀ i, E i ∈ Z := fun i => (mF _).1 (F.orderEmbOfFin_mem rfl i)
  have sE : ∀ s ∈ Z, ∃ i, E i = s := fun s hs => by
    have : s ∈ range E := by rw [Finset.range_orderEmbOfFin]; exact (mF s).2 hs
    exact this
  let t : ℕ → ℝ := fun k => if h : k < F.card then E ⟨k, h⟩ else 0
  have tE : ∀ k (h : k < F.card), t k = E ⟨k, h⟩ := fun k h => by simp only [t, dif_pos h]
  refine ⟨F.card - 1, t, ?_, ?_, fun k hk => ?_⟩
  · rw [tE 0 hp]
    obtain ⟨i, hi⟩ := sE 0 h0
    refine le_antisymm ?_ (hb (mE _)).1
    rw [← hi]; exact E.monotone (Fin.mk_le_of_le_val (Nat.zero_le _))
  · rw [tE _ (by omega)]
    obtain ⟨i, hi⟩ := sE c h1
    refine le_antisymm (hb (mE _)).2 ?_
    rw [← hi]; exact E.monotone (Fin.le_def.2 (by have := i.2; simp only; omega))
  · rw [tE k (by omega), tE (k + 1) (by omega)]
    refine ⟨E.strictMono (Fin.lt_def.2 (Nat.lt_succ_self k)), mE _, mE _, fun s hs hsZ => ?_⟩
    obtain ⟨i, rfl⟩ := sE s hsZ
    have a1 := Fin.lt_def.1 (E.lt_iff_lt.1 hs.1)
    have a2 := Fin.lt_def.1 (E.lt_iff_lt.1 hs.2)
    simp only at a1 a2
    omega

/-- an injective loop in the graph meets a vertex -/
theorem Gr.vertex (h : Gr X a b) {c : ℝ} (hc : 0 < c) {γ : ℝ → T} (hγ : ContinuousOn γ (Icc 0 c)) (hi : InjOn γ (Ico 0 c)) (h0 : γ 0 = γ c) (hX : ∀ s ∈ Icc 0 c, γ s ∈ X) : ∃ s ∈ Ico 0 c, γ s ∈ range a := by
  by_contra hno
  push Not at hno
  have h2 : ∀ s ∈ Icc 0 c, γ s ∉ range a := fun s hs => by
    rcases hs.2.eq_or_lt with h' | h'
    · rw [h', ← h0]; exact hno 0 ⟨le_rfl, hc⟩
    · exact hno s ⟨hs.1, h'⟩
  obtain ⟨j, φ, cφ, hφ⟩ := h.edge isPreconnected_Icc ⟨0, le_rfl, hc.le⟩ hγ fun s hs => ⟨hX s hs, h2 s hs⟩
  have m0 : (0 : ℝ) ∈ Icc 0 c := ⟨le_rfl, hc.le⟩
  have mc : c ∈ Icc (0 : ℝ) c := ⟨hc.le, le_rfl⟩
  have mh : c / 2 ∈ Icc (0 : ℝ) c := ⟨by linarith, by linarith⟩
  have ee : φ 0 = φ c := (h.2.2.1 j _ (hφ 0 m0).1 j _ (hφ c mc).1 (by rw [(hφ 0 m0).2, (hφ c mc).2, h0])).2
  have inj : ∀ s ∈ Ico 0 c, ∀ s' ∈ Ico 0 c, φ s = φ s' → s = s' := fun s hs s' hs' e => hi hs hs' (by rw [← (hφ s (Ico_subset_Icc_self hs)).2, ← (hφ s' (Ico_subset_Icc_self hs')).2, e])
  have ne : φ 0 ≠ φ (c / 2) := fun e => by have := inj 0 ⟨le_rfl, hc⟩ (c / 2) ⟨by linarith, by linarith⟩ e; linarith
  set w := (φ 0 + φ (c / 2)) / 2 with hw
  have w1 : w ∈ uIcc (φ 0) (φ (c / 2)) := by
    rw [mem_uIcc]; rcases le_total (φ 0) (φ (c / 2)) with l | l
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  have w2 : w ∈ uIcc (φ (c / 2)) (φ c) := by rw [← ee, uIcc_comm]; exact w1
  obtain ⟨s, hs, e1⟩ := intermediate_value_uIcc (cφ.mono (by rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ c / 2)]; exact Icc_subset_Icc le_rfl (by linarith))) w1
  obtain ⟨s', hs', e2⟩ := intermediate_value_uIcc (cφ.mono (by rw [uIcc_of_le (by linarith : c / 2 ≤ c)]; exact Icc_subset_Icc (by linarith) le_rfl)) w2
  rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ c / 2)] at hs
  rw [uIcc_of_le (by linarith : c / 2 ≤ c)] at hs'
  have n1 : s' ≠ c := fun e => ne (by rw [e, ← ee, hw] at e2; linarith)
  have n2 : s ≠ c / 2 := fun e => ne (by rw [e, hw] at e1; linarith)
  have := inj s ⟨hs.1, by linarith [hs.2]⟩ s' ⟨by linarith [hs'.1], lt_of_le_of_ne hs'.2 n1⟩ (e1.trans e2.symm)
  exact n2 (le_antisymm hs.2 (by rw [this]; exact hs'.1))

/-- **an injective loop that starts at a vertex is a closed walk** -/
theorem Gr.walk (h : Gr X a b) {c : ℝ} (hc : 0 < c) {γ : ℝ → T} (hγ : ContinuousOn γ (Icc 0 c)) (hi : InjOn γ (Ico 0 c)) (h0 : γ 0 = γ c) (hv : γ 0 ∈ range a) (hX : ∀ s ∈ Icc 0 c, γ s ∈ X) :
    ∃ (n : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t n = c ∧ ∀ k < n, t k < t (k + 1) ∧
      ∃ (j : Fin e) (φ : ℝ → ℝ), ContinuousOn φ (Icc (t k) (t (k + 1))) ∧ BijOn φ (Icc (t k) (t (k + 1))) (Icc (-1) 1) ∧ ∀ s ∈ Icc (t k) (t (k + 1)), γ s = b j (φ s) := by
  let Z : Set ℝ := {s | s ∈ Icc 0 c ∧ γ s ∈ range a}
  have fZ : Z.Finite := by
    have f1 : {s | s ∈ Ico 0 c ∧ γ s ∈ range a}.Finite := Set.Finite.of_finite_image ((Set.finite_range a).subset (by rintro _ ⟨s, hs, rfl⟩; exact hs.2)) (fun s (hs : s ∈ Ico 0 c ∧ γ s ∈ range a) s' (hs' : s' ∈ Ico 0 c ∧ γ s' ∈ range a) e => hi hs.1 hs'.1 e)
    refine (f1.union (Set.finite_singleton c)).subset fun s hs => ?_
    rcases hs.1.2.eq_or_lt with h' | h'
    · exact Or.inr h'
    · exact Or.inl ⟨⟨hs.1.1, h'⟩, hs.2⟩
  obtain ⟨n, t, t0, tn, ht⟩ := steps Z fZ hc (show (0 : ℝ) ∈ Icc 0 c ∧ γ 0 ∈ range a from ⟨⟨le_rfl, hc.le⟩, hv⟩) (show c ∈ Icc 0 c ∧ γ c ∈ range a from ⟨⟨hc.le, le_rfl⟩, by rw [← h0]; exact hv⟩) fun s hs => hs.1
  refine ⟨n, t, t0, tn, fun k hk => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := ht k hk
  refine ⟨h1, ?_⟩
  have sub : Icc (t k) (t (k + 1)) ⊆ Icc 0 c := Icc_subset_Icc h2.1.1 h3.1.2
  exact h.arc h1 (hγ.mono sub) (hi.mono (show Ioo (t k) (t (k + 1)) ⊆ Ico 0 c from fun s hs => ⟨h2.1.1.trans hs.1.le, hs.2.trans_le h3.1.2⟩)) h2.2 h3.2
    fun s hs => ⟨hX s (sub (Ioo_subset_Icc_self hs)), fun h' => h4 s hs ⟨sub (Ioo_subset_Icc_self hs), h'⟩⟩
end DISCTOP
end
#print axioms DISCTOP.Gr.walk
#print axioms DISCTOP.Gr.vertex
