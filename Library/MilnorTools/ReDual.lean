/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ConeClosed

@[expose] public section

/-!
# The flat charts of a pair of linked fans

HAND PROOF. `P` is an abstract pair of linked fans (`PM`), `G` and `H` are the matrices of a linked pair `(A, B)`, inverse to each other, and `ψ`, `φ` are the coordinates of a point `z`.
1. (`psi_re`, `im_eq`) `Re Q_(B) = H ψ` and `Im Q^A = G φ`. As `G H = 1`, `ψ = G (Re Q_(B))`.
2. (`g_uniq`, `g_flip`) `G` is the only right inverse of `H`. If a new vertex `q` replaces `a` in `A` and the column of `q` in `H` is `-H_a + ∑ c_e H_e`, then the matrix with the row `-G_a` at `q` and the rows `G_e + c_e G_a` is a right inverse of the new `H`. So it is the new `G`.
3. (`change`) At a point with `ψ_a = 0` the pair `(A', B)` is at `z` too, and step 2 gives the change of the chart.
4. (`loc_ex`, `both`, `row_at`) The local fan at `A` is complete and simplicial. So each vector `q` is `G φ` for one `φ ≥ 0` that depends continuously on `q`. A small change of `q` at the place `a` and a limit argument over the finitely many facets give, at a point with `Im Q_a = 0`, linked facets with each of the two signs of the row `a`.
5. (`chain`) Two facets at one point are joined by steps as in step 3. This follows from the connectedness of the pairs at a point (`PM.gal`), by induction on the length of the path.
6. (`chart`) By step 4 the map `z ↦ (ψ_a + i Im Q_a)_a` from the union of the cones with the first facet `A` to `(ℝ_≥0 + iℝ)^A` has a continuous inverse. So it is a homeomorphism.
7. (`tau_iff`, `Stc_eq`, `QU_eq`, `QL_eq`, `flat2`) The fan of level `m` of a finite irreducible Coxeter group is such a pair `P`. The definitions with sums over all vertices agree with those of the model, because the coordinates off the facet are `0`. So steps 1 to 6 give `FLAT2` for it; the second family is the first one for the dual pair, with the two parts exchanged.

FIDELITY. This is a support file. It states no printed result.
-/

namespace FLATCHARTS

open F1

set_option linter.unusedSectionVars false

namespace PM

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] (P : PM X E)

/-- all vertices -/
def V : Finset X := P.F.biUnion id

variable {P}

theorem sub_V {A : Finset X} (hA : A ∈ P.F) : A ⊆ P.V := fun _ ha => Finset.mem_biUnion.2 ⟨A, hA, ha⟩

theorem sum_V {A : Finset X} (hA : A ∈ P.F) {M : Type} [AddCommMonoid M] {f : X → M} (h : ∀ i, i ∉ A → f i = 0) : ∑ b ∈ P.V, f b = ∑ b ∈ A, f b :=
  (Finset.sum_subset (sub_V hA) fun i _ hi => h i hi).symm

variable (P)

/-- `Im Q^A(z)_a = (G φ)_a` -/
def im (A : Finset X) (z : E) (a : X) : ℝ := ∑ b ∈ P.V, P.g A a b * P.phi z b

/-- `Re Q_(B)(z)_b = (H ψ)_b` -/
def re (B : Finset X) (z : E) (b : X) : ℝ := ∑ a ∈ P.V, P.h B b a * P.psi z a

variable {P}

theorem im_eq {z : E} {A B : Finset X} (h : P.At z A B) (A' : Finset X) (a : X) : P.im A' z a = ∑ b ∈ B, P.g A' a b * P.phi z b :=
  sum_V (P.lkF h.1).2 fun i hi => by rw [h.2.2 i hi, mul_zero]

theorem re_eq {z : E} {A B : Finset X} (h : P.At z A B) (B' : Finset X) (b : X) : P.re B' z b = ∑ a ∈ A, P.h B' b a * P.psi z a :=
  sum_V (P.lkF h.1).1 fun i hi => by rw [h.2.1 i hi, mul_zero]

theorem re_dual (B : Finset X) (z : E) (b : X) : P.dual.im B z b = P.re B z b := rfl

/-- (2.1): `ψ = G (Re Q_(B))`, `Im Q^A = G φ` -/
theorem psi_re {z : E} {A B : Finset X} (h : P.At z A B) {a : X} (ha : a ∈ A) : P.psi z a = ∑ b ∈ B, P.g A a b * P.re B z b := by
  have e : ∀ b ∈ B, P.g A a b * P.re B z b = ∑ a' ∈ A, P.g A a b * P.h B b a' * P.psi z a' := fun b _ => by
    rw [re_eq h, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  have e2 : ∀ a' ∈ A, ∑ b ∈ B, P.g A a b * P.h B b a' * P.psi z a' = (if a = a' then 1 else 0) * P.psi z a' := fun a' ha' => by
    rw [← Finset.sum_mul, P.GH h.1 a ha a' ha']
  rw [Finset.sum_congr rfl e2]
  simp [ha]

/-- a right inverse of `H` is `G` -/
theorem g_uniq {A B : Finset X} (h : P.lk A B) (x : X → X → ℝ) (hx : ∀ b ∈ B, ∀ b' ∈ B, ∑ a ∈ A, P.h B b a * x a b' = if b = b' then 1 else 0) :
    ∀ a ∈ A, ∀ b ∈ B, P.g A a b = x a b := by
  intro a ha b' hb'
  have e1 : ∑ b ∈ B, P.g A a b * ∑ a' ∈ A, P.h B b a' * x a' b' = P.g A a b' := by
    rw [Finset.sum_congr rfl fun b hb => by rw [hx b hb b' hb']]
    simp [hb']
  have e2 : ∑ b ∈ B, P.g A a b * ∑ a' ∈ A, P.h B b a' * x a' b' = x a b' := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    rw [Finset.sum_congr rfl fun a' ha' => by rw [P.GH h a ha a' ha']]
    simp [ha]
  rw [← e1, e2]

/-- (1.3) for the matrices -/
theorem g_flip {A B : Finset X} {a q : X} {c : X → ℝ} (h : P.lk A B) (ha : a ∈ A) (hq : q ∉ A) (h' : P.lk (insert q (A.erase a)) B)
    (hc : ∀ b ∈ B, P.h B b q = -P.h B b a + ∑ e ∈ A.erase a, c e * P.h B b e) :
    ∀ b ∈ B, P.g (insert q (A.erase a)) q b = -P.g A a b ∧ ∀ e ∈ A.erase a, P.g (insert q (A.erase a)) e b = P.g A e b + c e * P.g A a b := by
  have hqe : q ∉ A.erase a := fun h => hq (Finset.mem_of_mem_erase h)
  have key := g_uniq h' (fun e b => if e = q then -P.g A a b else P.g A e b + c e * P.g A a b) (fun b hb b' hb' => by
    rw [Finset.sum_insert hqe, if_pos rfl, Finset.sum_congr rfl fun e he => by rw [if_neg fun h : e = q => hqe (h ▸ he)], hc b hb, ← P.HG h b hb b' hb', ← Finset.add_sum_erase A _ ha]
    simp only [mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_mul]
    have : ∑ i ∈ A.erase a, P.h B b i * (c i * P.g A a b') = -∑ i ∈ A.erase a, c i * P.h B b i * -P.g A a b' := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; ring)
  intro b hb
  refine ⟨?_, fun e he => ?_⟩
  · rw [key q (Finset.mem_insert_self _ _) b hb, if_pos rfl]
  · rw [key e (Finset.mem_insert_of_mem he) b hb, if_neg fun h : e = q => hqe (h ▸ he)]

/-- **2.2, (2.2)**: the change of the chart -/
theorem change {z : E} {A B : Finset X} {a q : X} {c : X → ℝ} (h : P.At z A B) (ha : a ∈ A) (h0 : P.psi z a = 0) (hq : q ∉ A) (h' : P.lk (insert q (A.erase a)) B)
    (hc : ∀ b ∈ B, P.h B b q = -P.h B b a + ∑ e ∈ A.erase a, c e * P.h B b e) :
    P.At z (insert q (A.erase a)) B ∧ P.psi z q = 0 ∧ P.im (insert q (A.erase a)) z q = -P.im A z a ∧
      ∀ e ∈ A.erase a, P.im (insert q (A.erase a)) z e = P.im A z e + c e * P.im A z a := by
  have k := g_flip h.1 ha hq h' hc
  have at' : P.At z (insert q (A.erase a)) B := ⟨h', fun i hi => by
    by_cases e : i = a
    · rw [e, h0]
    · exact h.2.1 i fun hA => hi (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨e, hA⟩)), h.2.2⟩
  refine ⟨at', h.2.1 q hq, ?_, fun e he => ?_⟩
  · rw [im_eq h, im_eq h, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b hb => by rw [(k b hb).1]; ring
  · rw [im_eq h, im_eq h, im_eq h, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b hb => by rw [(k b hb).2 e he]; ring

section Loc

/-- the inverse of `φ ↦ G φ`: the coordinates in the local fan at `A` -/
theorem loc_ex {A : Finset X} (hA : A ∈ P.F) : ∃ κ : (A → ℝ) → X → ℝ, (∀ i, Continuous fun q => κ q i) ∧ (∀ q, (∀ i, 0 ≤ κ q i) ∧ ∃ B, P.lk A B ∧ (∀ i, i ∉ B → κ q i = 0) ∧ ∀ a : A, q a = ∑ b ∈ B, P.g A a b * κ q b) ∧
    ∀ q B (p : X → ℝ), P.lk A B → (∀ i, 0 ≤ p i) → (∀ i, i ∉ B → p i = 0) → (∀ a : A, q a = ∑ b ∈ B, P.g A a b * p b) → κ q = p := by
  have hF := local_fan hA
  obtain ⟨κ, h1, h2⟩ := coord_ex hF
  have ev : ∀ (B : Finset X) (p : X → ℝ) (q : A → ℝ), q = ∑ b ∈ B, p b • P.rA A b ↔ ∀ a : A, q a = ∑ b ∈ B, P.g A a b * p b := fun B p q => by
    rw [funext_iff]
    refine forall_congr' fun a => ?_
    rw [Finset.sum_apply]
    refine Eq.congr_right (Finset.sum_congr rfl fun b _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
  refine ⟨κ, h1, fun q => ?_, fun q B p h h0 hB e => ?_⟩
  · obtain ⟨h0, c, hc, h3, e⟩ := h2 q
    exact ⟨h0, c, fac_FA.1 hc, h3, (ev _ _ _).1 e⟩
  · obtain ⟨h0', c, hc, h3, e'⟩ := h2 q
    exact uniq hF (fmem hc) (fmem (fac_FA.2 h)) h0' h0 h3 hB (e'.symm.trans ((ev _ _ _).2 e))

open Filter Topology in
theorem freq {α β : Type} {l : Filter α} [l.NeBot] {S : Finset β} {p : β → α → Prop} (h : ∀ a, ∃ b ∈ S, p b a) : ∃ b ∈ S, ∃ᶠ a in l, p b a := by
  by_contra hn
  push Not at hn
  have h1 : ∀ᶠ a in l, ∀ b ∈ S, ¬ p b a := (Filter.eventually_all_finset S).2 hn
  obtain ⟨a, ha⟩ := h1.exists
  obtain ⟨b, hb, hp⟩ := h a
  exact ha b hb hp

open Filter Topology in
/-- if the imaginary part is `0` at `a`, both signs of the row `a` occur at `z` -/
theorem both {z : E} {A B : Finset X} {a : X} (h : P.At z A B) (ha : a ∈ A) (h0 : P.im A z a = 0) (s : Bool) :
    ∃ B', P.At z A B' ∧ ∀ b ∈ B', 0 ≤ bsg s * P.g A a b := by
  obtain ⟨κ, k1, k2, k3⟩ := loc_ex (P.lkF h.1).1
  let q : ℝ → A → ℝ := fun ε a' => P.im A z a' + ε * if a' = ⟨a, ha⟩ then bsg s else 0
  have hq0 : κ (q 0) = P.phi z := k3 _ B _ h.1 (P.phi0 z) h.2.2 fun a' => by simp only [q, zero_mul, add_zero]; exact im_eq h A a'
  have hcq : Continuous q := continuous_pi fun a' => by fun_prop
  obtain ⟨B', hB', hf⟩ := freq (l := 𝓝[>] (0:ℝ)) (S := P.F) (p := fun B' ε => P.lk A B' ∧ (∀ i, i ∉ B' → κ (q ε) i = 0) ∧ ∀ a' : A, q ε a' = ∑ b ∈ B', P.g A a' b * κ (q ε) b)
    fun ε => by obtain ⟨-, B', h1, h2, h3⟩ := k2 (q ε); exact ⟨B', (P.lkF h1).2, h1, h2, h3⟩
  have hl := hf.exists.choose_spec.1
  refine ⟨B', ⟨hl, h.2.1, fun i hi => ?_⟩, ?_⟩
  · have ht : Tendsto (fun ε => κ (q ε) i) (𝓝[>] (0:ℝ)) (𝓝 (κ (q 0) i)) := (((k1 i).comp hcq).tendsto 0).mono_left nhdsWithin_le_nhds
    have := (isClosed_singleton (x := (0:ℝ))).mem_of_frequently_of_tendsto (hf.mono fun ε hε => hε.2.1 i hi) ht
    rw [hq0] at this; exact this
  · obtain ⟨ε, ⟨-, -, h3⟩, h4⟩ := (hf.and_eventually self_mem_nhdsWithin).exists
    have h5 := h3 ⟨a, ha⟩
    simp only [q, h0, zero_add, if_true] at h5
    have h6 := (k2 (q ε)).1
    have h4' : 0 < ε := h4
    rcases P.rg hl a ha with h7 | h7
    · intro b hb
      cases s
      · exfalso
        have := Finset.sum_nonneg fun b hb => mul_nonneg (h7 b hb) (h6 b)
        rw [← h5] at this; simp only [bsg] at this; norm_num at this; linarith
      · simpa [bsg] using h7 b hb
    · intro b hb
      cases s
      · simpa [bsg] using h7 b hb
      · exfalso
        have := Finset.sum_nonpos fun b hb => mul_nonpos_of_nonpos_of_nonneg (h7 b hb) (h6 b)
        rw [← h5] at this; simp only [bsg] at this; norm_num at this; linarith

/-- a pair at `z` with the sign `s` of the row `a`, if the imaginary part has this sign or is `0` -/
theorem row_at {z : E} {A B : Finset X} {a : X} (h : P.At z A B) (ha : a ∈ A) (s : Bool) (hs : 0 ≤ bsg s * P.im A z a) : ∃ B', P.At z A B' ∧ ∀ b ∈ B', 0 ≤ bsg s * P.g A a b := by
  by_cases h0 : P.im A z a = 0
  · exact both h ha h0 s
  · refine ⟨B, h, ?_⟩
    obtain ⟨s', hs'⟩ := rgs h.1 ha
    have h1 : 0 ≤ bsg s' * P.im A z a := by
      rw [im_eq h, Finset.mul_sum]; exact Finset.sum_nonneg fun b hb => by rw [← mul_assoc]; exact mul_nonneg (hs' b hb) (P.phi0 z b)
    have : s = s' := by
      by_contra hn
      have e : bsg s' = -bsg s := by cases s <;> cases s' <;> simp_all [bsg]
      rw [e, neg_mul] at h1
      have h2 : bsg s * P.im A z a = 0 := le_antisymm (by linarith) hs
      rcases mul_eq_zero.1 h2 with h3 | h3
      · cases s <;> simp [bsg] at h3
      · exact h0 h3
    rw [this]; exact hs'

end Loc

/-- a change of the first facet at `z` -/
def St1 (P : PM X E) (z : E) (A A' : Finset X) : Prop := ∃ B a, P.At z A B ∧ P.At z A' B ∧ a ∈ A ∧ P.psi z a = 0 ∧ A' ≠ A ∧ A.erase a ⊆ A'

theorem step_of {z : E} {A A' B : Finset X} (h : P.At z A B) (h' : P.At z A' B) (hc : (A ∩ A').card + 1 = A.card) : P.St1 z A A' := by
  have h1 : (A \ A').card = 1 := by have := Finset.card_sdiff_add_card_inter A A'; omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
  have h2 : a ∈ A \ A' := ha ▸ Finset.mem_singleton_self a
  obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 h2
  refine ⟨B, a, h, h', h3, h'.2.1 a h4, fun e => h4 (e ▸ h3), fun x hx => ?_⟩
  obtain ⟨h5, h6⟩ := Finset.mem_erase.1 hx
  by_contra hn
  exact h5 (Finset.mem_singleton.1 (ha ▸ Finset.mem_sdiff.2 ⟨h6, hn⟩))

/-- (2.3): two facets at `z` are joined by changes (2.2) at `z` -/
theorem chain {z : E} {A B A' B' : Finset X} (h : P.At z A B) (h' : P.At z A' B') : Relation.ReflTransGen (P.St1 z) A A' := by
  have key := P.gal z h.1 h.2.1 h.2.2 h'.1 h'.2.1 h'.2.2
  suffices ∀ Q : Finset X × Finset X, Relation.ReflTransGen _ (A, B) Q → Relation.ReflTransGen (P.St1 z) A Q.1 from this _ key
  intro Q hQ
  induction hQ with
  | refl => exact .refl
  | @tail Q R _ h1 ih =>
    obtain ⟨h2, h3, h4⟩ := h1
    rcases h4 with ⟨e, -⟩ | ⟨e, h5⟩
    · rw [← e]; exact ih
    · exact ih.tail (step_of (B := Q.2) h2 (e ▸ h3) h5)

section Hom

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- the chart at `A` as a function on `E` -/
noncomputable def QA (P : PM X E) (A : Finset X) (z : E) (a : X) : ℂ := P.psi z a + Complex.I * P.im A z a

/-- the union of the cones of the pairs with first member `A` -/
def St (P : PM X E) (A : Finset X) : Set E := {z | ∃ B, P.At z A B}

/-- **2.1**: the chart at `A` is a homeomorphism onto `(ℝ_≥0 + iℝ)^A` -/
theorem chart (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i) {A : Finset X} (hA : A ∈ P.F) :
    ∃ e : P.St A ≃ₜ {q : A → ℂ | ∀ a, 0 ≤ (q a).re}, ∀ z a, (e z).1 a = P.psi z a + Complex.I * P.im A z a := by
  classical
  obtain ⟨κ, k1, k2, k3⟩ := loc_ex hA
  let p : (A → ℂ) → X → ℝ := fun q a => if h : a ∈ A then (q ⟨a, h⟩).re else 0
  let w : (A → ℂ) → A → ℝ := fun q a => (q a).im
  let inv : (A → ℂ) → E := fun q => ∑ a ∈ P.V, p q a • P.r1 a + ∑ b ∈ P.V, κ (w q) b • P.r2 b
  have hp : ∀ q a, a ∉ A → p q a = 0 := fun q a h => dif_neg h
  have hinv : ∀ q : A → ℂ, (∀ a, 0 ≤ (q a).re) → P.psi (inv q) = p q ∧ P.phi (inv q) = κ (w q) ∧ ∃ B, P.lk A B ∧ (∀ i, i ∉ B → κ (w q) i = 0) ∧ ∀ a : A, w q a = ∑ b ∈ B, P.g A a b * κ (w q) b := by
    intro q hq
    obtain ⟨h0, B, h1, h2, h3⟩ := k2 (w q)
    have := P.uni h1 (p q) (κ (w q)) (fun i => by simp only [p]; split_ifs with h; exacts [hq _, le_rfl]) h0 (hp q) h2 (inv q) (by
      simp only [inv]
      rw [sum_V hA fun i hi => by rw [hp q i hi, zero_smul], sum_V (P.lkF h1).2 fun i hi => by rw [h2 i hi, zero_smul]])
    exact ⟨this.1, this.2, B, h1, h2, h3⟩
  have hat : ∀ q : A → ℂ, (∀ a, 0 ≤ (q a).re) → ∃ B, P.At (inv q) A B := fun q hq => by
    obtain ⟨h1, h2, B, h3, h4, -⟩ := hinv q hq
    exact ⟨B, h3, by rw [h1]; exact hp q, by rw [h2]; exact h4⟩
  have cim : ∀ a, Continuous fun z => P.im A z a := fun a => by
    unfold im; exact continuous_finsetSum _ fun b _ => continuous_const.mul (c2 b)
  refine ⟨{
    toFun := fun z => ⟨fun a => P.psi z a + Complex.I * P.im A z a, fun a => by simpa using P.psi0 z a⟩
    invFun := fun q => ⟨inv q.1, hat q.1 q.2⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun z a => rfl⟩
  · rintro ⟨z, B, h⟩
    refine Subtype.ext ?_
    set q : A → ℂ := fun a => P.psi z a + Complex.I * P.im A z a with hq
    have e1 : p q = P.psi z := by
      funext i; simp only [p]
      split_ifs with hi
      · simp [hq]
      · exact (h.2.1 i hi).symm
    have e2 : κ (w q) = P.phi z := k3 _ B _ h.1 (P.phi0 z) h.2.2 fun a => by
      rw [← im_eq h]; simp [w, hq]
    show inv q = z
    simp only [inv]
    rw [e1, e2, sum_V hA fun i hi => by rw [h.2.1 i hi, zero_smul], sum_V (P.lkF h.1).2 fun i hi => by rw [h.2.2 i hi, zero_smul]]
    exact h.eq.symm
  · rintro ⟨q, hq⟩
    refine Subtype.ext (funext fun a => ?_)
    obtain ⟨h1, h2, B, h3, h4, h5⟩ := hinv q hq
    have hz : P.At (inv q) A B := ⟨h3, by rw [h1]; exact hp q, by rw [h2]; exact h4⟩
    show (P.psi (inv q) a : ℂ) + Complex.I * P.im A (inv q) a = q a
    have e1 : P.psi (inv q) a = (q a).re := by rw [h1]; simp only [p]; rw [dif_pos a.2]
    have e2 : P.im A (inv q) a = (q a).im := by rw [im_eq hz, h2]; exact (h5 a).symm
    rw [e1, e2, mul_comm]; exact Complex.re_add_im _
  · refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    exact ((Complex.continuous_ofReal.comp (c1 a)).add (continuous_const.mul (Complex.continuous_ofReal.comp (cim a)))).comp continuous_subtype_val
  · refine Continuous.subtype_mk ?_ _
    have cw : Continuous w := continuous_pi fun a => Complex.continuous_im.comp (continuous_apply a)
    have cp : ∀ i, Continuous fun q => p q i := fun i => by
      by_cases h : i ∈ A
      · simp only [p, dif_pos h]; exact Complex.continuous_re.comp (continuous_apply _)
      · simp only [p, dif_neg h]; exact continuous_const
    have : Continuous inv := (continuous_finsetSum _ fun a _ => (cp a).smul continuous_const).add (continuous_finsetSum _ fun b _ => ((k1 b).comp cw).smul continuous_const)
    exact this.comp continuous_subtype_val

end Hom

end PM

end FLATCHARTS

namespace FLATCHARTS

open F1 F16 FUSSPL VIII11M

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

section Defs2

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `St(A)`: the union of the cones `cone(A, A')` over the facets `A'` linked with `A`; "`A` is at `z`" is `z ∈ Stc χ st m A` -/
def Stc (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) : Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
  {z | ∃ A', LK χ st m A A' ∧ z ∈ tau χ m (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) A'}

/-- `St'(A')`: the union of the cones `cone(A, A')` over the facets `A` linked with `A'` -/
def Std (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) : Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
  {z | ∃ A, LK χ st m A A' ∧ z ∈ tau χ m (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) A'}

/-- `Q^A(z)_a = ψ_a(z) + i ∑_b G_ab φ_b(z)`; the sum is over all vertices `b`, and `φ(z)` has a finite support -/
noncomputable def QU (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (z : (B →₀ ℝ) × (B →₀ ℝ)) (a : Set ((ℤ × B) × (B →₀ ℝ))) : ℂ :=
  psiV χ st m z a + Complex.I * (∑ᶠ b, gV χ st m (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) a b * phiV χ st m z b : ℝ)

/-- `Q_(A')(z)_b = ∑_a H_ba ψ_a(z) + i φ_b(z)` -/
noncomputable def QL (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (z : (B →₀ ℝ) × (B →₀ ℝ)) (b : Set ((ℤ × B) × (B →₀ ℝ))) : ℂ :=
  (∑ᶠ a, hV χ st m (A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) b a * psiV χ st m z a : ℝ) + Complex.I * phiV χ st m z b

end Defs2

section Lem2

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

attribute [local instance] FUSSRED.Cop.linearOrder in
include hM hst hm2 in
theorem tau_iff {A A' : Finset Cl} (h : LK χ st m A A') (z : V × V) : z ∈ tau χ m (A : Set Cl) A' ↔ (MP hM χ hm2 hst).At z A A' := by
  classical
  have e : (tau χ m (A : Set Cl) A' : Set (V × V)) = F75.coneOf (rj (rv χ m false) (rv χ m true)) (pr A A') := by
    rw [VIII11J.coneOf_cone]
    unfold tau VIII11J.cone
    congr 2
    ext x; constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨⟨false, v⟩, Finset.mem_coe.2 (mem_pr.2 (Or.inl ⟨rfl, hv⟩)), rfl⟩
      · exact ⟨⟨true, v⟩, Finset.mem_coe.2 (mem_pr.2 (Or.inr ⟨rfl, hv⟩)), rfl⟩
    · rintro ⟨⟨b, v⟩, hj, rfl⟩
      rcases mem_pr.1 (Finset.mem_coe.1 hj) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain rfl : b = false := h1
        exact Or.inl ⟨v, h2, rfl⟩
      · obtain rfl : b = true := h1
        exact Or.inr ⟨v, h2, rfl⟩
  rw [← SetLike.mem_coe, e]
  constructor
  · rintro ⟨p, hp, hz⟩
    rw [sum_pr] at hz
    have hp1 : ∀ a ∈ A, 0 ≤ p ⟨false, a⟩ := fun a ha => hp _ (mem_pr.2 (Or.inl ⟨rfl, ha⟩))
    have hp2 : ∀ a ∈ A', 0 ≤ p ⟨true, a⟩ := fun a ha => hp _ (mem_pr.2 (Or.inr ⟨rfl, ha⟩))
    have hu := (MP hM χ hm2 hst).uni h (fun a => if a ∈ A then p ⟨false, a⟩ else 0) (fun a => if a ∈ A' then p ⟨true, a⟩ else 0)
      (fun a => by split_ifs with h1; exacts [hp1 a h1, le_rfl]) (fun a => by split_ifs with h1; exacts [hp2 a h1, le_rfl])
      (fun a h1 => if_neg h1) (fun a h1 => if_neg h1) z (by
        refine hz.trans ?_
        congr 1
        · exact Finset.sum_congr rfl fun a ha => by rw [if_pos ha]; rfl
        · exact Finset.sum_congr rfl fun a ha => by rw [if_pos ha]; rfl)
    refine ⟨h, fun i hi => ?_, fun i hi => ?_⟩
    · rw [hu.1]; exact if_neg hi
    · rw [hu.2]; exact if_neg hi
  · intro hz
    refine ⟨fun j => if j.cp then phiV χ st m z j.vx else psiV χ st m z j.vx, fun j _ => ?_, ?_⟩
    · beta_reduce
      split_ifs
      · exact (MP hM χ hm2 hst).phi0 z _
      · exact (MP hM χ hm2 hst).psi0 z _
    · rw [sum_pr]; exact hz.eq

include hM hst hm2 in
theorem Stc_eq (A : Finset Cl) : Stc χ st m A = (MP hM χ hm2 hst).St A := by
  ext z
  exact ⟨fun ⟨A', h, h1⟩ => ⟨A', (tau_iff hM χ hm2 hst h z).1 h1⟩, fun ⟨A', h⟩ => ⟨A', h.1, (tau_iff hM χ hm2 hst h.1 z).2 h⟩⟩

include hM hst hm2 in
theorem Std_eq (A : Finset Cl) : Std χ st m A = (MP hM χ hm2 hst).dual.St A := by
  ext z
  exact ⟨fun ⟨A', h, h1⟩ => ⟨A', (PM.At_dual _).2 ((tau_iff hM χ hm2 hst h z).1 h1)⟩, fun ⟨A', h⟩ => ⟨A', ((PM.At_dual _).1 h).1, (tau_iff hM χ hm2 hst ((PM.At_dual _).1 h).1 z).2 ((PM.At_dual _).1 h)⟩⟩

include hM hst hm2 in
theorem fsum_V {f : Cl → ℝ} {S : Finset Cl} (hS : S ∈ (MP hM χ hm2 hst).F) (hf : ∀ i, i ∉ S → f i = 0) : ∑ᶠ b, f b = ∑ b ∈ (MP hM χ hm2 hst).V, f b :=
  finsum_eq_sum_of_support_subset _ fun i hi => Finset.mem_coe.2 (PM.sub_V hS (by by_contra h; exact hi (hf i h)))

include hM hst hm2 in
theorem QU_eq (A : Finset Cl) (z : V × V) (a : Cl) : QU χ st m A z a = (MP hM χ hm2 hst).QA A z a := by
  obtain ⟨A0, B0, h⟩ := (MP hM χ hm2 hst).at_ex z
  unfold QU PM.QA PM.im
  rw [fsum_V hM χ hm2 hst ((MP hM χ hm2 hst).lkF h.1).2 fun i hi => by rw [show phiV χ st m z i = 0 from h.2.2 i hi, mul_zero]]
  rfl

include hM hst hm2 in
theorem QL_eq (A : Finset Cl) (z : V × V) (b : Cl) : QL χ st m A z b = ((MP hM χ hm2 hst).re A z b : ℝ) + Complex.I * ((MP hM χ hm2 hst).phi z b : ℝ) := by
  obtain ⟨A0, B0, h⟩ := (MP hM χ hm2 hst).at_ex z
  unfold QL PM.re
  rw [fsum_V hM χ hm2 hst ((MP hM χ hm2 hst).lkF h.1).1 fun i hi => by rw [show psiV χ st m z i = 0 from h.2.1 i hi, mul_zero]]
  rfl

end Lem2

section Stmt2

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}

attribute [local instance] vtop

/-- **2.1**, the charts -/
def FLAT2 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Prop :=
  (∀ z, IsCrd χ st m z (psiV χ st m z) (phiV χ st m z) ∧ ∀ p q, IsCrd χ st m z p q → p = psiV χ st m z ∧ q = phiV χ st m z) ∧
  (∀ v, Continuous (fun z => psiV χ st m z v) ∧ Continuous (fun z => phiV χ st m z v)) ∧
  (∀ A A' : Finset (Set ((ℤ × B) × (B →₀ ℝ))), LK χ st m A A' → ∀ z ∈ tau χ m (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) A',
    (∀ v, v ∉ A → psiV χ st m z v = 0) ∧ (∀ v, v ∉ A' → phiV χ st m z v = 0) ∧ z = ∑ a ∈ A, psiV χ st m z a • rv χ m false a + ∑ b ∈ A', phiV χ st m z b • rv χ m true b ∧
    (∀ a ∈ A, QU χ st m A z a = psiV χ st m z a + Complex.I * ∑ b ∈ A', (gV χ st m (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) a b : ℂ) * phiV χ st m z b) ∧
    (∀ b ∈ A', QL χ st m A' z b = ∑ a ∈ A, (hV χ st m (A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) b a : ℂ) * psiV χ st m z a + Complex.I * phiV χ st m z b) ∧
    ∀ a ∈ A, QU χ st m A z a = ∑ b ∈ A', (gV χ st m (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) a b : ℂ) * QL χ st m A' z b) ∧
  (∀ A : Finset (Set ((ℤ × B) × (B →₀ ℝ))), (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∈ Fcs χ st m →
    ∃ e : Stc χ st m A ≃ₜ {q : A → ℂ | ∀ a, 0 ≤ (q a).re}, ∀ z : Stc χ st m A, ∀ a : A, (e z).1 a = QU χ st m A z a) ∧
  ∀ A' : Finset (Set ((ℤ × B) × (B →₀ ℝ))), (A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∈ Fcs χ st m →
    ∃ e : Std χ st m A' ≃ₜ {q : A' → ℂ | ∀ b, 0 ≤ (q b).im}, ∀ z : Std χ st m A', ∀ b : A', (e z).1 b = QL χ st m A' z b

end Stmt2

/-- the reflection of the plane in the line `Re = Im`, as a homeomorphism from `(ℝ_≥0 + iℝ)^S` onto `(ℝ + iℝ_≥0)^S` -/
noncomputable def swp (S : Type) : {q : S → ℂ | ∀ a, 0 ≤ (q a).re} ≃ₜ {q : S → ℂ | ∀ a, 0 ≤ (q a).im} where
  toFun q := ⟨fun a => ⟨(q.1 a).im, (q.1 a).re⟩, q.2⟩
  invFun q := ⟨fun a => ⟨(q.1 a).im, (q.1 a).re⟩, q.2⟩
  left_inv q := rfl
  right_inv q := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    have h1 : Continuous fun q : {q : S → ℂ | ∀ a, 0 ≤ (q a).re} => q.1 a := (continuous_apply a).comp continuous_subtype_val
    exact Complex.equivRealProdCLM.symm.continuous.comp ((Complex.continuous_im.comp h1).prodMk (Complex.continuous_re.comp h1))
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    have h1 : Continuous fun q : {q : S → ℂ | ∀ a, 0 ≤ (q a).im} => q.1 a := (continuous_apply a).comp continuous_subtype_val
    exact Complex.equivRealProdCLM.symm.continuous.comp ((Complex.continuous_im.comp h1).prodMk (Complex.continuous_re.comp h1))

section Prf2

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
theorem flat2 : FLAT2 cs χ st m := by
  have hm : 1 ≤ m := by omega
  obtain ⟨k1, k2, k3, k4, -⟩ := crd_all hM χ hm2 hst
  refine ⟨fun z => ⟨?_, fun p q ⟨A, A', h, g1, g2, g3, g4, g5⟩ => ?_⟩, fun v => ⟨k1 v, k2 v⟩, fun A A' h z hz => ?_, fun A hA => ?_, fun A' hA => ?_⟩
  · obtain ⟨A, A', h⟩ := k3 z
    exact ⟨A, A', h⟩
  · have := k4 h p q g1 g2 g3 g4 z g5
    exact ⟨this.1.symm, this.2.symm⟩
  · have ha := (tau_iff hM χ hm2 hst h z).1 hz
    refine ⟨ha.2.1, ha.2.2, ha.eq, fun a _ => ?_, fun b _ => ?_, fun a h1 => ?_⟩
    · rw [QU_eq hM χ hm2 hst, PM.QA, PM.im_eq ha, Complex.ofReal_sum]
      simp only [Complex.ofReal_mul]; rfl
    · rw [QL_eq hM χ hm2 hst, PM.re_eq ha, Complex.ofReal_sum]
      simp only [Complex.ofReal_mul]; rfl
    · rw [QU_eq hM χ hm2 hst, PM.QA, PM.im_eq ha, PM.psi_re ha h1]
      simp only [QL_eq hM χ hm2 hst, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun b _ => by rw [mul_left_comm]; rfl
  · obtain ⟨e, he⟩ := PM.chart (P := MP hM χ hm2 hst) k1 k2 ((mem_Fs hM χ hm hst).2 hA)
    refine ⟨(Homeomorph.setCongr (Stc_eq hM χ hm2 hst A)).trans e, fun z a => ?_⟩
    rw [QU_eq hM χ hm2 hst]; exact he _ _
  · obtain ⟨e, he⟩ := PM.chart (P := (MP hM χ hm2 hst).dual) k2 k1 ((mem_Fs hM χ hm hst).2 hA)
    refine ⟨((Homeomorph.setCongr (Std_eq hM χ hm2 hst A')).trans e).trans (swp _), fun z a => ?_⟩
    have h1 := he ⟨z.1, (Std_eq hM χ hm2 hst A') ▸ z.2⟩ a
    rw [QL_eq hM χ hm2 hst]
    show (⟨((e ⟨z.1, _⟩).1 a).im, ((e ⟨z.1, _⟩).1 a).re⟩ : ℂ) = _
    rw [h1, PM.re_dual]
    apply Complex.ext
    · simp
    · simp; rfl

end Prf2

end FLATCHARTS
