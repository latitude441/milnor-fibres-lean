/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorTools.SmulSimple
import Library.MilnorTools.TwoOfCos

/-!
# The change of the flat chart at a flip, and the facets round a mirror

HAND PROOF.
1. (`T_one`, `qf_ind`) `qf P A B z a` is the flat coordinate at the vertex `a` of `A`, computed with the linked facet `B`. Off the mirrors, two charts at one point differ by a real matrix `T`. The product `G H` gives this matrix for each second facet, so `T` and the chart do not depend on `B`.
2. (`row_s`) Each row of `G` has one sign. So if the imaginary part at `a` is not `0`, the row of `a` has the sign of this part.
3. (`qf_flip`) Let `A' = (A ∖ {a}) ∪ {q}` be the flip of `A` with the numbers `c_e`. The flip rule for the matrix `H` gives, by uniqueness of the inverse, the rule for `G` (`PM.g_flip`): the row of `q` is the negative of the row of `a`, and the row of `e` changes by `c_e` times the row of `a`. So the new chart has the coordinate `-Q_a` at `q` and `Q_e + c_e Q_a` at `e`.
4. (`fac_two`) If two facets at one point have the wall `A ∖ {a}` in common, then `ψ_a = 0` and the second facet is the flip of the first with the sign of the imaginary part.
5. (`track`) Let `A_0, …, A_K` be facets with one common wall `S`, each the flip of the one before. Let `w` be a function with a continuous argument `L`, `-π/2 < L < Kπ + π/2`, on a connected open set `N`. The statement `T(u)` says: for some `k` the facet `A_k` is at the point `ζ(u)`, `|L(u) - kπ| ≤ π/2`, the flat coordinate at the vertex off `S` is `(-1)^k w` near `u`, and the coordinate at `v` is `G + C_k w`, up to `θ`. If `L(u)` crosses `kπ ± π/2`, the real part of `(-1)^k w` changes its sign, and by steps 3 and 4 the facet changes to `A_(k ± 1)` and the formulas go over with `C_(k+1) = C_k + (-1)^k c_k`. Equalities of analytic functions near one point are used to keep the formulas. So `T` is an open and closed condition, and it holds on all of `N` if it holds at one point.
The last definitions of the file (`UNIT_CHN`, `UNIT_CNT`, `UNIT_XIT`) are statements only. They are not proved here.

FIDELITY. This is a support file. It states no printed result.
-/

section 

set_option linter.all false

set_option maxHeartbeats 1000000

namespace WALLN

open FLATCHARTS Topology Filter FANVM

section Abs

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}

/-- the flat chart from the pair `(A, B)`, as a function of all vertices -/
noncomputable def qf (P : PM X E) (A B : Finset X) (z : E) (a : X) : ℂ := (∑ b ∈ B, P.g A a b * P.re B z b : ℝ) + Complex.I * P.im A z a

theorem qf_at {z : E} {A B : Finset X} {a : X} (h : P.At z A B) (ha : a ∈ A) : qf P A B z a = P.QA A z a := by
  unfold qf PM.QA; rw [PM.psi_re h ha]

/-- the transition matrix does not depend on the second facet -/
theorem T_one {z0 : E} (hO : P.Off z0) {As Bs Bs' A B : Finset X} (h1 : P.At z0 As Bs) (h2 : P.At z0 As Bs') (h : P.At z0 A B) {a' a : X} (ha' : a' ∈ As) (ha : a ∈ A) :
    ∑ b ∈ Bs, P.g As a' b * P.h Bs b a = ∑ b ∈ Bs', P.g As a' b * P.h Bs' b a := by
  classical
  obtain ⟨T, hT⟩ := PM.T_ex hO h1 h
  have key : ∀ C, P.At z0 As C → ∑ b ∈ C, P.g As a' b * P.h C b a = T a' a := fun C hC => by
    have hA := PM.all_lk hO h hC
    have e1 : ∀ b' ∈ C, P.g As a' b' * P.h C b' a = ∑ x ∈ A, T a' x * (P.g A x b' * P.h C b' a) := fun b' hb' => by
      rw [← hT C hC b' hb' a' ha', Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun x hx => by rw [P.GH hA.1 x hx a ha]]
    simp [ha]
  rw [key _ h1, key _ h2]

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- the flat chart does not depend on the second facet -/
theorem qf_ind {z0 z : E} (hO : P.Off z0) {A B B' A₃ B₃ : Finset X} (h1 : P.At z0 A B) (h2 : P.At z0 A B') (h3 : P.At z0 A₃ B₃) (hz : P.At z A₃ B₃) {a : X} (ha : a ∈ A) : qf P A B z a = qf P A B' z a := by
  have e1 := PM.glue hO h1 h3 hz ⟨a, ha⟩
  have e2 := PM.glue hO h2 h3 hz ⟨a, ha⟩
  show P.QF A B z ⟨a, ha⟩ = P.QF A B' z ⟨a, ha⟩
  rw [e1, e2]
  unfold PM.TQ
  exact Finset.sum_congr rfl fun x _ => by dsimp only; rw [T_one hO h1 h2 h3 ha x.2]

/-- the sign of the row at a point with a coordinate that is not `0` -/
theorem row_s {z : E} {A B : Finset X} {a : X} (h : P.At z A B) (ha : a ∈ A) {s : Bool} (hs : 0 < bsg s * P.im A z a) : ∀ b ∈ B, 0 ≤ bsg s * P.g A a b := by
  have e : bsg s * P.im A z a = ∑ b ∈ B, bsg s * P.g A a b * P.phi z b := by rw [PM.im_eq h, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have k : (∀ b ∈ B, bsg s * P.g A a b ≤ 0) → False := fun k => by
    have := Finset.sum_nonpos fun b hb => mul_nonpos_of_nonpos_of_nonneg (k b hb) (P.phi0 z b)
    rw [← e] at this; linarith
  rcases P.rg h.1 a ha with h3 | h3 <;> cases s <;> intro b hb
  · exact (k fun b hb => by have := h3 b hb; simp [bsg]; linarith).elim
  · simpa [bsg] using h3 b hb
  · simpa [bsg] using h3 b hb
  · exact (k fun b hb => by have := h3 b hb; simp [bsg]; linarith).elim

/-- **THE CHANGE OF THE FLAT CHART AT A FLIP** -/
theorem qf_flip {z0 z : E} (hO : P.Off z0) {s : Bool} {A A' B A₃ B₃ : Finset X} {a q : X} {c : X → ℝ} (f : Flp P s A a q A' c) (ha : a ∈ A) (h1 : P.At z0 A B) (hs : 0 < bsg s * P.im A z0 a) (h3 : P.At z0 A₃ B₃) (hz : P.At z A₃ B₃) :
    P.lk A' B ∧ qf P A' B z q = -qf P A B z a ∧ ∀ e ∈ A.erase a, qf P A' B z e = qf P A B z e + c e * qf P A B z a := by
  obtain ⟨k1, k2⟩ := f.hc B h1.1 (row_s h1 ha hs)
  have h13 := PM.all_lk hO h1 h3
  obtain ⟨l1, l2⟩ := f.hc B₃ h13.1 (row_s h13 ha hs)
  have e := f.eq; subst e
  have m1 := PM.g_flip h1.1 ha f.qn k1 k2
  have m2 := PM.g_flip h13.1 ha f.qn l1 l2
  refine ⟨k1, ?_, fun e he => ?_⟩
  · unfold qf
    have r1 : ∑ b ∈ B, P.g (insert q (A.erase a)) q b * P.re B z b = -∑ b ∈ B, P.g A a b * P.re B z b := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun b hb => by rw [(m1 b hb).1, neg_mul]
    have r2 : ∑ b ∈ B₃, P.g (insert q (A.erase a)) q b * P.phi z b = -∑ b ∈ B₃, P.g A a b * P.phi z b := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun b hb => by rw [(m2 b hb).1, neg_mul]
    rw [PM.im_eq hz, PM.im_eq hz, r1, r2]; push_cast; ring
  · unfold qf
    have r1 : ∑ b ∈ B, P.g (insert q (A.erase a)) e b * P.re B z b = ∑ b ∈ B, P.g A e b * P.re B z b + c e * ∑ b ∈ B, P.g A a b * P.re B z b := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b hb => by rw [(m1 b hb).2 e he]; ring
    have r2 : ∑ b ∈ B₃, P.g (insert q (A.erase a)) e b * P.phi z b = ∑ b ∈ B₃, P.g A e b * P.phi z b + c e * ∑ b ∈ B₃, P.g A a b * P.phi z b := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b hb => by rw [(m2 b hb).2 e he]; ring
    rw [PM.im_eq hz, PM.im_eq hz, PM.im_eq hz, r1, r2]; push_cast; ring

/-- two facets at one point with a common wall -/
theorem fac_two {z0 : E} (hO : P.Off z0) {A B A' B' : Finset X} {a : X} (h : P.At z0 A B) (h' : P.At z0 A' B') (ha : a ∈ A) (hS : A.erase a ⊆ A') (hne : A' ≠ A) :
    P.psi z0 a = 0 ∧ ∀ s, 0 < bsg s * P.im A z0 a → ∀ q A₁ c, Flp P s A a q A₁ c → A' = A₁ := by
  have ha' : a ∉ A' := fun k => hne (Finset.eq_of_subset_of_card_le (fun x hx => by
    by_cases hxa : x = a
    · rw [hxa]; exact k
    · exact hS (Finset.mem_erase.2 ⟨hxa, hx⟩)) (by rw [P.cd (P.lkF h.1).1, P.cd (P.lkF h'.1).1])).symm
  refine ⟨h'.2.1 a ha', fun s hs q A₁ c f => ?_⟩
  obtain ⟨q', c', H⟩ := P.flA (P.lkF h.1).1 a ha s
  obtain ⟨-, -, -, u⟩ := H B h.1 (row_s h ha hs)
  have hA₁ : A₁ ≠ A := fun e => f.qn (e ▸ f.eq ▸ Finset.mem_insert_self _ _)
  rw [u A' (PM.all_lk hO h' h).1 hne hS, u A₁ (f.hc B h.1 (row_s h ha hs)).1 hA₁ (f.eq ▸ Finset.subset_insert _ _)]

theorem cos_abs {t : ℝ} (h : |t| < 3 * Real.pi / 2) (hc : 0 ≤ Real.cos t) : |t| ≤ Real.pi / 2 := by
  by_contra hn
  push Not at hn
  have := Real.cos_neg_of_pi_div_two_lt_of_lt hn (by linarith)
  rw [Real.cos_abs] at this; linarith

theorem w_pol {w : ℂ} {L : ℝ} (hw : w = ‖w‖ * Complex.exp (L * Complex.I)) (k : ℕ) : ((-1 : ℂ) ^ k * w).re = ‖w‖ * Real.cos (L - k * Real.pi) ∧ ((-1 : ℂ) ^ k * w).im = ‖w‖ * Real.sin (L - k * Real.pi) := by
  have e1 : ((-1 : ℂ) ^ k * w) = ((‖w‖ : ℝ) : ℂ) * ((((-1 : ℝ) ^ k * Real.cos L : ℝ) : ℂ) + (((-1 : ℝ) ^ k * Real.sin L : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [hw, Complex.exp_mul_I]
    push_cast; ring
  rw [Real.cos_sub_nat_mul_pi, Real.sin_sub_nat_mul_pi, e1]
  constructor
  · rw [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  · rw [Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]

/-- **TRACKING OF THE FACETS ROUND A MIRROR.** -/
theorem track (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i) {ζ : U → E} (hζ : Continuous ζ) {N : Set U} (hNo : IsOpen N) (hN : IsPreconnected N) (hO : ∀ u ∈ N, P.Off (ζ u))
    {K : ℕ} {S : Finset X} {v : X} (hv : v ∈ S) {A : ℕ → Finset X} {x : ℕ → X} {c : ℕ → X → ℝ} (hx : ∀ k ≤ K, x k ∉ S) (hA : ∀ k ≤ K, A k = insert (x k) S)
    (f1 : ∀ k < K, Flp P true (A k) (x k) (x (k + 1)) (A (k + 1)) (c k)) (f2 : ∀ k < K, Flp P false (A (k + 1)) (x (k + 1)) (x k) (A k) (c k))
    {Cn : ℕ → ℝ} (hC : ∀ k < K, Cn (k + 1) = Cn k + (-1) ^ k * c k v) {w G θ : U → ℂ} {L : U → ℝ} (hw : ∀ u ∈ N, w u = ‖w u‖ * Complex.exp (L u * Complex.I)) (hw0 : ∀ u ∈ N, w u ≠ 0) (hL : ContinuousOn L N)
    (hL1 : ∀ u ∈ N, -(Real.pi / 2) < L u) (hL2 : ∀ u ∈ N, L u < K * Real.pi + Real.pi / 2) (hS : ∀ u ∈ N, ∀ A' B', P.At (ζ u) A' B' → S ⊆ A')
    (hwa : ∀ u ∈ N, AnalyticAt ℂ w u) (hGa : ∀ u ∈ N, AnalyticAt ℂ G u) (an1 : ∀ u ∈ N, ∀ A' B', P.At (ζ u) A' B' → ∀ a ∈ A', a ≠ v → AnalyticAt ℂ (fun u' => qf P A' B' (ζ u') a) u)
    (an2 : ∀ u ∈ N, ∀ A' B', P.At (ζ u) A' B' → AnalyticAt ℂ (fun u' => qf P A' B' (ζ u') v + θ u') u) {T : U → Prop}
    (hT : ∀ u, T u ↔ ∃ k ≤ K, ∃ B, P.At (ζ u) (A k) B ∧ |L u - k * Real.pi| ≤ Real.pi / 2 ∧ (∀ᶠ u' in 𝓝 u, qf P (A k) B (ζ u') (x k) = (-1) ^ k * w u') ∧ ∀ᶠ u' in 𝓝 u, qf P (A k) B (ζ u') v + θ u' = G u' + Cn k * w u')
    {y₁ : U} (h1 : y₁ ∈ N) (hT1 : T y₁) : ∀ u ∈ N, T u := by
  classical
  have memx : ∀ k ≤ K, x k ∈ A k := fun k hk => by rw [hA k hk]; exact Finset.mem_insert_self _ _
  have memv : ∀ k ≤ K, v ∈ A k := fun k hk => by rw [hA k hk]; exact Finset.mem_insert_of_mem hv
  have hvx : ∀ k ≤ K, x k ≠ v := fun k hk e => hx k hk (e ▸ hv)
  have ers : ∀ k ≤ K, (A k).erase (x k) = S := fun k hk => by rw [hA k hk, Finset.erase_insert (hx k hk)]
  have val : ∀ u ∈ N, ∀ k ≤ K, ∀ B, P.At (ζ u) (A k) B → qf P (A k) B (ζ u) (x k) = (-1) ^ k * w u → P.psi (ζ u) (x k) = ‖w u‖ * Real.cos (L u - k * Real.pi) ∧ P.im (A k) (ζ u) (x k) = ‖w u‖ * Real.sin (L u - k * Real.pi) := fun u hu k hk B h e => by
    rw [qf_at h (memx k hk)] at e
    obtain ⟨e1, e2⟩ := w_pol (hw u hu) k
    rw [← e] at e1 e2
    rw [← e1, ← e2]; unfold PM.QA; constructor <;> simp
  have pos : ∀ u ∈ N, 0 < ‖w u‖ := fun u hu => norm_pos_iff.2 (hw0 u hu)
  have cosk : ∀ u ∈ N, ∀ k ≤ K, ∀ B, P.At (ζ u) (A k) B → qf P (A k) B (ζ u) (x k) = (-1) ^ k * w u → |L u - k * Real.pi| < 3 * Real.pi / 2 → |L u - k * Real.pi| ≤ Real.pi / 2 := fun u hu k hk B h e hl =>
    cos_abs hl (by have := (val u hu k hk B h e).1 ▸ P.psi0 (ζ u) (x k); exact nonneg_of_mul_nonneg_right this (pos u hu))
  have hLn : ∀ u ∈ N, ∀ᶠ y in 𝓝 u, |L y - L u| < Real.pi := fun u hu => by
    have := (hL.continuousAt (hNo.mem_nhds hu)).eventually (Metric.ball_mem_nhds (L u) Real.pi_pos)
    filter_upwards [this] with y hy; simpa [Real.dist_eq] using hy
  have step : ∀ u ∈ N, ∀ᶠ y in 𝓝 u, (T u → T y) ∧ (T y → T u) := by
    intro u hu
    have nr := (hζ.tendsto u).eventually (PM.near (P := P) c1 c2 (ζ u))
    refine Filter.Eventually.and ?_ ?_
    · by_cases hTu : T u
      swap
      · exact Eventually.of_forall fun y h => absurd h hTu
      obtain ⟨k, hk, B, h, hl, e1, e2⟩ := (hT u).1 hTu
      have key : ∀ A' B', P.At (ζ u) A' B' → ∃ k' ≤ K, A' = A k' ∧ |L u - k' * Real.pi| ≤ Real.pi / 2 ∧ (∀ᶠ u' in 𝓝 u, qf P (A k') B' (ζ u') (x k') = (-1) ^ k' * w u') ∧ ∀ᶠ u' in 𝓝 u, qf P (A k') B' (ζ u') v + θ u' = G u' + Cn k' * w u' := by
        intro A' B' h'
        have hO' := hO u hu
        by_cases hA' : A' = A k
        · subst hA'
          refine ⟨k, hk, rfl, hl, ?_, ?_⟩
          · filter_upwards [e1, nr] with u' a1 a2
            obtain ⟨A₃, B₃, h3⟩ := P.at_ex (ζ u')
            rw [← qf_ind hO' h h' (a2 _ _ h3) h3 (memx k hk)]; exact a1
          · filter_upwards [e2, nr] with u' a1 a2
            obtain ⟨A₃, B₃, h3⟩ := P.at_ex (ζ u')
            rw [← qf_ind hO' h h' (a2 _ _ h3) h3 (memv k hk)]; exact a1
        · obtain ⟨p0, p1⟩ := fac_two hO' h h' (memx k hk) (by rw [ers k hk]; exact hS u hu _ _ h') hA'
          obtain ⟨v1, v2⟩ := val u hu k hk B h e1.self_of_nhds
          have hi : P.im (A k) (ζ u) (x k) ≠ 0 := (hO' _ _ h).1 _ (memx k hk) p0
          have hcos : Real.cos (L u - k * Real.pi) = 0 := by
            rw [p0] at v1; rcases mul_eq_zero.1 v1.symm with h0 | h0
            · exact absurd h0 (pos u hu).ne'
            · exact h0
          have hlt : ¬ |L u - k * Real.pi| < Real.pi / 2 := fun h0 => (Real.cos_pos_of_mem_Ioo ⟨(abs_lt.1 h0).1, (abs_lt.1 h0).2⟩).ne' hcos
          have hle : |L u - k * Real.pi| = Real.pi / 2 := le_antisymm hl (not_lt.1 hlt)
          have go : ∀ (s : Bool) (k' : ℕ), k' ≤ K → 0 < bsg s * P.im (A k) (ζ u) (x k) → ∀ c', Flp P s (A k) (x k) (x k') (A k') c' → (-1 : ℂ) ^ k' = -(-1) ^ k → (Cn k' : ℂ) = Cn k + (-1) ^ k * c' v → |L u - k' * Real.pi| ≤ Real.pi / 2 →
              ∃ k' ≤ K, A' = A k' ∧ |L u - k' * Real.pi| ≤ Real.pi / 2 ∧ (∀ᶠ u' in 𝓝 u, qf P (A k') B' (ζ u') (x k') = (-1) ^ k' * w u') ∧ ∀ᶠ u' in 𝓝 u, qf P (A k') B' (ζ u') v + θ u' = G u' + Cn k' * w u' := by
            intro s k' hk' hs c' f ek eC hL'
            obtain rfl := p1 s hs _ _ _ f
            have h'B : P.At (ζ u) (A k') B := PM.all_lk hO' h' h
            refine ⟨k', hk', rfl, hL', ?_, ?_⟩
            · filter_upwards [e1, nr] with u' a1 a2
              obtain ⟨A₃, B₃, h3⟩ := P.at_ex (ζ u')
              rw [← qf_ind hO' h'B h' (a2 _ _ h3) h3 (memx k' hk'), (qf_flip hO' f (memx k hk) h hs (a2 _ _ h3) h3).2.1, a1, ek]; ring
            · filter_upwards [e1, e2, nr] with u' a1 a0 a2
              obtain ⟨A₃, B₃, h3⟩ := P.at_ex (ζ u')
              rw [← qf_ind hO' h'B h' (a2 _ _ h3) h3 (memv k' hk'), (qf_flip hO' f (memx k hk) h hs (a2 _ _ h3) h3).2.2 v (by rw [ers k hk]; exact hv), a1, eC]
              linear_combination a0
          rcases abs_eq (by positivity) |>.1 hle with h0 | h0
          ·
            have hkK : k < K := by
              rcases hk.lt_or_eq with h | h
              · exact h
              · subst h; have := hL2 u hu; linarith
            rw [h0, Real.sin_pi_div_two, mul_one] at v2
            refine go true (k + 1) hkK (by rw [v2]; simpa [bsg] using pos u hu) (c k) (f1 k hkK) (by ring) (by rw [hC k hkK]; push_cast; ring) ?_
            rw [show L u - ((k + 1 : ℕ) : ℝ) * Real.pi = -(Real.pi / 2) by push_cast; linarith, abs_neg, abs_of_pos (by positivity)]
          · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
              rcases k with _ | j
              · have := hL1 u hu; simp at h0; linarith
              · exact ⟨j, rfl⟩
            have hs' : Real.sin (-(Real.pi / 2)) = -1 := by rw [Real.sin_neg, Real.sin_pi_div_two]
            rw [h0, hs'] at v2
            refine go false j (by omega) (by rw [v2]; simpa [bsg] using pos u hu) (c j) (f2 j (by omega)) (by ring) (by rw [hC j (by omega)]; push_cast; ring) ?_
            rw [show L u - ((j : ℕ) : ℝ) * Real.pi = Real.pi / 2 by push_cast at h0; linarith, abs_of_pos (by positivity)]
      have fin : ∀ᶠ y in 𝓝 u, ∀ k' ≤ K, ∀ B' ∈ P.F, P.At (ζ u) (A k') B' → ∀ (hh : |L u - k' * Real.pi| ≤ Real.pi / 2 ∧ (∀ᶠ u' in 𝓝 u, qf P (A k') B' (ζ u') (x k') = (-1) ^ k' * w u') ∧ ∀ᶠ u' in 𝓝 u, qf P (A k') B' (ζ u') v + θ u' = G u' + Cn k' * w u'),
          (∀ᶠ u' in 𝓝 y, qf P (A k') B' (ζ u') (x k') = (-1) ^ k' * w u') ∧ ∀ᶠ u' in 𝓝 y, qf P (A k') B' (ζ u') v + θ u' = G u' + Cn k' * w u' := by
        have : ∀ k' ∈ Finset.range (K + 1), ∀ᶠ y in 𝓝 u, ∀ B' ∈ P.F, P.At (ζ u) (A k') B' → ∀ (hh : |L u - k' * Real.pi| ≤ Real.pi / 2 ∧ (∀ᶠ u' in 𝓝 u, qf P (A k') B' (ζ u') (x k') = (-1) ^ k' * w u') ∧ ∀ᶠ u' in 𝓝 u, qf P (A k') B' (ζ u') v + θ u' = G u' + Cn k' * w u'),
            (∀ᶠ u' in 𝓝 y, qf P (A k') B' (ζ u') (x k') = (-1) ^ k' * w u') ∧ ∀ᶠ u' in 𝓝 y, qf P (A k') B' (ζ u') v + θ u' = G u' + Cn k' * w u' := fun k' _ => by
          refine (Filter.eventually_all_finset _).2 fun B' _ => ?_
          by_cases hh : (∀ᶠ u' in 𝓝 u, qf P (A k') B' (ζ u') (x k') = (-1) ^ k' * w u') ∧ ∀ᶠ u' in 𝓝 u, qf P (A k') B' (ζ u') v + θ u' = G u' + Cn k' * w u'
          · filter_upwards [hh.1.eventually_nhds, hh.2.eventually_nhds] with y b1 b2 _ _; exact ⟨b1, b2⟩
          · exact Eventually.of_forall fun y _ h => absurd h.2 hh
        filter_upwards [(Filter.eventually_all_finset _).2 this] with y hy k' hk'
        exact hy k' (Finset.mem_range.2 (by omega))
      filter_upwards [fin, nr, hLn u hu, hNo.mem_nhds hu] with y b1 b2 b3 b4 _
      obtain ⟨A', B', h'⟩ := P.at_ex (ζ y)
      obtain ⟨k', hk', rfl, g1, g2, g3⟩ := key A' B' (b2 _ _ h')
      obtain ⟨d1, d2⟩ := b1 k' hk' B' (P.lkF h'.1).2 (b2 _ _ h') ⟨g1, g2, g3⟩
      refine (hT y).2 ⟨k', hk', B', h', cosk y b4 k' hk' B' h' d1.self_of_nhds ?_, d1, d2⟩
      calc |L y - k' * Real.pi| = |(L y - L u) + (L u - k' * Real.pi)| := by ring_nf
        _ ≤ |L y - L u| + |L u - k' * Real.pi| := abs_add_le _ _
        _ < 3 * Real.pi / 2 := by linarith
    ·
      have ball : ∀ {f g : U → ℂ}, AnalyticAt ℂ f u → AnalyticAt ℂ g u → ∀ᶠ y in 𝓝 u, (f =ᶠ[𝓝 y] g) → f =ᶠ[𝓝 u] g := fun {f g} hf hg => by
        obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hf.eventually_analyticAt.and hg.eventually_analyticAt)
        filter_upwards [Metric.ball_mem_nhds u hε] with y hy he
        exact (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z hz => (hb z hz).1) (fun z hz => (hb z hz).2) (convex_ball u ε).isPreconnected hy he).eventuallyEq_of_mem (Metric.ball_mem_nhds u hε)
      have fin : ∀ᶠ y in 𝓝 u, ∀ k' ∈ Finset.range (K + 1), ∀ B' ∈ P.F, P.At (ζ u) (A k') B' → ((∀ᶠ u' in 𝓝 y, qf P (A k') B' (ζ u') (x k') = (-1) ^ k' * w u') → ∀ᶠ u' in 𝓝 u, qf P (A k') B' (ζ u') (x k') = (-1) ^ k' * w u') ∧
          ((∀ᶠ u' in 𝓝 y, qf P (A k') B' (ζ u') v + θ u' = G u' + Cn k' * w u') → ∀ᶠ u' in 𝓝 u, qf P (A k') B' (ζ u') v + θ u' = G u' + Cn k' * w u') := by
        refine (Filter.eventually_all_finset _).2 fun k' hk' => (Filter.eventually_all_finset _).2 fun B' _ => ?_
        have hk' : k' ≤ K := by have := Finset.mem_range.1 hk'; omega
        by_cases h' : P.At (ζ u) (A k') B'
        · filter_upwards [ball (an1 u hu _ _ h' (x k') (memx k' hk') (hvx k' hk')) ((analyticAt_const (v := (-1 : ℂ) ^ k')).mul (hwa u hu)), ball (an2 u hu _ _ h') ((hGa u hu).add ((analyticAt_const (v := (Cn k' : ℂ))).mul (hwa u hu)))] with y b1 b2 _
          exact ⟨b1, b2⟩
        · exact Eventually.of_forall fun y h => absurd h h'
      filter_upwards [fin, nr, hLn u hu] with y b1 b2 b3 hy
      obtain ⟨k, hk, B, h, hl, e1, e2⟩ := (hT y).1 hy
      have h' := b2 _ _ h
      obtain ⟨d1, d2⟩ := b1 k (Finset.mem_range.2 (by omega)) B (P.lkF h.1).2 h'
      refine (hT u).2 ⟨k, hk, B, h', cosk u hu k hk B h' (d1 e1).self_of_nhds ?_, d1 e1, d2 e2⟩
      calc |L u - k * Real.pi| = |-(L y - L u) + (L y - k * Real.pi)| := by ring_nf
        _ ≤ |-(L y - L u)| + |L y - k * Real.pi| := abs_add_le _ _
        _ < 3 * Real.pi / 2 := by rw [abs_neg]; linarith
  intro u hu
  exact (hN.induction₂ (fun a b => T a ↔ T b) (fun a ha => (Filter.Eventually.filter_mono nhdsWithin_le_nhds ((step a ha).mono fun y h => ⟨h.1, h.2⟩))) (fun a b c _ _ _ h1 h2 => h1.trans h2) (fun a b _ _ h => h.symm) h1 hu).1 hT1

end Abs

end WALLN

end 

section 

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter

namespace WALLN

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open HREALM (IsRealFormm)

open ORTHM (IsEdgeBasism)

open PERC (Joint jp)

open TUBE (WallF Vx)

open OBEDGE (tube)

open ODDPLAN VTX REGKSEAM RSTART

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- **(CHN) THE FACETS ROUND THE MIRROR OF THE NODE `l`.** `A` is a facet over the belt cluster `J_s`, `i` a node at the time `s`, `l ≠ i` a node. The `m + 1` PREVIOUS flips of `A` at the vertex of `l`: `F 0 = A`, `F (k+1)` is the previous flip of `F k` at `x k`, the other vertices stay;
the number of the flip number `k` at the vertex of `i` is `2 cos(π / m_il)` for `k = 0` and `l` at the time `s + 1`, and `0` for all other `k` and for `l` at the time `s` (from `FNUM.unitProof_F5`, NumHi: `E_0 → E_m → ... → E_0`; NumLo: `D_0 → D_1 → ... → D_m → D_0`) -/
def UNIT_CHN : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → ∀ (st : B → B), IsSt cs χ st →
    ∀ (s : ℤ) (i l : B), IsPl χ (s, i) → l ≠ i → ∀ y f (A : Finset (Vx B)), Fct χ st m (Joint χ st m s ∅) y f A →
      ∃ (x : ℕ → Vx B) (F : ℕ → Finset (Vx B)) (c : ℕ → Vx B → ℝ), F 0 = A ∧ x 0 = cl χ st m (jp χ s ∅ l) (y (jp χ s ∅ l)) ∧ (∀ k ≤ m + 1, x k ∉ A.erase (x 0) ∧ F k = insert (x k) (A.erase (x 0))) ∧
        ∀ k < m + 1, WallF χ st m (F (k + 1) : Set (Vx B)) (F k : Set (Vx B)) (x (k + 1)) (x k) (c k) ∧ c k (cl χ st m (s, i) (y (s, i))) = if k = 0 ∧ χ.colour l ≠ χ.colour i then 2 * Real.cos (Real.pi / M i l) else 0

/-- the points at which all positive roots but the simple root `l` have a positive real part -/
def TL {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (l : B) : Set (B → ℂ) := {z | ∀ b ∈ F16.positiveRoots cs, b ≠ simpleRoot l → 0 < (pr M b z).re}

/-- **(CNT) THE SOLUTIONS ACROSS THE MIRROR OF THE NODE `l`**, at an odd level, rank one permitted. `q_l = α_l^(m+1) v` on the tube, `v` holomorphic, invariant under `s_l` and not `0` at the mirror points; and for each other node `i`: `q_i = H + (d_li / π) q_l log α_l` on the tube, `H` holomorphic and invariant under `s_l`
(from `ENDSM.nf_ex`, `ENDSM.jac`; the terms `k ≠ l` of the colour of `l` go into `H`; `d_li = 0` for `i` of the colour of `l`) -/
def UNIT_CNT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), Odd m → ∀ ω, F8.IsFundamentalWeights M ω → ∀ q, IsEdgeBasism cs χ m ω q → ∀ d, ENDSM.TDo cs χ m q d → ∀ l : B,
    ∃ v : (B → ℂ) → ℂ, AnalyticOnNhd ℂ v (TL cs l) ∧ (∀ z ∈ TL cs l, v (ac cs (cs.simple l) z) = v z) ∧ (∀ z ∈ TL cs l, pr M (simpleRoot l) z = 0 → v z ≠ 0) ∧ (∀ z ∈ tube M, q l z = pr M (simpleRoot l) z ^ (m + 1) * v z) ∧
      ∀ i, i ≠ l → ∃ H : (B → ℂ) → ℂ, AnalyticOnNhd ℂ H (TL cs l) ∧ (∀ z ∈ TL cs l, H (ac cs (cs.simple l) z) = H z) ∧ ∀ z ∈ tube M, q i z = H z + ((d l i / Real.pi : ℝ) : ℂ) * (q l z * Complex.log (pr M (simpleRoot l) z))

/-- **(XIT) THE SECTION `ξ` NEAR A MIRROR POINT**, for small multiples of a bounded set `V` of `U`: if all positive roots of the `W_b` but the simple root `l` of `W_a` have on `V` a real part `≥ δ > 0` after the turn by `ang`, then `ξ(t u)` is in `TL l` for small `t > 0`, and `α_l(ξ(t u)) = t ρ α_l(u_a) (1 + O(ε))`, with one number `ρ ≠ 0`
(from the factor `hA` of `RSTART.unitProof_XI`, with `IsLoc.ratio` for all roots) -/
def UNIT_XIT : Prop := Under fun B W _ _ M _ _ cs hM χ m hm2 st hst R Hb i r P hP s' hs κ τ hF hW R' Φ z p q c q' c' x' => ∀ ξ, IsSec cs z p ξ → ∀ (a : Fin r) (l : P a), ∃ ρ : ℂ, ρ ≠ 0 ∧
  ∀ (V : Set (US P)) (δ : ℝ), Bornology.IsBounded V → 0 < δ →
    (∀ u ∈ V, ∀ b', ∀ β ∈ F16.positiveRoots (pcs cs (P b')), (∀ h : b' = a, β ≠ simpleRoot (h ▸ l)) → δ ≤ (Complex.exp ((ang χ m i (P b') : ℂ) * Complex.I) * pr (F13.restrictMatrix M (P b')) β (u b')).re) →
    ∀ ε : ℝ, 0 < ε → ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t < t₁ → ∀ u ∈ V, ξ ((t : ℂ) • u) ∈ TL cs l.1 ∧
      ‖pr M (simpleRoot l.1) (ξ ((t : ℂ) • u)) - (t : ℂ) * ρ * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a)‖ ≤ ε * ‖(t : ℂ) * ρ * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a)‖

end WALLN

end 
