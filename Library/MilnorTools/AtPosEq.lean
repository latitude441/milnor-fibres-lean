/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LabNonneg
public import Library.MilnorTools.FlatHomeo

@[expose] public section

/-!
# A flat map on the open tube of a facet is given by one chart

HAND PROOF. `P` is a flat piecewise linear structure: each point `z` has coordinates `ψ(z) ≥ 0` on a facet `A` and `φ(z) ≥ 0` on a facet `B` linked with `A`, and the matrices `G^(A,B)`, `H^(A,B)` are inverse to each other. The chart at `A` is `(ψ(z), G^A φ(z))`, read in a frame `f`.
(1) `cA_tr`, `Bj_tr`, `tr_tr`: the frame `f` on `A` gives the frame `b ↦ ∑_a g_ab f(a)` on `B`. In it, the chart of the dual structure is the first chart with the two parts exchanged. Since `G H = 1` and `H G = 1`, it is a frame again, and to do this twice gives `f` back. So the data have a dual
(`Dat.dual`). (2) `at_pos`, `at_pos_eq`, `off_pos`: a point with positive coordinates on `A` is in cells of `A` only, because all facets have the same number of members. It is on no mirror: each row of `H` has one sign, so a coordinate `∑ h_ba ψ_a = 0` would make the whole row 0, against
`H G = 1`. (3) `jex`: the chart at `A` has a continuous inverse `j` on the pairs `(p, y)` with `p ≥ 0`. (4) `lin_eq`: two linear maps that agree near a point are equal. (5) `tube`: let `G = β ∘ (chart in the frame f)` near one point of the open tube `{ψ_a > 0}`. Let `Ω` be the convex set of the
pairs `(p, y)` with `p > 0` whose image in the frame is in `K`, and `S` the open set where the identity is true near the point. `Ω` is connected and meets `S`, so it is sufficient that `S` is closed in `Ω`. Let `q₀ ∈ Ω` be a limit of points of `S`. By continuity the identity is true at `q₀`. By (2)
the point `j(q₀)` is on no mirror, so near it `G = β ∘ (chart in a frame f')`. At points of `S` near `q₀` the two formulas agree and `β` is injective, so the linear maps of `f` and `f'` are equal by (4). So `q₀ ∈ S`, and `Ω ⊆ S`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace COVA

open FLATCHARTS FLATCHARTS.PM

section Alg

variable {X E T : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] [AddCommGroup T] [Module ℝ T]

/-- the linear map `p ↦ ∑ p_a f(a)` -/
noncomputable def NL (A : Finset X) (f : X → T) : (A → ℝ) →ₗ[ℝ] T := Fintype.linearCombination ℝ (fun a : A => f a)

theorem NL_ap (A : Finset X) (f : X → T) (p : A → ℝ) : NL A f p = ∑ a : A, p a • f a := Fintype.linearCombination_apply ℝ _ p

/-- `f` is a basis on `A` -/
def Bj (A : Finset X) (f : X → T) : Prop := Function.Bijective (NL A f)

/-- the chart at `A` read in the frame `f` -/
noncomputable def cA (P : PM X E) (A : Finset X) (f : X → T) (z : E) : T × T := (∑ a ∈ A, P.psi z a • f a, ∑ a ∈ A, P.im A z a • f a)

/-- the frame on the second member `B` that belongs to the frame `f` on `A` -/
noncomputable def tr (P : PM X E) (A : Finset X) (f : X → T) (b : X) : T := ∑ a ∈ A, P.g A a b • f a

variable {P : PM X E}

theorem cA_tr {z : E} {A B : Finset X} (h : P.At z A B) (f : X → T) : cA P.dual B (tr P A f) z = (cA P A f z).swap := by
  have e1 : ∀ (c : X → ℝ), ∑ b ∈ B, c b • tr P A f b = ∑ a ∈ A, (∑ b ∈ B, P.g A a b * c b) • f a := fun c => by
    unfold tr
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
  refine Prod.ext ?_ ?_
  · show ∑ b ∈ B, P.phi z b • tr P A f b = ∑ a ∈ A, P.im A z a • f a
    rw [e1]; exact Finset.sum_congr rfl fun a _ => by rw [im_eq h]
  · show ∑ b ∈ B, P.re B z b • tr P A f b = ∑ a ∈ A, P.psi z a • f a
    rw [e1]; exact Finset.sum_congr rfl fun a ha => by rw [psi_re h ha]

theorem Bj_tr {A B : Finset X} (h : P.lk A B) {f : X → T} (hf : Bj A f) : Bj B (tr P A f) := by
  let L : (B → ℝ) → (A → ℝ) := fun q a => ∑ b : B, P.g A a b * q b
  let L' : (A → ℝ) → (B → ℝ) := fun q b => ∑ a : A, P.h B b a * q a
  have h1 : ∀ q, L (L' q) = q := fun q => by
    funext a
    show ∑ b : B, P.g A a b * ∑ a' : A, P.h B b a' * q a' = q a
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ a' : A, ∑ b : B, P.g A a b * (P.h B b a' * q a') = (if (a : X) = a' then (1 : ℝ) else 0) * q a' := fun a' => by
      rw [← P.GH h a a.2 a' a'.2, ← Finset.sum_coe_sort B, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl fun a' _ => this a', Finset.sum_eq_single a (fun a' _ hn => by rw [if_neg fun e => hn (Subtype.ext e).symm, zero_mul]) fun hn => absurd (Finset.mem_univ _) hn, if_pos rfl, one_mul]
  have h2 : ∀ q, L' (L q) = q := fun q => by
    funext a
    show ∑ b : A, P.h B a b * ∑ a' : B, P.g A b a' * q a' = q a
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ a' : B, ∑ b : A, P.h B a b * (P.g A b a' * q a') = (if (a : X) = a' then (1 : ℝ) else 0) * q a' := fun a' => by
      rw [← P.HG h a a.2 a' a'.2, ← Finset.sum_coe_sort A, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl fun a' _ => this a', Finset.sum_eq_single a (fun a' _ hn => by rw [if_neg fun e => hn (Subtype.ext e).symm, zero_mul]) fun hn => absurd (Finset.mem_univ _) hn, if_pos rfl, one_mul]
  have h3 : ⇑(NL B (tr P A f)) = NL A f ∘ L := by
    funext q
    rw [Function.comp_apply, NL_ap, NL_ap]
    show ∑ b : B, q b • ∑ a ∈ A, P.g A a b • f a = ∑ a : A, (∑ b : B, P.g A a b * q b) • f a
    rw [Finset.sum_coe_sort A fun a => (∑ b : B, P.g A a b * q b) • f a]
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
  unfold Bj; rw [h3]
  exact hf.comp ⟨fun q q' e => by rw [← h2 q, e, h2], fun q => ⟨L' q, h1 q⟩⟩

theorem tr_tr {A B : Finset X} (h : P.lk A B) (f : X → T) {a : X} (ha : a ∈ A) : tr P.dual B (tr P A f) a = f a := by
  show ∑ b ∈ B, P.h B b a • ∑ a' ∈ A, P.g A a' b • f a' = f a
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have : ∀ a' ∈ A, ∑ b ∈ B, (P.h B b a * P.g A a' b) • f a' = (if a' = a then (1 : ℝ) else 0) • f a' := fun a' ha' => by
    rw [← Finset.sum_smul, ← P.GH h a' ha' a ha]
    exact congrArg (· • f a') (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  rw [Finset.sum_congr rfl this]
  simp [ha]

/-- the chart as a point of `ℝ^A × ℝ^A` -/
noncomputable def Q (P : PM X E) (A : Finset X) (z : E) : (A → ℝ) × (A → ℝ) := (fun a => P.psi z a, fun a => P.im A z a)

/-- the frame as a linear map on both parts -/
noncomputable def MM (A : Finset X) (f : X → T) : (A → ℝ) × (A → ℝ) →ₗ[ℝ] T × T := (NL A f).prodMap (NL A f)

theorem cA_Q (A : Finset X) (f : X → T) (z : E) : cA P A f z = MM A f (Q P A z) := by
  refine Prod.ext ?_ ?_
  · show _ = NL A f _
    rw [NL_ap]; exact (Finset.sum_coe_sort A fun a => P.psi z a • f a).symm
  · show _ = NL A f _
    rw [NL_ap]; exact (Finset.sum_coe_sort A fun a => P.im A z a • f a).symm

/-- a point with positive coordinates on a facet `A` is in the star of `A` -/
theorem at_pos {A : Finset X} (hA : A ∈ P.F) {z : E} (h : ∀ a ∈ A, 0 < P.psi z a) : ∃ B, P.At z A B := by
  obtain ⟨A', B, hz⟩ := P.at_ex z
  have h1 : A ⊆ A' := fun a ha => by
    by_contra hn
    exact (h a ha).ne' (hz.2.1 a hn)
  have h2 : A = A' := Finset.eq_of_subset_of_card_le h1 (by rw [P.cd hA, P.cd (P.lkF hz.1).1])
  exact ⟨B, h2 ▸ hz⟩

theorem at_pos_eq {A A' B : Finset X} (hA : A ∈ P.F) {z : E} (h : ∀ a ∈ A, 0 < P.psi z a) (hz : P.At z A' B) : A' = A := by
  have h1 : A ⊆ A' := fun a ha => by
    by_contra hn
    exact (h a ha).ne' (hz.2.1 a hn)
  exact (Finset.eq_of_subset_of_card_le h1 (by rw [P.cd hA, P.cd (P.lkF hz.1).1])).symm

/-- it is on no mirror -/
theorem off_pos {A : Finset X} (hA : A ∈ P.F) {z : E} (h : ∀ a ∈ A, 0 < P.psi z a) : P.Off z := by
  intro A' B hz
  obtain rfl := at_pos_eq hA h hz
  refine ⟨fun a ha h0 => absurd h0 (h a ha).ne', fun b hb _ h0 => ?_⟩
  rw [re_eq hz] at h0
  have h1 : ∀ a ∈ A', P.h B b a = 0 := by
    rcases P.rh hz.1 b hb with h2 | h2
    · have := (Finset.sum_eq_zero_iff_of_nonneg fun a ha => mul_nonneg (h2 a ha) (h a ha).le).1 h0
      exact fun a ha => (mul_eq_zero.1 (this a ha)).resolve_right (h a ha).ne'
    · have := (Finset.sum_eq_zero_iff_of_nonpos fun a ha => mul_nonpos_of_nonpos_of_nonneg (h2 a ha) (h a ha).le).1 h0
      exact fun a ha => (mul_eq_zero.1 (this a ha)).resolve_right (h a ha).ne'
  have h3 := P.HG hz.1 b hb b hb
  rw [Finset.sum_eq_zero fun a ha => by rw [h1 a ha, zero_mul], if_pos rfl] at h3
  exact zero_ne_one h3

theorem off_dual {z : E} (h : P.Off z) : P.dual.Off z := fun A B hz => (h B A (At_dual P |>.1 hz)).symm

end Alg

/-- two linear maps that agree near a point are equal -/
theorem lin_eq {V T : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [AddCommGroup T] [Module ℝ T] {L L' : V →ₗ[ℝ] T} {q : V} (h : ∀ᶠ q' in 𝓝 q, L q' = L' q') : L = L' := by
  ext v
  have h1 : Tendsto (fun t : ℝ => q + t • v) (𝓝[≠] 0) (𝓝 q) := by
    have : Continuous fun t : ℝ => q + t • v := by fun_prop
    have h2 := this.tendsto 0
    rw [zero_smul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨t, h2, h3⟩ := ((h1.eventually h).and self_mem_nhdsWithin).exists
  have h4 := h.self_of_nhds
  rw [map_add, map_add, h4, map_smul, map_smul] at h2
  exact smul_right_injective T h3 (add_left_cancel h2)

section Top

variable {X E T U : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

variable [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] [TopologicalSpace U] [T2Space U]

/-- THE DATA. `K` is an open convex set of `T × T` (real part, imaginary part), `β` an injective continuous map of `K` to `U` (a real flat box), and `G` a map to `U` that is continuous at the points `z` on no mirror and FLAT there with respect to the box:
if `G(z) = β(w)`, then near `z` the map `G` is `β` of a real linear image of the flat chart at `z`. -/
structure Dat (P : PM X E) (K : Set (T × T)) (β : T × T → U) (G : E → U) : Prop where
  c1 : ∀ i, Continuous fun z => P.psi z i
  c2 : ∀ i, Continuous fun z => P.phi z i
  Ko : IsOpen K
  Kc : Convex ℝ K
  inj : Set.InjOn β K
  bc : ContinuousOn β K
  gc : ∀ z, P.Off z → ContinuousAt G z
  loc : ∀ z, P.Off z → ∀ w ∈ K, G z = β w → ∀ A B, P.At z A B → ∃ f : X → T, Bj A f ∧ (∑ a ∈ A, (∑ b ∈ B, P.g A a b * P.re B z b) • f a, ∑ a ∈ A, P.im A z a • f a) = w ∧
    ∀ᶠ z' in 𝓝 z, G z' = β (∑ a ∈ A, (∑ b ∈ B, P.g A a b * P.re B z' b) • f a, ∑ a ∈ A, P.im A z' a • f a)

variable {P : PM X E} {K : Set (T × T)} {β : T × T → U} {G : E → U}

theorem Dat.dual (D : Dat P K β G) : Dat P.dual (Prod.swap ⁻¹' K) (β ∘ Prod.swap) G where
  c1 := D.c2
  c2 := D.c1
  Ko := D.Ko.preimage continuous_swap
  Kc := D.Kc.is_linear_preimage ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  inj := fun p hp q hq h => Prod.swap_injective (D.inj hp hq h)
  bc := D.bc.comp continuous_swap.continuousOn fun _ h => h
  gc := fun z hz => D.gc z (off_dual hz)
  loc := fun z hz w hw h B A hAt => by
    have hAt : P.At z A B := (At_dual P).1 hAt
    obtain ⟨f, h1, h2, h3⟩ := D.loc z (off_dual hz) w.swap hw h A B hAt
    have key : ∀ z', ((∑ b ∈ B, (∑ a ∈ A, P.h B b a * P.im A z' a) • tr P A f b, ∑ b ∈ B, P.re B z' b • tr P A f b) : T × T) =
        ((∑ a ∈ A, (∑ b ∈ B, P.g A a b * P.re B z' b) • f a, ∑ a ∈ A, P.im A z' a • f a) : T × T).swap := fun z' => by
      have e1 : ∀ (c : X → ℝ), ∑ b ∈ B, c b • tr P A f b = ∑ a ∈ A, (∑ b ∈ B, P.g A a b * c b) • f a := fun c => by
        unfold tr
        simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
      refine Prod.ext ?_ ?_
      · show ∑ b ∈ B, _ • tr P A f b = ∑ a ∈ A, P.im A z' a • f a
        rw [e1]
        refine Finset.sum_congr rfl fun a ha => congrArg (· • f a) ?_
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        have : ∀ a' ∈ A, ∑ b ∈ B, P.g A a b * (P.h B b a' * P.im A z' a') = (if a = a' then 1 else 0) * P.im A z' a' := fun a' ha' => by
          rw [← P.GH hAt.1 a ha a' ha', Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [Finset.sum_congr rfl this]; simp [ha]
      · show ∑ b ∈ B, _ • tr P A f b = ∑ a ∈ A, _ • f a
        rw [e1]
    refine ⟨tr P A f, Bj_tr hAt.1 h1, ?_, ?_⟩
    · exact (key z).trans (by rw [h2, Prod.swap_swap])
    · filter_upwards [h3] with z' hz'
      show G z' = β (Prod.swap _)
      rw [hz']; exact congrArg β ((congrArg Prod.swap (key z')).trans (Prod.swap_swap _)).symm

/-- the inverse of the chart at `A` -/
theorem jex (D : Dat P K β G) {A : Finset X} (hA : A ∈ P.F) : ∃ (j : (A → ℝ) × (A → ℝ) → E) (κ : (A → ℝ) → X → ℝ), Continuous j ∧ (∀ i, Continuous fun y => κ y i) ∧
    (∀ q, (∀ a, 0 ≤ q.1 a) → (∃ B, P.At (j q) A B) ∧ Q P A (j q) = q ∧ P.phi (j q) = κ q.2) ∧ ∀ z B, P.At z A B → j (Q P A z) = z := by
  classical
  obtain ⟨κ, k1, k2, k3⟩ := loc_ex hA
  let p : (A → ℝ) → X → ℝ := fun q a => if h : a ∈ A then q ⟨a, h⟩ else 0
  have hp : ∀ i, Continuous fun q => p q i := fun i => by
    by_cases h : i ∈ A
    · simp only [p, dite_eq_left h]; exact continuous_apply _
    · simp only [p, dite_eq_right h]; exact continuous_const
  let j : (A → ℝ) × (A → ℝ) → E := fun q => ∑ a ∈ A, p q.1 a • P.r1 a + ∑ b ∈ P.V, κ q.2 b • P.r2 b
  have hj : Continuous j := (continuous_finsetSum _ fun a _ => ((hp a).comp continuous_fst).smul continuous_const).add
    (continuous_finsetSum _ fun b _ => ((k1 b).comp continuous_snd).smul continuous_const)
  have key : ∀ q, (∀ a, 0 ≤ q.1 a) → ∃ B, P.At (j q) A B ∧ P.psi (j q) = p q.1 ∧ P.phi (j q) = κ q.2 ∧ ∀ a : A, q.2 a = ∑ b ∈ B, P.g A a b * κ q.2 b := fun q hq => by
    obtain ⟨h0, B, hB, h1, h2⟩ := k2 q.2
    have h3 : ∀ i, i ∉ A → p q.1 i = 0 := fun i hi => dite_eq_right hi
    have h4 := P.uni hB (p q.1) (κ q.2) (fun i => by by_cases h : i ∈ A; · simp only [p, dite_eq_left h]; exact hq _
                                                     · simp only [p, dite_eq_right h]; exact le_rfl) h0 h3 h1 (j q) (by
      show _ + _ = _ + _
      rw [sum_V (P.lkF hB).2 fun i hi => by rw [h1 i hi, zero_smul]])
    exact ⟨B, ⟨hB, fun i hi => by rw [h4.1, h3 i hi], fun i hi => by rw [h4.2, h1 i hi]⟩, h4.1, h4.2, h2⟩
  refine ⟨j, κ, hj, k1, fun q hq => ?_, fun z B hz => ?_⟩
  · obtain ⟨B, h1, h2, h3, h4⟩ := key q hq
    refine ⟨⟨B, h1⟩, Prod.ext (funext fun a => ?_) (funext fun a => ?_), h3⟩
    · show P.psi (j q) a = q.1 a
      rw [h2]; simp only [p, dite_eq_left a.2]
    · show P.im A (j q) a = q.2 a
      rw [im_eq h1, h3, h4 a]
  · have h1 : κ (Q P A z).2 = P.phi z := k3 _ B _ hz.1 (P.phi0 z) hz.2.2 fun a => im_eq hz A a
    show ∑ a ∈ A, p (Q P A z).1 a • P.r1 a + ∑ b ∈ P.V, κ (Q P A z).2 b • P.r2 b = z
    rw [h1, sum_V (P.lkF hz.1).2 fun i hi => by rw [hz.2.2 i hi, zero_smul], Finset.sum_congr rfl fun a ha => by rw [show p (Q P A z).1 a = P.psi z a from dite_eq_left ha]]
    exact hz.eq.symm

theorem Q_cont (D : Dat P K β G) (A : Finset X) : Continuous (Q P A) := by
  show Continuous fun z => ((fun a : A => P.psi z a), fun a : A => P.im A z a)
  have a1 : Continuous fun z => fun a : A => P.psi z a := continuous_pi fun a => D.c1 a
  have a2 : Continuous fun z => fun a : A => P.im A z a := continuous_pi fun a => by
    show Continuous fun z => P.im A z a
    unfold PM.im; exact continuous_finsetSum _ fun b _ => continuous_const.mul (D.c2 b)
  exact a1.prodMk a2

theorem MM_cont (A : Finset X) (f : X → T) : Continuous (MM A f) := LinearMap.continuous_of_finiteDimensional _

theorem cA_cont (D : Dat P K β G) (A : Finset X) (f : X → T) : Continuous (cA P A f) := by
  rw [show cA P A f = fun z => MM A f (Q P A z) from funext fun z => cA_Q A f z]
  exact (MM_cont A f).comp (Q_cont D A)

/-- `G` is `β` of the chart at `A` in the frame `f` on the WHOLE open tube of `A`, as far as the values are in `K` -/
structure GA (P : PM X E) (K : Set (T × T)) (β : T × T → U) (G : E → U) (A : Finset X) (f : X → T) : Prop where
  mem : A ∈ P.F
  bj : Bj A f
  eq : ∀ z, (∀ a ∈ A, 0 < P.psi z a) → cA P A f z ∈ K → G z = β (cA P A f z)

/-- **the tube lemma**: if `G` is `β` of the chart at `A` near one point of the open tube, then on all of the tube -/
theorem tube (D : Dat P K β G) {A : Finset X} (hA : A ∈ P.F) {f : X → T} (hf : Bj A f) {z₁ : E} (h1 : ∀ a ∈ A, 0 < P.psi z₁ a) (h2 : cA P A f z₁ ∈ K) (h3 : ∀ᶠ z in 𝓝 z₁, G z = β (cA P A f z)) : GA P K β G A f := by
  refine ⟨hA, hf, ?_⟩
  obtain ⟨j, κ, j1, -, j2, j3⟩ := jex D hA
  let Ω : Set ((A → ℝ) × (A → ℝ)) := {q | (∀ a, 0 < q.1 a) ∧ MM A f q ∈ K}
  have hΩc : Convex ℝ Ω := by
    have h4 : Convex ℝ {q : (A → ℝ) × (A → ℝ) | ∀ a, 0 < q.1 a} := by
      intro x hx y hy s t hs ht hst a
      show 0 < s * x.1 a + t * y.1 a
      rcases hs.eq_or_lt with h | h
      · have : t = 1 := by linarith
        rw [← h, this]; simpa using hy a
      · exact add_pos_of_pos_of_nonneg (mul_pos h (hx a)) (mul_nonneg ht (hy a).le)
    exact h4.inter (D.Kc.linear_preimage (MM A f))
  have hQ : ∀ q : (A → ℝ) × (A → ℝ), (∀ a, 0 < q.1 a) → cA P A f (j q) = MM A f q ∧ ∀ a ∈ A, 0 < P.psi (j q) a := fun q hq => by
    have h5 := (j2 q fun a => (hq a).le).2.1
    refine ⟨by rw [cA_Q, h5], fun a ha => ?_⟩
    have h6 := congrFun (congrArg Prod.fst h5) ⟨a, ha⟩
    exact (hq ⟨a, ha⟩).trans_eq h6.symm
  have hpos : ∀ q : (A → ℝ) × (A → ℝ), (∀ a, 0 < q.1 a) → ∀ᶠ q' in 𝓝 q, ∀ a, 0 < q'.1 a := fun q hq =>
    eventually_all.2 fun a => ((continuous_apply a).comp continuous_fst).continuousAt.eventually_const_lt (hq a)
  let S : Set ((A → ℝ) × (A → ℝ)) := {q | ∀ᶠ q' in 𝓝 q, G (j q') = β (MM A f q')}
  have hS : IsOpen S := isOpen_iff_mem_nhds.2 fun q hq => (eventually_eventually_nhds.2 hq)
  obtain ⟨B₁, hB₁⟩ := at_pos hA h1
  have e1 : j (Q P A z₁) = z₁ := j3 z₁ B₁ hB₁
  have q1 : Q P A z₁ ∈ Ω ∩ S := by
    refine ⟨⟨fun a => h1 a a.2, by rw [← cA_Q]; exact h2⟩, ?_⟩
    have h4 : Tendsto j (𝓝 (Q P A z₁)) (𝓝 z₁) := by have := j1.tendsto (Q P A z₁); rwa [e1] at this
    filter_upwards [h4.eventually h3, hpos (Q P A z₁) fun a => h1 a a.2] with q a1 a2
    rw [a1, (hQ q a2).1]
  have hsub : Ω ⊆ S := by
    refine hΩc.isPreconnected.subset_of_closure_inter_subset hS ⟨_, q1⟩ ?_
    rintro q₀ ⟨hc, hq0, hq1⟩
    have hoff : P.Off (j q₀) := off_pos hA (hQ q₀ hq0).2
    have hKev : ∀ᶠ q in 𝓝 q₀, MM A f q ∈ K := (MM_cont A f).continuousAt.eventually_mem (D.Ko.mem_nhds hq1)
    have t1 : Tendsto (fun q => G (j q)) (𝓝 q₀) (𝓝 (G (j q₀))) := (D.gc _ hoff).tendsto.comp (j1.tendsto q₀)
    have t2 : Tendsto (fun q => β (MM A f q)) (𝓝 q₀) (𝓝 (β (MM A f q₀))) := ((D.bc.continuousAt (D.Ko.mem_nhds hq1)).tendsto).comp ((MM_cont A f).tendsto q₀)
    have hfr := mem_closure_iff_frequently.1 hc
    have e0 : G (j q₀) = β (MM A f q₀) := tendsto_nhds_unique_of_frequently_eq t1 t2 (hfr.mono fun q hq => (show ∀ᶠ q' in 𝓝 q, G (j q') = β (MM A f q') from hq).self_of_nhds)
    obtain ⟨B, hB⟩ := at_pos hA (hQ q₀ hq0).2
    obtain ⟨f', hf', hv, hev⟩ := D.loc _ hoff _ hq1 e0 A B hB
    have hre : ∀ q : (A → ℝ) × (A → ℝ), (∀ a, 0 < q.1 a) → ((∑ a ∈ A, (∑ b ∈ B, P.g A a b * P.re B (j q) b) • f' a, ∑ a ∈ A, P.im A (j q) a • f' a) : T × T) = MM A f' q := fun q hq => by
      obtain ⟨B', hB'⟩ := at_pos hA (hQ q hq).2
      have h5 := (j2 q fun a => (hq a).le).2.1
      rw [← h5, ← cA_Q, h5]
      exact Prod.ext (Finset.sum_congr rfl fun a ha => by rw [← psi_re' hB.1 hB'.2.1 ha]) rfl
    rw [hre q₀ hq0] at hv
    have hK' : ∀ᶠ q in 𝓝 q₀, MM A f' q ∈ K := (MM_cont A f').continuousAt.eventually_mem (D.Ko.mem_nhds (by rw [hv]; exact hq1))
    have hev' : ∀ᶠ q in 𝓝 q₀, G (j q) = β (MM A f' q) := by
      filter_upwards [(j1.tendsto q₀).eventually hev, hpos q₀ hq0] with q a1 a2
      rw [a1, hre q a2]
    obtain ⟨q, hqS, a1, a2, a3⟩ := (hfr.and_eventually ((eventually_eventually_nhds.2 hev').and ((eventually_eventually_nhds.2 hKev).and (eventually_eventually_nhds.2 hK')))).exists
    have h6 : MM A f' = MM A f := lin_eq (q := q) (by
      filter_upwards [hqS, a1, a2, a3] with q' b1 b2 b3 b4
      exact D.inj b4 b3 (b2.symm.trans b1))
    show ∀ᶠ q in 𝓝 q₀, _
    rw [← h6]; exact hev'
  intro z hz hzK
  obtain ⟨B, hB⟩ := at_pos hA hz
  have h4 := hsub (show Q P A z ∈ Ω from ⟨fun a => hz a a.2, by rw [← cA_Q]; exact hzK⟩)
  have h5 := (show ∀ᶠ q' in 𝓝 (Q P A z), G (j q') = β (MM A f q') from h4).self_of_nhds
  rw [j3 z B hB] at h5
  rw [h5, cA_Q]

end Top

end COVA
