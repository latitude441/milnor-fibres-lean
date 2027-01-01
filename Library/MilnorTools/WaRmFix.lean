/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ReDual

@[expose] public section

/-!
# Mirrors, and the change of the flat chart at a wall

HAND PROOF. Points `z` of `V × V` are described by pairs of linked facets `(A, A')`: `z = ∑ ψ_a(z) a
+ i ∑ φ_b(z) b` with coefficients `≥ 0`, and `Q^A(z)_a = ψ_a(z) + i Im_a(z)`, where `Im_a(z) = ∑
g_ab φ_b(z)` is a sum over `b ∈ A'`.

(1) For a facet `A` and `a ∈ A` the wall opposite to `a` spans a hyperplane, and its reflection `w`
fixes all vertices of `A` other than `a`. If `A'` is linked with `A`, then `w` fixes `b ∈ A'` when
`g_ab = 0`, and conversely (`wallA`, `fixA`). To see this, write the vector of `b` in the vectors of
`A`; only the coefficient `g_ab` of `a` matters. The rotation that exchanges the two facets of a
pair gives the same for `A'` (`wallB`, `fixB`).

(2) Let `ψ_a(z) = 0` and `Im_a(z) = 0`. The numbers `g_ab`, `b ∈ A'`, have one sign and `φ_b ≥ 0`,
so `g_ab φ_b(z) = 0` for each `b`. So the reflection of (1) fixes all vertices that occur in `z`,
and it fixes `z` (`mir_a`).

(3) Conversely let a reflection `s` fix `z`. Its fixed space has codimension at most `2` in `V × V`
(`rf_dim`). Each point of the fixed space is in the span of the fixed vertices of some pair of
facets. A real vector space is not a finite union of proper subspaces, so one pair near `z` has a
span that contains the fixed space. As `s` fixes no facet pointwise (`rf_nf`), the count of
dimensions gives one vertex `a` with both coordinates `0` (`mir_b`). So `z` is on a mirror exactly
when some coordinate `Q^A(z)_a` is `0`.

(4) If `ψ_a(z) = 0`, the point is also in the star of the facet with the next or the previous
complement in place of `a`, and the flat coordinates change by `Q_a ↦ -Q_a`, `Q_e ↦ Q_e + c_e Q_a`
with the coefficients `c_e` of the relation of the exchange (`chg22`). Any two facets at `z` are
connected by such changes. `flat3` collects these statements.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace FLATCHARTS

open F1

set_option linter.unusedSectionVars false

/-- reflections that act on the model of the linked pairs; self-dual (`MR.dual`) -/
structure MR {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] (P : PM X E) (I : Type) where
  act : I → E →ₗ[ℝ] E
  prm : I → X → X
  fix_iff : ∀ s z, act s z = z ↔ ∀ x, (P.psi z x ≠ 0 ∨ P.phi z x ≠ 0) → prm s x = x
  dim : ∀ s, 2 * P.n ≤ Module.finrank ℝ (LinearMap.ker (act s - LinearMap.id)) + 2
  nf : ∀ s, ∀ A ∈ P.F, ∃ a ∈ A, prm s a ≠ a
  wA : ∀ A ∈ P.F, ∀ a ∈ A, ∃ s, (∀ e ∈ A.erase a, prm s e = e) ∧ ∀ B, P.lk A B → ∀ b ∈ B, P.g A a b = 0 → prm s b = b
  wB : ∀ B ∈ P.F, ∀ b ∈ B, ∃ s, (∀ e ∈ B.erase b, prm s e = e) ∧ ∀ A, P.lk A B → ∀ a ∈ A, P.h B b a = 0 → prm s a = a
  gA : ∀ s A B, P.lk A B → ∀ a ∈ A, (∀ e ∈ A.erase a, prm s e = e) → prm s a ≠ a → ∀ b ∈ B, prm s b = b → P.g A a b = 0
  gB : ∀ s A B, P.lk A B → ∀ b ∈ B, (∀ e ∈ B.erase b, prm s e = e) → prm s b ≠ b → ∀ a ∈ A, prm s a = a → P.h B b a = 0

namespace MR

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E} {I : Type}

def dual (M : MR P I) : MR P.dual I where
  act := M.act
  prm := M.prm
  fix_iff s z := (M.fix_iff s z).trans (forall_congr' fun x => by rw [or_comm]; rfl)
  dim := M.dim
  nf := M.nf
  wA := M.wB
  wB := M.wA
  gA s B A h := M.gB s A B h
  gB s B A h := M.gA s A B h

/-- **Lemma 2.1 (a)** -/
theorem mir_a (M : MR P I) {z : E} {A B : Finset X} (h : P.At z A B) {a : X} (ha : a ∈ A) (h0 : P.psi z a = 0) (hi : P.im A z a = 0) : ∃ s, M.act s z = z ∧ ∀ e ∈ A.erase a, M.prm s e = e := by
  obtain ⟨s, h1, h2⟩ := M.wA A (P.lkF h.1).1 a ha
  refine ⟨s, (M.fix_iff s z).2 fun x hx => ?_, h1⟩
  rcases hx with hx | hx
  · have hA : x ∈ A := by by_contra hn; exact hx (h.2.1 x hn)
    exact h1 x (Finset.mem_erase.2 ⟨fun e => hx (e ▸ h0), hA⟩)
  · have hB : x ∈ B := by by_contra hn; exact hx (h.2.2 x hn)
    refine h2 B h.1 x hB ?_
    rw [PM.im_eq h] at hi
    have h3 : P.g A a x * P.phi z x = 0 := by
      rcases P.rg h.1 a ha with h4 | h4
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun b hb => mul_nonneg (h4 b hb) (P.phi0 z b)).1 hi x hB
      · exact (Finset.sum_eq_zero_iff_of_nonpos fun b hb => mul_nonpos_of_nonpos_of_nonneg (h4 b hb) (P.phi0 z b)).1 hi x hB
    exact (mul_eq_zero.1 h3).resolve_right hx

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

open Filter Topology in
/-- **Lemma 2.1 (b)** -/
theorem mir_b (M : MR P I) (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i) {s : I} {z : E} (h : M.act s z = z) :
    ∃ A B, P.At z A B ∧ ∃ a ∈ A, P.psi z a = 0 ∧ P.im A z a = 0 := by
  classical
  let K : Submodule ℝ E := LinearMap.ker (M.act s - LinearMap.id)
  have hK : ∀ w, w ∈ K ↔ M.act s w = w := fun w => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  let fx : Finset X → Finset X := fun A => A.filter fun x => M.prm s x = x
  let gn : Finset X × Finset X → Finset E := fun Q => (fx Q.1).image P.r1 ∪ (fx Q.2).image P.r2
  let L : Finset X × Finset X → Submodule ℝ E := fun Q => Submodule.span ℝ (gn Q : Set E)
  have mL : ∀ w A B, P.At w A B → M.act s w = w → w ∈ L (A, B) := by
    intro w A B hw hs
    have h1 := (M.fix_iff s w).1 hs
    rw [hw.eq]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun a ha => ?_) (Submodule.sum_mem _ fun a ha => ?_)
    · by_cases h2 : P.psi w a = 0
      · rw [h2, zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨ha, h1 a (Or.inl h2)⟩)))))
    · by_cases h2 : P.phi w a = 0
      · rw [h2, zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨ha, h1 a (Or.inr h2)⟩)))))
  let S : Finset (Subspace ℝ K) := ((P.F ×ˢ P.F).image fun Q => (L Q).comap K.subtype).filter (· ≠ ⊤)
  obtain ⟨d, hd⟩ := (Set.ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem (s := S) (by simp [S]))
  have hd' : ∀ Q ∈ P.F ×ˢ P.F, (d : E) ∈ L Q → K ≤ L Q := by
    intro Q hQ hdQ
    have : (L Q).comap K.subtype = ⊤ := by
      by_contra hn
      exact hd (Set.mem_biUnion (x := (L Q).comap K.subtype) (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hQ, hn⟩)) hdQ)
    intro w hw
    have h1 : (⟨w, hw⟩ : K) ∈ (L Q).comap K.subtype := this ▸ Submodule.mem_top
    exact h1
  let w : ℝ → E := fun ε => z + ε • (d : E)
  have hwc : Continuous w := continuous_const.add (continuous_id.smul continuous_const)
  have hw0 : w 0 = z := by simp [w]
  have hws : ∀ ε, M.act s (w ε) = w ε := fun ε => by
    simp only [w]; rw [map_add, map_smul, h, (hK _).1 d.2]
  obtain ⟨⟨A, B⟩, hQ, hf⟩ := PM.freq (l := 𝓝[>] (0:ℝ)) (S := P.F ×ˢ P.F) (p := fun Q ε => P.At (w ε) Q.1 Q.2)
    fun ε => by obtain ⟨A, B, h1⟩ := P.at_ex (w ε); exact ⟨(A, B), Finset.mem_product.2 (P.lkF h1.1), h1⟩
  have hl := hf.exists.choose_spec.1
  have hz : P.At z A B := by
    refine ⟨hl, fun i hi => ?_, fun i hi => ?_⟩
    · have ht : Tendsto (fun ε => P.psi (w ε) i) (𝓝[>] (0:ℝ)) (𝓝 (P.psi (w 0) i)) := (((c1 i).comp hwc).tendsto 0).mono_left nhdsWithin_le_nhds
      have := (isClosed_singleton (x := (0:ℝ))).mem_of_frequently_of_tendsto (hf.mono fun ε hε => hε.2.1 i hi) ht
      rw [hw0] at this; exact this
    · have ht : Tendsto (fun ε => P.phi (w ε) i) (𝓝[>] (0:ℝ)) (𝓝 (P.phi (w 0) i)) := (((c2 i).comp hwc).tendsto 0).mono_left nhdsWithin_le_nhds
      have := (isClosed_singleton (x := (0:ℝ))).mem_of_frequently_of_tendsto (hf.mono fun ε hε => hε.2.2 i hi) ht
      rw [hw0] at this; exact this
  have hdL : (d : E) ∈ L (A, B) := by
    obtain ⟨ε, h1, h2⟩ := (hf.and_eventually self_mem_nhdsWithin).exists
    have h2' : (0:ℝ) < ε := h2
    have h3 := Submodule.sub_mem _ (mL _ _ _ h1 (hws ε)) (mL _ _ _ hz h)
    simp only [w, add_sub_cancel_left] at h3
    exact (Submodule.smul_mem_iff _ h2'.ne').1 h3
  have hle : Module.finrank ℝ K ≤ (fx A).card + (fx B).card :=
    (Submodule.finrank_mono (hd' _ hQ hdL)).trans ((finrank_span_finset_le_card _).trans ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)))
  have hdim := M.dim s
  obtain ⟨hA, hB⟩ := P.lkF hz.1
  have hlt : ∀ C ∈ P.F, (fx C).card < P.n := fun C hC => by
    rw [← P.cd hC]
    obtain ⟨a, ha, h1⟩ := M.nf s C hC
    exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h2 => h1 (Finset.mem_filter.1 (h2 ha)).2⟩
  have h1 := hlt A hA
  have h2 := hlt B hB
  have hcA : (fx A).card + 1 = P.n := by
    have : 2 * P.n ≤ Module.finrank ℝ K + 2 := hdim
    omega
  obtain ⟨a, ha, hsa⟩ := M.nf s A hA
  have hfe : fx A = A.erase a := Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_erase.2 ⟨fun e => hsa (e ▸ (Finset.mem_filter.1 hx).2), (Finset.mem_filter.1 hx).1⟩) (by
    rw [Finset.card_erase_of_mem ha, P.cd hA]; omega)
  have hfx := (M.fix_iff s z).1 h
  refine ⟨A, B, hz, a, ha, by by_contra hn; exact hsa (hfx a (Or.inl hn)), ?_⟩
  rw [PM.im_eq hz]
  refine Finset.sum_eq_zero fun b hb => ?_
  by_cases hb0 : P.phi z b = 0
  · rw [hb0, mul_zero]
  · rw [M.gA s A B hz.1 a ha (fun e he => by rw [← hfe] at he; exact (Finset.mem_filter.1 he).2) hsa b hb (hfx b (Or.inr hb0)), zero_mul]

/-- **Lemma 2.1** for the first copy -/
theorem mirror (M : MR P I) (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i) (z : E) :
    (∃ s, M.act s z = z) ↔ ∃ A B, P.At z A B ∧ ∃ a ∈ A, P.psi z a = 0 ∧ P.im A z a = 0 :=
  ⟨fun ⟨_, h⟩ => M.mir_b c1 c2 h, fun ⟨_, _, h, _, ha, h0, hi⟩ => (M.mir_a h ha h0 hi).imp fun _ h => h.1⟩

/-- **Lemma 2.1 (c)**, for the second copy -/
theorem mirror' (M : MR P I) (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i) (z : E) :
    (∃ s, M.act s z = z) ↔ ∃ A B, P.At z A B ∧ ∃ b ∈ B, P.phi z b = 0 ∧ P.re B z b = 0 :=
  (M.dual.mirror c2 c1 z).trans ⟨fun ⟨B, A, h, h1⟩ => ⟨A, B, P.At_dual.1 h, h1⟩, fun ⟨A, B, h, h1⟩ => ⟨B, A, P.At_dual.2 h, h1⟩⟩

end MR

end FLATCHARTS

namespace FLATCHARTS

open F1 F16 FUSSPL VIII11M

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `w` is a reflection of `W`: a conjugate of a simple reflection -/
def IsRf (cs : CoxeterSystem M W) (w : W) : Prop := ∃ (u : W) (i : B), w = u * cs.simple i * u⁻¹

end Defs

section Refl

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C D : Set (ℤ × B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))}

/-- the root of a reflection -/
theorem rf_root {w : W} (hw : IsRf cs w) : ∃ β : V, β ≠ 0 ∧ ∀ v, ρ cs w v = v - ip M β v • β := by
  obtain ⟨u, i, rfl⟩ := hw
  refine ⟨ρ cs u (simpleRoot i), fun h => ?_, fun v => ?_⟩
  · have := congrArg (ρ cs u⁻¹) h
    rw [rho_inv, map_zero] at this
    have h2 := DFunLike.congr_fun this i
    unfold simpleRoot at h2
    simp at h2
  · rw [rho_mul, rho_mul, rho_simple, map_sub, map_smul, rho_inv']
    congr 2
    rw [← ip_rho (cs := cs) u, rho_inv']

include hM hst hm2 in
/-- the vectors of a facet span the space -/
theorem y_span (hA : Fct χ st m C y f A) (s : ℤ) (v : V) : ∃ c : ℤ × B → ℝ, v = ∑ a ∈ Wn χ m C s, c a • y a := by
  have hm : 1 ≤ m := by omega
  obtain ⟨c, hc⟩ := l_span hM χ hm hst hA.clu s (ρ cs (f s)⁻¹ v)
  refine ⟨c, ?_⟩
  have := congrArg (ρ cs (f s)) hc
  rw [rho_inv', map_sum] at this
  rw [this]; exact Finset.sum_congr rfl fun a ha => by rw [map_smul, ← hA.el s a ha]

include hM hst in
theorem Wa_fix {w : W} {a : ℤ × B} {v : V} : Wa cs w (cl χ st m a v) = cl χ st m a v ↔ ρ cs w v = v := by
  rw [Wa_cl χ w a v]
  exact ⟨fun h => cl_inj hM χ hst h, fun h => by rw [h]⟩

include hM hst hm2 in
/-- a reflection fixes no facet pointwise -/
theorem rf_nf {w : W} (hw : IsRf cs w) {A : Finset Cl} (hAF : (A : Set Cl) ∈ Fcs χ st m) : ∃ a ∈ A, Wa cs w a ≠ a := by
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst hAF
  by_contra hn
  push Not at hn
  obtain ⟨β, h0, hβ⟩ := rf_root hw
  have h1 : ∀ v, ρ cs w v = v := fun v => by
    obtain ⟨c, hc⟩ := y_span hM χ hm2 hst hA 0 v
    rw [hc, map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, (Wa_fix hM χ hst).1 (hn _ (Finset.mem_coe.1 ((hA.vec _).2 ⟨a, ((mem_Wn χ).1 ha).1, rfl⟩)))]
  have h2 := hβ β
  rw [h1] at h2
  have h3 : ip M β β • β = 0 := by have := sub_eq_self.1 h2.symm; exact this
  rcases smul_eq_zero.1 h3 with h4 | h4
  · exact (ip_pos (cs := cs) h0).ne' h4
  · exact h0 h4

include hM hst in
/-- a vertex and its image in one facet are equal: `W` keeps the labels -/
theorem Wa_lab {w : W} (hA : Fct χ st m C y f A) {v : Cl} (hv : v ∈ A) (hw : Wa cs w v ∈ A) : Wa cs w v = v := by
  obtain ⟨a, ha, rfl⟩ := (hA.vec v).1 hv
  rw [Wa_cl χ w a (y a)] at hw ⊢
  obtain ⟨e, he, h1⟩ := (hA.vec _).1 hw
  obtain ⟨k, h2, -⟩ := (cl_iff hM χ hst).1 h1
  rw [h1, h2, FIVEFLIPS.vtx_lift hM χ hst hA ha k]

include hM hst hm2 in
/-- the reflection of the wall root of `A` at `a` (Lemma 1.3, with the root `f_s d_a`, `s = t_a`) -/
theorem wallA {A : Finset Cl} (hAF : (A : Set Cl) ∈ Fcs χ st m) {a : Cl} (ha : a ∈ A) : ∃ w, IsRf cs w ∧ (∀ e ∈ A.erase a, Wa cs w e = e) ∧
    ∀ A', LK χ st m A A' → ∀ b ∈ A', gV χ st m (A : Set Cl) a b = 0 → Wa cs w b = b := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst hAF
  obtain ⟨a0, ha0, rfl⟩ := (hA.vec a).1 ha
  let w : W := f a0.1 * (Fw χ a0.1 * cs.simple a0.2 * (Fw χ a0.1)⁻¹) * (f a0.1)⁻¹
  have hw : ∀ v, ρ cs w v = v - ip M (dv χ a0) (ρ cs (f a0.1)⁻¹ v) • ρ cs (f a0.1) (dv χ a0) := fun v => by
    simp only [w]; rw [rho_mul, rho_mul, refl_d, map_sub, map_smul, rho_inv']
  have h1 : ∀ e ∈ A.erase (cl χ st m a0 (y a0)), Wa cs w e = e := fun e he => by
    obtain ⟨hne, he⟩ := Finset.mem_erase.1 he
    obtain ⟨e0, he0, rfl⟩ := vlift hM χ hst hA a0.1 he
    obtain ⟨p1, p2, p3⟩ := (mem_Wn χ).1 he0
    refine (Wa_fix hM χ hst).2 ?_
    have h2 : bk χ a0 e0 = 0 := FIVEFLIPS.cp0 hM χ hA.clu.1 p1 ha0 (fun h => hne (by rw [h])) (by omega) (by omega)
    rw [hw, hA.el a0.1 e0 he0, rho_inv]
    unfold bk at h2
    rw [h2, zero_smul, sub_zero]
  refine ⟨w, ⟨f a0.1 * Fw χ a0.1, a0.2, by simp only [w, mul_inv_rev, mul_assoc]⟩, h1, fun A' h b hb h0 => ?_⟩
  obtain ⟨D, y', f', hB⟩ := fcs_ex hM χ hm hst h.2.1
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hA.clu D
  obtain ⟨b0, hb0, rfl⟩ := (hB.vec b).1 hb
  refine (Wa_fix hM χ hst).2 ?_
  rw [G_vec hM χ hm hst hA hB h.2.2 hG hb0, map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [map_smul]
  have hev := (hA.vec _).2 ⟨e, ((mem_Wn χ).1 he).1, rfl⟩
  by_cases h2 : cl χ st m e (y e) = cl χ st m a0 (y a0)
  · rw [← gV_eq hM χ hm hst hA hG hB.clu.1.pl hb0 he (y' b0), h2, h0, zero_smul, zero_smul]
  · rw [(Wa_fix hM χ hst).1 (h1 _ (Finset.mem_erase.2 ⟨h2, Finset.mem_coe.1 hev⟩))]

include hM hst hm2 in
theorem fixA {A A' : Finset Cl} (h : LK χ st m A A') {w : W} {a : Cl} (ha : a ∈ A) (h1 : ∀ e ∈ A.erase a, Wa cs w e = e) (h2 : Wa cs w a ≠ a) {b : Cl} (hb : b ∈ A') (h3 : Wa cs w b = b) :
    gV χ st m (A : Set Cl) a b = 0 := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst h.1
  obtain ⟨D, y', f', hB⟩ := fcs_ex hM χ hm hst h.2.1
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hA.clu D
  obtain ⟨b0, hb0, rfl⟩ := (hB.vec b).1 hb
  obtain ⟨a0, ha0, rfl⟩ := vlift hM χ hst hA (b0.1 - LL + 1) ha
  have h4 := (Wa_fix hM χ hst).1 h3
  have e1 := G_vec hM χ hm hst hA hB h.2.2 hG hb0
  have h5 : ∑ e ∈ Wn χ m C (b0.1 - LL + 1), G e b0 • (ρ cs w (y e) - y e) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← map_smul]
    rw [← map_sum, ← e1, h4, sub_self]
  rw [Finset.sum_eq_single a0 (fun e he hn => by
    have hev := (hA.vec _).2 ⟨e, ((mem_Wn χ).1 he).1, rfl⟩
    rw [(Wa_fix hM χ hst).1 (h1 _ (Finset.mem_erase.2 ⟨fun e1 => hn (cl_win hM χ hst he ha0 e1), Finset.mem_coe.1 hev⟩)), sub_self, smul_zero]) fun hn => absurd ha0 hn] at h5
  rw [gV_eq hM χ hm hst hA hG hB.clu.1.pl hb0 ha0 (y' b0)]
  exact (smul_eq_zero.1 h5).resolve_right fun h6 => h2 ((Wa_fix hM χ hst).2 (sub_eq_zero.1 h6))

include hM hst in
theorem Rm_inj {u v : Cl} (hu : u ∈ Vtx χ st m) (hv : v ∈ Vtx χ st m) (h : Rm χ st u = Rm χ st v) : u = v := by
  rw [← Ri_R hM χ hst hu, h, Ri_R hM χ hst hv]

theorem Wa_Rm (w : W) (v : Cl) : Wa cs w (Rm χ st v) = Rm χ st (Wa cs w v) := by
  unfold Wa Rm
  rw [Set.image_image, Set.image_image]
  exact Set.image_congr fun q _ => by simp

include hM hst in
theorem Wa_Rm_fix {A : Set Cl} (hA : A ∈ Fcs χ st m) (w : W) {v : Cl} (hv : v ∈ A) : Wa cs w (Rm χ st v) = Rm χ st v ↔ Wa cs w v = v := by
  rw [Wa_Rm]
  refine ⟨fun h => Rm_inj hM χ hst ?_ (fcs_vtx χ hA hv) h, fun h => by rw [h]⟩
  exact fcs_vtx χ (fcs_W χ w hA) ⟨v, hv, rfl⟩

include hM hst hm2 in
theorem wallB {A' : Finset Cl} (hBF : (A' : Set Cl) ∈ Fcs χ st m) {b : Cl} (hb : b ∈ A') : ∃ w, IsRf cs w ∧ (∀ e ∈ A'.erase b, Wa cs w e = e) ∧
    ∀ A, LK χ st m A A' → ∀ a ∈ A, hV χ st m (A' : Set Cl) b a = 0 → Wa cs w a = a := by
  have hm : 1 ≤ m := by omega
  obtain ⟨w, h1, h2, h3⟩ := wallA hM χ hm2 hst (A := RF χ st A') (by rw [coe_RF]; exact fcs_R hM χ hm hst hBF) (Finset.mem_image_of_mem _ hb)
  refine ⟨w, h1, fun e he => ?_, fun A h a ha h0 => ?_⟩
  · obtain ⟨hne, he⟩ := Finset.mem_erase.1 he
    exact (Wa_Rm_fix hM χ hst hBF w he).1 (h2 _ (Finset.mem_erase.2 ⟨fun h => hne (Rm_inj hM χ hst (fcs_vtx χ hBF he) (fcs_vtx χ hBF hb) h), Finset.mem_image_of_mem _ he⟩))
  · exact h3 A ((lk_RF hM χ hm2 hst h.1 h.2.1).2 h) a ha (by rw [coe_RF, (rot12 hM χ hm2 hst h ha hb).1, h0, neg_zero])

include hM hst hm2 in
theorem fixB {A A' : Finset Cl} (h : LK χ st m A A') {w : W} {b : Cl} (hb : b ∈ A') (h1 : ∀ e ∈ A'.erase b, Wa cs w e = e) (h2 : Wa cs w b ≠ b) {a : Cl} (ha : a ∈ A) (h3 : Wa cs w a = a) :
    hV χ st m (A' : Set Cl) b a = 0 := by
  have h' := (lk_RF hM χ hm2 hst h.1 h.2.1).2 h
  have := fixA hM χ hm2 hst h' (w := w) (Finset.mem_image_of_mem _ hb) (fun e he => by
    obtain ⟨hne, he⟩ := Finset.mem_erase.1 he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 he
    exact (Wa_Rm_fix hM χ hst h.2.1 w hu).2 (h1 u (Finset.mem_erase.2 ⟨fun e => hne (by rw [e]), hu⟩))) (fun e => h2 ((Wa_Rm_fix hM χ hst h.2.1 w hb).1 e)) ha h3
  rw [coe_RF, (rot12 hM χ hm2 hst h ha hb).1] at this
  linarith

/-- the fixed space of a reflection has codimension at most `2` in `V × V` -/
theorem rf_dim {w : W} (hw : IsRf cs w) : 2 * Fintype.card B ≤ Module.finrank ℝ (LinearMap.ker (FUSSRAY.wL cs w - LinearMap.id)) + 2 := by
  obtain ⟨β, -, hβ⟩ := rf_root hw
  let ψ : (V × V) →ₗ[ℝ] (ℝ × ℝ) := (ip M β).prodMap (ip M β)
  have h1 : LinearMap.ker ψ ≤ LinearMap.ker (FUSSRAY.wL cs w - LinearMap.id) := fun z hz => by
    have hz' : (ip M β z.1, ip M β z.2) = ((0:ℝ), (0:ℝ)) := hz
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    show (ρ cs w z.1, ρ cs w z.2) = z
    rw [hβ, hβ, (Prod.mk.inj hz').1, (Prod.mk.inj hz').2]; simp
  have h2 := Submodule.finrank_mono h1
  have h3 := LinearMap.finrank_range_add_finrank_ker ψ
  have h4 : Module.finrank ℝ (LinearMap.range ψ) ≤ 2 := (Submodule.finrank_le _).trans (by simp)
  have h5 : Module.finrank ℝ (V × V) = 2 * Fintype.card B := by rw [Module.finrank_prod, Module.finrank_finsupp_self, two_mul]
  omega

/-- the image of a facet -/
noncomputable def WF (cs : CoxeterSystem M W) (w : W) (A : Finset Cl) : Finset Cl := A.image (Wa cs w)

include hM hst hm2 in
theorem lk_WF (w : W) {A A' : Finset Cl} (h : LK χ st m A A') : LK χ st m (WF cs w A) (WF cs w A') := by
  have hm : 1 ≤ m := by omega
  unfold WF
  refine ⟨by rw [Finset.coe_image]; exact fcs_W χ w h.1, by rw [Finset.coe_image]; exact fcs_W χ w h.2.1, fun v hv v' hv' => ?_⟩
  rw [Finset.coe_image] at hv hv'
  obtain ⟨u, hu, rfl⟩ := hv
  obtain ⟨u', hu', rfl⟩ := hv'
  exact lk_W hM χ hm hst w (h.2.2 u hu u' hu')

theorem Wa_inv (w : W) (v : Cl) : Wa cs w (Wa cs w⁻¹ v) = v := by
  unfold Wa
  rw [Set.image_image]
  have : (fun q : (ℤ × B) × V => ((q.1, ρ cs w (ρ cs w⁻¹ q.2)) : (ℤ × B) × V)) = id := funext fun q => by rw [rho_inv']; rfl
  exact (congrArg (fun F => F '' v) this).trans (Set.image_id v)

theorem Wa_inj (w : W) : Function.Injective (Wa cs w : Cl → Cl) := fun u v h => by
  have h1 := Wa_inv (cs := cs) w⁻¹ u
  have h2 := Wa_inv (cs := cs) w⁻¹ v
  rw [inv_inv] at h1 h2
  rw [← h1, h, h2]

end Refl

end FLATCHARTS

namespace FLATCHARTS

open F1 F16 FUSSPL VIII11M

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

section Glob

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
/-- the points fixed by `w ∈ W`: all vertices of the coordinates are fixed -/
theorem fix_iff' (w : W) (z : V × V) : FUSSRAY.wL cs w z = z ↔ ∀ x, (psiV χ st m z x ≠ 0 ∨ phiV χ st m z x ≠ 0) → Wa cs w x = x := by
  have hm : 1 ≤ m := by omega
  obtain ⟨A, A', h⟩ := (MP hM χ hm2 hst).at_ex z
  have hl : LK χ st m A A' := h.1
  have he : z = ∑ a ∈ A, psiV χ st m z a • rv χ m false a + ∑ b ∈ A', phiV χ st m z b • rv χ m true b := h.eq
  have hp : ∀ i, i ∉ A → psiV χ st m z i = 0 := h.2.1
  have hq : ∀ i, i ∉ A' → phiV χ st m z i = 0 := h.2.2
  have hw : FUSSRAY.wL cs w z = ∑ a ∈ A, psiV χ st m z a • rv χ m false (Wa cs w a) + ∑ b ∈ A', phiV χ st m z b • rv χ m true (Wa cs w b) := by
    conv_lhs => rw [he]
    rw [map_add, map_sum, map_sum]
    congr 1
    · exact Finset.sum_congr rfl fun a ha => by rw [map_smul, W_rv χ w false (fcs_vtx χ hl.1 ha)]
    · exact Finset.sum_congr rfl fun a ha => by rw [map_smul, W_rv χ w true (fcs_vtx χ hl.2.1 ha)]
  constructor
  · intro hz
    have h1 := lk_WF hM χ hm2 hst w hl
    have ex : ∀ (S : Finset Cl) (p : Cl → ℝ) (b : Bool), ∑ a ∈ WF cs w S, p (Wa cs w⁻¹ a) • rv χ m b a = ∑ a ∈ S, p a • rv χ m b (Wa cs w a) := fun S p b => by
      unfold WF
      rw [Finset.sum_image fun a _ a' _ e => Wa_inj w e]
      refine Finset.sum_congr rfl fun a _ => ?_
      have := Wa_inv (cs := cs) w⁻¹ a
      rw [inv_inv] at this; rw [this]
    have ez : ∀ (S : Finset Cl) (p : Cl → ℝ), (∀ i, i ∉ S → p i = 0) → ∀ i, i ∉ WF cs w S → p (Wa cs w⁻¹ i) = 0 := fun S p hS i hi =>
      hS _ fun h2 => hi (by have := Finset.mem_image_of_mem (Wa cs w) h2; rwa [Wa_inv] at this)
    obtain ⟨u1, u2⟩ := (MP hM χ hm2 hst).uni h1 (fun i => psiV χ st m z (Wa cs w⁻¹ i)) (fun i => phiV χ st m z (Wa cs w⁻¹ i)) (fun i => (MP hM χ hm2 hst).psi0 z _) (fun i => (MP hM χ hm2 hst).phi0 z _) (ez _ _ hp) (ez _ _ hq) z
      (by
        show z = ∑ a ∈ WF cs w A, psiV χ st m z (Wa cs w⁻¹ a) • rv χ m false a + ∑ b ∈ WF cs w A', phiV χ st m z (Wa cs w⁻¹ b) • rv χ m true b
        rw [ex, ex]; exact hz.symm.trans hw)
    have inv' : ∀ x : Cl, Wa cs w⁻¹ (Wa cs w x) = x := fun x => by have := Wa_inv (cs := cs) w⁻¹ x; rwa [inv_inv] at this
    rintro x (hx | hx)
    · have h2 : psiV χ st m z (Wa cs w x) ≠ 0 := by
        have := congrFun u1 (Wa cs w x)
        rw [inv' x] at this
        exact fun e => hx (this.symm.trans e)
      obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst hl.1
      exact Wa_lab hM χ hst hA (by by_contra hn; exact hx (hp x hn)) (by by_contra hn; exact h2 (hp _ hn))
    · have h2 : phiV χ st m z (Wa cs w x) ≠ 0 := by
        have := congrFun u2 (Wa cs w x)
        rw [inv' x] at this
        exact fun e => hx (this.symm.trans e)
      obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst hl.2.1
      exact Wa_lab hM χ hst hA (by by_contra hn; exact hx (hq x hn)) (by by_contra hn; exact h2 (hq _ hn))
  · intro hx
    rw [hw]
    conv_rhs => rw [he]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h0 : psiV χ st m z a = 0
      · rw [h0, zero_smul, zero_smul]
      · rw [hx a (Or.inl h0)]
    · refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h0 : phiV χ st m z a = 0
      · rw [h0, zero_smul, zero_smul]
      · rw [hx a (Or.inr h0)]

/-- the reflections of `W` on the model -/
noncomputable def RP : MR (MP hM χ hm2 hst) {w : W // IsRf cs w} where
  act s := FUSSRAY.wL cs s.1
  prm s := Wa cs s.1
  fix_iff s z := fix_iff' hM χ hm2 hst s.1 z
  dim s := rf_dim s.2
  nf s A hA := rf_nf hM χ hm2 hst s.2 ((mem_Fs hM χ (by omega) hst).1 hA)
  wA A hA a ha := by
    obtain ⟨w, h1, h2, h3⟩ := wallA hM χ hm2 hst ((mem_Fs hM χ (by omega) hst).1 hA) ha
    exact ⟨⟨w, h1⟩, h2, h3⟩
  wB A hA a ha := by
    obtain ⟨w, h1, h2, h3⟩ := wallB hM χ hm2 hst ((mem_Fs hM χ (by omega) hst).1 hA) ha
    exact ⟨⟨w, h1⟩, h2, h3⟩
  gA s A B h a ha h1 h2 b hb h3 := fixA hM χ hm2 hst h ha h1 h2 hb h3
  gB s A B h b hb h1 h2 a ha h3 := fixB hM χ hm2 hst h hb h1 h2 ha h3

end Glob

end FLATCHARTS

namespace FLATCHARTS

open F1 F16 FUSSPL VIII11M

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

section Defs3

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- the data of a change of the chart at `z` from the facet `A` (cluster `C`, vectors `y`, group elements `f`) at the lift `a₀`: `A` is at `z`, `ψ_a(z) = 0` for `a = [a₀; y a₀]`, and
`q₀` is the previous complement of `a₀` in `C - a₀` (allowed if `Im Q^A(z)_a ≥ 0`) or the next one (allowed if `Im Q^A(z)_a ≤ 0`); `g e` is the coefficient `c_e`. So both are allowed if `Q^A(z)_a = 0`. -/
def Chg (χ : Bicolouring cs) (st : B → B) (m : ℕ) (z : (B →₀ ℝ) × (B →₀ ℝ)) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W) (a₀ q₀ : ℤ × B) (c : ℝ) (g : (ℤ × B) →₀ ℝ) : Prop :=
  Fct χ st m C y f (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∧ a₀ ∈ C ∧ z ∈ Stc χ st m A ∧ psiV χ st m z (cl χ st m a₀ (y a₀)) = 0 ∧
    ((FIVEFLIPS.IsNext χ st m (FIVEFLIPS.Rem χ st m C a₀) q₀ a₀ c g ∧ 0 ≤ (QU χ st m A z (cl χ st m a₀ (y a₀))).im) ∨
      (FIVEFLIPS.IsNext χ st m (FIVEFLIPS.Rem χ st m C a₀) a₀ q₀ c g ∧ (QU χ st m A z (cl χ st m a₀ (y a₀))).im ≤ 0))

open Classical in
/-- the new facet `A - a + a*`, `a = [a₀; y a₀]`, `a* = [q₀; ∑ c_e y_e - y a₀]` -/
noncomputable def newF (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (y : ℤ × B → B →₀ ℝ) (a₀ q₀ : ℤ × B) (g : (ℤ × B) →₀ ℝ) : Finset (Set ((ℤ × B) × (B →₀ ℝ))) :=
  insert (nwv χ st m y a₀ q₀ g) (A.erase (cl χ st m a₀ (y a₀)))

/-- `z` is on a mirror: a reflection of `W` (a conjugate of a simple reflection) fixes `z`; `W` acts on both parts of `V × V` -/
def OnMir (cs : CoxeterSystem M W) (z : (B →₀ ℝ) × (B →₀ ℝ)) : Prop :=
  ∃ w : W, IsRf cs w ∧ F16.CoxeterSystem.geometricRepresentation cs w z.1 = z.1 ∧ F16.CoxeterSystem.geometricRepresentation cs w z.2 = z.2

/-- **2.2 and Lemma 2.1**, the change of the chart and the mirrors -/
def FLAT3 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Prop :=
  (∀ C, IsCl χ st m C → ∀ a₀ ∈ C, (∃ q₀ c g, FIVEFLIPS.IsNext χ st m (FIVEFLIPS.Rem χ st m C a₀) q₀ a₀ c g) ∧ ∃ q₀ c g, FIVEFLIPS.IsNext χ st m (FIVEFLIPS.Rem χ st m C a₀) a₀ q₀ c g) ∧
  (∀ z A C y f a₀ q₀ c g, Chg χ st m z A C y f a₀ q₀ c g →
    nwv χ st m y a₀ q₀ g ∉ A ∧ z ∈ Stc χ st m (newF χ st m A y a₀ q₀ g) ∧
      (∃ A', LK χ st m A A' ∧ LK χ st m (newF χ st m A y a₀ q₀ g) A' ∧ z ∈ tau χ m (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) A' ∧ z ∈ tau χ m (newF χ st m A y a₀ q₀ g : Set (Set ((ℤ × B) × (B →₀ ℝ)))) A') ∧
      QU χ st m (newF χ st m A y a₀ q₀ g) z (nwv χ st m y a₀ q₀ g) = -QU χ st m A z (cl χ st m a₀ (y a₀)) ∧
      ∀ e ∈ A, e ≠ cl χ st m a₀ (y a₀) → QU χ st m (newF χ st m A y a₀ q₀ g) z e = QU χ st m A z e + (cfe χ st m y g e : ℂ) * QU χ st m A z (cl χ st m a₀ (y a₀))) ∧
  (∀ z A A₁, z ∈ Stc χ st m A → z ∈ Stc χ st m A₁ → Relation.ReflTransGen (fun S T => ∃ C y f a₀ q₀ c g, Chg χ st m z S C y f a₀ q₀ c g ∧ T = newF χ st m S y a₀ q₀ g) A A₁) ∧
  (∀ z A, z ∈ Stc χ st m A → ∀ a ∈ A, psiV χ st m z a = 0 → (QU χ st m A z a).im = 0 →
    ∃ w : W, IsRf cs w ∧ (∀ e ∈ A, e ≠ a → Wa cs w e = e) ∧ Wa cs w a ≠ a ∧ F16.CoxeterSystem.geometricRepresentation cs w z.1 = z.1 ∧ F16.CoxeterSystem.geometricRepresentation cs w z.2 = z.2) ∧
  (∀ z, OnMir cs z ↔ ∃ A, z ∈ Stc χ st m A ∧ ∃ a ∈ A, psiV χ st m z a = 0 ∧ (QU χ st m A z a).im = 0) ∧
  ∀ z, OnMir cs z ↔ ∃ A', z ∈ Std χ st m A' ∧ ∃ b ∈ A', phiV χ st m z b = 0 ∧ (QL χ st m A' z b).re = 0

end Defs3

/-- `FLAT3` for each finite irreducible Coxeter system, each two-colouring and each `m ≥ 2` -/
def UNIT_FLATCH3 : Prop :=
  ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m →
    (∃! st : B → B, ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → FLAT3 cs χ st m

section Prf3

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

theorem mir_wL (w : W) (z : V × V) : FUSSRAY.wL cs w z = z ↔ ρ cs w z.1 = z.1 ∧ ρ cs w z.2 = z.2 := by
  rw [Prod.ext_iff]; exact Iff.rfl

theorem newF_eq (A : Finset Cl) (y : ℤ × B → V) (a₀ q₀ : ℤ × B) (g : (ℤ × B) →₀ ℝ) : newF χ st m A y a₀ q₀ g = insert (nwv χ st m y a₀ q₀ g) (A.erase (cl χ st m a₀ (y a₀))) := by
  unfold newF; congr!

include hM hst hm2 in
theorem QU_im (A : Finset Cl) (z : V × V) (a : Cl) : (QU χ st m A z a).im = (MP hM χ hm2 hst).im A z a := by
  rw [QU_eq hM χ hm2 hst, PM.QA]; simp

include hM hst hm2 in
theorem QL_re (A : Finset Cl) (z : V × V) (a : Cl) : (QL χ st m A z a).re = (MP hM χ hm2 hst).re A z a := by
  rw [QL_eq hM χ hm2 hst]; simp

include hM hst hm2 in
/-- a change of the chart -/
theorem chg22 {z : V × V} {A : Finset Cl} {C : Set (ℤ × B)} {y : ℤ × B → V} {f : ℤ → W} {a₀ q₀ : ℤ × B} {c : ℝ} {g : (ℤ × B) →₀ ℝ} (h : Chg χ st m z A C y f a₀ q₀ c g) :
    nwv χ st m y a₀ q₀ g ∉ A ∧ (∃ A', (MP hM χ hm2 hst).At z A A' ∧ (MP hM χ hm2 hst).At z (newF χ st m A y a₀ q₀ g) A') ∧
      QU χ st m (newF χ st m A y a₀ q₀ g) z (nwv χ st m y a₀ q₀ g) = -QU χ st m A z (cl χ st m a₀ (y a₀)) ∧
      ∀ e ∈ A, e ≠ cl χ st m a₀ (y a₀) → QU χ st m (newF χ st m A y a₀ q₀ g) z e = QU χ st m A z e + (cfe χ st m y g e : ℂ) * QU χ st m A z (cl χ st m a₀ (y a₀)) := by
  obtain ⟨hA, ha₀, hz, h0, hs⟩ := h
  rw [Stc_eq hM χ hm2 hst] at hz
  obtain ⟨A', h1⟩ := hz
  have ha : cl χ st m a₀ (y a₀) ∈ A := Finset.mem_coe.1 ((hA.vec _).2 ⟨a₀, ha₀, rfl⟩)
  simp only [QU_im hM χ hm2 hst] at hs
  obtain ⟨s, hs1, hs2⟩ : ∃ s : Bool, (if s then FIVEFLIPS.IsNext χ st m (FIVEFLIPS.Rem χ st m C a₀) q₀ a₀ c g else FIVEFLIPS.IsNext χ st m (FIVEFLIPS.Rem χ st m C a₀) a₀ q₀ c g) ∧
      0 ≤ bsg s * (MP hM χ hm2 hst).im A z (cl χ st m a₀ (y a₀)) := by
    rcases hs with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact ⟨true, by simpa using h2, by simpa [bsg] using h3⟩
    · exact ⟨false, by simpa using h2, by simpa [bsg] using h3⟩
  obtain ⟨A₁, h2, h3⟩ := PM.row_at h1 ha s hs2
  obtain ⟨k1, k2, k3, -⟩ := flipA_ex hM χ hm2 hst hA ha₀ s hs1 A₁ h2.1 h3
  obtain ⟨g1, g2, g3, g4⟩ := PM.change h2 ha h0 k1 k2 k3
  rw [newF_eq]
  refine ⟨k1, ⟨A₁, h2, g1⟩, ?_, fun e he hne => ?_⟩
  · rw [QU_eq hM χ hm2 hst, QU_eq hM χ hm2 hst, PM.QA, PM.QA, g2, g3, show (MP hM χ hm2 hst).psi z (cl χ st m a₀ (y a₀)) = 0 from h0]
    push_cast; ring
  · rw [QU_eq hM χ hm2 hst, QU_eq hM χ hm2 hst, QU_eq hM χ hm2 hst, PM.QA, PM.QA, PM.QA, g4 e (Finset.mem_erase.2 ⟨hne, he⟩), show (MP hM χ hm2 hst).psi z (cl χ st m a₀ (y a₀)) = 0 from h0]
    push_cast; ring

include hM hst hm2 in
theorem flat3 : FLAT3 cs χ st m := by
  have hm : 1 ≤ m := by omega
  obtain ⟨k1, k2, -⟩ := crd_all hM χ hm2 hst
  refine ⟨fun C hC a₀ ha₀ => ?_, fun z A C y f a₀ q₀ c g h => ?_, fun z A A₁ h h' => ?_, fun z A h a ha h0 hi => ?_, fun z => ?_, fun z => ?_⟩
  · obtain ⟨h1, h2, -⟩ := FIVEFLIPS.flip1 χ hM hm2 hst C hC a₀ ha₀
    exact ⟨h2, h1⟩
  · obtain ⟨h1, ⟨A', h2, h3⟩, h4, h5⟩ := chg22 hM χ hm2 hst h
    refine ⟨h1, ?_, ⟨A', h2.1, h3.1, (tau_iff hM χ hm2 hst h2.1 z).2 h2, (tau_iff hM χ hm2 hst h3.1 z).2 h3⟩, h4, h5⟩
    rw [Stc_eq hM χ hm2 hst]; exact ⟨A', h3⟩
  · rw [Stc_eq hM χ hm2 hst] at h h'
    obtain ⟨A', h⟩ := h
    obtain ⟨A₁', h'⟩ := h'
    refine Relation.ReflTransGen.mono (fun S T ⟨D, a, g1, g2, g3, g4, g5, g6⟩ => ?_) _ _ (PM.chain h h')
    have hS : (S : Set Cl) ∈ Fcs χ st m := g1.1.1
    obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst hS
    obtain ⟨a₀, ha₀, rfl⟩ := (hA.vec a).1 g3
    obtain ⟨⟨b₁, c₁, g₁, hn⟩, ⟨b₂, c₂, g₂, hp⟩, -⟩ := FIVEFLIPS.flip1 χ hM hm2 hst C hA.clu a₀ ha₀
    have hzS : z ∈ Stc χ st m S := by rw [Stc_eq hM χ hm2 hst]; exact ⟨D, g1⟩
    obtain ⟨s, hs⟩ := PM.rgs g1.1 g3
    have hs' : 0 ≤ bsg s * (MP hM χ hm2 hst).im S z (cl χ st m a₀ (y a₀)) := by
      rw [PM.im_eq g1, Finset.mul_sum]
      exact Finset.sum_nonneg fun b hb => by rw [← mul_assoc]; exact mul_nonneg (hs b hb) ((MP hM χ hm2 hst).phi0 z b)
    cases s
    · obtain ⟨-, -, -, u⟩ := flipA_ex hM χ hm2 hst hA ha₀ false (q0 := b₁) (c0 := c₁) (g := g₁) (by simpa using hn) D g1.1 hs
      exact ⟨C, y, f, a₀, b₁, c₁, g₁, ⟨hA, ha₀, hzS, g4, Or.inr ⟨hn, by rw [QU_im hM χ hm2 hst]; simpa [bsg] using hs'⟩⟩, by rw [newF_eq]; exact u T g2.1 g5 g6⟩
    · obtain ⟨-, -, -, u⟩ := flipA_ex hM χ hm2 hst hA ha₀ true (q0 := b₂) (c0 := c₂) (g := g₂) (by simpa using hp) D g1.1 hs
      exact ⟨C, y, f, a₀, b₂, c₂, g₂, ⟨hA, ha₀, hzS, g4, Or.inl ⟨hp, by rw [QU_im hM χ hm2 hst]; simpa [bsg] using hs'⟩⟩, by rw [newF_eq]; exact u T g2.1 g5 g6⟩
  · rw [Stc_eq hM χ hm2 hst] at h
    obtain ⟨A', h⟩ := h
    rw [QU_im hM χ hm2 hst] at hi
    obtain ⟨s, h1, h2⟩ := (RP hM χ hm2 hst).mir_a h ha h0 hi
    have h3 : ∀ e ∈ A, e ≠ a → Wa cs s.1 e = e := fun e he hne => h2 e (Finset.mem_erase.2 ⟨hne, he⟩)
    refine ⟨s.1, s.2, h3, fun h4 => ?_, (mir_wL s.1 z).1 h1⟩
    obtain ⟨x, hx, hx'⟩ := rf_nf hM χ hm2 hst s.2 h.1.1
    by_cases e : x = a
    · exact hx' (e ▸ h4)
    · exact hx' (h3 x hx e)
  · have := (RP hM χ hm2 hst).mirror k1 k2 z
    constructor
    · rintro ⟨w, hw, h1⟩
      obtain ⟨A, A', h2, a, ha, h3, h4⟩ := this.1 ⟨⟨w, hw⟩, (mir_wL w z).2 h1⟩
      exact ⟨A, by rw [Stc_eq hM χ hm2 hst]; exact ⟨A', h2⟩, a, ha, h3, by rw [QU_im hM χ hm2 hst]; exact h4⟩
    · rintro ⟨A, h1, a, ha, h3, h4⟩
      rw [Stc_eq hM χ hm2 hst] at h1
      obtain ⟨A', h2⟩ := h1
      rw [QU_im hM χ hm2 hst] at h4
      obtain ⟨s, h5⟩ := this.2 ⟨A, A', h2, a, ha, h3, h4⟩
      exact ⟨s.1, s.2, (mir_wL s.1 z).1 h5⟩
  · have := (RP hM χ hm2 hst).mirror' k1 k2 z
    constructor
    · rintro ⟨w, hw, h1⟩
      obtain ⟨A, A', h2, a, ha, h3, h4⟩ := this.1 ⟨⟨w, hw⟩, (mir_wL w z).2 h1⟩
      exact ⟨A', by rw [Std_eq hM χ hm2 hst]; exact ⟨A, (PM.At_dual _).2 h2⟩, a, ha, h3, by rw [QL_re hM χ hm2 hst]; exact h4⟩
    · rintro ⟨A', h1, a, ha, h3, h4⟩
      rw [Std_eq hM χ hm2 hst] at h1
      obtain ⟨A, h2⟩ := h1
      rw [QL_re hM χ hm2 hst] at h4
      obtain ⟨s, h5⟩ := this.2 ⟨A, A', (PM.At_dual _).1 h2, a, ha, h3, h4⟩
      exact ⟨s.1, s.2, (mir_wL s.1 z).1 h5⟩

end Prf3

theorem unitProof_FLATCH3 : UNIT_FLATCH3 := by
  intro B W _ _ _ _ M cs hM χ m hm2
  exact ⟨(FIVEFLIPS.unitProof_FIVEFLIPS2 cs hM χ m hm2).1, fun st hst => flat3 hM χ hm2 hst⟩

end FLATCHARTS
