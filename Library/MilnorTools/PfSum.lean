/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.WaRmFix

@[expose] public section

/-!
# The symmetries of the flat charts

HAND PROOF of `flat5`. A point `z` of the star of the facet `A` is `∑_(a ∈ A) ψ_a ρ_1(a) + ∑_(b ∈ A') φ_b ρ_2(b)` with a linked facet `A'` and `ψ, φ ≥ 0`. These numbers are unique, and the chart is `QU_A(z)_a = ψ_a + i ∑_b g_ab φ_b`.
1. `pf` is the push-forward of coordinates along a map of vertices, and `pf_sum` is the change of the sum. `push1`: let a linear map carry the `ρ_1(a)` to `ρ_1(σ a)` and the `ρ_2(b)` to `ρ_2(τ b)`, and let the images of `A`, `A'` be linked. Then the coordinates of the image point are the push-forwards, because the coordinates are unique. `push2` is the case in which the map exchanges the two copies.
2. `w ∈ W`: use `push1` with `σ = τ = w`. Linked facets go to linked facets and the entries `g_ab` do not change. So the chart at `wz` is the chart at `z`.
3. A real `r ≥ 0`: the coordinates are multiplied by `r`, so the chart is multiplied by `r`.
4. Multiplication by `ζ`: it carries `ρ_1(a)` to `ρ_2(a)` and `ρ_2(b)` to `ρ_1` of the rotated vertex. Use `push2`. The entries `g` of the new pair are the negatives of the entries `h` of the old pair, so the chart of the first kind at `ζz` is `-i` times the chart of the second kind at `z`.
5. Complex conjugation: use `push1` with the two reflections of the complex. The entries `g_ab` change the sign, so the chart becomes its complex conjugate.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

namespace FLATCHARTS

open F1 F16 FUSSPL VIII11M

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

section Defs5

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}

open Classical in
/-- the image of a finite set of vertices -/
noncomputable def img (σ : Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ))) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) : Finset (Set ((ℤ × B) × (B →₀ ℝ))) := A.image σ

/-- **2.3 (a), (b), (c)**, the symmetries of the charts under `W`, the scaling, the multiplication by `ζ` and the complex conjugation -/
def FLAT5 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Prop :=
  (∀ w : W, ∀ z A, z ∈ Stc χ st m A → FUSSRAY.wL cs w z ∈ Stc χ st m (img (Wa cs w) A) ∧ ∀ a ∈ A, QU χ st m (img (Wa cs w) A) (FUSSRAY.wL cs w z) (Wa cs w a) = QU χ st m A z a) ∧
  (∀ r : ℝ, 0 ≤ r → ∀ z A, z ∈ Stc χ st m A → r • z ∈ Stc χ st m A ∧ ∀ a ∈ A, QU χ st m A (r • z) a = r * QU χ st m A z a) ∧
  (∀ z A', z ∈ Std χ st m A' → ze χ m z ∈ Stc χ st m (img (Rm χ st) A') ∧ ∀ b ∈ A', QU χ st m (img (Rm χ st) A') (ze χ m z) (Rm χ st b) = -Complex.I * QL χ st m A' z b) ∧
  ∀ z A, z ∈ Stc χ st m A → cjL B z ∈ Stc χ st m (img S1 A) ∧ ∀ a ∈ A, QU χ st m (img S1 A) (cjL B z) (S1 a) = (starRingEnd ℂ) (QU χ st m A z a)

end Defs5

section Push

variable {X : Type} [DecidableEq X]

/-- the push-forward of a coordinate vector -/
noncomputable def pf (σ : X → X) (A : Finset X) (p : X → ℝ) (v : X) : ℝ := ∑ a ∈ A, if σ a = v then p a else 0

theorem pf_sum {N : Type} [AddCommGroup N] [Module ℝ N] (σ : X → X) (A : Finset X) (p : X → ℝ) (F : X → N) : ∑ v ∈ A.image σ, pf σ A p v • F v = ∑ a ∈ A, p a • F (σ a) := by
  unfold pf
  simp only [Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a ha => by rw [Finset.sum_ite_eq, if_pos (Finset.mem_image_of_mem _ ha)]

theorem pf_nn (σ : X → X) (A : Finset X) {p : X → ℝ} (h : ∀ i, 0 ≤ p i) (v : X) : 0 ≤ pf σ A p v := Finset.sum_nonneg fun a _ => by split_ifs; exacts [h a, le_rfl]

theorem pf_off (σ : X → X) (A : Finset X) (p : X → ℝ) (v : X) (hv : v ∉ A.image σ) : pf σ A p v = 0 := Finset.sum_eq_zero fun a ha => if_neg fun h : σ a = v => hv (h ▸ Finset.mem_image_of_mem _ ha)

theorem pf_at (σ : X → X) (A : Finset X) (p : X → ℝ) (hσ : ∀ a ∈ A, ∀ b ∈ A, σ a = σ b → a = b) {a : X} (ha : a ∈ A) : pf σ A p (σ a) = p a := by
  unfold pf
  rw [Finset.sum_eq_single_of_mem a ha fun b hb hne => if_neg fun h => hne (hσ b hb a ha h), if_pos rfl]

end Push

section Prf5

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C : Set (ℤ × B)} {y : ℤ × B → (B →₀ ℝ)} {f : ℤ → W} {A : Set (Set ((ℤ × B) × (B →₀ ℝ)))}

theorem img_eq (σ : Cl → Cl) (A : Finset Cl) : img σ A = A.image σ := by unfold img; congr!

/-- the facet `w A` -/
theorem fct_W (w : W) (hA : Fct χ st m C y f A) : Fct χ st m C (fun x => ρ cs w (y x)) (fun s => w * f s) (Wa cs w '' A) where
  clu := hA.clu
  vec v := by
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (hA.vec u).1 hu
      exact ⟨a, ha, Wa_cl χ w a (y a)⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, (hA.vec _).2 ⟨a, ha, rfl⟩, Wa_cl χ w a (y a)⟩
  tw a ha := by
    show ρ cs w (y (shk χ st m 1 a)) = sgv m (ρ cs w (y a))
    rw [hA.tw a ha, sgv_sg, sgv_sg, map_smul]
  el s a ha := by
    show ρ cs w (y a) = ρ cs (w * f s) (lv χ a)
    rw [hA.el s a ha, rho_mul]

include hM hst hm2 in
/-- `G^(wA, wA') = G^(A, A')` -/
theorem gV_W (w : W) {A A' : Finset Cl} (h : LK χ st m A A') {a b : Cl} (ha : a ∈ A) (hb : b ∈ A') : gV χ st m (Wa cs w '' (A : Set Cl)) (Wa cs w a) (Wa cs w b) = gV χ st m (A : Set Cl) a b := by
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst h.1
  obtain ⟨D, y', f', hA'⟩ := fcs_ex hM χ hm hst h.2.1
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hA.clu D
  obtain ⟨b0, hb0, rfl⟩ := (hA'.vec b).1 hb
  obtain ⟨a0, ha0, rfl⟩ := vlift hM χ hst hA (b0.1 - LL + 1) ha
  rw [gV_eq hM χ hm hst hA hG hA'.clu.1.pl hb0 ha0, Wa_cl, Wa_cl]
  exact gV_eq hM χ hm hst (fct_W χ w hA) hG hA'.clu.1.pl hb0 ha0 _

include hM in
/-- `d_x̄ = - c d_x` -/
theorem dv_br {x : ℤ × B} (hx : IsPl χ x) : dv χ (br x) = -ρ cs (χ.prod false) (dv χ x) := by
  have h1 : ρ cs (χ.prod false * χ.prod true) (ρ cs (χ.prod true) (lv χ x)) = ρ cs (χ.prod false) (lv χ x) := by rw [rho_mul, col_sq]
  have h2 : ρ cs (χ.prod false) (ρ cs (χ.prod false * χ.prod true) (lv χ x)) = ρ cs (χ.prod true) (lv χ x) := by rw [rho_mul, col_sq]
  rw [dl hM χ (br_pl χ hx), lv_br hM χ hx, dl hM χ hx, map_sub, h1, h2]; abel

include hM hst hm2 in
/-- the facet `S A` -/
theorem fct_S (hA : Fct χ st m C y f A) : Fct χ st m (br '' C) (fun x => y (br x)) (fun s => f (-s - LL + 1) * χ.prod true) (S1 '' A) where
  clu := cl_map χ br_br br_br (fun _ h => PC_br hM χ (by omega) hst h) (fun _ h => PC_br hM χ (by omega) hst h) hA.clu
  vec v := by
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (hA.vec u).1 hu
      exact ⟨br a, ⟨a, ha, rfl⟩, by rw [S1_cl, br_br]⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨_, (hA.vec _).2 ⟨a, ha, rfl⟩, by rw [S1_cl, br_br]⟩
  tw := by
    rintro _ ⟨a, ha, rfl⟩
    show y (br (shk χ st m 1 (br a))) = sgv m (y (br (br a)))
    rw [sh_br, br_br, br_br, tw_all hM χ hst hA.clu.1 hA.tw ha (-1), mul_neg, sgv_neg', mul_one]
  el s := by
    rintro x hx
    obtain ⟨⟨a, ha, rfl⟩, h2, h3⟩ := (mem_Wn χ).1 hx
    show y (br (br a)) = ρ cs (f (-s - LL + 1) * χ.prod true) (lv χ (br a))
    have h2' : s ≤ -a.1 := h2
    have h3' : -a.1 ≤ s + LL - 1 := h3
    rw [br_br, lv_br hM χ (hA.clu.1.pl a ha), rho_mul, col_sq]
    exact hA.el _ a ((mem_Wn χ).2 ⟨ha, by omega, by omega⟩)

include hM hst hm2 in
/-- `H^(SA', SA)_(Sa, Sb) = G^(A, A')_ab` (the linked pair is `(SA', SA)`) -/
theorem cf_S {A : Finset Cl} (hAF : (A : Set Cl) ∈ Fcs χ st m) {a b : Cl} (ha : a ∈ A) (hb : b ∈ Vtx χ st m) : hV χ st m (S1 '' (A : Set Cl)) (S1 a) (S1 b) = gV χ st m (A : Set Cl) a b := by
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst hAF
  obtain ⟨z, g, hz, rfl⟩ := hb
  obtain ⟨c, hc⟩ := d_span hM χ hm hst hA.clu (z.1 + (1 - LL)) (dv χ z)
  obtain ⟨a0, ha0, rfl⟩ := vlift hM χ hst hA (z.1 + (1 - LL)) ha
  obtain ⟨p1, p2, p3⟩ := (mem_Wn χ).1 ha0
  have t : ∀ b : ℤ × B, (br b).1 = -b.1 := fun _ => rfl
  unfold hV gV
  rw [cf_eq hM χ hm hst hA p1 hz p2 p3 hc, S1_cl, S1_cl]
  have hS := fct_S hM χ hm2 hst hA
  have hc' : dv χ (br z) = ∑ e ∈ Wn χ m (br '' C) ((br z).1 + 0), c (br e) • dv χ e := by
    rw [dv_br hM χ hz, hc, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' br br (fun e he => ?_) (fun e he => ?_) (fun e _ => br_br e) (fun e _ => br_br e) (fun e he => ?_)
    · obtain ⟨q1, q2, q3⟩ := (mem_Wn χ).1 he
      exact (mem_Wn χ).2 ⟨⟨e, q1, rfl⟩, by rw [t, t]; omega, by rw [t, t]; omega⟩
    · obtain ⟨⟨e, q1, rfl⟩, q2, q3⟩ := (mem_Wn χ).1 he
      rw [t, t] at q2 q3
      rw [br_br]
      exact (mem_Wn χ).2 ⟨q1, by omega, by omega⟩
    · rw [br_br, dv_br hM χ (hA.clu.1.pl e ((mem_Wn χ).1 he).1), map_smul, smul_neg]
  have := cf_eq hM χ hm hst hS (x := br a0) (z := br z) (δ := 0) ⟨a0, p1, rfl⟩ (br_pl χ hz) (by rw [t, t]; omega) (by rw [t, t]; omega) hc' (ρ cs g (lv χ z))
  simp only [br_br] at this
  exact this

include hM hst hm2 in
/-- `G^(SA, RSA')_(Sa, RSb) = - G^(A, A')_ab`; `RS` is the map `VIII11M.S2`, `R^-1` the map `VIII11M.Rm` -/
theorem gV_S {A A' : Finset Cl} (h : LK χ st m A A') (h' : LK χ st m (A.image S1) (A'.image (S2 χ st))) {a b : Cl} (ha : a ∈ A) (hb : b ∈ A') :
    gV χ st m (S1 '' (A : Set Cl)) (S1 a) (S2 χ st b) = -gV χ st m (A : Set Cl) a b := by
  have h1 := (rot12 hM χ hm2 hst h' (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb)).2
  have hv := fcs_vtx χ h.2.1 hb
  rw [Finset.coe_image, S2_eq, R_Ri hM χ hst (vS1 hM χ hv), cf_S hM χ hm2 hst h.1 ha hv, ← S2_eq] at h1
  linarith

include hM hst hm2 in
/-- a linear map that carries the rays of `cone(A, A')` to rays, first copy to first copy -/
theorem push1 {φ : (V × V) →ₗ[ℝ] (V × V)} {σ τ : Cl → Cl} {z : V × V} {A A' : Finset Cl} (h : (MP hM χ hm2 hst).At z A A') (h' : LK χ st m (A.image σ) (A'.image τ))
    (h1 : ∀ a ∈ A, φ (rv χ m false a) = rv χ m false (σ a)) (h2 : ∀ a ∈ A', φ (rv χ m true a) = rv χ m true (τ a)) :
    psiV χ st m (φ z) = pf σ A (psiV χ st m z) ∧ phiV χ st m (φ z) = pf τ A' (phiV χ st m z) := by
  refine (MP hM χ hm2 hst).uni h' _ _ (pf_nn σ A ((MP hM χ hm2 hst).psi0 z)) (pf_nn τ A' ((MP hM χ hm2 hst).phi0 z)) (pf_off σ A _) (pf_off τ A' _) _ ?_
  rw [pf_sum, pf_sum]
  conv_lhs => rw [h.eq]
  rw [map_add, map_sum, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun a ha => by rw [map_smul]; exact congrArg _ (h1 a ha)
  · exact Finset.sum_congr rfl fun a ha => by rw [map_smul]; exact congrArg _ (h2 a ha)

include hM hst hm2 in
/-- the same, with the copies exchanged -/
theorem push2 {φ : (V × V) →ₗ[ℝ] (V × V)} {σ τ : Cl → Cl} {z : V × V} {A A' : Finset Cl} (h : (MP hM χ hm2 hst).At z A A') (h' : LK χ st m (A'.image τ) (A.image σ))
    (h1 : ∀ a ∈ A, φ (rv χ m false a) = rv χ m true (σ a)) (h2 : ∀ a ∈ A', φ (rv χ m true a) = rv χ m false (τ a)) :
    psiV χ st m (φ z) = pf τ A' (phiV χ st m z) ∧ phiV χ st m (φ z) = pf σ A (psiV χ st m z) := by
  refine (MP hM χ hm2 hst).uni h' _ _ (pf_nn τ A' ((MP hM χ hm2 hst).phi0 z)) (pf_nn σ A ((MP hM χ hm2 hst).psi0 z)) (pf_off τ A' _) (pf_off σ A _) _ ?_
  rw [pf_sum, pf_sum]
  conv_lhs => rw [h.eq]
  rw [map_add, map_sum, map_sum, add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun a ha => by rw [map_smul]; exact congrArg _ (h2 a ha)
  · exact Finset.sum_congr rfl fun a ha => by rw [map_smul]; exact congrArg _ (h1 a ha)

include hM hst hm2 in
/-- the chart at a point, from a pair and the coordinates -/
theorem QU_at {z : V × V} {A A' : Finset Cl} (h : (MP hM χ hm2 hst).At z A A') (a : Cl) : QU χ st m A z a = psiV χ st m z a + Complex.I * (∑ b ∈ A', phiV χ st m z b • gV χ st m (A : Set Cl) a b : ℝ) := by
  rw [QU_eq hM χ hm2 hst, PM.QA, PM.im_eq h, Finset.sum_congr rfl fun b _ => mul_comm _ _]; rfl

include hM hst hm2 in
theorem flat5 : FLAT5 cs χ st m := by
  have hm : 1 ≤ m := by omega
  refine ⟨fun w z A hz => ?_, fun r hr z A hz => ?_, fun z A' hz => ?_, fun z A hz => ?_⟩
  · rw [Stc_eq hM χ hm2 hst] at hz
    obtain ⟨A', h⟩ := hz
    have hl : LK χ st m (A.image (Wa cs w)) (A'.image (Wa cs w)) := lk_WF hM χ hm2 hst w h.1
    obtain ⟨u1, u2⟩ := push1 hM χ hm2 hst h hl (φ := FUSSRAY.wL cs w) (fun a ha => W_rv χ w false (fcs_vtx χ h.1.1 ha)) (fun a ha => W_rv χ w true (fcs_vtx χ h.1.2.1 ha))
    have h' : (MP hM χ hm2 hst).At (FUSSRAY.wL cs w z) (A.image (Wa cs w)) (A'.image (Wa cs w)) := ⟨hl, fun i hi => (congrFun u1 i).trans (pf_off _ _ _ i hi), fun i hi => (congrFun u2 i).trans (pf_off _ _ _ i hi)⟩
    rw [img_eq, Stc_eq hM χ hm2 hst]
    refine ⟨⟨_, h'⟩, fun a ha => ?_⟩
    rw [QU_at hM χ hm2 hst h', QU_at hM χ hm2 hst h, u1, u2, pf_at _ _ _ (fun a _ b _ e => Wa_inj w e) ha, pf_sum]
    congr 3
    exact Finset.sum_congr rfl fun b hb => by rw [Finset.coe_image, gV_W hM χ hm2 hst w h.1 ha hb]
  · rw [Stc_eq hM χ hm2 hst] at hz ⊢
    obtain ⟨A', h⟩ := hz
    obtain ⟨u1, u2⟩ := (MP hM χ hm2 hst).uni h.1 (fun i => r * psiV χ st m z i) (fun i => r * phiV χ st m z i) (fun i => mul_nonneg hr ((MP hM χ hm2 hst).psi0 z i)) (fun i => mul_nonneg hr ((MP hM χ hm2 hst).phi0 z i))
      (fun i hi => by rw [show psiV χ st m z i = 0 from h.2.1 i hi, mul_zero]) (fun i hi => by rw [show phiV χ st m z i = 0 from h.2.2 i hi, mul_zero]) (r • z) (by
        conv_lhs => rw [h.eq]
        rw [smul_add, Finset.smul_sum, Finset.smul_sum]; simp only [smul_smul]; rfl)
    have u1' : psiV χ st m (r • z) = fun i => r * psiV χ st m z i := u1
    have u2' : phiV χ st m (r • z) = fun i => r * phiV χ st m z i := u2
    have h' : (MP hM χ hm2 hst).At (r • z) A A' := ⟨h.1, fun i hi => (congrFun u1 i).trans (by rw [show psiV χ st m z i = 0 from h.2.1 i hi, mul_zero]), fun i hi => (congrFun u2 i).trans (by rw [show phiV χ st m z i = 0 from h.2.2 i hi, mul_zero])⟩
    refine ⟨⟨_, h'⟩, fun a ha => ?_⟩
    rw [QU_at hM χ hm2 hst h', QU_at hM χ hm2 hst h, u1', u2']
    simp only [smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    push_cast; ring
  · rw [Std_eq hM χ hm2 hst] at hz
    obtain ⟨A, h⟩ := hz
    have h : (MP hM χ hm2 hst).At z A A' := (PM.At_dual _).1 h
    have hl : LK χ st m (A'.image (Rm χ st)) (A.image id) := by rw [Finset.image_id]; exact (lk_RF hM χ hm2 hst h.1.1 h.1.2.1).2 h.1
    obtain ⟨u1, u2⟩ := push2 hM χ hm2 hst h hl (φ := ze χ m) (fun a ha => ze_1 χ (fcs_vtx χ h.1.1 ha)) (fun a ha => ze_2 hM χ hst (fcs_vtx χ h.1.2.1 ha))
    have h' : (MP hM χ hm2 hst).At (ze χ m z) (A'.image (Rm χ st)) (A.image id) := ⟨hl, fun i hi => (congrFun u1 i).trans (pf_off _ _ _ i hi), fun i hi => (congrFun u2 i).trans (pf_off _ _ _ i hi)⟩
    rw [img_eq, Stc_eq hM χ hm2 hst]
    refine ⟨⟨_, h'⟩, fun b hb => ?_⟩
    rw [QU_at hM χ hm2 hst h', QL_eq hM χ hm2 hst, PM.re_eq h, u1, u2, pf_at _ _ _ (fun a ha b hb e => Rm_inj hM χ hst (fcs_vtx χ h.1.2.1 ha) (fcs_vtx χ h.1.2.1 hb) e) hb, pf_sum]
    have e : ∑ a ∈ A, psiV χ st m z a • gV χ st m (A'.image (Rm χ st) : Finset Cl) (Rm χ st b) (id a) = -∑ a ∈ A, (MP hM χ hm2 hst).h A' b a * (MP hM χ hm2 hst).psi z a := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.coe_image, id, (rot12 hM χ hm2 hst h.1 ha hb).1, smul_eq_mul]
      show _ = -(hV χ st m (A' : Set Cl) b a * psiV χ st m z a)
      ring
    rw [e]
    show ((phiV χ st m z b : ℝ) : ℂ) + _ = -Complex.I * (_ + Complex.I * ((phiV χ st m z b : ℝ) : ℂ))
    push_cast
    linear_combination (phiV χ st m z b : ℂ) * Complex.I_mul_I
  · rw [Stc_eq hM χ hm2 hst] at hz
    obtain ⟨A', h⟩ := hz
    have hl : LK χ st m (A.image S1) (A'.image (S2 χ st)) := by
      refine ⟨by rw [Finset.coe_image]; exact fcs_S1 hM χ hm hst h.1.1, by rw [Finset.coe_image]; exact fcs_S2 hM χ hm hst h.1.2.1, fun v hv v' hv' => ?_⟩
      rw [Finset.coe_image] at hv hv'
      obtain ⟨u, hu, rfl⟩ := hv
      obtain ⟨u', hu', rfl⟩ := hv'
      exact lk_S hM χ hm hst (h.1.2.2 u hu u' hu')
    obtain ⟨u1, u2⟩ := push1 hM χ hm2 hst h hl (φ := cjL B) (fun a ha => cj_1 χ (fcs_vtx χ h.1.1 ha)) (fun a ha => cj_2 hM χ hst (fcs_vtx χ h.1.2.1 ha))
    have h' : (MP hM χ hm2 hst).At (cjL B z) (A.image S1) (A'.image (S2 χ st)) := ⟨hl, fun i hi => (congrFun u1 i).trans (pf_off _ _ _ i hi), fun i hi => (congrFun u2 i).trans (pf_off _ _ _ i hi)⟩
    rw [img_eq, Stc_eq hM χ hm2 hst]
    refine ⟨⟨_, h'⟩, fun a ha => ?_⟩
    have inj : ∀ a ∈ A, ∀ b ∈ A, S1 a = S1 b → a = b := fun a ha b hb e => by rw [← S1_S1 χ (fcs_vtx χ h.1.1 ha), e, S1_S1 χ (fcs_vtx χ h.1.1 hb)]
    rw [QU_at hM χ hm2 hst h', QU_at hM χ hm2 hst h, u1, u2, pf_at _ _ _ inj ha, pf_sum]
    have e : ∑ b ∈ A', phiV χ st m z b • gV χ st m (A.image S1 : Finset Cl) (S1 a) (S2 χ st b) = -∑ b ∈ A', phiV χ st m z b • gV χ st m (A : Set Cl) a b := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b hb => by rw [Finset.coe_image, gV_S hM χ hm2 hst h.1 hl ha hb, smul_neg]
    rw [e, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring

end Prf5

end FLATCHARTS
