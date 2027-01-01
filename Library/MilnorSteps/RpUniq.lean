/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.PlFct

@[expose] public section

/-!
# The linear form of a real flat function in the stars, and its change along a chain of stars

HAND PROOF. (1) `lk_mem`: a point that is a sum with coefficients `≥ 0` of the first rays of `A` and the second rays of `A'`, with `(A, A')` linked, is in the star of `A`. (2) At a regular point of a star a real flat function is a unique real linear form in the coordinates of this star: it exists and is unique in a chart (`rp_ex`, `rp_uniq`). (3) `Stp` describes a step: the places over the nodes of a set `F` move to their earlier neighbours, the vectors of the places change the sign, and each list with some places moved is compatible. Then the two facets are linked (`stp_lk`).
(4) `stp_rp`: at a point where the coordinates at the moving vertices are purely imaginary with a positive imaginary part, move the places one by one. Each single move is a flip whose numbers are 0, so the form changes only by the sign at the moved vertex (`rp_wall`). By induction over `F` the form changes by the signs on `F`. The converse follows from existence and uniqueness in (2). (5) `trk`: for a path that is in the star of the facet `b_p` during the window `[2p-1, 2p+1]`, the form is constant in each window, and at the end of a window it changes by the signs of the step. The proof is by induction on `p`.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/


open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM

open STARM (Lst)

open Set (Icc)

section Abs

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}

/-- a point of the cone of a linked pair is in the star of the first facet -/
theorem lk_mem {ι : Type} [Fintype ι] [DecidableEq ι] {A A' : Finset X} (hl : P.lk A A') {v v' : ι → X} (hv : Function.Injective v) (hAv : ∀ x, x ∈ A ↔ ∃ l, v l = x) (hv' : Function.Injective v') (hAv' : ∀ x, x ∈ A' ↔ ∃ l, v' l = x) (a b : ι → ℝ) (ha : ∀ l, 0 ≤ a l) (hb : ∀ l, 0 ≤ b l) :
    ∑ l, a l • P.r1 (v l) + ∑ l, b l • P.r2 (v' l) ∈ P.St A := by
  classical
  let e : (ι → X) → (ι → ℝ) → X → ℝ := fun v a x => ∑ l, if v l = x then a l else 0
  have e1 : ∀ v, Function.Injective v → ∀ a l, e v a (v l) = a l := fun v hv a l => by
    simp only [e]; rw [Finset.sum_eq_single l (fun k _ hk => ite_eq_right fun h => hk (hv h)) fun h => absurd (Finset.mem_univ l) h, ite_eq_left rfl]
  have e0 : ∀ v (A : Finset X), (∀ x, x ∈ A ↔ ∃ l, v l = x) → ∀ a x, x ∉ A → e v a x = 0 := fun v A hAv a x hx => Finset.sum_eq_zero fun l _ => ite_eq_right fun h => hx ((hAv x).2 ⟨l, h⟩)
  have ep : ∀ v a, (∀ l, 0 ≤ a l) → ∀ x, 0 ≤ e v a x := fun v a ha x => Finset.sum_nonneg fun l _ => by split_ifs; exacts [ha l, le_rfl]
  have es : ∀ v (A : Finset X), Function.Injective v → (∀ x, x ∈ A ↔ ∃ l, v l = x) → ∀ (a : ι → ℝ) (ρ : X → E), ∑ x ∈ A, e v a x • ρ x = ∑ l, a l • ρ (v l) := fun v A hv hAv a ρ => by
    have eA : A = Finset.univ.image v := by ext x; rw [hAv]; simp
    rw [eA, Finset.sum_image fun _ _ _ _ h => hv h]; exact Finset.sum_congr rfl fun l _ => by rw [e1 v hv]
  obtain ⟨h1, h2⟩ := P.uni hl (e v a) (e v' b) (ep v a ha) (ep v' b hb) (e0 v A hAv a) (e0 v' A' hAv' b) (∑ l, a l • P.r1 (v l) + ∑ l, b l • P.r2 (v' l)) (by rw [es v A hv hAv, es v' A' hv' hAv'])
  exact ⟨A', hl, fun i hi => by rw [h1]; exact e0 v A hAv a i hi, fun i hi => by rw [h2]; exact e0 v' A' hAv' b i hi⟩

end Abs

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

/-- **a step**: the places `x k`, `k ∈ F`, all at the time `s`, are the earlier neighbours of the places `x' k`, with `d(x' k) = -d(x k)`; each mixed list is compatible -/
structure Stp (χ : Bicolouring cs) (st : B → B) (m : ℕ) (x x' : B → ℤ × B) (F : Finset B) (s : ℤ) : Prop where
  mix : ∀ S : Finset B, Cmp χ m s (Finset.univ.image fun l => if l ∈ S then x l else x' l) ∧ Function.Injective fun l => if l ∈ S then x l else x' l
  off : ∀ l, l ∉ F → x' l = x l
  t : ∀ l ∈ F, (x l).1 = s ∧ (x' l).1 ≤ s + χ.order
  r : ∀ l ∈ F, dv χ (x' l) = -dv χ (x l)

/-- the form with the signs of a step -/
def sgF (F : Finset B) (T : B → ℝ) (l : B) : ℝ := if l ∈ F then -T l else T l

include hM hst hm2 in
/-- the two facets of a step, and their pair is linked -/
theorem stp_lk {x x' : B → ℤ × B} {F : Finset B} {s : ℤ} (h : Stp χ st m x x' F s) (g : W) :
    vs (pv cs χ st m g x) ∈ (PP).F ∧ Lst (vs (pv cs χ st m g x)) (pv cs χ st m g x) ∧ vs (pv cs χ st m g x') ∈ (PP).F ∧ Lst (vs (pv cs χ st m g x')) (pv cs χ st m g x') ∧ (PP).lk (vs (pv cs χ st m g x)) (vs (pv cs χ st m g x')) := by
  classical
  have a1 := h.mix Finset.univ
  have a2 := h.mix ∅
  simp only [Finset.mem_univ, ite_true, Finset.notMem_empty, ite_false] at a1 a2
  obtain ⟨C, y, f, h1, h2, h3, h4⟩ := pl_fct hM χ hm2 hst a1.1 a1.2 g
  obtain ⟨C', y', f', h1', h2', h3', h4'⟩ := pl_fct hM χ hm2 hst a2.1 a2.2 g
  have ev : STARM.vt χ st m x y = pv cs χ st m g x := funext fun i => by unfold STARM.vt pv; rw [h3 _ (h4 i)]
  have ev' : STARM.vt χ st m x' y' = pv cs χ st m g x' := funext fun i => by unfold STARM.vt pv; rw [h3' _ (h4' i)]
  have l1 := STARM.lst_vt χ hM hst h1 h2
  have l1' := STARM.lst_vt χ hM hst h1' h2'
  rw [ev] at l1; rw [ev'] at l1'
  obtain ⟨lk, -⟩ := FANVM.lk_flip hM χ hm2 hst h1.clu h1'.clu h2 h2' F (fun _ _ => 0) s h1 h1' h3 h3' h4 h4' h.off h.t
    (fun i hi => by rw [h.r i hi]; simp) (fun i hi j hj hcj => absurd rfl hcj)
  exact ⟨((PP).lkF lk).1, l1, ((PP).lkF lk).2, l1', lk⟩

include hM hst hm2 in
/-- the form of a real flat function in a chart of a star is unique -/
theorem rp_uniq {A : Finset Cl} (hA : A ∈ (PP).F) {a : B → Cl} (ha : Lst A a) {z : V × V} (hz : ¬ OnMir cs z) (hzA : z ∈ Stc χ st m A) {g : V × V → ℂ} (hg : Fl χ st m z g) {T T' : B → ℝ} (h : RpC χ st m A a T z g) (h' : RpC χ st m A a T' z g) : T = T' := by
  obtain ⟨c, c1, c2, c3, c4⟩ := ch_rp hM χ hm2 hst hA ha hz hzA
  have h1 : (fun l => T l - T' l) = 0 := lin_zero c1 (by
    filter_upwards [c4 T g hg h, c4 T' g hg h'] with y e1 e2
    rw [e1] at e2
    simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]; exact sub_eq_zero.2 e2)
  funext l; exact sub_eq_zero.1 (congrFun h1 l)

include hM hst hm2 in
/-- each real flat function has a form in the chart -/
theorem rp_ex {A : Finset Cl} (hA : A ∈ (PP).F) {a : B → Cl} (ha : Lst A a) {z : V × V} (hz : ¬ OnMir cs z) (hzA : z ∈ Stc χ st m A) {g : V × V → ℂ} (hg : Fl χ st m z g) : ∃ T, RpC χ st m A a T z g := by
  obtain ⟨c, c1, c2, c3, c4⟩ := ch_rp hM χ hm2 hst hA ha hz hzA
  obtain ⟨L, hL⟩ := c3 g hg
  exact ⟨L, by unfold RpC; filter_upwards [hL, c.open_source.mem_nhds c1] with z' b1 b2 b3; rw [b1]; exact Finset.sum_congr rfl fun l _ => by rw [c2 z' b2 b3]⟩

include hM hst hm2 in
/-- **the change of the form at a step**, at a point with `Re Q = 0`, `Im Q > 0` at all moving vertices of the later facet -/
theorem stp_rp {x x' : B → ℤ × B} {F : Finset B} {s : ℤ} (h : Stp χ st m x x' F s) (w : W) {z : V × V} (hz : ¬ OnMir cs z) (hzA : z ∈ Stc χ st m (vs (pv cs χ st m w x')))
    (h0 : ∀ k ∈ F, psiV χ st m z (pv cs χ st m w x' k) = 0) (h1 : ∀ k ∈ F, 0 < (QU χ st m (vs (pv cs χ st m w x')) z (pv cs χ st m w x' k)).im) {g : V × V → ℂ} (hg : Fl χ st m z g) :
    z ∈ Stc χ st m (vs (pv cs χ st m w x)) ∧ ∀ T, RpC χ st m (vs (pv cs χ st m w x')) (pv cs χ st m w x') T z g ↔ RpC χ st m (vs (pv cs χ st m w x)) (pv cs χ st m w x) (sgF F T) z g := by
  classical
  let y : Finset B → B → ℤ × B := fun S l => if l ∈ S then x l else x' l
  have ey : ∀ S l, y S l = if l ∈ S then x l else x' l := fun _ _ => rfl
  have key : ∀ S : Finset B, S ⊆ F → vs (pv cs χ st m w (y S)) ∈ (PP).F ∧ Lst (vs (pv cs χ st m w (y S))) (pv cs χ st m w (y S)) ∧ z ∈ Stc χ st m (vs (pv cs χ st m w (y S))) ∧ (∀ k ∈ F, k ∉ S → 0 < (QU χ st m (vs (pv cs χ st m w (y S))) z (pv cs χ st m w (y S) k)).im) ∧
      ∀ T, RpC χ st m (vs (pv cs χ st m w x')) (pv cs χ st m w x') T z g → RpC χ st m (vs (pv cs χ st m w (y S))) (pv cs χ st m w (y S)) (sgF S T) z g := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have e : y ∅ = x' := funext fun l => by rw [ey]; simp
      obtain ⟨-, -, a1, a2, -⟩ := stp_lk hM χ hm2 hst h w
      rw [e]
      refine ⟨a1, a2, hzA, fun k hk _ => h1 k hk, fun T hT => ?_⟩
      have : sgF ∅ T = T := funext fun l => by unfold sgF; simp
      rw [this]; exact hT
    | insert k S hkS ih =>
      intro hS
      have hkF : k ∈ F := hS (Finset.mem_insert_self _ _)
      obtain ⟨b1, b2, b3, b4, b5⟩ := ih fun l hl => hS (Finset.mem_insert_of_mem hl)
      have yk : y S k = x' k := by rw [ey, ite_eq_right hkS]
      have yk' : y (insert k S) k = x k := by rw [ey, ite_eq_left (Finset.mem_insert_self _ _)]
      have yo : ∀ l, l ≠ k → y S l = y (insert k S) l := fun l hl => by rw [ey, ey]; simp [hl]
      obtain ⟨f1, f2, f3, f4, f5⟩ := pl_flp hM χ hm2 hst (h.mix (insert k S)).1 (h.mix (insert k S)).2 (h.mix S).1 (h.mix S).2 w (k := k) yo (by have := (h.t k hkF).1; rwa [← yk'] at this) (by have := (h.t k hkF).2; rwa [← yk] at this)
        (c := fun _ => 0) (by have := h.r k hkF; rw [← yk, ← yk'] at this; simp only [zero_smul, Finset.sum_const_zero, add_zero]; exact this) (fun i _ hi => absurd rfl hi) (c' := fun _ => 0) (fun _ _ => rfl)
      have po : ∀ l, l ≠ k → pv cs χ st m w (y (insert k S)) l = pv cs χ st m w (y S) l := fun l hl => by unfold pv; rw [yo l hl]
      have p0 : psiV χ st m z (pv cs χ st m w (y S) k) = 0 := by have := h0 k hkF; unfold pv at this ⊢; rwa [yk]
      have q0 := b4 k hkF hkS
      obtain ⟨w1, w2, w3⟩ := wall_val hM χ hm2 hst f4 po f5 b3 p0 q0.le
      refine ⟨f1, f2, w1, fun l hl hlS => ?_, fun T hT => ?_⟩
      · have hlk : l ≠ k := fun e => hlS (e ▸ Finset.mem_insert_self _ _)
        rw [w3 l hlk]; simpa using b4 l hl fun e => hlS (Finset.mem_insert_of_mem e)
      · have := rp_wall hM χ hm2 hst f3 f1 f4 f2 po f5 hz b3 p0 q0 hg (b5 T hT)
        convert this using 1
        funext l; unfold sgF
        by_cases hl : l = k
        · subst hl; simp [hkS]
        · simp [hl]
  obtain ⟨c1, c2, c3, -, c5⟩ := key F subset_rfl
  have e : y F = x := funext fun l => by rw [ey]; split_ifs with hl; exacts [rfl, h.off l hl]
  rw [e] at c1 c2 c3 c5
  refine ⟨c3, fun T => ⟨c5 T, fun hT => ?_⟩⟩
  obtain ⟨-, -, a1, a2, -⟩ := stp_lk hM χ hm2 hst h w
  obtain ⟨L, hL⟩ := rp_ex hM χ hm2 hst a1 a2 hz hzA hg
  have h2 := rp_uniq hM χ hm2 hst c1 c2 hz c3 hg hT (c5 L hL)
  have : T = L := funext fun l => by
    have := congrFun h2 l; unfold sgF at this
    split_ifs at this; exacts [neg_injective this, this]
  rw [this]; exact hL

include hM hst hm2 in
/-- **the form of a continuation along a chain of stars**: the windows are `2p - 1 ≤ s ≤ 2p + 1` -/
theorem trk {b : ℕ → B → Cl} {N : ℕ} {F : Finset B} (hN : 2 * N ≤ m + 1) (hb : ∀ p ≤ N, vs (b p) ∈ (PP).F ∧ Lst (vs (b p)) (b p)) {Z : ℝ → V × V} (hZ : Continuous Z) (hr : ∀ s ∈ Icc (0 : ℝ) m, ¬ OnMir cs (Z s))
    (hS : ∀ p ≤ N, ∀ s ∈ Icc (0 : ℝ) m, 2 * p - 1 ≤ s → s ≤ 2 * p + 1 → Z s ∈ Stc χ st m (vs (b p)))
    (hw : ∀ p < N, ∀ g, Fl χ st m (Z (2 * p + 1)) g → ∀ T, RpC χ st m (vs (b p)) (b p) T (Z (2 * p + 1)) g → RpC χ st m (vs (b (p + 1))) (b (p + 1)) (sgF F T) (Z (2 * p + 1)) g)
    {G : ℝ → V × V → ℂ} (hG : FCt χ st m (fun t => Z (t * m)) G) {T : B → ℝ} (h0 : RpC χ st m (vs (b 0)) (b 0) T (Z 0) (G 0)) :
    ∀ p ≤ N, ∀ t ∈ Icc (0 : ℝ) 1, 2 * p - 1 ≤ t * m → t * m ≤ 2 * p + 1 → RpC χ st m (vs (b p)) (b p) ((sgF F)^[p] T) (Z (t * m)) (G t) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, t * m ∈ Icc (0 : ℝ) m := fun t ht => ⟨mul_nonneg ht.1 hm0.le, by have := mul_le_mul_of_nonneg_right ht.2 hm0.le; linarith⟩
  have hq : ContinuousOn (fun t : ℝ => Z (t * m)) (Icc 0 1) := (hZ.comp (by fun_prop)).continuousOn
  intro p
  induction p with
  | zero =>
    intro _ t ht a1 a2
    refine rp_star hM χ hm2 hst (hb 0 (Nat.zero_le _)).1 (hb 0 (Nat.zero_le _)).2 hq (fun t ht => hr _ (hin t ht)) hG le_rfl ht.2 ht.1 (fun s hs => ?_) (by rw [zero_mul]; exact h0) t (Set.right_mem_Icc.2 ht.1)
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    exact hS 0 (Nat.zero_le _) _ (hin s hs') (by push_cast; linarith [(hin s hs').1]) (by have := mul_le_mul_of_nonneg_right hs.2 hm0.le; linarith)
  | succ p ih =>
    intro hp t ht a1 a2
    push_cast at a1 a2
    let u : ℝ := (2 * p + 1) / m
    have hu : u * m = 2 * p + 1 := div_mul_cancel₀ _ hm0.ne'
    have hu0 : 0 ≤ u := by positivity
    have hut : u ≤ t := (div_le_iff₀ hm0).2 (by linarith)
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu0, hut.trans ht.2⟩
    have k1 := ih (by omega) u huI (by rw [hu]; linarith) hu.le
    rw [hu] at k1
    have k2 := hw p (by omega) (G u) (by have := (hG u huI).1; simpa only [hu] using this) _ k1
    refine rp_star hM χ hm2 hst (hb (p + 1) hp).1 (hb (p + 1) hp).2 hq (fun t ht => hr _ (hin t ht)) hG hu0 ht.2 hut (fun s hs => ?_) (by rw [hu, Function.iterate_succ_apply']; exact k2) t (Set.right_mem_Icc.2 hut)
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hu0.trans hs.1, hs.2.trans ht.2⟩
    have m1 := mul_le_mul_of_nonneg_right hs.1 hm0.le
    have m2 := mul_le_mul_of_nonneg_right hs.2 hm0.le
    exact hS (p + 1) hp _ (hin s hs') (by push_cast; linarith) (by push_cast; linarith)

end A

end PLZ5
