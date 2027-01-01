/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.CKApply

@[expose] public section

/-!
# The projection from a vertex: its value on the chamber cones, and the homotopy equivalence of the quotients

HAND PROOF. (1) `diag`: in a fan of pairs, a sum `∑ a_l r₁(v_l) + ∑ b_l r₂(v_l)` with `a, b ≥ 0` over the vertices of one facet `A` is in the cone of `(A, A)` and has the coordinates `a`, `b`. (2) `xp_cl`, `vp_fac`: for `n₀ ≤ n₁ ≤ m` the places `(1, l)` moved by `n₁` turns and `(0, l)` moved by `n₀` turns are the window of a cluster. So their vertices are a facet, with different vertices, because the times and the nodes differ (`xp_inj`, `vp_inj`), and the rays are known (`vp_ray`). (3) `ph_vp`, `pz_vp`: the vertices of the components of the link of `v_i` go to these vertices. So on
this cone the projection `P_v` forgets the coordinate at `v_i` and splits the others over the components. (4) `ray_sum`, `QC_chS`: the points of `C` and of `ζ^(-m) C` are such sums; for odd `m` the nodes of one colour use the second copy of the rays. This gives the branch of the coordinates `Q_l` on the two cones, with the factors `1` and `i^(±m)`. (5) `quo_hty`: a map with a section, and a contraction onto the section that respects two relations, gives a homotopy equivalence of the quotients. (6) `hty`: the projection of the star has a section `s` and the fibres are half planes, so
(5) applies. The map is compatible with the group of the component, it keeps the property to be on no mirror (`mir_pz`), and so it is a homotopy equivalence of the orbit spaces of the regular parts. (7) `projW` collects the properties of `P_v`.

FIDELITY. `ProjSt` is a definition: it lists the statements of the projection lemma (Lemma A.14) other than the sentence on the loops. The file is a support file; the printed lemma is stated in the folder `MilnorFibres/`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS FANVM

open TUBE (WallF Vx)

open LINKM (Star ph FACETS LABELS WALLS Pts lv0 lv1 lv_it up_it sh_m1 cl_up)

open FUSSLINK (em pcs pchi Comps)

attribute [local instance] FUSSLINK.setFin

section Abs

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}

/-- the point of the cone `(A, A)` with given coordinates -/
theorem diag {ι : Type} [Fintype ι] [DecidableEq ι] {A : Finset X} (hA : A ∈ P.F) {v : ι → X} (hv : Function.Injective v) (hAv : ∀ x, x ∈ A ↔ ∃ l, x = v l) (a b : ι → ℝ) (ha : ∀ l, 0 ≤ a l) (hb : ∀ l, 0 ≤ b l) :
    P.At (∑ l, a l • P.r1 (v l) + ∑ l, b l • P.r2 (v l)) A A ∧ (∀ l, P.psi (∑ l, a l • P.r1 (v l) + ∑ l, b l • P.r2 (v l)) (v l) = a l) ∧
      ∀ l, P.im A (∑ l, a l • P.r1 (v l) + ∑ l, b l • P.r2 (v l)) (v l) = b l := by
  classical
  let e : (ι → ℝ) → X → ℝ := fun a x => ∑ l, if v l = x then a l else 0
  have e1 : ∀ a l, e a (v l) = a l := fun a l => by
    simp only [e]; rw [Finset.sum_eq_single l (fun k _ hk => ite_eq_right fun h => hk (hv h)) fun h => absurd (Finset.mem_univ l) h, ite_eq_left rfl]
  have e0 : ∀ a x, x ∉ A → e a x = 0 := fun a x hx => Finset.sum_eq_zero fun l _ => ite_eq_right fun h => hx ((hAv x).2 ⟨l, h.symm⟩)
  have ep : ∀ a, (∀ l, 0 ≤ a l) → ∀ x, 0 ≤ e a x := fun a ha x => Finset.sum_nonneg fun l _ => by split_ifs; exacts [ha l, le_rfl]
  have eA : A = Finset.univ.image v := by ext x; rw [hAv]; simp [eq_comm]
  have es : ∀ (a : ι → ℝ) (ρ : X → E), ∑ x ∈ A, e a x • ρ x = ∑ l, a l • ρ (v l) := fun a ρ => by
    rw [eA, Finset.sum_image fun _ _ _ _ h => hv h]; exact Finset.sum_congr rfl fun l _ => by rw [e1]
  obtain ⟨h1, h2⟩ := P.uni (P.self hA) (e a) (e b) (ep a ha) (ep b hb) (e0 a) (e0 b) (∑ l, a l • P.r1 (v l) + ∑ l, b l • P.r2 (v l)) (by rw [es, es])
  have hat : P.At (∑ l, a l • P.r1 (v l) + ∑ l, b l • P.r2 (v l)) A A := ⟨P.self hA, fun i hi => by rw [h1]; exact e0 a i hi, fun i hi => by rw [h2]; exact e0 b i hi⟩
  refine ⟨hat, fun l => by rw [h1, e1], fun l => ?_⟩
  have hl : v l ∈ A := (hAv _).2 ⟨l, rfl⟩
  rw [PM.im_eq hat, Finset.sum_congr rfl fun x hx => by rw [P.gs hA _ hl _ hx], h2]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, hl, ite_true, e1]

end Abs

section Lab

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B} (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

/-- the place of the node `l`: `(1, l)[n₁]` if `l ∈ I_1`, `(0, l)[n₀]` if `l ∈ I_0` -/
noncomputable def Xp (χ : Bicolouring cs) (st : B → B) (n₀ n₁ : ℕ) (l : B) : ℤ × B := if χ.colour l = true then (up χ st)^[n₁] (1, l) else (up χ st)^[n₀] (0, l)

/-- its vertex with the group element `1` -/
noncomputable def Vp (χ : Bicolouring cs) (st : B → B) (m n₀ n₁ : ℕ) (l : B) : Set ((ℤ × B) × (B →₀ ℝ)) := cl χ st m (Xp χ st n₀ n₁ l) (lv χ (Xp χ st n₀ n₁ l))

include hM hst in
theorem xp_pl (n₀ n₁ : ℕ) (l : B) : IsPl χ (Xp χ st n₀ n₁ l) := by
  unfold Xp
  split_ifs with h
  · exact (up_it hM χ hst n₁ _).2.1 (by unfold IsPl; simp [h])
  · exact (up_it hM χ hst n₀ _).2.1 (by unfold IsPl; simp [h])

include hM hst in
/-- the time and the vector -/
theorem xp_t (n₀ n₁ : ℕ) (l : B) : (Xp χ st n₀ n₁ l).1 = if χ.colour l = true then 1 + (n₁ : ℤ) * χ.order else (n₀ : ℤ) * χ.order := by
  unfold Xp
  split_ifs with h
  · rw [(up_it hM χ hst n₁ _).1]
  · rw [(up_it hM χ hst n₀ _).1]; simp

include hM hst hm in
theorem xp_lv (n₀ n₁ : ℕ) (l : B) : lv χ (Xp χ st n₀ n₁ l) = sgv (if χ.colour l = true then n₁ else n₀ : ℕ) (TWM.fundW M l) := by
  unfold Xp
  split_ifs with h
  · rw [lv_it hM χ hst, lv1]
    congr 1
    ext j
    rw [F59.OppAux.prod_coeff]
    have h3 : 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) (TWM.fundW M l) = if j = l then 1 else 0 := by rw [← LINKM.ip_om hM χ l j, ip_gf]
    split_ifs with h4
    · rw [h3, if_neg (by rintro rfl; rw [h] at h4; exact Bool.noConfusion h4), sub_zero]
    · rw [sub_zero]
  · rw [lv_it hM χ hst, lv0]

include hM hst in
theorem xp_inj (n₀ n₁ : ℕ) : Function.Injective (Xp χ st n₀ n₁) := by
  have hi : Function.Injective (up χ st) := Function.LeftInverse.injective (dn_up hM χ hst)
  intro l k h
  have hh := PERC.two_h hM χ
  have t := congrArg Prod.fst h
  rw [xp_t hM χ hst, xp_t hM χ hst] at t
  have hc : χ.colour l = χ.colour k := by
    have p1 := xp_pl hM χ hst n₀ n₁ l
    have p2 := xp_pl hM χ hst n₀ n₁ k
    cases h1 : χ.colour l <;> cases h2 : χ.colour k <;> simp only [h1, h2, if_true, if_false, Bool.false_eq_true] at t ⊢
    · exfalso
      have h5 : (χ.order : ℤ) ∣ 1 := ⟨(n₀ : ℤ) - n₁, by linear_combination -t⟩
      have := Int.le_of_dvd one_pos h5; omega
    · exfalso
      have h5 : (χ.order : ℤ) ∣ 1 := ⟨(n₀ : ℤ) - n₁, by linear_combination t⟩
      have := Int.le_of_dvd one_pos h5; omega
  unfold Xp at h
  rw [hc] at h
  split_ifs at h with h1
  · exact congrArg Prod.snd (hi.iterate _ h)
  · exact congrArg Prod.snd (hi.iterate _ h)

include hM hm hst in
/-- the places are the window of a cluster, for `n₀ ≤ n₁ ≤ m` -/
theorem xp_cl {n₀ n₁ : ℕ} (h0 : n₀ ≤ n₁) (h1 : n₁ ≤ m) : ∃ C, IsCl χ st m C ∧ ∀ x, x ∈ Wn χ m C 0 ↔ ∃ l, x = Xp χ st n₀ n₁ l := by
  classical
  have hh := PERC.two_h hM χ
  have hC0 : ∀ k ≤ m, ∃ C, IsCl χ st m C ∧ (∀ l, χ.colour l = false → (0, l) ∈ C) ∧ ∀ l, χ.colour l = true → (up χ st)^[k] (1, l) ∈ C := fun k hk => by
    refine ⟨_, TUBE.pos_cl hM χ hm hst (Nat.sub_le m k), fun l hl => ⟨(0, l), by unfold IsPl; simp [hl], Or.inl rfl, SL_refl χ _⟩, fun l hl => ?_⟩
    have hp : IsPl χ (-1, l) := by unfold IsPl; simp [hl]
    obtain ⟨d1, d2, -⟩ := TUBE.dn_it hM χ hst (m - k) (-1, l)
    refine ⟨(dn χ st)^[m - k] (-1, l), d2 hp, Or.inr (by rw [d1]), 1, ?_⟩
    have e : ∀ n x, shk χ st m 1 ((dn χ st)^[n] x) = (dn χ st)^[n] (shk χ st m 1 x) := fun n => by
      induction n with
      | zero => intro x; rfl
      | succ n ih => intro x; rw [Function.iterate_succ_apply', VIII11M.sh_dn hM χ hst, ih, Function.iterate_succ_apply']
    have c : ∀ n x, (dn χ st)^[n] ((up χ st)^[n] x) = x := fun n => (Function.LeftInverse.iterate (dn_up hM χ hst) n)
    rw [e, sh_m1 hM χ hm hst hl]
    have : (up χ st)^[m] (1, l) = (up χ st)^[m - k] ((up χ st)^[k] (1, l)) := by rw [← Function.iterate_add_apply]; congr 2; omega
    rw [this, c]
  have hC : ∀ n, ∀ k ≤ m, ∃ C, IsCl χ st m C ∧ ∀ l, Xp χ st n (n + k) l ∈ C := fun n k hk => by
    induction n with
    | zero =>
      obtain ⟨C, c1, c2, c3⟩ := hC0 k hk
      refine ⟨C, c1, fun l => ?_⟩
      unfold Xp; split_ifs with h
      · rw [zero_add]; exact c3 l h
      · exact c2 l (by simpa using h)
    | succ n ih =>
      obtain ⟨C, c1, c2⟩ := ih
      refine ⟨_, cl_up hM χ hst c1, fun l => ⟨_, c2 l, ?_⟩⟩
      unfold Xp; split_ifs with h
      · rw [show n + 1 + k = (n + k) + 1 by ring]; exact (Function.iterate_succ_apply' (up χ st) (n + k) (1, l)).symm
      · exact (Function.iterate_succ_apply' (up χ st) n (0, l)).symm
  obtain ⟨C, c1, c2⟩ := hC n₀ (n₁ - n₀) (by omega)
  rw [show n₀ + (n₁ - n₀) = n₁ by omega] at c2
  have e : Finset.univ.image (Xp χ st n₀ n₁) = Wn χ m C 0 := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      refine (mem_Wn χ).2 ⟨c2 l, ?_⟩
      have a0 : (0 : ℤ) ≤ n₀ * χ.order := by positivity
      have a1 : (n₀ : ℤ) * χ.order ≤ m * χ.order := mul_le_mul_of_nonneg_right (by exact_mod_cast h0.trans h1) (by positivity)
      have a2 : (0 : ℤ) ≤ n₁ * χ.order := by positivity
      have a3 : (n₁ : ℤ) * χ.order ≤ m * χ.order := mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (by positivity)
      rw [xp_t hM χ hst]; unfold Lp
      split_ifs <;> constructor <;> linarith
    · rw [Finset.card_image_of_injective _ (xp_inj hM χ hst n₀ n₁)]
      exact card_le hM χ (Wn_Cmp hM χ c1.1 0)
  exact ⟨C, c1, fun x => by rw [← e]; simp [eq_comm]⟩

include hM hm hst in
/-- the vertices are a facet -/
theorem vp_fac {n₀ n₁ : ℕ} (h0 : n₀ ≤ n₁) (h1 : n₁ ≤ m) : {v | ∃ l, v = Vp χ st m n₀ n₁ l} ∈ Fcs χ st m := by
  obtain ⟨C, c1, c2⟩ := xp_cl hM χ hm hst h0 h1
  refine ⟨C, 1, c1, ?_⟩
  ext v; unfold fac
  constructor
  · rintro ⟨l, rfl⟩; exact ⟨_, (c2 _).2 ⟨l, rfl⟩, by rw [map_one]; rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨l, rfl⟩ := (c2 a).1 ha
    exact ⟨l, by rw [map_one]; rfl⟩

/-- the rays of the vertices -/
theorem vp_ray (hM : IsIrreducible M) (hm : 1 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (n₀ n₁ : ℕ) (b : Bool) (l : B) :
    rv χ m b (Vp χ st m n₀ n₁ l) = ROTCM.phv (m * χ.order) ((if χ.colour l = true then (m : ℤ) - 2 * n₁ else -2 * n₀) + FUSSRAY.bt b) (TWM.fundW M l) := by
  unfold Vp
  rw [rv_cl, rr_phv, xp_t hM χ hst, xp_lv hM χ hm hst]
  split_ifs with h
  · rw [← phv_sg (m * χ.order) ((m : ℤ) - 2 * n₁ + FUSSRAY.bt b) n₁]
    congr 1; push_cast; ring
  · rw [← phv_sg (m * χ.order) (-2 * (n₀ : ℤ) + FUSSRAY.bt b) n₀]
    congr 1; push_cast; ring

end Lab

section Hty

/-- a map with a section and a contraction onto it, compatible with two relations, gives a homotopy equivalence of the quotients -/
theorem quo_hty {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (rX : X → X → Prop) (rY : Y → Y → Prop) (p : X → Y) (hp : Continuous p) (s : Y → X) (hs : Continuous s) (ps : ∀ y, p (s y) = y)
    (H : unitInterval × X → X) (hH : Continuous H) (H0 : ∀ x, H (0, x) = s (p x)) (H1 : ∀ x, H (1, x) = x) (kp : ∀ x x', rX x x' → rY (p x) (p x')) (ks : ∀ y y', rY y y' → rX (s y) (s y'))
    (kH : ∀ t x x', rX x x' → rX (H (t, x)) (H (t, x'))) : ∃ e : ContinuousMap.HomotopyEquiv (Quot rX) (Quot rY), ∀ x, e (Quot.mk rX x) = Quot.mk rY (p x) := by
  let f : C(Quot rX, Quot rY) := ⟨Quot.map p kp, continuous_quot_lift _ (continuous_quot_mk.comp hp)⟩
  let g : C(Quot rY, Quot rX) := ⟨Quot.map s ks, continuous_quot_lift _ (continuous_quot_mk.comp hs)⟩
  let G : unitInterval × Quot rX → Quot rX := fun q => Quot.map (fun x => H (q.1, x)) (kH q.1) q.2
  have hG : Continuous G := (isQuotientMap_quot_mk (r := rX)).continuous_lift_prod_right (g := G) (continuous_quot_mk.comp hH)
  refine ⟨⟨f, g, ⟨⟨⟨G, hG⟩, ?_, ?_⟩⟩, ?_⟩, fun x => rfl⟩
  · rintro ⟨x⟩; exact congrArg (Quot.mk rX) (H0 x)
  · rintro ⟨x⟩; exact congrArg (Quot.mk rX) (H1 x)
  · have : f.comp g = ContinuousMap.id _ := by ext ⟨y⟩; exact congrArg (Quot.mk rY) (ps y)
    rw [this]

end Hty

section Main

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}

variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

local notation "QQ" c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)

variable (hL : LABELS cs χ st m i P s' κ τ) (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

include hL in
theorem kap_xp {n₀ n₁ : ℕ} (h0 : n₀ ≤ m) (h1 : n₁ ≤ m) (c : Fin r) (l : P c) : κ c (Xp (pchi χ (P c)) (s' c) n₀ n₁ l) = Xp χ st n₀ n₁ l.1 := by
  have e : (pchi χ (P c)).colour l = χ.colour l.1 := rfl
  unfold Xp; rw [e]
  cases h : χ.colour l.1
  · simpa using hL.b0 c l h n₀ h0
  · simpa using (hL.b1 c l h).2 n₁ h1

include hM hm2 hst hP hs hL in
/-- the vertices of the components go to the vertices -/
theorem ph_vp {n₀ n₁ : ℕ} (h0 : n₀ ≤ n₁) (h1 : n₁ ≤ m) (c : Fin r) (l : P c) : ph cs i κ τ 1 c (Vp (pchi χ (P c)) (s' c) m n₀ n₁ l) = Vp χ st m n₀ n₁ l.1 := by
  have hm : 1 ≤ m := by omega
  have hp := xp_pl (hP.irr c) (pchi χ (P c)) (hs c) n₀ n₁ l
  obtain ⟨C, -, hC⟩ := xp_cl (hP.irr c) (pchi χ (P c)) hm (hs c) h0 h1
  obtain ⟨-, w1, w2⟩ := (mem_Wn _).1 ((hC _).2 ⟨l, rfl⟩)
  unfold Vp
  rw [LINKM.ph_cl χ hL 1 c hp, kap_xp χ hL (h0.trans h1) h1]
  congr 1
  unfold LINKM.pv
  rw [← (hL.lv c _ hp w1 (by linarith)).2.2, kap_xp χ hL (h0.trans h1) h1, map_one]; rfl

include hM hm2 hst in
/-- the vertex `v_i` -/
theorem vt_vp {n₀ n₁ : ℕ} (h : if χ.colour i = true then n₁ = m else n₀ = 0) : LINKM.vt χ st m i (1 : W) = Vp χ st m n₀ n₁ i := by
  have hm : 1 ≤ m := by omega
  have e := xp_lv hM χ hm hst n₀ n₁ i
  unfold LINKM.vt Vp LINKM.va
  rw [e, map_one]
  unfold Xp
  split_ifs at h ⊢ with hc
  · subst h
    rw [← sh_m1 hM χ hm hst hc]
    ext q
    have k1 : ∀ k : ℤ, shk χ st n₁ (k + 1) (-1, i) = shk χ st n₁ k (shk χ st n₁ 1 (-1, i)) := fun k => by rw [sh_sh' hM χ hst]
    have k2 : ∀ k : ℤ, sgv ((n₁ : ℤ) * (k + 1)) (TWM.fundW M i) = sgv ((n₁ : ℤ) * k) (sgv (n₁ : ℕ) (TWM.fundW M i)) := fun k => by
      rw [mul_add, mul_one, sgv_sg, sgv_sg, sgv_sg, smul_smul, sg_add]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨k - 1, ?_⟩
      have a := k1 (k - 1); have b := k2 (k - 1)
      rw [sub_add_cancel] at a b
      exact Prod.ext a b
    · rintro ⟨k, rfl⟩; exact ⟨k + 1, Prod.ext (k1 k).symm (k2 k).symm⟩
  · subst h; simp [sgv]

/-- the vertices are a facet of the model -/
theorem vp_F (n₀ n₁ : ℕ) (h0 : n₀ ≤ n₁) (h1 : n₁ ≤ m) : ∃ A ∈ (PP).F, ∀ v, v ∈ A ↔ ∃ l, v = Vp χ st m n₀ n₁ l := by
  obtain ⟨A, hA⟩ := fin_of hM χ hst (vp_fac hM χ (by omega) hst h0 h1) (by omega)
  refine ⟨A, (mem_Fs hM χ (by omega) hst).2 (hA ▸ vp_fac hM χ (by omega) hst h0 h1), fun v => ?_⟩
  rw [← Finset.mem_coe, hA]; rfl

include hM hm2 hst in
theorem vp_inj (n₀ n₁ : ℕ) (h0 : n₀ ≤ n₁) (h1 : n₁ ≤ m) : Function.Injective (Vp χ st m n₀ n₁) := by
  classical
  obtain ⟨A, hA, h⟩ := vp_F hM χ hm2 hst n₀ n₁ h0 h1
  have e : A = Finset.univ.image (Vp χ st m n₀ n₁) := by ext v; rw [h]; simp [eq_comm]
  have c : A.card = Fintype.card B := (PP).cd hA
  rw [e] at c
  exact fun x y hxy => Finset.card_image_iff.1 (c.trans Finset.card_univ.symm) (Finset.mem_coe.2 (Finset.mem_univ x)) (Finset.mem_coe.2 (Finset.mem_univ y)) hxy

include hL in
/-- **THE VALUE OF `P_v` ON THE CONE OF THE CHAMBER FACET** -/
theorem pz_vp {n₀ n₁ : ℕ} (h0 : n₀ ≤ n₁) (h1 : n₁ ≤ m) (h : if χ.colour i = true then n₁ = m else n₀ = 0) (a b : B → ℝ) (ha : ∀ l, 0 ≤ a l) (hb : ∀ l, 0 ≤ b l) (hi : 0 < a i) (c : Fin r) :
    0 < psiV χ st m (∑ l, a l • rv χ m false (Vp χ st m n₀ n₁ l) + ∑ l, b l • rv χ m true (Vp χ st m n₀ n₁ l)) (LINKM.vt χ st m i 1) ∧
    pz hM χ hm2 hst hP hs hF hW 1 c (∑ l, a l • rv χ m false (Vp χ st m n₀ n₁ l) + ∑ l, b l • rv χ m true (Vp χ st m n₀ n₁ l)) =
      ∑ l : P c, a l.1 • rv (pchi χ (P c)) m false (Vp (pchi χ (P c)) (s' c) m n₀ n₁ l) + ∑ l : P c, b l.1 • rv (pchi χ (P c)) m true (Vp (pchi χ (P c)) (s' c) m n₀ n₁ l) := by
  classical
  obtain ⟨A, hA, hv⟩ := vp_F hM χ hm2 hst n₀ n₁ h0 h1
  obtain ⟨A', hA', hv'⟩ := vp_F (hP.irr c) (pchi χ (P c)) hm2 (hs c) n₀ n₁ h0 h1
  have inj := vp_inj hM χ hm2 hst n₀ n₁ h0 h1
  have inj' := vp_inj (hP.irr c) (pchi χ (P c)) hm2 (hs c) n₀ n₁ h0 h1
  obtain ⟨k1, k2, k3⟩ := diag (P := PP) hA inj hv a b ha hb
  obtain ⟨q1, q2, q3⟩ := diag (P := QQ c) hA' inj' hv' (fun l => a l.1) (fun l => b l.1) (fun l => ha _) fun l => hb _
  have hvi := vt_vp hM χ hm2 hst h
  have hu : LINKM.vt χ st m i 1 ∈ A := (hv _).2 ⟨i, hvi⟩
  have hz : 0 < psiV χ st m (∑ l, a l • rv χ m false (Vp χ st m n₀ n₁ l) + ∑ l, b l • rv χ m true (Vp χ st m n₀ n₁ l)) (LINKM.vt χ st m i 1) := by
    rw [hvi]; exact hi.trans_eq (k2 i).symm
  refine ⟨hz, ?_⟩
  have hl : lnk χ hm2 hP hs i κ τ 1 c A = A' := by
    symm
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨l, rfl⟩ := (hv' x).1 hx
      unfold lnk
      exact Finset.mem_filter.2 ⟨PM.sub_V hA' hx, by rw [ph_vp hM χ hm2 hst hP hs hL h0 h1]; exact (hv _).2 ⟨l.1, rfl⟩⟩
    · rw [(QQ c).cd hA', (QQ c).cd ((lnk_ok hM χ hm2 hst hP hs hF hW 1 c).fac A hA hu)]
  refine (((ptm hM χ hm2 hst hP hs hF hW 1).rl c _ hz A A k1).2.2 _ ⟨?_, fun x hx => ?_⟩).symm
  · rw [hl]; exact ⟨A', q1⟩
  · rw [hl] at hx ⊢
    obtain ⟨l, rfl⟩ := (hv' x).1 hx
    rw [ph_vp hM χ hm2 hst hP hs hL h0 h1]
    exact ⟨(q2 l).trans (k2 l.1).symm, (q3 l).trans (k3 l.1).symm⟩

end Main

section Cham

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

/-- the point `∑ x_l ω_l` of the chamber `C` -/
noncomputable def chP (M : CoxeterMatrix B) (x : B → ℝ) : (B →₀ ℝ) × (B →₀ ℝ) := (∑ l, x l • TWM.fundW M l, 0)

/-- the point `ζ^(-m) ∑ x_l ω_l` of `ζ^(-m) C`; `ζ` is the multiplication by `e^(iπ/(mh+2))` -/
noncomputable def chZ (χ : Bicolouring cs) (m : ℕ) (x : B → ℝ) : (B →₀ ℝ) × (B →₀ ℝ) := ROTCM.rotL B (-(Real.pi * m / ((m : ℝ) * χ.order + 2))) (chP M x)

theorem phv_ad (H : ℕ) (n : ℤ) (y y' : B →₀ ℝ) : ROTCM.phv H n (y + y') = ROTCM.phv H n y + ROTCM.phv H n y' := by
  unfold ROTCM.phv; simp [smul_add]

theorem phv_sm (H : ℕ) (n : ℤ) (c : ℝ) (y : B →₀ ℝ) : ROTCM.phv H n (c • y) = c • ROTCM.phv H n y := by
  unfold ROTCM.phv; exact Prod.ext (smul_comm _ _ _) (smul_comm _ _ _)

theorem phv_su {ι : Type} (s : Finset ι) (H : ℕ) (n : ℤ) (f : ι → B →₀ ℝ) : ROTCM.phv H n (∑ j ∈ s, f j) = ∑ j ∈ s, ROTCM.phv H n (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold ROTCM.phv; simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, phv_ad, ih]

theorem chP_phv (χ : Bicolouring cs) (m : ℕ) (x : B → ℝ) : chP M x = ROTCM.phv (m * χ.order) 0 (∑ l, x l • TWM.fundW M l) := by
  unfold chP ROTCM.phv; simp

theorem chZ_phv (χ : Bicolouring cs) (m : ℕ) (x : B → ℝ) : chZ χ m x = ROTCM.phv (m * χ.order) (-m) (∑ l, x l • TWM.fundW M l) := by
  unfold chZ chP ROTCM.phv
  rw [ROTCM.rotL_apply]
  have e : -(Real.pi * m / ((m : ℝ) * χ.order + 2)) = Real.pi * ((-(m : ℤ) : ℤ) : ℝ) / (((m * χ.order : ℕ) : ℝ) + 2) := by push_cast; ring
  rw [e]; simp

/-- the first part: 0 at the nodes that lie on the second copy -/
def cA (χ : Bicolouring cs) (m : ℕ) (σ : Bool) (x : B → ℝ) (l : B) : ℝ := if χ.colour l ≠ σ ∧ m % 2 = 1 then 0 else x l

/-- the second part -/
def cB (χ : Bicolouring cs) (m : ℕ) (σ : Bool) (x : B → ℝ) (l : B) : ℝ := if χ.colour l ≠ σ ∧ m % 2 = 1 then x l else 0

theorem ray_sum (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B} (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (σ : Bool) (x : B → ℝ) :
    ROTCM.phv (m * χ.order) (if σ = true then -(m : ℤ) else 0) (∑ l, x l • TWM.fundW M l) =
      ∑ l, cA χ m σ x l • rv χ m false (Vp χ st m (if σ = true then (m + 1) / 2 else 0) (if σ = true then m else (m + 1) / 2) l) +
        ∑ l, cB χ m σ x l • rv χ m true (Vp χ st m (if σ = true then (m + 1) / 2 else 0) (if σ = true then m else (m + 1) / 2) l) := by
  rw [phv_su, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [phv_sm, vp_ray χ hM hm hst, vp_ray χ hM hm hst]
  have b0 : FUSSRAY.bt false = 0 := rfl
  have b1 : FUSSRAY.bt true = 1 := rfl
  rw [b0, b1]
  unfold cA cB
  have h2 := Nat.div_add_mod (m + 1) 2
  by_cases ho : m % 2 = 1
  · have hp : 2 * (((m + 1) / 2 : ℕ) : ℤ) = m + 1 := by omega
    cases σ <;> cases hc : χ.colour l <;> simp only [ho, ne_eq, not_true_eq_false, false_and, reduceCtorEq, not_false_eq_true, and_self, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, zero_smul, add_zero, zero_add]
    · simp
    · congr 2; linarith
    · congr 2; linarith
    · congr 2; ring
  · have hp : 2 * (((m + 1) / 2 : ℕ) : ℤ) = m := by omega
    cases σ <;> cases hc : χ.colour l <;> simp only [ho, and_false, Bool.false_eq_true, ite_true, ite_false, zero_smul, add_zero]
    · simp
    · congr 2; linarith
    · congr 2; linarith
    · congr 2; ring

/-- the factor of the branch `(eq:QC)` of `Q_l` on `C` (`σ = false`): `1` for `l ∈ I_0`, `i^m` for `l ∈ I_1`; and on `ζ^(-m) C` (`σ = true`): `i^(-m)` for `l ∈ I_0`, `1` for `l ∈ I_1` -/
noncomputable def QCc (χ : Bicolouring cs) (m : ℕ) (σ : Bool) (l : B) : ℂ := if χ.colour l = σ then 1 else if σ = true then (Complex.I ^ m)⁻¹ else Complex.I ^ m

/-- the branch `(eq:QC)` of `Q_l` on `C` (`σ = false`) or on `ζ^(-m) C` (`σ = true`), as a function of the point: the factor times the coordinate `x_l = ⟨α_l, ·⟩` of the point of `C` -/
noncomputable def QC (χ : Bicolouring cs) (m : ℕ) (σ : Bool) (z : (B →₀ ℝ) × (B →₀ ℝ)) (l : B) : ℂ :=
  QCc χ m σ l * (ip M (simpleRoot l) (if σ = true then ROTCM.rotL B (Real.pi * m / ((m : ℝ) * χ.order + 2)) z else z).1 : ℝ)

end Cham

section Fin

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}

variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

variable (hL : LABELS cs χ st m i P s' κ τ) (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

/-- `St(v)°`: the points of `St(v)` that are on no mirror; `v` is any vertex -/
abbrev StO (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (v : Vx B) : Type := {z : (B →₀ ℝ) × (B →₀ ℝ) // 0 < psiV χ st m z v ∧ ¬ OnMir cs z}

/-- `(𝓜')°`: the points of the product of the spaces of the components that are on no mirror of `W'` -/
abbrev MpO (cs : CoxeterSystem M W) (P : Fin r → Set B) : Type := {q : ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ) // ∀ c, ¬ OnMir (pcs cs (P c)) (q c)}

/-- one orbit of `W' = W_(I - i)` in `St(v)°` -/
def rSt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (v : Vx B) (i : B) (z z' : StO cs χ st m v) : Prop := ∃ w ∈ F16.parabolic cs {j | j ≠ i}, z'.1 = FUSSRAY.wL cs w z.1

/-- one orbit of `W' = ∏ W_c` in `(𝓜')°` -/
def rMp (cs : CoxeterSystem M W) (P : Fin r → Set B) (q q' : MpO cs P) : Prop := ∃ u : ∀ c, F13.parabolic cs (P c), ∀ c, q'.1 c = FUSSRAY.wL (pcs cs (P c)) (u c) (q.1 c)

include hF hW in
theorem mir_pz {z : (B →₀ ℝ) × (B →₀ ℝ)} (hz : 0 < psiV χ st m z (LINKM.vt χ st m i 1)) :
    OnMir cs z ↔ ∃ c, OnMir (pcs cs (P c)) (pz hM χ hm2 hst hP hs hF hW 1 c z) := by
  have h := FANVM.reg_fan hM χ hm2 hst hP hs hF hW 1 (e := toVC cs z) (by rw [LinearEquiv.symm_apply_apply]; exact hz)
  rw [LinearEquiv.symm_apply_apply, ← ENDN.reg_mir, LinearEquiv.symm_apply_apply] at h
  rw [← not_iff_not, h, not_exists]
  exact forall_congr' fun c => by rw [← ENDN.reg_mir, LinearEquiv.symm_apply_apply]

include hF hW in
theorem hty : ∃ (hp : ∀ z : StO cs χ st m (LINKM.vt χ st m i 1), ∀ c, ¬ OnMir (pcs cs (P c)) (pz hM χ hm2 hst hP hs hF hW 1 c z.1)) (e : ContinuousMap.HomotopyEquiv (Quot (rSt cs χ st m (LINKM.vt χ st m i 1) i)) (Quot (rMp cs P))),
    ∀ z, e (Quot.mk _ z) = Quot.mk _ ⟨fun c => pz hM χ hm2 hst hP hs hF hW 1 c z.1, hp z⟩ := by
  have hp : ∀ z : StO cs χ st m (LINKM.vt χ st m i 1), ∀ c, ¬ OnMir (pcs cs (P c)) (pz hM χ hm2 hst hP hs hF hW 1 c z.1) := fun z c h => z.2.2 ((mir_pz hM χ hm2 hst hP hs hF hW z.2.1).2 ⟨c, h⟩)
  refine ⟨hp, ?_⟩
  obtain ⟨y, s, y1, y2, -, s1, s2, s3⟩ := fibre hM χ hm2 hst hP hs hF hW 1
  have act : ∀ w ∈ F16.parabolic cs {j | j ≠ i}, ∀ u, Pts cs w u → ∀ z, 0 < psiV χ st m z (LINKM.vt χ st m i 1) → 0 < psiV χ st m (FUSSRAY.wL cs w z) (LINKM.vt χ st m i 1) ∧
      (∀ c, pz hM χ hm2 hst hP hs hF hW 1 c (FUSSRAY.wL cs w z) = FUSSRAY.wL (pcs cs (P c)) (u c) (pz hM χ hm2 hst hP hs hF hW 1 c z)) ∧ y (FUSSRAY.wL cs w z) = y z := fun w hw u hu z hz => by
    have fw := (LINKM.fix_om hM χ i w).2 hw
    have e : (1 : W) * w * 1⁻¹ = w := by group
    have a := pz_n hM χ hm2 hst hP hs hF hW fw hu 1 hz
    have b := y_n hM χ hm2 hst hP hs hF hW fw hu 1 (y := y) (fun z hz => (y2 z hz).2) hz
    rw [e] at a b
    exact ⟨by rw [a.1]; exact hz, a.2, b⟩
  have sact : ∀ w ∈ F16.parabolic cs {j | j ≠ i}, ∀ u, Pts cs w u → ∀ q : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ, 0 < q.2.re → s (fun c => FUSSRAY.wL (pcs cs (P c)) (u c) (q.1 c), q.2) = FUSSRAY.wL cs w (s q) := fun w hw u hu q hq => by
    obtain ⟨a1, a2, a3⟩ := s2 q hq
    obtain ⟨b1, b2, b3⟩ := act w hw u hu _ a1
    have := s3 _ b1
    rw [b3, a3] at this
    rw [← this]
    congr 2
    funext c; rw [b2, a2]
  have so : ∀ q : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ, 0 < q.2.re → (∀ c, ¬ OnMir (pcs cs (P c)) (q.1 c)) → 0 < psiV χ st m (s q) (LINKM.vt χ st m i 1) ∧ ¬ OnMir cs (s q) := fun q hq h => by
    obtain ⟨a1, a2, -⟩ := s2 q hq
    refine ⟨a1, fun h1 => ?_⟩
    obtain ⟨c, hc⟩ := (mir_pz hM χ hm2 hst hP hs hF hW a1).1 h1
    rw [a2] at hc; exact h c hc
  have hre : ∀ (t : unitInterval) (z : StO cs χ st m (LINKM.vt χ st m i 1)), 0 < (((1 - (t : ℝ) : ℝ) : ℂ) + ((t : ℝ) : ℂ) * y z.1).re := fun t z => by
    have h1 : (y z.1).re = _ := (y2 z.1 z.2.1).1
    have h2 : 0 < (y z.1).re := by rw [h1]; exact z.2.1
    have t0 := t.2.1; have t1 := t.2.2
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le t0 with h | h
    · rw [← h]; norm_num
    · have := mul_pos h h2; linarith
  have pc : Continuous fun z : StO cs χ st m (LINKM.vt χ st m i 1) => fun c => pz hM χ hm2 hst hP hs hF hW 1 c z.1 :=
    continuous_pi fun c => (pz_cont hM χ hm2 hst hP hs hF hW 1 c).comp_continuous continuous_subtype_val fun z => z.2.1
  have yc : Continuous fun z : StO cs χ st m (LINKM.vt χ st m i 1) => y z.1 := y1.comp_continuous continuous_subtype_val fun z => z.2.1
  refine quo_hty (rSt cs χ st m (LINKM.vt χ st m i 1) i) (rMp cs P) (fun z => ⟨fun c => pz hM χ hm2 hst hP hs hF hW 1 c z.1, hp z⟩) (pc.subtype_mk _)
    (fun q => ⟨s (q.1, 1), so _ (by simp) q.2⟩) ((s1.comp_continuous (continuous_subtype_val.prodMk continuous_const) fun q => by simp).subtype_mk _)
    (fun q => Subtype.ext (funext fun c => (s2 (q.1, 1) (by simp)).2.1 c))
    (fun q => ⟨s (fun c => pz hM χ hm2 hst hP hs hF hW 1 c q.2.1, ((1 - (q.1 : ℝ) : ℝ) : ℂ) + ((q.1 : ℝ) : ℂ) * y q.2.1), so _ (hre q.1 q.2) (hp q.2)⟩)
    (Continuous.subtype_mk (s1.comp_continuous ((pc.comp continuous_snd).prodMk ?_) fun q => hre q.1 q.2) _) (fun z => ?_) (fun z => ?_) ?_ ?_ ?_
  · exact (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).add ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul (yc.comp continuous_snd))
  · refine Subtype.ext ?_
    show s (_, _) = s (_, _)
    congr 2; simp
  · refine Subtype.ext ?_
    show s (_, _) = _
    rw [← s3 z.1 z.2.1]
    congr 2
    · funext c; rw [s3 z.1 z.2.1]
    · rw [s3 z.1 z.2.1]; simp
  · rintro z z' ⟨w, hw, h⟩
    obtain ⟨u, hu⟩ := LINKM.split_ex' (cs := cs) hP hw
    exact ⟨u, fun c => by show pz hM χ hm2 hst hP hs hF hW 1 c z'.1 = _; rw [h]; exact (act w hw u hu z.1 z.2.1).2.1 c⟩
  · rintro q q' ⟨u, hu⟩
    obtain ⟨w, hw, h⟩ := LINKM.glue_ex' (cs := cs) hP u
    refine ⟨w, hw, ?_⟩
    show s (q'.1, 1) = _
    rw [← sact w hw u h (q.1, 1) (by simp)]
    congr 2; exact funext hu
  · rintro t z z' ⟨w, hw, h⟩
    obtain ⟨u, hu⟩ := LINKM.split_ex' (cs := cs) hP hw
    refine ⟨w, hw, ?_⟩
    obtain ⟨b1, b2, b3⟩ := act w hw u hu z.1 z.2.1
    show s (_, _) = FUSSRAY.wL cs w (s (_, _))
    rw [← sact w hw u hu _ (hre t z), h, b3, funext b2]

end Fin

section Last

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- the point with the coordinates `x` of `C` (`σ = false`) or of `ζ^(-m) C` (`σ = true`) -/
noncomputable def chS {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (σ : Bool) (x : B → ℝ) : (B →₀ ℝ) × (B →₀ ℝ) :=
  if σ = true then chZ χ m x else chP M x

theorem chS_phv {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (σ : Bool) (x : B → ℝ) :
    chS χ m σ x = ROTCM.phv (m * χ.order) (if σ = true then -(m : ℤ) else 0) (∑ l, x l • TWM.fundW M l) := by
  unfold chS; split_ifs
  · exact chZ_phv χ m x
  · exact chP_phv χ m x

theorem QC_chS {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (σ : Bool) (x : B → ℝ) (l : B) :
    QC χ m σ (chS χ m σ x) l = QCc χ m σ l * x l := by
  have h : ip M (simpleRoot l) (∑ k, x k • TWM.fundW M k) = x l := by
    rw [map_sum, Finset.sum_eq_single l (fun k _ hk => by rw [map_smul, LINKM.ip_om hM χ k l, ite_eq_right hk.symm, smul_zero]) fun h => absurd (Finset.mem_univ l) h, map_smul, LINKM.ip_om hM χ l l, ite_eq_left rfl]
    simp
  unfold QC chS
  cases σ
  · simp only [Bool.false_eq_true, ite_false]; unfold chP; rw [h]
  · simp only [ite_true]
    unfold chZ
    rw [show ROTCM.rotL B (Real.pi * m / ((m : ℝ) * χ.order + 2)) (ROTCM.rotL B (-(Real.pi * m / ((m : ℝ) * χ.order + 2))) (chP M x)) = chP M x by
      rw [ROTCM.rotL_apply, ROTCM.rotL_apply]; unfold chP
      simp only [smul_zero, sub_zero, add_zero, Real.cos_neg, Real.sin_neg, smul_smul, ← sub_smul, ← add_smul]
      refine Prod.ext ?_ ?_
      · show (_ : ℝ) • _ = _
        rw [show ∀ a b : ℝ, a * a - b * -b = a ^ 2 + b ^ 2 from fun a b => by ring, Real.cos_sq_add_sin_sq, one_smul]
      · show (_ : ℝ) • _ = _
        rw [show ∀ a b : ℝ, b * a + a * -b = 0 from fun a b => by ring, zero_smul]]
    unfold chP; rw [h]

/-- the statements of `lem:proj` other than the sentence on the loops: `e c x` is the vertex of `W` that belongs to the vertex `x` of the component `c`, `Lk c A` is the image `(A ∖ v)'` in the component `c`, `Pv` is `P_v` -/
def ProjSt {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (i : B) (r : ℕ) (P : Fin r → Set B) (hP : Comps M {i} P) (s' : ∀ c, P c → P c)
    (hs : ∀ c j, F16.CoxeterSystem.geometricRepresentation (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
    (e : ∀ c, Vx (P c) → Vx B) (Lk : ∀ c, Finset (Vx B) → Finset (Vx (P c))) (Pv : (B →₀ ℝ) × (B →₀ ℝ) → ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) : Prop :=
      let v := LINKM.vt χ st m i (1 : W)
      let F := MP hM χ hm2 hst
      let F' := fun c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)
      (∀ A ∈ F.F, v ∈ A → (∀ c, Lk c A ∈ (F' c).F) ∧ ∀ a, a ∈ A ↔ a = v ∨ ∃ c, ∃ x ∈ Lk c A, e c x = a) ∧
      (∀ A' : ∀ c, Finset (Vx (P c)), (∀ c, A' c ∈ (F' c).F) → ∃! A, A ∈ F.F ∧ v ∈ A ∧ ∀ c, Lk c A = A' c) ∧
      (∀ z, 0 < F.psi z v → ∀ A, z ∈ F.St A → v ∈ A ∧ ∀ c, Pv z c ∈ (F' c).St (Lk c A) ∧ (∀ x ∈ Lk c A, (F' c).QA (Lk c A) (Pv z c) x = F.QA A z (e c x)) ∧
        ∀ p ∈ (F' c).St (Lk c A), (∀ x ∈ Lk c A, (F' c).QA (Lk c A) p x = F.QA A z (e c x)) → p = Pv z c) ∧
      ContinuousOn Pv {z | 0 < F.psi z v} ∧
      (∀ w ∈ F16.parabolic cs {j | j ≠ i}, (∃ u : ∀ c, F13.parabolic cs (P c), Pts cs w u) ∧ ∀ u : ∀ c, F13.parabolic cs (P c), Pts cs w u → ∀ z, 0 < F.psi z v → 0 < F.psi (FUSSRAY.wL cs w z) v ∧ ∀ c, Pv (FUSSRAY.wL cs w z) c = FUSSRAY.wL (pcs cs (P c)) (u c) (Pv z c)) ∧
      (∀ z, 0 < F.psi z v → ∀ A ∈ F.F, v ∈ A → (∀ c, Pv z c ∈ (F' c).St (Lk c A)) → z ∈ F.St A) ∧
      (∀ A ∈ F.F, v ∈ A → ∀ p : ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ), (∀ c, p c ∈ (F' c).St (Lk c A)) →
        (∀ z, (0 < F.psi z v ∧ Pv z = p) ↔ z ∈ F.St A ∧ (∀ c, ∀ x ∈ Lk c A, F.QA A z (e c x) = (F' c).QA (Lk c A) (p c) x) ∧ 0 < (F.QA A z v).re) ∧
        ∀ q : ℂ, 0 < q.re → ∃! z, (0 < F.psi z v ∧ Pv z = p) ∧ F.QA A z v = q) ∧
      (∀ z, 0 < F.psi z v → (OnMir cs z ↔ ∃ c, OnMir (pcs cs (P c)) (Pv z c))) ∧
      (∃ (hp : ∀ z : StO cs χ st m v, ∀ c, ¬ OnMir (pcs cs (P c)) (Pv z.1 c)) (E : ContinuousMap.HomotopyEquiv (Quot (rSt cs χ st m v i)) (Quot (rMp cs P))), ∀ z, E (Quot.mk _ z) = Quot.mk _ ⟨Pv z.1, hp z⟩) ∧
      ∀ x : B → ℝ, (∀ l, 0 < x l) → 0 < F.psi (chS χ m (χ.colour i) x) v ∧ (∀ c, Pv (chS χ m (χ.colour i) x) c = chS (pchi χ (P c)) m (χ.colour i) fun l : P c => x l.1) ∧
        ∀ c (l : P c), QC χ m (χ.colour i) (chS χ m (χ.colour i) x) l.1 = QC (pchi χ (P c)) m (χ.colour i) (Pv (chS χ m (χ.colour i) x) c) l

theorem projW {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (i : B) (r : ℕ) (P : Fin r → Set B) (hP : Comps M {i} P) (s' : ∀ c, P c → P c)
    (hs : ∀ c j, F16.CoxeterSystem.geometricRepresentation (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
    (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ) (hL : LABELS cs χ st m i P s' κ τ) (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ) :
    ProjSt cs hM χ m hm2 st hst i r P hP s' hs (ph cs i κ τ 1) (fun c A => lnk χ hm2 hP hs i κ τ 1 c A) (fun z c => pz hM χ hm2 hst hP hs hF hW 1 c z) := by
  classical
  have L := lnkF_ok hM χ hm2 hst hP hs hF hW 1
  have hpt := ptm hM χ hm2 hst hP hs hF hW 1
  obtain ⟨y, s, -, y2, -, -, s2, s3⟩ := fibre hM χ hm2 hst hP hs hF hW 1
  have rl : ∀ {z : (B →₀ ℝ) × (B →₀ ℝ)}, 0 < psiV χ st m z (LINKM.vt χ st m i 1) → ∀ {A C}, (MP hM χ hm2 hst).At z A C → ∀ c p, (∃ B', (MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)).At p (lnk χ hm2 hP hs i κ τ 1 c A) B') →
      (∀ x ∈ lnk χ hm2 hP hs i κ τ 1 c A, (MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)).QA (lnk χ hm2 hP hs i κ τ 1 c A) p x = (MP hM χ hm2 hst).QA A z (ph cs i κ τ 1 c x)) → p = pz hM χ hm2 hst hP hs hF hW 1 c z := fun {z} hz {A C} hA c p h1 h2 => by
    refine ((hpt.rl c z hz A C hA).2.2 p ⟨h1, fun x hx => ?_⟩)
    have h3 := h2 x hx
    unfold PM.QA at h3
    exact ⟨by simpa using congrArg Complex.re h3, by simpa using congrArg Complex.im h3⟩
  have back : ∀ z, 0 < psiV χ st m z (LINKM.vt χ st m i 1) → ∀ A ∈ (MP hM χ hm2 hst).F, LINKM.vt χ st m i 1 ∈ A → (∀ c, pz hM χ hm2 hst hP hs hF hW 1 c z ∈ (MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)).St (lnk χ hm2 hP hs i κ τ 1 c A)) → z ∈ (MP hM χ hm2 hst).St A :=
    fun z hz A hA hv h => at_of_lnk hM χ hm2 hst hP hs hF hW 1 hz hA hv h
  refine ⟨?_, ?_, ?_, ?_, ?_, back, ?_, ?_, ?_, ?_⟩
  · intro A hA hv
    refine ⟨fun c => (L.one c).fac A hA hv, fun a => ⟨fun ha => ?_, ?_⟩⟩
    · by_cases h1 : a = LINKM.vt χ st m i 1
      · exact Or.inl h1
      · exact Or.inr (L.sur A hA hv a ha h1)
    · rintro (rfl | ⟨c, x, hx, rfl⟩)
      · exact hv
      · exact ((L.one c).mem A hA hv x hx).1
  · intro A' hA'
    have hA2 : ∀ c, (A' c : Set (Vx (P c))) ∈ Fcs (pchi χ (P c)) (s' c) m := fun c => (mem_Fs (hP.irr c) (pchi χ (P c)) (by omega) (hs c)).1 (hA' c)
    obtain ⟨k1, k2⟩ := (hF 1).1.mapsTo hA2
    obtain ⟨A, hA⟩ := fin_of hM χ hst k1 (by omega)
    have g1 : A ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ (by omega) hst).2 (hA ▸ k1)
    have g2 : LINKM.vt χ st m i 1 ∈ A := by rw [← Finset.mem_coe, hA]; exact k2
    have g3 : ∀ c, lnk χ hm2 hP hs i κ τ 1 c A = A' c := fun c => Finset.coe_injective (lnk_star χ hm2 hP hs hF hA2 hA.symm c)
    exact ⟨A, ⟨g1, g2, g3⟩, fun A₂ h => L.ext h.1 h.2.1 g1 g2 fun c => (h.2.2 c).trans (g3 c).symm⟩
  · rintro z hz A ⟨C, hC⟩
    have k := fun c => pz_at hM χ hm2 hst hP hs hF hW 1 c hz hC
    have hv : LINKM.vt χ st m i 1 ∈ A := by by_contra hn; exact hz.ne' (hC.2.1 _ hn)
    exact ⟨hv, fun c => ⟨(k c).2.1, (k c).2.2, fun p h1 h2 => rl hz hC c p h1 h2⟩⟩
  · exact continuousOn_pi.2 fun c => pz_cont hM χ hm2 hst hP hs hF hW 1 c
  · intro w hw
    refine ⟨LINKM.split_ex' (cs := cs) hP hw, fun u hu z hz => ?_⟩
    have e : (1 : W) * w * 1⁻¹ = w := by group
    have a := pz_n hM χ hm2 hst hP hs hF hW ((LINKM.fix_om hM χ i w).2 hw) hu 1 hz
    rw [e] at a
    exact ⟨hz.trans_eq a.1.symm, a.2⟩
  · intro A hA hv p hp
    have key : ∀ z, (0 < psiV χ st m z (LINKM.vt χ st m i 1) ∧ (fun c => pz hM χ hm2 hst hP hs hF hW 1 c z) = p) → ∃ C, (MP hM χ hm2 hst).At z A C := fun z hz => back z hz.1 A hA hv fun c => by rw [congrFun hz.2 c]; exact hp c
    have reQ : ∀ z, ((MP hM χ hm2 hst).QA A z (LINKM.vt χ st m i 1)).re = psiV χ st m z (LINKM.vt χ st m i 1) := fun z => by
      unfold PM.QA; simp; rfl
    refine ⟨fun z => ⟨fun hz => ?_, fun ⟨⟨C, hC⟩, h2, h3⟩ => ?_⟩, fun q hq => ?_⟩
    · obtain ⟨C, hC⟩ := key z hz
      exact ⟨⟨C, hC⟩, fun c x hx => by rw [← congrFun hz.2 c]; exact ((pz_at hM χ hm2 hst hP hs hF hW 1 c hz.1 hC).2.2 x hx).symm, by rw [reQ]; exact hz.1⟩
    · rw [reQ] at h3
      exact ⟨h3, funext fun c => (rl h3 hC c (p c) (hp c) fun x hx => (h2 c x hx).symm).symm⟩
    · let T : ℂ := Complex.I * tA (X' := fun c => Vx (P c)) (E' := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) (MP hM χ hm2 hst) (fun c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)) (LINKM.vt χ st m i 1) (ph cs i κ τ 1) A p
      have hT : (q - T).re = q.re := by simp [T]
      have hy : ∀ z, 0 < psiV χ st m z (LINKM.vt χ st m i 1) ∧ (fun c => pz hM χ hm2 hst hP hs hF hW 1 c z) = p → (MP hM χ hm2 hst).QA A z (LINKM.vt χ st m i 1) = y z + T := fun z hz => by
        obtain ⟨C, hC⟩ := key z hz
        rw [(y2 z hz.1).2 A C hC]; simp only [T]; rw [← hz.2]
      obtain ⟨a1, a2, a3⟩ := s2 (p, q - T) (by rw [hT]; exact hq)
      refine ⟨s (p, q - T), ⟨⟨a1, funext a2⟩, by rw [hy _ ⟨a1, funext a2⟩, a3]; ring⟩, fun z hz => ?_⟩
      have h1 := s3 z hz.1.1
      have h2 : y z = q - T := by rw [← hz.2, hy z hz.1]; ring
      rw [h2, show (fun c => pz hM χ hm2 hst hP hs hF hW 1 c z) = p from hz.1.2] at h1
      exact h1.symm
  · exact fun z hz => mir_pz hM χ hm2 hst hP hs hF hW hz
  · exact hty hM χ hm2 hst hP hs hF hW
  · intro x hx
    have hm : 1 ≤ m := by omega
    have n1 : (if χ.colour i = true then (m + 1) / 2 else 0) ≤ if χ.colour i = true then m else (m + 1) / 2 := by split_ifs <;> omega
    have n2 : (if χ.colour i = true then m else (m + 1) / 2) ≤ m := by split_ifs <;> omega
    have n3 : if χ.colour i = true then (if χ.colour i = true then m else (m + 1) / 2) = m else (if χ.colour i = true then (m + 1) / 2 else 0) = 0 := by split_ifs <;> rfl
    have pA : ∀ l, 0 ≤ cA χ m (χ.colour i) x l := fun l => by unfold cA; split_ifs; exacts [le_rfl, (hx l).le]
    have pB : ∀ l, 0 ≤ cB χ m (χ.colour i) x l := fun l => by unfold cB; split_ifs; exacts [(hx l).le, le_rfl]
    have pi : 0 < cA χ m (χ.colour i) x i := by unfold cA; simp [hx i]
    have e0 : chS χ m (χ.colour i) x = _ := (chS_phv χ m (χ.colour i) x).trans (ray_sum hM χ hm hst (χ.colour i) x)
    have k := fun c => pz_vp hM χ hm2 hst hP hs hL hF hW n1 n2 n3 _ _ pA pB pi c
    have e1 : ∀ c, pz hM χ hm2 hst hP hs hF hW 1 c (chS χ m (χ.colour i) x) = chS (pchi χ (P c)) m (χ.colour i) fun l : P c => x l.1 := fun c => by
      rw [e0, (k c).2, (chS_phv (pchi χ (P c)) m (χ.colour i) _).trans (ray_sum (hP.irr c) (pchi χ (P c)) hm (hs c) (χ.colour i) _)]
      rfl
    refine ⟨?_, e1, fun c l => ?_⟩
    · obtain ⟨A, hA, hv⟩ := vp_F hM χ hm2 hst _ _ n1 n2
      obtain ⟨-, k2, -⟩ := diag (P := MP hM χ hm2 hst) hA (vp_inj hM χ hm2 hst _ _ n1 n2) hv _ _ pA pB
      have := k2 i
      rw [e0]
      rw [← vt_vp hM χ hm2 hst n3] at this
      exact pi.trans_eq this.symm
    · show _ = QC (pchi χ (P c)) m (χ.colour i) (pz hM χ hm2 hst hP hs hF hW 1 c (chS χ m (χ.colour i) x)) l
      rw [e1, QC_chS hM, QC_chS (hP.irr c)]; rfl

end Last

end PLZ5
