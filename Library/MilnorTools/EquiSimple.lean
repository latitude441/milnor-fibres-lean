/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.OvSimpleIff

@[expose] public section

/-!
# The numbers of the half turns are those of the Coxeter diagram

HAND PROOF. Let the group be irreducible of rank at least 2. The half turn of the function `p_k` round the wall `D_j` changes `p_k` by `± i d_jk p_j`. The file
proves that there are positive scales `s_j` with `s_k d_jk = 2 cos(π / m_jk) s_j` (`num_scale`, `num_all`).

(1) Rank two (`num_w`, `num_b`). With `η = e^(iπ/h)` take a point `z` with invariant quadratic form 0 in the tube with `p_w(z) = i η p_b(z) ≠ 0`. The reflection
in the white wall takes the point with the two values exchanged to `η⁻¹ z`. The arc from `z` to `η⁻¹ z` stays on one side of the wall. Homogeneity along the arc
gives `d = η + η⁻¹ = 2 cos(π/h)`. The other wall follows by the symmetry of the two nodes.

(2) `num_data`: `d_jk = 0` if `m_jk = 2`; else `d_jk > 0` and `d_jk d_kj = 4 cos²(π t / m_jk)` with `1 ≤ t < m_jk / 2`. This uses the library values and the
uniqueness of the half turn at a point with all `p_j ≠ 0`.

(3) `via_class`: by induction on the nodes of one colour, continuation along the product of that colour adds the sum of the terms `i d_jk p_j`.

(4) `eig_ex`: restrict to the Coxeter plane. The colour products act there as the two reflections of `I₂(h)` (`equi_simple`), and `p_j` is `v_j > 0` times a
function of the rank two case. Compare the two continuations: `∑_j d_jk v_j = 2 cos(π/h) v_k`.

(5) `tree_scale`: the diagram is a tree. So positive numbers `a_jk` with `a_jk a_kj = 1` come from one positive function on the nodes, by induction on the
distance from a base node. Apply this to `d_jk / f_jk` with `f_jk = √(d_jk d_kj)`.

(6) `two_eig`: `f` is symmetric and at most `e_jk = 2 cos(π / m_jk)` in each entry, and both matrices have a positive eigenvector, `x` and `ρ`, with the same
eigenvalue. So `∑ (e_jk - f_jk) x_j ρ_k = 0` with terms `≥ 0`, and `f = e`.

FIDELITY. Support file: it states no printed result of a paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

open Topology Filter

namespace CLNUM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- (the text of `CLBELT.HalfNum`) the numbers of the half turns (`CLHREAL.numbers`): the half turn of `p_k` through `D_j^±` is `p_k ± i d_jk p_j` -/
def HalfNum (p : B → (B → ℂ) → ℂ) (d : B → B → ℝ) : Prop :=
  (∀ j, d j j = 0) ∧ ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ j k, CLHREAL.IsTurn cs χ s j (p k) (fun z => p k z + s * Complex.I * d j k * p j z)

/-- (the text of `CLBELT.Num`) after one scaling `P_j = s_j p_j`, `s_j > 0`, the half turns are those of the diagram: the half turn of `P_k` through `D_j^±` is `P_k ± 2i cos(π / m_jk) P_j`. -/
def Num (d : B → B → ℝ) : Prop := ∃ s : B → ℝ, (∀ j, 0 < s j) ∧ ∀ j k, j ≠ k → s k * d j k = 2 * Real.cos (Real.pi / M j k) * s j

end Def

end CLNUM

end

section

open Topology Filter

namespace CLNUM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRANK2 CLHREAL OBEDGE CLORTH CLRK2HOL

open CLBOUND (BV good_tube closure_tube)

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B}

local notation "η" => eta (Bicolouring.order χ)

local notation "ϑ" => th (Bicolouring.order χ)

variable (r : R2 χ w b)

variable {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω)

variable {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasis cs χ ω p)

include r hω hp

/-- an isotropic point of the tube: `z_- = 0` and `p_w(z) = i η p_b(z) ≠ 0` -/
theorem iso_ex : ∃ z ∈ tube M, zmL χ w b z = 0 ∧ p b z ≠ 0 ∧ p w z = Complex.I * η * p b z := by
  obtain ⟨n, xi, A, N⟩ := nmap_ex r hω hp
  have hs := sin_pos (hm3 r)
  have h1 : (-η).im < 0 := by rw [Complex.neg_im, eta_imm]; linarith
  have h2 : -η ∈ Complex.slitPlane := Or.inr h1.ne
  obtain ⟨h3, h4⟩ := N.ratio _ h2
  refine ⟨n (-η), N.tube _ h2, ?_, h3, ?_⟩
  · rw [(N.low _ h1).2.1, N.centre]
    unfold Nn
    rw [map_smul, br, zm_pq r hω, smul_zero]
  · have : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-Complex.I) * h4 + p w (n (-η)) * this

omit hω hp in
/-- at an isotropic point the reflection in the white wall is the swap, up to the factor `η` -/
theorem iso_ro {z : B → ℂ} (hz : zmL χ w b z = 0) : wC cs (cs.simple w) (sg w b z) = η⁻¹ • z ∧ Xc M w z = -η * Xc M b z := by
  have hη := eta_ne χ.order
  have h1 : Xc M b z = -η⁻¹ * Xc M w z := by rw [zm_app] at hz; linear_combination hz
  have h2 : Xc M w z = -η * Xc M b z := by rw [h1]; field_simp
  refine ⟨?_, h2⟩
  refine ext_XY r ?_ ?_
  · rw [X_sw r, X_sg r, Y_sg r, map_smul, smul_eq_mul, eta_cc, h2]; field_simp; ring
  · rw [Y_sw r, Y_sg r, map_smul, smul_eq_mul, h2]; field_simp

omit hω hp in
/-- the arc from the isotropic point `z` of the tube to `η⁻¹ z = s_w(swap z)` is in `D_w^-` -/
theorem iso_arc {z : B → ℂ} (ht : z ∈ tube M) (hz : zmL χ w b z = 0) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : Complex.exp ((τ : ℂ) * (-((ϑ : ℂ) * Complex.I))) • z ∈ Dj cs (-1) w := by
  obtain ⟨h1, h2⟩ := iso_ro r hz
  have hs := sin_pos (hm3 r)
  have hc := cos_pos (hm3 r)
  have he : Complex.exp (-((ϑ : ℂ) * Complex.I)) = η⁻¹ := by rw [eta_eq, Complex.exp_neg]
  have him : |(-((ϑ : ℂ) * Complex.I)).im| < Real.pi := by
    have h3 : (-((ϑ : ℂ) * Complex.I)).im = -ϑ := by simp
    rw [h3, abs_neg, abs_of_pos (th_pos (hm3 r))]; linarith [th_lt (hm3 r), Real.pi_pos]
  have ht' : sg w b z ∈ tube M := (sg_tube r).2 ht
  obtain ⟨hX, hY⟩ := (mem_tube r).1 ht
  have hY2 : (Xc M w z).re = Real.sin ϑ * (Xc M b z).im - Real.cos ϑ * (Xc M b z).re := by
    rw [h2, neg_mul, Complex.neg_re, Complex.mul_re, eta_re, eta_imm]; ring
  have hXi : 0 < (Xc M b z).im := by
    have : 0 < Real.sin ϑ * (Xc M b z).im := by have := mul_pos hc hX; linarith
    exact (pos_iff_pos_of_mul_pos this).1 hs
  have hX2 : Xc M b z = -η⁻¹ * Xc M w z := by rw [zm_app] at hz; linear_combination hz
  have hYi : (Xc M w z).im < 0 := by
    have h3 : (Xc M b z).re = -(Real.cos ϑ * (Xc M w z).re) - Real.sin ϑ * (Xc M w z).im := by
      rw [hX2, neg_mul, Complex.neg_re, Complex.mul_re, etai_re, etai_im]; ring
    have h4 := mul_pos hc hY
    have h5 : 0 < Real.sin ϑ * -(Xc M w z).im := by linarith
    have := (pos_iff_pos_of_mul_pos h5).1 hs
    linarith
  rw [mem_Dj]
  refine ⟨fun u hu hne => ?_, ?_⟩
  · rw [map_smul, smul_eq_mul]
    refine re_star (re_pos cs hu ht) ?_ him hτ
    rw [he, ← smul_eq_mul, ← map_smul, ← h1]
    obtain ⟨x, y, e⟩ := ptt_surj (sg w b z)
    rw [e, wC_ptt, ptt_re, gf_act, cs.inv_simple, ← ptt_re _ x y, ← e]
    exact re_pos cs (sj_PR cs w hu hne) ht'
  · have h3 : ∀ y : ℂ, -1 * y.im = (Complex.I * y).re := fun y => by simp
    show 0 < -1 * (Xc M w _).im
    rw [h3, map_smul, smul_eq_mul, mul_left_comm]
    refine re_star ?_ ?_ him hτ
    · rw [← h3]; linarith
    · rw [mul_left_comm, he, ← smul_eq_mul (η⁻¹), ← map_smul, ← h1, Y_sw r, Y_sg r, ← h3, Complex.neg_im]; linarith

/-- **the number of the half turn of `p_b` through the white wall** -/
theorem num_w {d : ℝ} (h : IsTurn cs χ (-1) w (p b) fun z => p b z + ((-1 : ℝ) : ℂ) * Complex.I * d * p w z) : d = 2 * Real.cos (Real.pi / χ.order) := by
  obtain ⟨z, ht, hz, hne, hr⟩ := iso_ex r hω hp
  obtain ⟨h1, h2⟩ := iso_ro r hz
  obtain ⟨F, f1, f2, f3⟩ := h
  have hη := eta_ne χ.order
  have he : Complex.exp (-((ϑ : ℂ) * Complex.I)) = η⁻¹ := by rw [eta_eq, Complex.exp_neg]
  have ht' : sg w b z ∈ tube M := (sg_tube r).2 ht
  have harc := fun τ (hτ : τ ∈ Set.Icc (0 : ℝ) 1) => iso_arc r ht hz hτ
  have a0 : z ∈ Dj cs (-1) w := by have := harc 0 ⟨le_rfl, zero_le_one⟩; simpa using this
  have a1 : η⁻¹ • z ∈ Dj cs (-1) w := by have := harc 1 ⟨zero_le_one, le_rfl⟩; rwa [Complex.ofReal_one, one_mul, he] at this
  have g1 := hom_path (χ := χ) (f := F) (z := z) (s := -((ϑ : ℂ) * Complex.I)) fun τ hτ => f1 _ (harc τ hτ)
  rw [he, f2 z ht a0] at g1
  have g2 : p b (sg w b z) + ((-1 : ℝ) : ℂ) * Complex.I * d * p w (sg w b z) = F (wa cs (cs.simple w) (sg w b z)) := f3 (sg w b z) ht' (by rw [wa_eq, h1]; exact a1)
  rw [wa_eq, h1, g1, p_sg r hω hp (subset_closure ht), p_sg' r hω hp (subset_closure ht), hr] at g2
  have hk : Complex.exp (kap χ * -((ϑ : ℂ) * Complex.I)) = -Complex.I * η⁻¹ := by
    have h3 : (kap χ * -((ϑ : ℂ) * Complex.I)) = -((Real.pi : ℂ) / 2 * Complex.I) + -((ϑ : ℂ) * Complex.I) := by
      have h4 : ((χ.order : ℂ)) * (ϑ : ℂ) = (Real.pi : ℂ) := by exact_mod_cast th_mul (hm3 r)
      unfold kap; linear_combination (-(Complex.I / 2)) * h4
    rw [h3, Complex.exp_add, he, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [hk] at g2
  have h5 : ((d : ℂ)) = η + η⁻¹ := by
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast at g2
    have h6 : ((d : ℂ) - (η + η⁻¹)) * p b z = 0 := by linear_combination Complex.I * g2 + ((d : ℂ) * p b z - η * p b z - η⁻¹ * p b z) * hI
    exact sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_right hne)
  rw [← eta_cc] at h5
  exact_mod_cast h5

omit hω hp in
theorem sb_sg (z : B → ℂ) : wC cs (cs.simple b) (sg w b z) = sg w b (wC cs (cs.simple w) z) := by
  obtain ⟨x, y, rfl⟩ := ptt_surj z
  have e : ∀ x y, sg w b (ptt x y) = ptt (dl w b x) (dl w b y) := fun x y => by rw [ptt, map_add, map_smul, sg_cv, sg_cv, ptt]
  have h1 : ∀ v, F16.CoxeterSystem.geometricRepresentation cs (cs.simple b) (dl w b v) = dl w b (F16.CoxeterSystem.geometricRepresentation cs (cs.simple w) v) := fun v => by
    rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, dl_simple, Equiv.swap_apply_left, ← gf_dl r (simpleRoot w) v, dl_simple, Equiv.swap_apply_left]
  rw [e, wC_ptt, wC_ptt, e, h1, h1]

omit hω hp in
/-- the swap maps a half turn through the black wall to a half turn through the white wall -/
theorem turn_sg {s : ℝ} {f g : (B → ℂ) → ℂ} (h : IsTurn cs χ s b f g) : IsTurn cs χ s w (fun z => f (sg w b z)) fun z => g (sg w b z) := by
  obtain ⟨F, h1, h2, h3⟩ := h
  have hD : ∀ z, z ∈ Dj cs s w → sg w b z ∈ Dj cs s b := fun z hz => by
    rw [mem_Dj] at hz ⊢
    refine ⟨fun u hu hne => ?_, ?_⟩
    · rw [pr_sg r]
      exact hz.1 _ (dl_PR r hu) fun h => hne (by have := congrArg (dl w b) h; rwa [dl_dl, dl_simple, Equiv.swap_apply_left] at this)
    · rw [pr_sg r, dl_simple, Equiv.swap_apply_right]; exact hz.2
  refine ⟨fun z => F (sg w b z), fun z hz => sol_sg r (h1 _ (hD z hz)), fun z hz hz' => h2 _ ((sg_tube r).2 hz) (hD z hz'), fun z hz hz' => ?_⟩
  rw [wa_eq] at hz' ⊢
  have := h3 (sg w b z) ((sg_tube r).2 hz) (by rw [wa_eq, sb_sg r]; exact hD _ hz')
  rw [wa_eq, sb_sg r] at this
  exact this

/-- **the number of the half turn of `p_w` through the black wall** -/
theorem num_b {d : ℝ} (h : IsTurn cs χ (-1) b (p w) fun z => p w z + ((-1 : ℝ) : ℂ) * Complex.I * d * p b z) : d = 2 * Real.cos (Real.pi / χ.order) :=
  num_w r hω hp (turn_congr cs χ (turn_sg r h) (fun z hz => (p_sg r hω hp (subset_closure hz)).symm) fun z hz => by rw [p_sg r hω hp (subset_closure hz), p_sg' r hω hp (subset_closure hz)])

end Two

end CLNUM

end

section

open Topology Filter

namespace CLNUM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRANK2 CLHREAL OBEDGE CLORTH

open CLBOUND (BV good_tube closure_tube)

open CLSLICE (nd nd_t nd_f nd_col col_nd IsPv Lr Lr_apply Lc Lc_cv form_L pr_Ls tube_L sol_L base_L wb_ne)

local notation "gf" => F16.CoxeterMatrix.geometricForm

section Gen

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

variable (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasis cs χ ω p)

include hM hω hp

theorem eb_of : EB cs χ ω p fun j x => CLORTH.PP p x j where
  bv := hp.1
  rs j := CLBOUND.bv_re cs χ hM (hp.1 j)
  val i j := by
    show (p j (cv (ω i))).re = _
    rw [hp.2]; split_ifs <;> simp
  re j x hx := edge_real cs hM hω hp hx j
  wall j x hx h := (PP_sign cs hM hω hp hx j).2.2 h
  pos j x hx h := lt_of_le_of_ne (PP_sign cs hM hω hp hx j).1 fun h' => h ((PP_sign cs hM hω hp hx j).2.1 h'.symm)

/-- a point of the tube where all `p_j` are not zero -/
theorem pt_ne : ∃ z ∈ tube M, ∀ j, p j z ≠ 0 := by
  obtain ⟨x, hx, hP⟩ := PP_onto cs hM hω hp (y := fun _ => 1) fun _ => zero_le_one
  refine ⟨re2c x, re2c_tube.2 ((PP_open cs hM hω hp hx).2 fun j => by rw [hP]; exact one_pos), fun j => ?_⟩
  rw [edge_real cs hM hω hp hx, hP]; simp

theorem num_data (h2 : 2 ≤ Fintype.card B) {d : B → B → ℝ} (h0 : ∀ j, d j j = 0) (ht : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ j k, IsTurn cs χ s j (p k) (fun z => p k z + s * Complex.I * d j k * p j z)) :
    (∀ j k, M j k = 2 → d j k = 0) ∧ (∀ j k, 3 ≤ M j k → 0 < d j k) ∧
    ∀ j k, 3 ≤ M j k → ∃ t : ℕ, 1 ≤ t ∧ 2 * t < M j k ∧ d j k * d k j = 4 * Real.cos (Real.pi * t / M j k) ^ 2 := by
  have E := eb_of cs hM hω hp
  obtain ⟨z, hz, hne⟩ := pt_ne cs hM hω hp
  have key : ∀ j k, k ≠ j → gf M (simpleRoot k) (simpleRoot j) ≠ 0 → 0 < d j k := fun j k hk hk' => by
    obtain ⟨e, -, h3, h4⟩ := numbers cs hM h2 hω E j
    have hs : ∀ c : ℂ, ∀ z ∈ tube M, IsSol cs χ (fun z => p k z + c * p j z) z := fun c z hz => by
      have := ((hp.1 k).lin cs χ (hp.1 j) 1 c).1 z hz
      simpa using this
    have h5 := turn_uniq' cs χ (Or.inl rfl) (hs _) (hs _) (ht 1 (Or.inl rfl) j k) (h4 1 (Or.inl rfl) k) z hz
    have h6 : (1 : ℝ) * Complex.I * (d j k : ℂ) = (1 : ℝ) * Complex.I * (e k : ℂ) := mul_right_cancel₀ (hne j) (add_left_cancel h5)
    have h7 : (d j k : ℂ) = (e k : ℂ) := mul_left_cancel₀ (by simp : ((1 : ℝ) : ℂ) * Complex.I ≠ 0) h6
    have h8 : d j k = e k := by exact_mod_cast h7
    rw [h8]; exact h3 k hk hk'
  obtain ⟨a1, a2, a3⟩ := half_bc cs hM h2 hω E h0 key ht
  exact ⟨a1, a2, fun j k h => by obtain ⟨t, b1, b2, b3, -⟩ := a3 j k h; exact ⟨t, b1, b2, b3⟩⟩

omit hω hp hM in
/-- numbers at two nodes of one colour are `0` -/
theorem same_col {d : B → B → ℝ} (h0 : ∀ j, d j j = 0) (h2 : ∀ j k, M j k = 2 → d j k = 0) {j k : B} (h : χ.colour j = χ.colour k) : d j k = 0 := by
  by_cases e : j = k
  · rw [e, h0]
  · exact h2 j k (F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ e h)

/-- the coordinates after the half turns at the nodes of `S` -/
noncomputable def eS (d : B → B → ℝ) (k : B) (S : Finset B) : B → ℂ := fun i => if i = k then 1 else if i ∈ S then Complex.I * d i k else 0

omit hM hω in
theorem lc_eS (d : B → B → ℝ) {k : B} {S : Finset B} (hk : k ∉ S) (z : B → ℂ) : lc p (eS d k S) z = p k z + ∑ j ∈ S, Complex.I * d j k * p j z := by
  unfold lc eS
  have h1 : ∀ i, (if i = k then (1 : ℂ) else if i ∈ S then Complex.I * d i k else 0) * p i z = (if i = k then p k z else 0) + if i ∈ S then Complex.I * d i k * p i z else 0 := fun i => by
    by_cases e : i = k
    · subst e; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hk, one_mul, add_zero]
    · rw [ite_eq_right e, ite_eq_right e]; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k, ite_eq_left (Finset.mem_univ k)]
  congr 1
  rw [← Finset.sum_filter]; congr 1; ext i; simp

/-- **the continuation along the product of the reflections of one colour** -/
theorem via_class {d : B → B → ℝ} (h0 : ∀ j, d j j = 0) (h2 : ∀ j k, M j k = 2 → d j k = 0) (ht : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ j k, IsTurn cs χ s j (p k) (fun z => p k z + s * Complex.I * d j k * p j z))
    {c : Bool} {k : B} (hk : χ.colour k ≠ c) (S : Finset B) : (∀ i ∈ S, χ.colour i = c) → ∀ comm, Via cs χ (S.noncommProd cs.simple comm) (lc p (eS d k ∅)) (lc p (eS d k S)) ∧
      ∀ a, χ.colour a = c → a ∉ S → F16.CoxeterSystem.geometricRepresentation cs (S.noncommProd cs.simple comm) (simpleRoot a) = simpleRoot a := by
  have E := eb_of cs hM hω hp
  induction S using Finset.induction_on with
  | empty =>
    intro _ comm
    rw [Finset.noncommProd_empty]
    exact ⟨via_one cs hM (lc_sol cs E _), fun a _ _ => F16.Glue.geometricRepresentation_one_apply cs _⟩
  | insert a S ha ih =>
    intro hS comm
    have hS' : ∀ i ∈ S, χ.colour i = c := fun i hi => hS i (Finset.mem_insert_of_mem hi)
    have hac : χ.colour a = c := hS a (Finset.mem_insert_self a S)
    have comm' : (S : Set B).Pairwise (Function.onFun Commute cs.simple) := comm.mono fun i hi => Finset.mem_insert_of_mem hi
    obtain ⟨h3, h4⟩ := ih hS' comm'
    have h5 : (insert a S).noncommProd cs.simple comm = S.noncommProd cs.simple comm' * cs.simple a := Finset.noncommProd_insert_of_notMem' S a cs.simple comm ha
    rw [h5]
    constructor
    · refine via_step cs (by rw [h4 a hac ha]; exact simple_PR cs a) (lc_sol cs E _) (lc_sol cs E _) h3 ?_
      have h6 := lc_turn cs ht a (eS d k S)
      have hka : a ≠ k := fun e => hk (by rw [← e]; exact hac)
      have h7 : ∑ l, ph d a l * eS d k S l = Complex.I * d a k := by
        rw [Finset.sum_eq_single k (fun l _ hl => ?_) fun h => absurd (Finset.mem_univ k) h]
        · unfold ph eS; rw [ite_eq_left rfl, mul_one]
        · unfold ph eS
          rw [ite_eq_right hl]
          by_cases hlS : l ∈ S
          · rw [same_col cs (χ := χ) h0 h2 (hac.trans (hS' l hlS).symm)]; simp
          · rw [ite_eq_right hlS, mul_zero]
      have h8 : Alg.Tr (ph d) a (eS d k S) = eS d k (insert a S) := by
        show eS d k S + (∑ l, ph d a l * eS d k S l) • Pi.single a 1 = _
        rw [h7]
        funext i
        rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        unfold eS
        by_cases hia : i = a
        · subst hia
          rw [ite_eq_right hka, ite_eq_right hka, ite_eq_right ha, ite_eq_left (Finset.mem_insert_self _ _), Pi.single_eq_same]; simp
        · rw [Pi.single_eq_of_ne hia, mul_zero, add_zero]
          by_cases hik : i = k
          · rw [ite_eq_left hik, ite_eq_left hik]
          · rw [ite_eq_right hik, ite_eq_right hik]
            by_cases hiS : i ∈ S
            · rw [ite_eq_left hiS, ite_eq_left (Finset.mem_insert_of_mem hiS)]
            · rw [ite_eq_right hiS, ite_eq_right fun h => (Finset.mem_insert.1 h).elim hia hiS]
      rw [h8] at h6; exact h6
    · intro a' ha' hn
      have hne : a ≠ a' := fun e => hn (by rw [e]; exact Finset.mem_insert_self _ _)
      rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hne (hac.trans ha'.symm), mul_zero, zero_smul, sub_zero]
      exact h4 a' ha' fun h => hn (Finset.mem_insert_of_mem h)

end Gen

section Plane

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

variable {B' W' : Type} [Fintype B'] [DecidableEq B'] {M' : CoxeterMatrix B'} [Group W'] [Finite W'] {cs' : CoxeterSystem M' W'} {χ' : Bicolouring cs'} {w b : B'}

variable (r : R2 χ' w b) (hh : M' w b = χ.order) {ρ : B → ℝ} (P : IsPv χ ρ)

include r hh P

/-- the reflection of `W'` in the wall of the colour `c` is induced by the product of the reflections of the colour `c` (a copy of the first case of `CLSLICE.equi`) -/
theorem equi_simple (i : B') (v : B' →₀ ℝ) : Lr χ ρ w b (F16.CoxeterSystem.geometricRepresentation cs' (cs'.simple i) v) = F16.CoxeterSystem.geometricRepresentation cs (χ.prod (χ'.colour i)) (Lr χ ρ w b v) := by
  have h1 : F16.CoxeterSystem.geometricRepresentation cs (χ.prod (χ'.colour i)) (Lr χ ρ w b v) = Lr χ ρ w b v - ∑ j ∈ Finset.univ.filter (fun j => χ.colour j = χ'.colour i), (2 * gf M (simpleRoot j) (Lr χ ρ w b v)) • simpleRoot j :=
    F47.ResApi.prod_apply16 cs χ _ _
  rw [h1, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul]
  congr 1
  rw [Finset.sum_congr rfl fun j hj => by rw [form_L r hh P, (Finset.mem_filter.1 hj).2, nd_col r]]
  ext k
  rw [Finsupp.smul_apply, Lr_apply, Finset.sum_apply', Finset.sum_filter]
  have h2 : ∀ j, (if χ.colour j = χ'.colour i then ((2 * (ρ j * gf M' (simpleRoot i) v)) • (simpleRoot j : B →₀ ℝ)) k else 0) = if j = k then (if χ.colour k = χ'.colour i then 2 * (ρ k * gf M' (simpleRoot i) v) else 0) else 0 := fun j => by
    by_cases hjk : j = k
    · subst hjk; simp [simpleRoot]
    · simp [simpleRoot, hjk]
  rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_ite_eq' Finset.univ k]
  rw [ite_eq_left (Finset.mem_univ k)]
  by_cases hc : χ.colour k = χ'.colour i
  · rw [ite_eq_left hc, hc, nd_col r]; simp [simpleRoot]; ring
  · rw [ite_eq_right hc]
    have : nd w b (χ.colour k) ≠ i := fun h => hc (by rw [← h, col_nd r])
    simp [simpleRoot, this.symm]

/-- the continuation through `V + iC` restricts to the plane -/
theorem via_L (ho : χ'.order = χ.order) {g : W} {g' : W'} (hg : ∀ v, Lr χ ρ w b (F16.CoxeterSystem.geometricRepresentation cs' g' v) = F16.CoxeterSystem.geometricRepresentation cs g (Lr χ ρ w b v)) {f k : (B → ℂ) → ℂ}
    (h : Via cs χ g f k) : Via cs' χ' g' (fun z => f (Lc χ ρ w b z)) fun z => k (Lc χ ρ w b z) := by
  obtain ⟨F, h1, h2, h3⟩ := h
  have hU : ∀ z ∈ Up M', Lc χ ρ w b z ∈ Up M := fun z hz j => by
    rw [pr_Ls r hh P, Complex.im_ofReal_mul]; exact mul_pos (P.pos j) (hz _)
  have hw : ∀ z, Lc χ ρ w b (wC cs' g' z) = wC cs g (Lc χ ρ w b z) := fun z => by
    obtain ⟨x, y, rfl⟩ := ptt_surj z
    have e : ∀ x y, Lc χ ρ w b (ptt x y) = ptt (Lr χ ρ w b x) (Lr χ ρ w b y) := fun x y => by rw [ptt, map_add, map_smul, Lc_cv, Lc_cv, ptt]
    rw [wC_ptt, e, e, wC_ptt, hg, hg]
  refine ⟨fun z => F (Lc χ ρ w b z), fun z hz => sol_L r hh P ho (h1 _ (hU z hz)), fun z hz hz' => h2 _ (tube_L r hh P hz) (hU z hz'), fun z hz hz' => ?_⟩
  have h4 : wC cs g (Lc χ ρ w b z) ∈ Up M := by rw [← hw]; exact hU _ hz'
  show k (Lc χ ρ w b z) = F (Lc χ ρ w b (wC cs' g' z))
  rw [hw]; exact h3 _ (tube_L r hh P hz) h4

variable (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B)

variable {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasis cs χ ω p)

variable {ω' : B' → B' →₀ ℝ} (hω' : F8.IsFundamentalWeights M' ω') {p' : B' → (B' → ℂ) → ℂ} (hp' : IsEdgeBasis cs' χ' ω' p')

include hM h2 hω hp hω' hp'

/-- **the eigenvector of the half turn numbers**: `∑_j d_jk v_j = 2 cos(π/h) v_k` -/
theorem eig_ex {d : B → B → ℝ} (h0 : ∀ j, d j j = 0) (ht : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ j k, IsTurn cs χ s j (p k) (fun z => p k z + s * Complex.I * d j k * p j z)) :
    ∃ v : B → ℝ, (∀ j, 0 < v j) ∧ ∀ k, ∑ j, d j k * v j = 2 * Real.cos (Real.pi / χ.order) * v k := by
  have ho : χ'.order = χ.order := by rw [order_eq r]; exact hh
  obtain ⟨v, hv, hb⟩ := base_L r hh P hM ho hω hp hω' hp'
  obtain ⟨a1, -, -⟩ := num_data cs hM hω hp h2 h0 ht
  refine ⟨v, hv, fun k => ?_⟩
  set c := !χ.colour k with hc
  have hkc : χ.colour k ≠ c := by rw [hc]; cases χ.colour k <;> simp
  have hck : χ.colour k = !c := by rw [hc, Bool.not_not]
  set i := nd w b c with hi
  set i' := nd w b (!c) with hi'
  have E' := eb_of cs' r.irr hω' hp'
  have h2' : 2 ≤ Fintype.card B' := (CLRK2HOL.card_of (wb_ne r) r.all).ge
  obtain ⟨e, he0, -, het⟩ := numbers cs' r.irr h2' hω' E' i
  have hnum : e i' = 2 * Real.cos (Real.pi / χ.order) := by
    rw [← ho]
    have h3 := het (-1) (Or.inr rfl) i'
    cases hcc : c
    · rw [hi, hi', hcc] at h3
      rw [hi', hcc]; exact num_w r hω' hp' h3
    · rw [hi, hi', hcc] at h3
      rw [hi', hcc]; exact num_b r hω' hp' h3
  have sol1 : ∀ x y : ℂ, ∀ z ∈ tube M', IsSol cs' χ' (fun z => x * p' i' z + y * p' i z) z := fun x y z hz => ((hp'.1 i').lin cs' χ' (hp'.1 i) x y).1 z hz
  have v1 : Via cs' χ' (cs'.simple i) (fun z => (v k : ℂ) * p' i' z) fun z => (v k : ℂ) * p' i' z + (v k * e i' * Complex.I : ℂ) * p' i z := by
    have s1 : ∀ z ∈ tube M', IsSol cs' χ' (fun z => (v k : ℂ) * p' i' z) z := fun z hz => by simpa using sol1 (v k) 0 z hz
    have t1 : IsTurn cs' χ' 1 i (fun z => (v k : ℂ) * p' i' z) fun z => (v k : ℂ) * p' i' z + (v k * e i' * Complex.I : ℂ) * p' i z :=
      turn_congr cs' χ' (turn_sum cs' χ' ({()} : Finset Unit) (fun _ => het 1 (Or.inl rfl) i') fun _ => (v k : ℂ)) (fun z _ => by simp) fun z _ => by simp; ring
    have := via_step cs' (w := 1) (k := i) (by rw [F16.Glue.geometricRepresentation_one_apply]; exact simple_PR cs' i) s1 (sol1 _ _) (via_one cs' r.irr s1) t1
    rwa [one_mul] at this
  have hS : ∀ j ∈ Finset.univ.filter (fun j => χ.colour j = c), χ.colour j = c := fun j hj => (Finset.mem_filter.1 hj).2
  have hkS : k ∉ Finset.univ.filter (fun j => χ.colour j = c) := fun h => hkc (hS k h)
  have v2 := via_L r hh P ho (g := χ.prod c) (g' := cs'.simple i) (fun x => by rw [equi_simple r hh P, hi, col_nd r]) (via_class cs hM hω hp h0 a1 ht hkc (Finset.univ.filter fun j => χ.colour j = c) hS _).1
  have hbj : ∀ z ∈ tube M', ∀ j, p j (Lc χ ρ w b z) = (v j : ℂ) * p' (nd w b (χ.colour j)) z := fun z hz j => hb z (subset_closure hz) j
  set T : ℝ := ∑ j ∈ Finset.univ.filter (fun j => χ.colour j = c), d j k * v j with hT
  have v3 : Via cs' χ' (cs'.simple i) (fun z => (v k : ℂ) * p' i' z) fun z => (v k : ℂ) * p' i' z + (T * Complex.I : ℂ) * p' i z := by
    obtain ⟨F, f1, f2, f3⟩ := v2
    refine ⟨F, f1, fun z hz hz' => ?_, fun z hz hz' => ?_⟩
    · rw [f2 z hz hz']
      show lc p (eS d k ∅) (Lc χ ρ w b z) = (v k : ℂ) * p' i' z
      rw [lc_eS cs hp d (Finset.notMem_empty k), Finset.sum_empty, add_zero, hbj z hz, hck]
    · rw [← f3 z hz hz']
      show _ = lc p (eS d k _) (Lc χ ρ w b z)
      rw [lc_eS cs hp d hkS, hbj z hz, hck, hT]
      push_cast
      rw [Finset.sum_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hbj z hz, hS j hj]; ring
  obtain ⟨z, hz, hne⟩ := pt_ne cs' r.irr hω' hp'
  have h5 := add_left_cancel (via_uniq cs' (sol1 _ _) (sol1 _ _) v3 v1 z hz)
  have h6 := mul_right_cancel₀ Complex.I_ne_zero (mul_right_cancel₀ (hne i) h5)
  have h7 : T = v k * e i' := by exact_mod_cast h6
  rw [hnum] at h7
  have h8 : ∑ j, d j k * v j = T := by
    rw [hT, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : χ.colour j = c
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj, same_col cs (χ := χ) h0 a1 (by rw [hck]; exact Bool.eq_not.2 hj), zero_mul]
  rw [h8, h7]; ring

end Plane

end CLNUM

end

section

open Topology Filter

namespace CLNUM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRANK2 CLHREAL OBEDGE CLORTH

open CLSLICE (IsPv)

/-- **scaling on a tree**: positive numbers `a_jk` on the edges with `a_jk a_kj = 1` come from one positive function `s`: `s_k a_jk = s_j` -/
theorem tree_scale {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic) (hc : G.Connected) (col : V → Bool) (hcol : ∀ u v, G.Adj u v → col u ≠ col v) (a : V → V → ℝ)
    (ha : ∀ j k, G.Adj j k → 0 < a j k) (hi : ∀ j k, G.Adj j k → a j k * a k j = 1) : ∃ s : V → ℝ, (∀ j, 0 < s j) ∧ ∀ j k, G.Adj j k → s k * a j k = s j := by
  classical
  obtain ⟨b⟩ := hc.nonempty
  obtain ⟨f1, f2, f3, f4⟩ := F25.Forest.forestFacts G hG
  have hr : ∀ t, G.Reachable b t := fun t => hc.preconnected b t
  have hne : ∀ j k, G.Adj j k → G.dist b j ≠ G.dist b k := fun j k h e => by
    have h1 := f2 col hcol b j (hr j)
    have h2 := f2 col hcol b k (hr k)
    rw [e] at h1
    have h3 := hcol j k h
    have h4 : (col j = col b ↔ col k = col b) := h1.trans h2.symm
    revert h3 h4; cases col j <;> cases col k <;> cases col b <;> simp
  have pred : ∀ n t, G.dist b t = n + 1 → ∃ q, G.Adj q t ∧ G.dist b q = n := fun n t h => by
    obtain ⟨p, hp⟩ := (hr t).exists_walk_length_eq_dist
    obtain ⟨q, hq, p', e1, e2⟩ := f4 b t p hp (by rw [hp, h]; omega)
    refine ⟨q, hq, ?_⟩
    have h1 := congrArg SimpleGraph.Walk.length e1
    rw [SimpleGraph.Walk.length_concat, hp, h, e2] at h1; omega
  have key : ∀ n : ℕ, ∃ s : V → ℝ, (∀ j, 0 < s j) ∧ ∀ j k, G.Adj j k → G.dist b j ≤ n → G.dist b k ≤ n → s k * a j k = s j := fun n => by
    induction n with
    | zero => exact ⟨fun _ => 1, fun _ => one_pos, fun j k h h1 h2 => absurd (by omega : G.dist b j = G.dist b k) (hne j k h)⟩
    | succ n ih =>
      obtain ⟨s, h1, h2⟩ := ih
      let q : V → V := fun t => if h : G.dist b t = n + 1 then (pred n t h).choose else t
      have hq : ∀ t, G.dist b t = n + 1 → G.Adj (q t) t ∧ G.dist b (q t) = n := fun t h => by
        have : q t = (pred n t h).choose := dite_eq_left h
        rw [this]; exact (pred n t h).choose_spec
      let s' : V → ℝ := fun t => if G.dist b t = n + 1 then s (q t) * a t (q t) else s t
      have hs1 : ∀ t, G.dist b t = n + 1 → s' t = s (q t) * a t (q t) := fun t h => ite_eq_left h
      have hs2 : ∀ t, G.dist b t ≠ n + 1 → s' t = s t := fun t h => ite_eq_right h
      have hnew : ∀ j k, G.Adj j k → G.dist b j ≤ n + 1 → G.dist b k = n + 1 → s' k = s j * a k j ∧ s' j = s j := fun j k h h3 h4 => by
        have h5 := hne j k h
        have h6 := (f1 b j k h (hr j)).2
        have h7 : G.dist b j = n := by omega
        have h8 : q k = j := f3 b k (q k) j (hr k) (hq k h4).1 h (by rw [(hq k h4).2, h4]) (by rw [h7, h4])
        exact ⟨by rw [hs1 k h4, h8], hs2 j (by omega)⟩
      refine ⟨s', fun t => ?_, fun j k h h3 h4 => ?_⟩
      · by_cases h : G.dist b t = n + 1
        · rw [hs1 t h]; exact mul_pos (h1 _) (ha _ _ (hq t h).1.symm)
        · rw [hs2 t h]; exact h1 t
      · by_cases hk : G.dist b k = n + 1
        · obtain ⟨e1, e2⟩ := hnew j k h h3 hk
          rw [e1, e2, mul_assoc, mul_comm (a k j), hi j k h, mul_one]
        · by_cases hj : G.dist b j = n + 1
          · obtain ⟨e1, e2⟩ := hnew k j h.symm h4 hj
            rw [e1, e2]
          · rw [hs2 k hk, hs2 j hj]; exact h2 j k h (by omega) (by omega)
  obtain ⟨s, h1, h2⟩ := key (Finset.univ.sup (G.dist b))
  exact ⟨s, h1, fun j k h => h2 j k h (Finset.le_sup (Finset.mem_univ j)) (Finset.le_sup (Finset.mem_univ k))⟩

/-- **two positive eigenvectors with one eigenvalue**: if `0 ≤ f ≤ e` entry by entry, `e` symmetric, `f x = λ x` and `e ρ = λ ρ` with `x, ρ > 0`, then `f = e` -/
theorem two_eig {V : Type} [Fintype V] {f e : V → V → ℝ} {x ρ : V → ℝ} {l : ℝ} (hle : ∀ j k, f j k ≤ e j k) (hx : ∀ j, 0 < x j) (hρ : ∀ j, 0 < ρ j)
    (h1 : ∀ k, ∑ j, f j k * x j = l * x k) (h2 : ∀ j, ∑ k, e j k * ρ k = l * ρ j) (j k : V) : f j k = e j k := by
  have h3 : ∑ j, ∑ k, (e j k - f j k) * (x j * ρ k) = 0 := by
    have a1 : ∑ j, ∑ k, e j k * (x j * ρ k) = ∑ j, l * (x j * ρ j) := Finset.sum_congr rfl fun j _ => by
      rw [← mul_left_comm, ← h2 j, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    have a2 : ∑ j, ∑ k, f j k * (x j * ρ k) = ∑ j, l * (x j * ρ j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, ← h1 k, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [a1, a2, sub_self]
  have h4 : ∀ j k, 0 ≤ (e j k - f j k) * (x j * ρ k) := fun j k => mul_nonneg (sub_nonneg.2 (hle j k)) (mul_pos (hx j) (hρ k)).le
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Finset.sum_nonneg fun k _ => h4 j k).1 h3 j (Finset.mem_univ j)
  have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => h4 j k).1 h5 k (Finset.mem_univ k)
  have h7 := (mul_eq_zero.1 h6).resolve_right (mul_pos (hx j) (hρ k)).ne'
  linarith

section Main

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

/-- **the scaling of the half turn numbers** -/
theorem num_scale (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasis cs χ ω p) {d : B → B → ℝ} (h0 : ∀ j, d j j = 0)
    (ht : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ j k, IsTurn cs χ s j (p k) (fun z => p k z + s * Complex.I * d j k * p j z)) :
    ∃ s : B → ℝ, (∀ j, 0 < s j) ∧ ∀ j k, j ≠ k → s k * d j k = 2 * Real.cos (Real.pi / M j k) * s j := by
  have h3 := CLSLICE.three_le cs χ hM h2
  have h1 : χ.order ≠ 1 := by omega
  obtain ⟨ρ, P⟩ := CLSLICE.pv_ex cs χ hM h2
  have hf := CLSLICE.i2_fin χ.order h1 (by omega)
  obtain ⟨ω', hω'⟩ := F8.exists_isFundamentalWeights (CLSLICE.i2 χ.order h1).toCoxeterSystem
  have r : R2 (CLSLICE.i2c χ.order h1) false true := CLSLICE.i2_R2 χ.order h3
  obtain ⟨-, -, -, -, -, hB⟩ := CLBOUND.unitProof_CLBOUND Bool _ (CLSLICE.i2 χ.order h1) (CLSLICE.i2 χ.order h1).toCoxeterSystem r.irr (CLSLICE.i2c χ.order h1)
  obtain ⟨p', hp', hd', -⟩ := hB ω' hω'
  obtain ⟨v, hv, he⟩ := eig_ex r (CLSLICE.i2_wb _ _) P hM h2 hω hp hω' ⟨hp', hd'⟩ h0 ht
  obtain ⟨a1, a2, a3⟩ := num_data cs hM hω hp h2 h0 ht
  have hsym : ∀ j k, M j k = M k j := fun j k => M.symmetric j k
  have hbond : ∀ j k, j ≠ k → M j k = 2 ∨ 3 ≤ M j k := fun j k hjk => by
    have h4 : M j k ≠ 1 := M.off_diagonal j k hjk
    have h5 : M j k ≠ 0 := by
      rw [← F16.Glue.orderOf_simple_mul_simple cs j k]; exact (orderOf_pos _).ne'
    omega
  have hadj : ∀ j k, (F16.coxeterGraph M).Adj j k → j ≠ k ∧ 3 ≤ M j k := fun j k h => by
    have h4 : j ≠ k ∧ M j k ≠ 2 := (F13.Glue.coxeterGraph_adj_iff M j k).1 h
    exact ⟨h4.1, (hbond j k h4.1).resolve_left h4.2⟩
  have hadj' : ∀ j k, 3 ≤ M j k → (F16.coxeterGraph M).Adj j k := fun j k h => (F13.Glue.coxeterGraph_adj_iff M j k).2 ⟨fun e => by rw [e, M.diagonal] at h; omega, by omega⟩
  let f : B → B → ℝ := fun j k => Real.sqrt (d j k * d k j)
  have fsym : ∀ j k, f j k = f k j := fun j k => by show Real.sqrt _ = Real.sqrt _; rw [mul_comm]
  have fpos : ∀ j k, 3 ≤ M j k → 0 < f j k := fun j k h => Real.sqrt_pos.2 (mul_pos (a2 j k h) (a2 k j (by rw [hsym]; exact h)))
  have fsq : ∀ j k, 3 ≤ M j k → f j k * f j k = d j k * d k j := fun j k h => Real.mul_self_sqrt (mul_pos (a2 j k h) (a2 k j (by rw [hsym]; exact h))).le
  have fz : ∀ j k, d j k = 0 → f j k = 0 := fun j k h => by show Real.sqrt _ = 0; rw [h, zero_mul, Real.sqrt_zero]
  let e : B → B → ℝ := fun j k => if k = j then 0 else 2 * Real.cos (Real.pi / (M j k : ℝ))
  have hle : ∀ j k, f j k ≤ e j k := fun j k => by
    by_cases hjk : j = k
    · subst hjk; rw [fz j j (h0 j)]; exact (ite_eq_left rfl).ge
    · have he' : e j k = 2 * Real.cos (Real.pi / (M j k : ℝ)) := ite_eq_right (Ne.symm hjk)
      rw [he']
      rcases hbond j k hjk with h4 | h4
      · rw [fz j k (a1 j k h4), h4]
        have : Real.cos (Real.pi / ((2 : ℕ) : ℝ)) = 0 := by exact_mod_cast Real.cos_pi_div_two
        rw [this, mul_zero]
      · obtain ⟨t, t1, t2, t3⟩ := a3 j k h4
        have hm : (3 : ℝ) ≤ M j k := by exact_mod_cast h4
        have hm0 : (0 : ℝ) < M j k := by linarith
        have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast t1
        have ht2 : 2 * (t : ℝ) < M j k := by exact_mod_cast t2
        have hpi := Real.pi_pos
        have hc0 : 0 ≤ Real.cos (Real.pi * t / M j k) := Real.cos_nonneg_of_mem_Icc ⟨by have : 0 ≤ Real.pi * t / M j k := by positivity
                                                                                        linarith, by rw [div_le_div_iff₀ hm0 two_pos]; nlinarith⟩
        have h5 : f j k = 2 * Real.cos (Real.pi * t / M j k) := by
          show Real.sqrt _ = _
          rw [t3, show 4 * Real.cos (Real.pi * t / M j k) ^ 2 = (2 * Real.cos (Real.pi * t / M j k)) ^ 2 by ring, Real.sqrt_sq (by linarith)]
        rw [h5]
        have h6 : Real.cos (Real.pi * t / M j k) ≤ Real.cos (Real.pi / M j k) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by rw [div_le_iff₀ hm0]; nlinarith) (by rw [div_le_div_iff_of_pos_right hm0]; nlinarith)
        linarith
  obtain ⟨s, hs, hst⟩ := tree_scale (F16.coxeterGraph M) (F24.Glue.coxeterGraph_isAcyclic cs) hM.2 χ.colour (fun u v h => F16.Glue.colour_ne_of_adj χ h) (fun j k => d j k / f j k)
    (fun j k h => div_pos (a2 j k (hadj j k h).2) (fpos j k (hadj j k h).2)) fun j k h => by
      have h4 := (hadj j k h).2
      rw [fsym k j, div_mul_div_comm, fsq j k h4, div_self (mul_pos (a2 j k h4) (a2 k j (by rw [hsym]; exact h4))).ne']
  have hsd : ∀ j k, s k * d j k = f j k * s j := fun j k => by
    by_cases h : 3 ≤ M j k
    · have h4 := hst j k (hadj' j k h)
      rw [← h4]; have := (fpos j k h).ne'; field_simp
    · have h4 : d j k = 0 := by
        by_cases hjk : j = k
        · rw [hjk, h0]
        · exact a1 j k ((hbond j k hjk).resolve_right h)
      rw [fz j k h4, h4, mul_zero, zero_mul]
  have h4 := two_eig (f := f) (e := e) (x := fun j => s j * v j) (ρ := ρ) (l := 2 * Real.cos (Real.pi / χ.order)) hle (fun j => mul_pos (hs j) (hv j)) P.pos (fun k => by
      have : ∑ j, f j k * (s j * v j) = s k * ∑ j, d j k * v j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, ← hsd j k]; ring
      rw [this, he k]; ring) fun j => by
      rw [mul_assoc, ← P.eig j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      show (if k = j then 0 else 2 * Real.cos (Real.pi / (M j k : ℝ))) * ρ k = _
      split_ifs <;> ring
  exact ⟨s, hs, fun j k hjk => by rw [hsd j k, h4 j k]; show (if k = j then 0 else _) * s j = _; rw [ite_eq_right (Ne.symm hjk)]⟩

end Main

end CLNUM

end

section

namespace CLNUM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRANK2 OBEDGE CLORTH

theorem num_all {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) {χ : Bicolouring cs}
    {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} (hω : F8.IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p) {d : B → B → ℝ} (h : HalfNum cs χ p d) : Num (M := M) d :=
  num_scale cs hM h2 hω hp h.1 h.2

end CLNUM

end
