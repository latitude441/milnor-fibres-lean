/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FixEven

@[expose] public section

/-!
# The condition at the mirrors

HAND PROOF. The claim (`Mir`): a frame formula with a value in the box `K` never stands at a point on a mirror. For even `m` this is `mir_even`; here is the case of odd `m`, rank at least 2.
(1) Suppose that the point `z` is on a mirror. By the description of the mirrors there is a facet `A` at `z` with a vertex `a0 = [q0; y]` at which both parts of the coordinate are 0, and the frame formula goes along a chain of facets to `A`. The vectors of the other places of `A` in
the window of `a0` go to the frame by one injective linear map `L` (`lam_ex`; these vectors are a basis). (2) One step (`step`): remove the place `q` and put the next complement `q1` in its place. The coordinate at `q` is 0, so the point stays in the cone, the
formula goes over to the new facet with the same value, and the frame at the new vertex is again `L` of its vector, because the new vector is `-u + ∑ (coefficients) y_e` and `L` is linear. There is no other complement between, so the steps end at the place `a0` moved by one full period
(`round`). (3) For odd `m` the period changes the sign of the vector. So after one round the frame at the class of `a0` is `L(-y')`, where `y'` is the new vector at `a0`. The other places have their old vectors, so `y'` is `y` or `y` minus the root of the wall (`iso_two`:
an element that fixes the other vectors moves `y` by a multiple `tβ`, and the invariant form gives `t(1 + t) = 0`). (4) If `y' = y`, the facet is `A` again, and the uniqueness of the frame gives `L(-y) = L(y)`, so `y = 0`, a contradiction. (5) If `y' = y - β`, then the reflection `s`
of the mirror takes `A` to the new facet and fixes `z`. The invariance of the map under `W` and the uniqueness of the frame give `-y' = y`, so `β = 2y`. In rank at least 2 the root of a place is not twice its weight (`no_iso`), because a node of a connected graph with two
or more nodes has a neighbour. This is a contradiction.

FIDELITY. A support file. It states no printed result.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

open Topology Filter

namespace COVA

open FLATCHARTS FLATCHARTS.PM

section Vec

open F1 F16 FUSSPL VIII11M

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

local notation "OM" => VIII11J.om M

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C D : Set (ℤ × B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))}

/-- in rank at least 2 a root of a place is not twice the weight of the place -/
theorem no_iso (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (x : ℤ × B) : dv χ x ≠ (2 : ℝ) • lv χ x := by
  intro h
  have h3 : ∀ j, j ≠ x.2 → ip M (simpleRoot j) (simpleRoot x.2) = 0 := fun j hj => by
    have h4 : bk χ (x.1, j) x = 0 := (e1 hM χ (x := x) (y := (x.1, j)) rfl).trans (if_neg fun e => hj (congrArg Prod.snd e))
    have h5 : ip M (dv χ (x.1, j)) (dv χ x) = 0 := by rw [h, map_smul]; unfold bk at h4; rw [h4, smul_zero]
    have h6 : ip M (ρ cs (Fw χ x.1) (simpleRoot j)) (ρ cs (Fw χ x.1) (simpleRoot x.2)) = 0 := h5
    rwa [ip_rho] at h6
  have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨j, hj⟩ := hM.2.preconnected.exists_adj_of_nontrivial x.2
  have h7 := F37.Glue.geometricForm_simpleRoot_neg_of_adj (M := M) hj.symm
  have h8 := h3 j hj.ne'
  rw [ip_gf] at h8
  have h9 : F16.CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot x.2) < 0 := h7
  linarith

include hM hst in
/-- a class in a facet: the place is in the cluster, the vector is the vector of the place -/
theorem lift_mem (hA : Fct χ st m C y f A) {x : ℤ × B} {v : V} (h : cl χ st m x v ∈ A) : x ∈ C ∧ y x = v := by
  obtain ⟨a, ha, e⟩ := (hA.vec _).1 h
  obtain ⟨k, rfl, rfl⟩ := (cl_iff hM χ hst).1 e.symm
  exact ⟨hA.clu.1.sh a ha k, tw_all hM χ hst hA.clu.1 hA.tw ha k⟩

include hM hst in
theorem cl_ne (hA : Fct χ st m C y f A) {x x' : ℤ × B} (hx : x ∈ C) (hx' : x' ∈ C) : cl χ st m x (y x) = cl χ st m x' (y x') ↔ SL χ st m x' x := by
  constructor
  · intro h
    obtain ⟨k, h1, -⟩ := (cl_iff hM χ hst).1 h.symm
    exact ⟨k, h1⟩
  · rintro ⟨k, rfl⟩
    exact FIVEFLIPS.vtx_lift hM χ hst hA hx' k

include hM hst hm2 in
/-- an element of `W` that fixes all vectors of a window but one moves this one by the root of the wall or not at all -/
theorem iso_two (hA : Fct χ st m C y f A) {a0 : ℤ × B} (ha0 : a0 ∈ C) {g : W} (hg : ∀ e ∈ Wn χ m C a0.1, e ≠ a0 → ρ cs g (y e) = y e) :
    ρ cs g (y a0) = y a0 ∨ ρ cs g (y a0) = y a0 - ρ cs (f a0.1) (dv χ a0) := by
  have hL := L_pos hM χ (m := m)
  have ha : a0 ∈ Wn χ m C a0.1 := (mem_Wn χ).2 ⟨ha0, le_rfl, by omega⟩
  set β := ρ cs (f a0.1) (dv χ a0) with hβ
  have b1 : ∀ e ∈ Wn χ m C a0.1, e ≠ a0 → ip M β (y e) = 0 := fun e he hne => by
    obtain ⟨p1, p2, p3⟩ := (mem_Wn χ).1 he
    rw [hA.el _ e he, hβ, ip_rho]
    exact FIVEFLIPS.cp0 hM χ hA.clu.1 p1 ha0 hne (by omega) (by omega)
  have b2 : ip M β (y a0) = 1 := by
    rw [hA.el _ a0 ha, hβ, ip_rho]; exact (e1 hM χ rfl).trans (if_pos rfl)
  have b3 : ip M β β = 2 := by
    rw [hβ, ip_rho]; unfold dv; rw [ip_rho, ip_gf, F16.Glue.geometricForm_simpleRoot_self, mul_one]
  have par : ∀ v, (∀ e ∈ Wn χ m C a0.1, e ≠ a0 → ip M v (y e) = 0) → v = ip M v (y a0) • β := fun v hv => by
    refine ip_ext (cs := cs) fun u => ?_
    obtain ⟨c, hc⟩ := y_span hM χ hm2 hst hA a0.1 u
    rw [hc, map_sum, map_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [map_smul, map_smul, map_smul, LinearMap.smul_apply]
    by_cases hne : e = a0
    · rw [hne, b2, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one]
    · rw [hv e he hne, b1 e he hne, smul_zero, smul_zero, smul_zero]
  have h1 := par (ρ cs g (y a0) - y a0) fun e he hne => by
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    conv_lhs => rw [← hg e he hne]
    rw [ip_rho]
  set t := ip M (ρ cs g (y a0) - y a0) (y a0)
  have h2 : ρ cs g (y a0) = y a0 + t • β := by rw [← h1]; abel
  have h3 := ip_rho (cs := cs) g (y a0) (y a0)
  rw [h2] at h3
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, b2, b3] at h3
  rw [ip_symm (y a0) β, b2] at h3
  have h4 : t * (1 + t) = 0 := by linarith
  rcases mul_eq_zero.1 h4 with h5 | h5
  · left; rw [h2, h5, zero_smul, add_zero]
  · right; rw [h2, show t = -1 by linarith, neg_one_smul, sub_eq_add_neg]

variable {T U : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] [TopologicalSpace U] [T2Space U]

variable {K : Set (T × T)} {β : T × T → U} {G : (B →₀ ℝ) × (B →₀ ℝ) → U}

include hM hst hm2 in
/-- the vectors of a window go to the frame by one injective linear map -/
theorem lam_ex {A : Finset Cl} (hA : Fct χ st m C y f (A : Set Cl)) (s : ℤ) {F : Cl → T} (hF : Bj A F) : ∃ L : V →ₗ[ℝ] T, Function.Injective L ∧ ∀ e ∈ Wn χ m C s, F (cl χ st m e (y e)) = L (y e) := by
  classical
  have hm : 1 ≤ m := by omega
  let Y : Cl → V := fun v => ∑ e ∈ Wn χ m C s, if cl χ st m e (y e) = v then y e else 0
  have hY : ∀ e ∈ Wn χ m C s, Y (cl χ st m e (y e)) = y e := fun e he => by
    show ∑ e' ∈ Wn χ m C s, _ = _
    rw [Finset.sum_eq_single_of_mem e he fun e' he' hne => if_neg fun h => hne (cl_win hM χ hst he' he h), if_pos rfl]
  have eA : A = (Wn χ m C s).image fun a => cl χ st m a (y a) := Finset.coe_injective (by rw [Finset.coe_image]; exact A_img hM χ hst hA _)
  have hs : Function.Surjective (NL A Y) := fun v => by
    obtain ⟨c, hc⟩ := y_span hM χ hm2 hst hA s v
    refine ⟨fun v => ∑ a ∈ Wn χ m C s, if cl χ st m a (y a) = v then c a else 0, ?_⟩
    rw [NL_ap, Finset.sum_coe_sort A fun v => (∑ a ∈ Wn χ m C s, if cl χ st m a (y a) = v then c a else 0) • Y v]
    simp only [Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm, hc]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_ite_eq, if_pos (by rw [eA]; exact Finset.mem_image_of_mem _ ha), hY a ha]
  have hd : Module.finrank ℝ (A → ℝ) = Module.finrank ℝ V := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, A_card hM χ hm hst hA, Module.finrank_finsupp_self]
  let e : (A → ℝ) ≃ₗ[ℝ] V := LinearEquiv.ofBijective (NL A Y) ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2 hs, hs⟩
  refine ⟨(NL A F).comp e.symm.toLinearMap, hF.1.comp e.symm.injective, fun a ha => ?_⟩
  have hv : cl χ st m a (y a) ∈ A := Finset.mem_coe.1 ((hA.vec _).2 ⟨a, ((mem_Wn χ).1 ha).1, rfl⟩)
  have hs : ∀ {T' : Type} [AddCommGroup T'] [Module ℝ T'] (f : Cl → T') (a : A), NL A f (Pi.single a 1) = f a := fun f a => by
    rw [NL_ap, Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul]) fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same, one_smul]
  have h1 : e (Pi.single ⟨_, hv⟩ 1) = y a := (hs Y ⟨_, hv⟩).trans (hY a ha)
  have h2 : e.symm (y a) = Pi.single ⟨_, hv⟩ 1 := e.symm_apply_eq.2 h1.symm
  show _ = NL A F (e.symm (y a))
  rw [h2, hs]

/-- the state of the round: at the complement `q` of the other places of `A` stands the vertex `[q; u]`, and the frame at this vertex is `L u` -/
def Sta (hM : IsIrreducible M) (χ : Bicolouring cs) (hm2 : 2 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (K : Set (T × T)) (β : T × T → U) (G : V × V → U)
    (E0 : Finset Cl) (F : Cl → T) (L : V →ₗ[ℝ] T) (w0 : T × T) (z : V × V) (q : ℤ × B) (u : V) : Prop :=
  ∃ (A1 B1 : Finset Cl) (F1 : Cl → T), A1 = insert (cl χ st m q u) E0 ∧ cl χ st m q u ∉ E0 ∧ (MP hM χ hm2 hst).At z A1 B1 ∧ psiV χ st m z (cl χ st m q u) = 0 ∧
    (MP hM χ hm2 hst).im A1 z (cl χ st m q u) = 0 ∧ GA (MP hM χ hm2 hst) K β G A1 F1 ∧ cA (MP hM χ hm2 hst) A1 F1 z = w0 ∧ (∀ e ∈ E0, F1 e = F e) ∧ F1 (cl χ st m q u) = L u

theorem step (D0 : Dat (MP hM χ hm2 hst) K β G) {A : Finset Cl} (hA : Fct χ st m C y f (A : Set Cl)) {a0 : ℤ × B} (ha0 : a0 ∈ C) {F : Cl → T} {L : V →ₗ[ℝ] T}
    (hL : ∀ e ∈ Wn χ m C a0.1, F (cl χ st m e (y e)) = L (y e)) {w0 : T × T} (hw : w0 ∈ K) {z : V × V} {q : ℤ × B} {u : V} (h0 : a0.1 ≤ q.1) (h1 : q.1 < a0.1 + LL)
    (H : Sta hM χ hm2 hst K β G (A.erase (cl χ st m a0 (y a0))) F L w0 z q u) :
    ∃ q1 u1, q.1 < q1.1 ∧ (q1 = shk χ st m 1 a0 ∨ q1.1 < a0.1 + LL) ∧ Sta hM χ hm2 hst K β G (A.erase (cl χ st m a0 (y a0))) F L w0 z q1 u1 := by
  classical
  have hm : 1 ≤ m := by omega
  set E0 := A.erase (cl χ st m a0 (y a0)) with hE0
  obtain ⟨A1, B1, F1, eA, hn, hz, hps, him, hGA, hv, hF1, hF2⟩ := H
  obtain ⟨C1, y1, f1, hA1⟩ := fcs_ex hM χ hm hst hz.1.1
  have hmem : cl χ st m q u ∈ A1 := by rw [eA]; exact Finset.mem_insert_self _ _
  have hsub : ∀ e ∈ E0, e ∈ A1 := fun e he => by rw [eA]; exact Finset.mem_insert_of_mem he
  obtain ⟨hq, rfl⟩ := lift_mem hM χ hst hA1 (Finset.mem_coe.2 hmem)
  have hcA : ∀ e ∈ C, cl χ st m e (y e) ∈ A := fun e he => Finset.mem_coe.1 ((hA.vec _).2 ⟨e, he, rfl⟩)
  have hN1 : ∀ e ∈ FIVEFLIPS.Rem χ st m C a0, e ∈ FIVEFLIPS.Rem χ st m C1 q ∧ y1 e = y e := fun e he => by
    have h2 : cl χ st m e (y e) ∈ E0 := Finset.mem_erase.2 ⟨fun h => he.2 ((cl_ne hM χ hst hA he.1 ha0).1 h), hcA e he.1⟩
    obtain ⟨h3, h4⟩ := lift_mem hM χ hst hA1 (Finset.mem_coe.2 (hsub _ h2))
    refine ⟨⟨h3, fun h => hn ?_⟩, h4⟩
    rw [← (cl_ne hM χ hst hA1 h3 hq).2 h, h4]; exact h2
  have hN2 : ∀ e ∈ FIVEFLIPS.Rem χ st m C1 q, e ∈ FIVEFLIPS.Rem χ st m C a0 := fun e he => by
    have h2 : cl χ st m e (y1 e) ∈ A1 := Finset.mem_coe.1 ((hA1.vec _).2 ⟨e, he.1, rfl⟩)
    rw [eA] at h2
    rcases Finset.mem_insert.1 h2 with h3 | h3
    · exact absurd ((cl_ne hM χ hst hA1 he.1 hq).1 h3) he.2
    · obtain ⟨h4, h5⟩ := Finset.mem_erase.1 h3
      obtain ⟨h6, h7⟩ := lift_mem hM χ hst hA (Finset.mem_coe.2 h5)
      exact ⟨h6, fun h => h4 (by rw [← h7]; exact (cl_ne hM χ hst hA h6 ha0).2 h)⟩
  have hN : FIVEFLIPS.Rem χ st m C1 q = FIVEFLIPS.Rem χ st m C a0 := Set.ext fun e => ⟨hN2 e, fun h => (hN1 e h).1⟩
  obtain ⟨⟨q1, c, g, hq1⟩, -⟩ := FIVEFLIPS.next_ex χ hM hm2 hst hA1.clu hq
  have hadd : FIVEFLIPS.Add χ st m (FIVEFLIPS.Rem χ st m C a0) (shk χ st m 1 a0) = C := by
    rw [← FIVEFLIPS.add_rem χ hA.clu.1 ha0]
    conv_rhs => rw [FIVEFLIPS.add_rem χ hA.clu.1 ha0]
    have e2 : FIVEFLIPS.Add χ st m (FIVEFLIPS.Rem χ st m C a0) (shk χ st m 1 a0) = FIVEFLIPS.Add χ st m (FIVEFLIPS.Rem χ st m C a0) a0 := by
      unfold FIVEFLIPS.Add
      congr 1
      ext x
      exact ⟨fun h => SL_trans hM χ hst ⟨1, rfl⟩ h, fun h => SL_trans hM χ hst (SL_symm hM χ hst ⟨1, rfl⟩) h⟩
    rw [FIVEFLIPS.add_rem χ hA.clu.1 ha0, e2, FIVEFLIPS.add_rem χ hA.clu.1 ha0]
  have hcp : VIII11C.Cpl χ OM st m (FIVEFLIPS.Rem χ st m C1 q) (shk χ st m 1 a0) := by
    rw [hN]
    exact (FIVEFLIPS.cpl_iff hM χ hm hst _ _).2 ⟨hA.clu.1.pl _ (hA.clu.1.sh a0 ha0 1), by rw [hadd]; exact hA.clu⟩
  have ht : (shk χ st m 1 a0).1 = a0.1 + LL := by rw [sh_fst', one_mul]
  have hend : q1 = shk χ st m 1 a0 ∨ q1.1 < a0.1 + LL := by
    by_cases h2 : q1.1 < a0.1 + LL
    · exact Or.inr h2
    · left
      rcases FIVEFLIPS.no_other hM χ hm hst hA1.clu hq hq1 hcp (by rw [ht]; omega) (by rw [ht]; omega) with h3 | h3
      · rw [h3] at ht; omega
      · exact h3.symm
  have hle : q1.1 ≤ a0.1 + LL := by
    rcases hend with h2 | h2
    · rw [h2, ht]
    · exact h2.le
  refine ⟨q1, (g.sum fun e r => r • y1 e) - y1 q, by have := hq1.lo; omega, hend, ?_⟩
  obtain ⟨B2, hB2, hs⟩ := both hz hmem him false
  obtain ⟨k1, k2, k3, -⟩ := flipA_ex hM χ hm2 hst hA1 hq false (q0 := q1) (c0 := c) (g := g) (by rw [if_neg (by simp)]; exact hq1) B2 hB2.1 hs
  have hE : A1.erase (cl χ st m q (y1 q)) = E0 := by rw [eA, Finset.erase_insert hn]
  obtain ⟨j1, j2, j3, -⟩ := change hB2 hmem hps k1 k2 k3
  obtain ⟨j4, j5⟩ := hGA.move D0 hB2 j1 (by rw [hv]; exact hw)
  have key : ∀ e ∈ A1, tr (MP hM χ hm2 hst).dual B2 (tr (MP hM χ hm2 hst) A1 F1) e = F1 e := fun e he => tr_tr hB2.1 F1 he
  rw [hE] at j1 j3 j4 j5
  refine ⟨_, B2, _, rfl, fun h => k1 (hsub _ h), j1, j2, j3.trans (by rw [him, neg_zero]), j4, j5.trans hv, fun e he => (key e (hsub e he)).trans (hF1 e he), ?_⟩
  have e1 : tr (MP hM χ hm2 hst).dual B2 (tr (MP hM χ hm2 hst) A1 F1) (nwv χ st m y1 q q1 g) = -F1 (cl χ st m q (y1 q)) + ∑ e ∈ E0, cfe χ st m y1 g e • F1 e := by
    rw [← key _ hmem, Finset.sum_congr rfl fun e he => by rw [← key e (hsub e he)]]
    show ∑ b ∈ B2, hV χ st m (B2 : Set Cl) b (nwv χ st m y1 q q1 g) • _ = -(∑ b ∈ B2, hV χ st m (B2 : Set Cl) b _ • _) + ∑ e ∈ E0, cfe χ st m y1 g e • ∑ b ∈ B2, hV χ st m (B2 : Set Cl) b e • _
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [k3 b hb, hE, add_smul, neg_smul, Finset.sum_smul]
    simp only [smul_smul]
  refine e1.trans ?_
  have e2 : ∑ e ∈ E0, cfe χ st m y1 g e • F1 e = ∑ x ∈ g.support, g x • L (y1 x) := by
    unfold cfe
    simp only [Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨p1, p2, p3⟩ := hq1.sup x hx
    have p4 := hN2 x p1
    have p5 := (hN1 x p4).2
    have p6 : cl χ st m x (y1 x) ∈ E0 := by rw [p5]; exact Finset.mem_erase.2 ⟨fun h => p4.2 ((cl_ne hM χ hst hA p4.1 ha0).1 h), hcA x p4.1⟩
    rw [Finset.sum_ite_eq, if_pos p6, hF1 _ p6, p5, hL x ((mem_Wn χ).2 ⟨p4.1, by omega, by omega⟩)]
  rw [e2, hF2, map_sub, Finsupp.sum, map_sum]
  simp only [map_smul]
  abel

/-- one round -/
theorem round (D0 : Dat (MP hM χ hm2 hst) K β G) {A : Finset Cl} (hA : Fct χ st m C y f (A : Set Cl)) {a0 : ℤ × B} (ha0 : a0 ∈ C) {F : Cl → T} {L : V →ₗ[ℝ] T}
    (hL : ∀ e ∈ Wn χ m C a0.1, F (cl χ st m e (y e)) = L (y e)) {w0 : T × T} (hw : w0 ∈ K) {z : V × V} : ∀ (n : ℕ) {q : ℤ × B} {u : V}, a0.1 ≤ q.1 → q.1 < a0.1 + LL → (a0.1 + LL - q.1).toNat ≤ n →
    Sta hM χ hm2 hst K β G (A.erase (cl χ st m a0 (y a0))) F L w0 z q u →
    ∃ u1, Sta hM χ hm2 hst K β G (A.erase (cl χ st m a0 (y a0))) F L w0 z (shk χ st m 1 a0) u1 := by
  intro n
  induction n with
  | zero => intro q u h0 h1 h2; omega
  | succ n ih =>
    intro q u h0 h1 h2 H
    obtain ⟨q1, u1, h3, h4, h5⟩ := step hM χ hm2 hst D0 hA ha0 hL hw h0 h1 H
    rcases h4 with rfl | h4
    · exact ⟨u1, h5⟩
    · exact ih (by omega) h4 (by omega) h5

/-- **the condition at the mirrors for odd `m`**, rank at least 2 -/
theorem mir_odd (hodd : Odd m) (hB : 2 ≤ Fintype.card B) (D0 : Dat (MP hM χ hm2 hst) K β G) (hG : ∀ w z, G (FUSSRAY.wL cs w z) = G z) : Mir (MP hM χ hm2 hst) K β G := by
  classical
  have hm : 1 ≤ m := by omega
  have hsg : ∀ v : V, sgv ((m : ℤ) * 1) v = -v := fun v => by
    unfold sgv; rw [if_neg]; rw [mul_one, Int.not_even_iff_odd]; exact_mod_cast hodd
  intro A₀ f₀ z A₀' h₀ hz₀ hK₀
  by_contra hO
  obtain ⟨w, hw, hS⟩ := off_or hM χ hm2 hst hO
  have c1 := (crd_all hM χ hm2 hst).1
  have c2 := (crd_all hM χ hm2 hst).2.1
  obtain ⟨A, A', hz, a, ha, hps, him⟩ := ((RP hM χ hm2 hst).mirror c1 c2 z).1 ⟨⟨w, hw⟩, hS⟩
  obtain ⟨F, h, hv⟩ : ∃ F, GA (MP hM χ hm2 hst) K β G A F ∧ cA (MP hM χ hm2 hst) A F z = cA (MP hM χ hm2 hst) A₀ f₀ z := by
    have key := chain hz₀ hz
    clear ha hps him
    clear hz
    induction key with
    | refl => exact ⟨f₀, h₀, rfl⟩
    | @tail A₁ A₂ _ h1 ih =>
      obtain ⟨f₁, k1, k2⟩ := ih
      obtain ⟨B₁, a, h2, h3, -⟩ := h1
      obtain ⟨k4, k5⟩ := k1.move D0 h2 h3 (by rw [k2]; exact hK₀)
      exact ⟨_, k4, k5.trans k2⟩
  have hK : cA (MP hM χ hm2 hst) A F z ∈ K := by rw [hv]; exact hK₀
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst hz.1.1
  obtain ⟨a0, ha0, rfl⟩ := (hA.vec a).1 ha
  have hLL := L_pos hM χ (m := m)
  obtain ⟨L, hLi, hL⟩ := lam_ex hM χ hm2 hst hA a0.1 h.bj
  have ha0W : a0 ∈ Wn χ m C a0.1 := (mem_Wn χ).2 ⟨ha0, le_rfl, by omega⟩
  obtain ⟨u, A1, B1, F1, eA, hn, hz1, -, -, hGA, hv1, hF1, hF2⟩ := round hM χ hm2 hst D0 hA ha0 hL hK (z := z) _ le_rfl (by omega) le_rfl
    ⟨A, A', F, (Finset.insert_erase ha).symm, Finset.notMem_erase _ _, hz, hps, him, h, rfl, fun _ _ => rfl, hL a0 ha0W⟩
  obtain ⟨C1, y1, f1, hA1⟩ := fcs_ex hM χ hm hst hz1.1.1
  obtain ⟨hq, hu⟩ := lift_mem hM χ hst hA1 (Finset.mem_coe.2 (show cl χ st m (shk χ st m 1 a0) u ∈ A1 by rw [eA]; exact Finset.mem_insert_self _ _))
  have ha1 : a0 ∈ C1 := by
    have := hA1.clu.1.sh _ hq (-1)
    rwa [sh_sh' hM χ hst, neg_add_cancel, sh_zero'] at this
  have hu1 : u = -y1 a0 := by rw [← hu, tw_all hM χ hst hA1.clu.1 hA1.tw ha1, hsg]
  have hcu : cl χ st m (shk χ st m 1 a0) u = cl χ st m a0 (y1 a0) := by rw [← hu]; exact FIVEFLIPS.vtx_lift hM χ hst hA1 ha1 1
  have hy : ∀ e ∈ Wn χ m C a0.1, e ≠ a0 → e ∈ C1 ∧ y1 e = y e := fun e he hne => by
    have h2 : cl χ st m e (y e) ∈ A.erase (cl χ st m a0 (y a0)) := Finset.mem_erase.2 ⟨fun h => hne (cl_win hM χ hst he ha0W h), Finset.mem_coe.1 ((hA.vec _).2 ⟨e, ((mem_Wn χ).1 he).1, rfl⟩)⟩
    exact lift_mem hM χ hst hA1 (Finset.mem_coe.2 (by rw [eA]; exact Finset.mem_insert_of_mem h2))
  have hgg : ∀ e ∈ Wn χ m C a0.1, e ∈ C1 → ρ cs (f1 a0.1 * (f a0.1)⁻¹) (y e) = y1 e := fun e he he1 => by
    rw [hA.el _ e he, hA1.el a0.1 e ((mem_Wn χ).2 ⟨he1, ((mem_Wn χ).1 he).2⟩), rho_mul, rho_inv]
  have hor := iso_two hM χ hm2 hst hA ha0 (g := f1 a0.1 * (f a0.1)⁻¹) fun e he hne => by rw [hgg e he (hy e he hne).1, (hy e he hne).2]
  rw [hgg a0 ha0W ha1] at hor
  have hK1 : cA (MP hM χ hm2 hst) A1 F1 z ∈ K := by rw [hv1]; exact hK
  have hbk : ip M (dv χ a0) (lv χ a0) = 1 := (e1 hM χ rfl).trans (if_pos rfl)
  have hyl : y a0 = ρ cs (f a0.1) (lv χ a0) := hA.el _ a0 ha0W
  have hy0 : y a0 ≠ 0 := fun h0 => by
    have h2 := congrArg (ρ cs (f a0.1)⁻¹) (hyl.symm.trans h0)
    rw [rho_inv, map_zero] at h2
    rw [h2, map_zero] at hbk; exact zero_ne_one hbk
  rcases hor with h2 | h2
  ·
    have h3 : A1 = A := by rw [eA, hcu, h2, Finset.insert_erase ha]
    subst h3
    have h4 := hGA.uniq D0 h hz1 hK1 hK _ ha
    rw [← h2, ← hcu, hF2, hcu, h2, hL a0 ha0W] at h4
    have h5 := hLi h4
    rw [hu1, h2] at h5
    exact hy0 (self_eq_neg.1 h5.symm)
  ·
    obtain ⟨s, hs1, hs2⟩ := (RP hM χ hm2 hst).mir_a hz ha hps him
    have hs1 : FUSSRAY.wL cs s.1 z = z := hs1
    have hs2 : ∀ e ∈ A.erase (cl χ st m a0 (y a0)), Wa cs s.1 e = e := hs2
    have hfix : ∀ e ∈ Wn χ m C a0.1, e ≠ a0 → ρ cs s.1 (y e) = y e := fun e he hne => by
      refine (Wa_fix hM χ hst).1 (hs2 _ (Finset.mem_erase.2 ⟨fun h => hne (cl_win hM χ hst he ha0W h), Finset.mem_coe.1 ((hA.vec _).2 ⟨e, ((mem_Wn χ).1 he).1, rfl⟩)⟩))
    have h3 : ρ cs s.1 (y a0) = y1 a0 := by
      rcases iso_two hM χ hm2 hst hA ha0 hfix with h4 | h4
      · obtain ⟨v, hv2, hv3⟩ := rf_nf hM χ hm2 hst s.2 hz.1.1
        exfalso; refine hv3 ?_
        by_cases hva : v = cl χ st m a0 (y a0)
        · rw [hva]; exact (Wa_fix hM χ hst).2 h4
        · exact hs2 v (Finset.mem_erase.2 ⟨hva, hv2⟩)
      · rw [h4, h2]
    have h4 : Wa cs s.1 (cl χ st m a0 (y a0)) = cl χ st m a0 (y1 a0) := by rw [Wa_cl χ, h3]
    have h5 : A.image (Wa cs s.1) = A1 := by
      conv_lhs => rw [← Finset.insert_erase ha]
      rw [Finset.image_insert, h4, eA, hcu]
      congr 1
      exact (Finset.image_congr fun e he => hs2 e (Finset.mem_coe.1 he)).trans Finset.image_id
    have H := sy_rf hM χ hm2 hst s.2
    have k1 := H.GA (hG s.1) h
    have k2 := H.cA hz F
    rw [hs1] at k2
    rw [h5] at k1 k2
    have hmem1 : cl χ st m a0 (y1 a0) ∈ A1 := by rw [eA, hcu]; exact Finset.mem_insert_self _ _
    have k3 := hGA.uniq D0 k1 hz1 hK1 (by rw [k2]; exact hK) _ hmem1
    rw [← hcu, hF2, hcu, ← h4, Function.comp_apply, H.tt, hL a0 ha0W] at k3
    have k4 := hLi k3
    rw [hu1, h2, hyl] at k4
    have k5 : ρ cs (f a0.1) (dv χ a0) = (2 : ℝ) • ρ cs (f a0.1) (lv χ a0) := by
      rw [two_smul]; nth_rewrite 2 [← k4]; abel
    refine no_iso χ hM hB a0 ?_
    have k6 := congrArg (ρ cs (f a0.1)⁻¹) k5
    rwa [map_smul, rho_inv, rho_inv] at k6

/-- **the condition at the mirrors**, for each `m ≥ 2` and rank at least 2 -/
theorem mir_all (hB : 2 ≤ Fintype.card B) (D0 : Dat (MP hM χ hm2 hst) K β G) (hG : ∀ w z, G (FUSSRAY.wL cs w z) = G z) : Mir (MP hM χ hm2 hst) K β G := by
  rcases Nat.even_or_odd m with h | h
  · exact mir_even hM χ hm2 hst h D0 hG
  · exact mir_odd hM χ hm2 hst h hB D0 hG

end Vec

end COVA
