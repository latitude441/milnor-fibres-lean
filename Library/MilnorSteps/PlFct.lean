/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.WallVal

@[expose] public section

/-!
# Facets that are given by places, and the ring of facets round a wall of the chamber facet

HAND PROOF. (1) `pl_fct`: `n` different compatible places in one window are the window of exactly one cluster, by the number of the places. With a group element `g` they give a facet, and its vertices are the classes of the places. (2) `pl_flp`: two such lists that differ in one place, with a relation `d_(x'_k) = -d_(x_k) + ∑ c_i d_(x_i)` in the window, are the two facets of a flip, and the numbers of the flip are the `c_i`. (3) `bk_pl`, `pl_cmp`: places over different nodes that come from the times `-1`, `0`, `1` by whole turns have the pairing 0 where the condition asks for
it, because a turn changes the vector only by a sign. So such places in one window are compatible and different. (4) `rel_G`: the flip from `(-1, k)` to `(1, k)` has the numbers `Γ_ik` at the nodes of the time 0 (`two_rel`). (5) `ringC`: start at the facet `D` of the chamber and move the vertex over `k` by one turn at a time. Each step is a flip with the numbers 0, except the step that passes the time 0, which has the numbers `Γ_lk` by (4). After `m + 1` steps the facet is `s_k D`. The proof goes by the position of the step.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/


open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM FIVEFLIPS PERC FNUM

open TUBE (WallC WallF)

open STARM (Lst SU J_ex SU_uniq)

open Set (Icc)

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "ω" => TWM.fundW M

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

/-- the vertices of the places `x` with the group element `g` -/
noncomputable def pv (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (g : W) (x : B → ℤ × B) (l : B) : Cl := cl χ st m (x l) (ρ cs g (lv χ (x l)))

include hM hst hm2 in
/-- compatible places in one window: a facet -/
theorem pl_fct {s : ℤ} {x : B → ℤ × B} (hZ : Cmp χ m s (Finset.univ.image x)) (hi : Function.Injective x) (g : W) :
    ∃ C y f, Fct χ st m C y f (vs (pv cs χ st m g x) : Set Cl) ∧ Enu χ st m C x ∧ (∀ e ∈ Wn χ m C s, y e = ρ cs g (lv χ e)) ∧ ∀ i, x i ∈ Wn χ m C s := by
  classical
  have hm : 1 ≤ m := by omega
  have h1 := orb_PC hM χ hm hst hZ
  have h2 := Wn_orb hM χ hm hst hZ
  have h3 : IsCl χ st m (orb χ st m (Finset.univ.image x)) := cl_of_card hM χ hm hst h1 s (by rw [h2, Finset.card_image_of_injective _ hi]; rfl)
  obtain ⟨y, f, h4, h5⟩ := VIII11M.fct_ex hM χ hm hst h3 g s
  have hx : ∀ i, x i ∈ Wn χ m (orb χ st m (Finset.univ.image x)) s := fun i => by rw [h2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have e : fac χ st m (orb χ st m (Finset.univ.image x)) g s = (vs (pv cs χ st m g x) : Set Cl) := by
    ext v; constructor
    · rintro ⟨a, ha, rfl⟩
      rw [h2] at ha; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      exact Finset.mem_coe.2 (mem_vs (pv cs χ st m g x) i)
    · intro h; obtain ⟨i, rfl⟩ := vs_mem (Finset.mem_coe.1 h); exact ⟨x i, hx i, rfl⟩
  rw [e] at h4
  refine ⟨_, y, f, h4, ⟨fun i => ((mem_Wn χ).1 (hx i)).1, fun a ha => ?_⟩, fun e he => by rw [h4.el s e he, h5], hx⟩
  obtain ⟨z, hz, hza⟩ := ha
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
  refine ⟨i, hza, fun j hj => hi ?_⟩
  have h6 := (mem_Wn χ).1 (hx i)
  have h7 := (mem_Wn χ).1 (hx j)
  exact SL_win hM χ (SL_trans hM χ hst hj (SL_symm hM χ hst hza)) (by omega) (by omega)

include hM hst hm2 in
/-- the previous flip of a facet that is given by places -/
theorem pl_flp {s : ℤ} {x x' : B → ℤ × B} (hZ : Cmp χ m s (Finset.univ.image x)) (hi : Function.Injective x) (hZ' : Cmp χ m s (Finset.univ.image x')) (hi' : Function.Injective x') (g : W) {k : B} (he : ∀ l, l ≠ k → x' l = x l)
    (t : (x k).1 = s) (t' : (x' k).1 ≤ s + χ.order) {c : B → ℝ} (hr : dv χ (x' k) = -dv χ (x k) + ∑ i ∈ Finset.univ.filter (· ∉ ({k} : Finset B)), c i • dv χ (x i)) (hr' : ∀ i, i ≠ k → c i ≠ 0 → (x i).1 ≤ (x' k).1)
    {c' : Cl → ℝ} (hc : ∀ l, l ≠ k → c' (pv cs χ st m g x l) = c l) :
    vs (pv cs χ st m g x) ∈ (PP).F ∧ Lst (vs (pv cs χ st m g x)) (pv cs χ st m g x) ∧ vs (pv cs χ st m g x') ∈ (PP).F ∧ Lst (vs (pv cs χ st m g x')) (pv cs χ st m g x') ∧
      FANVM.Flp PP true (vs (pv cs χ st m g x')) (pv cs χ st m g x' k) (pv cs χ st m g x k) (vs (pv cs χ st m g x)) c' := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, h1, h2, h3, h4⟩ := pl_fct hM χ hm2 hst hZ hi g
  obtain ⟨C', y', f', h1', h2', h3', h4'⟩ := pl_fct hM χ hm2 hst hZ' hi' g
  have ev : STARM.vt χ st m x y = pv cs χ st m g x := funext fun i => by unfold STARM.vt pv; rw [h3 _ (h4 i)]
  have ev' : STARM.vt χ st m x' y' = pv cs χ st m g x' := funext fun i => by unfold STARM.vt pv; rw [h3' _ (h4' i)]
  have l1 := STARM.lst_vt χ hM hst h1 h2
  have l1' := STARM.lst_vt χ hM hst h1' h2'
  rw [ev] at l1; rw [ev'] at l1'
  obtain ⟨lk, hg⟩ := FANVM.lk_flip hM χ hm2 hst h1.clu h1'.clu h2 h2' {k} (fun i _ => c i) s h1 h1' h3 h3' h4 h4' (fun i hi => he i (by simpa using hi)) (fun i hi => by rw [Finset.mem_singleton.1 hi]; exact ⟨t, t'⟩)
    (fun i hi => by rw [Finset.mem_singleton.1 hi]; exact hr) (fun i hi j hj hcj => by rw [Finset.mem_singleton.1 hi]; exact hr' j (by simpa using hj) hcj)
  rw [ev, ev'] at hg
  have hvl : ∀ l, l ≠ k → pv cs χ st m g x' l = pv cs χ st m g x l := fun l hl => by unfold pv; rw [he l hl]
  have g1 : gV χ st m (vs (pv cs χ st m g x) : Set Cl) (pv cs χ st m g x k) (pv cs χ st m g x' k) = -1 := by rw [hg]; simp [ODDEND.flM]
  have hne : pv cs χ st m g x k ∉ vs (pv cs χ st m g x') := fun h => by
    obtain ⟨l, hl⟩ := (l1'.2 _).1 h
    by_cases hlk : l = k
    · subst hlk
      have := (PP).gs ((PP).lkF lk).1 (pv cs χ st m g x l) (l1.mem l) (pv cs χ st m g x l) (l1.mem l)
      rw [ite_eq_left rfl] at this
      have g2 : gV χ st m (vs (pv cs χ st m g x) : Set Cl) (pv cs χ st m g x l) (pv cs χ st m g x l) = 1 := this
      rw [hl, g2] at g1; norm_num at g1
    · rw [hvl l hlk] at hl; exact hlk (l1.1 hl)
  refine ⟨((PP).lkF lk).1, l1, ((PP).lkF lk).2, l1', FANVM.flp_prev (P := PP) lk (l1'.mem k) hne ?_ g1 fun e he' => ?_⟩
  · ext v
    rw [l1.2, Finset.mem_insert, Finset.mem_erase, l1'.2]
    constructor
    · rintro ⟨l, rfl⟩
      by_cases hl : l = k
      · left; rw [hl]
      · right; rw [← hvl l hl]; exact ⟨fun h => hl (l1'.1 h), l, rfl⟩
    · rintro (rfl | ⟨h5, l, rfl⟩)
      · exact ⟨k, rfl⟩
      · exact ⟨l, (hvl l fun h => h5 (by rw [h])).symm⟩
  · obtain ⟨h5, h6⟩ := Finset.mem_erase.1 he'
    obtain ⟨l, rfl⟩ := (l1'.2 _).1 h6
    have hl : l ≠ k := fun h => h5 (by rw [h])
    rw [hvl l hl, hc l hl]
    refine (hg l k).trans ?_
    simp [ODDEND.flM, hl, hl.symm]

/-- the places of the ring: the time `0`, or earlier or later places over a node of the colour `I_1` -/
def IsP (χ : Bicolouring cs) (st : B → B) (x : B → ℤ × B) : Prop := ∀ l, (χ.colour l = false ∧ x l = (0, l)) ∨ (χ.colour l = true ∧ ((∃ a : ℕ, x l = (dn χ st)^[a] (-1, l)) ∨ ∃ b : ℕ, x l = (up χ st)^[b] (1, l)))

include hM hst in
theorem bk_pl {x : B → ℤ × B} (hx : IsP χ st x) {l l' : B} (h : l ≠ l') (ht : (x l).1 ≤ (x l').1) : bk χ (x l) (x l') = 0 := by
  have hh := PERC.two_h hM χ
  have ev : ∀ a (y : ℤ × B), ∃ e : ℝ, dv χ ((dn χ st)^[a] y) = e • dv χ y := fun a y => (TUBE.dn_it hM χ hst a y).2.2
  have eu : ∀ a (y : ℤ × B), ∃ e : ℝ, dv χ ((up χ st)^[a] y) = e • dv χ y := fun a y => by
    rcases (LINKM.up_it hM χ hst a y).2.2 with h | h
    · exact ⟨1, by rw [h, one_smul]⟩
    · exact ⟨-1, by rw [h, neg_one_smul]⟩
  have bE : ∀ a (y z : ℤ × B), bk χ y z = 0 → bk χ ((dn χ st)^[a] y) z = 0 := fun a y z h => by obtain ⟨e, he⟩ := ev a y; unfold bk at h ⊢; rw [he, map_smul, LinearMap.smul_apply, h, smul_zero]
  have bU : ∀ a (y z : ℤ × B), bk χ y z = 0 → bk χ ((up χ st)^[a] y) z = 0 := fun a y z h => by obtain ⟨e, he⟩ := eu a y; unfold bk at h ⊢; rw [he, map_smul, LinearMap.smul_apply, h, smul_zero]
  have lE : ∀ a (y z : ℤ × B), bk χ y z = 0 → bk χ y ((dn χ st)^[a] z) = 0 := fun a y z h => by unfold bk at h ⊢; rw [lv_dnit hM χ hst, sgv_sg, map_smul, h, smul_zero]
  have lU : ∀ a (y z : ℤ × B), bk χ y z = 0 → bk χ y ((up χ st)^[a] z) = 0 := fun a y z h => by unfold bk at h ⊢; rw [LINKM.lv_it hM χ hst, sgv_sg, map_smul, h, smul_zero]
  have tE : ∀ (a : ℕ) l, ((dn χ st)^[a] (-1, l)).1 ≤ -1 := fun a l => by
    have : (0 : ℤ) ≤ a * χ.order := by positivity
    rw [(TUBE.dn_it hM χ hst a (-1, l)).1]; dsimp only; omega
  have tU : ∀ (a : ℕ) l, 1 ≤ ((up χ st)^[a] (1, l)).1 := fun a l => by
    have : (0 : ℤ) ≤ a * χ.order := by positivity
    rw [(LINKM.up_it hM χ hst a (1, l)).1]; dsimp only; omega
  have q1 : ∀ t : ℤ, bk χ (t, l) (t, l') = 0 := fun t => by
    have := e1 hM χ (x := (t, l')) (y := (t, l)) rfl
    rwa [ite_eq_right (fun e => h (congrArg Prod.snd e))] at this
  rcases hx l with ⟨c, e⟩ | ⟨c, ⟨a, e⟩ | ⟨a, e⟩⟩ <;> rcases hx l' with ⟨c', e'⟩ | ⟨c', ⟨a', e'⟩ | ⟨a', e'⟩⟩ <;> rw [e, e'] at ht ⊢
  · exact q1 0
  · have := tE a' l'; dsimp only at ht; omega
  · exact lU _ _ _ (bk_step hM χ (by unfold IsPl; simp [c]) (by unfold IsPl; simp [c']) (by norm_num))
  · exact bE _ _ _ (bk_step hM χ (by unfold IsPl; simp [c]) (by unfold IsPl; simp [c']) (by norm_num))
  · exact bE _ _ _ (lE _ _ _ (q1 _))
  · refine bE _ _ _ (lU _ _ _ ?_)
    have := bk_two hM χ (x := (-1, l)) (y := (1, l')) (by unfold IsPl; simp [c]) (by unfold IsPl; simp [c']) (by norm_num)
    rwa [ite_eq_right h] at this
  · have := tU a l; dsimp only at ht; omega
  · have := tE a' l'; have := tU a l; omega
  · exact bU _ _ _ (lU _ _ _ (q1 _))

include hM hst in
/-- such places in one window are compatible and different -/
theorem pl_cmp {x : B → ℤ × B} (hx : IsP χ st x) {s : ℤ} (hs : ∀ l, s ≤ (x l).1 ∧ (x l).1 ≤ s + Lp χ m - 1) : Cmp χ m s (Finset.univ.image x) ∧ Function.Injective x := by
  classical
  refine ⟨(Cmp_def χ).2 ⟨fun y hy => ?_, fun y hy z hz hne hle => ?_⟩, fun l l' h => by_contra fun hne => ?_⟩
  · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hy
    refine ⟨?_, hs l⟩
    rcases hx l with ⟨c, e⟩ | ⟨c, ⟨a, e⟩ | ⟨a, e⟩⟩ <;> rw [e]
    · unfold IsPl; simp [c]
    · exact (TUBE.dn_it hM χ hst a _).2.1 (by unfold IsPl; simp [c])
    · exact (LINKM.up_it hM χ hst a _).2.1 (by unfold IsPl; simp [c])
  · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hz
    exact bk_pl hM χ hst hx (fun e => hne (by rw [e])) hle
  · have h1 := bk_pl hM χ hst hx hne (by rw [h])
    have h2 := e1 hM χ (x := x l') (y := x l) (by rw [h])
    rw [h1, ite_eq_left h] at h2
    norm_num at h2

include hM hst hm2 in
/-- the relation of the wall with the numbers `Γ` -/
theorem rel_G {k : B} (hk : χ.colour k = true) : dv χ (1, k) = -dv χ (-1, k) + ∑ i ∈ Finset.univ.filter (· ∉ ({k} : Finset B)), (if χ.colour i = false then Gam M i k else 0) • dv χ (0, i) := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨-, -, -, c, h3, h4, h5⟩ := (FNUM.unitProof_F5 B W M cs hM χ m hm st hst (-1) k).1 (by unfold IsPl; simp [hk])
  norm_num only at h3 h4 h5
  have hN : ∀ e, IsPl χ ((-1 : ℤ) + 1, e) → ((-1 : ℤ) + 1, e) ∈ Rem χ st m (Joint χ st m (-1) ∅) (-1, k) := fun e he => by
    refine ⟨⟨_, he, Or.inl (by norm_num), SL_refl χ _⟩, fun h => ?_⟩
    have hL : Lp χ m = (m : ℤ) * χ.order + 2 := rfl
    have hh := PERC.two_h hM χ
    have : (0 : ℤ) ≤ m * χ.order := by positivity
    have := SL_win hM χ h (by dsimp only; omega) (by dsimp only; omega)
    have := congrArg Prod.fst this; norm_num at this
  have h := (two_rel hM χ hm hst (t := -1) (l := k) (c := c) (by unfold IsPl; simp [hk]) (by norm_num only; exact h3) hN (S := Finset.univ.filter fun i => χ.colour i = false) (fun e => by unfold IsPl; simp)).1
  norm_num only at h
  have e : ∑ i ∈ Finset.univ.filter (· ∉ ({k} : Finset B)), (if χ.colour i = false then Gam M i k else 0) • dv χ (0, i) = ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = false), Gam M i k • dv χ (0, i) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : χ.colour i = false
    · have : i ≠ k := fun e => by rw [e, hk] at hi; exact Bool.noConfusion hi
      simp [hi, this]
    · simp [hi]
  rw [e, ← h]; abel

/-- the list of the facet of `C` (`cham_st`): the vertices `v_i`, `i ∈ I_0`, and the vertices over `I_1` moved by `p₀ = m / 2` steps -/
noncomputable def lC (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (l : B) : Cl :=
  if χ.colour l = true then cl χ st m ((dn χ st)^[m / 2] (-1, l)) (sgv (m / 2 : ℕ) (ω l)) else vO cs χ st m l

/-- the vertices of the ring at the vertex over `k ∈ I_1` of the facet of `C` -/
noncomputable def wC' (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (k : B) (p : ℕ) : Cl :=
  if m / 2 + p ≤ m then cl χ st m ((dn χ st)^[m / 2 + p] (-1, k)) (sgv (m / 2 + p : ℕ) (ω k)) else cl χ st m ((dn χ st)^[m / 2 + p - (m + 1)] (-1, k)) (sgv (m / 2 + p - (m + 1) : ℕ) (ρ cs (cs.simple k) (ω k)))

/-- the lists of the facets of this ring -/
noncomputable def aC (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (k : B) (p : ℕ) (l : B) : Cl := if l = k then wC' cs χ st m k p else lC cs χ st m l

include hM hst hm2 in
theorem lC_inj : Function.Injective (lC cs χ st m) ∧ lC cs χ st m = Vp χ st m 0 ((m + 1) / 2) := by
  have hm : 1 ≤ m := by omega
  have csh : ∀ x y, cl χ st m (shk χ st m 1 x) (sgv (m : ℤ) y) = cl χ st m x y := fun x y => by have := cl_sh hM χ hst (m := m) 1 x y; rwa [mul_one] at this
  have dnsh : ∀ p x, shk χ st m 1 ((dn χ st)^[p] x) = (dn χ st)^[p] (shk χ st m 1 x) := fun p => by
    induction p with
    | zero => intro x; rfl
    | succ p ih => intro x; rw [Function.iterate_succ_apply', sh_dn hM χ hst, ih, Function.iterate_succ_apply']
  have dnup : ∀ p q x, p ≤ q → (dn χ st)^[p] ((up χ st)^[q] x) = (up χ st)^[q - p] x := fun p q x h => by
    rw [show (up χ st)^[q] x = (up χ st)^[p] ((up χ st)^[q - p] x) by rw [← Function.iterate_add_apply]; congr 2; omega]
    exact (Function.LeftInverse.iterate (dn_up hM χ hst) p) _
  have e : lC cs χ st m = Vp χ st m 0 ((m + 1) / 2) := by
    funext l
    unfold lC Vp
    rw [xp_lv hM χ hm hst]
    split_ifs with h
    · rw [← csh ((dn χ st)^[m / 2] (-1, l)), dnsh, LINKM.sh_m1 hM χ hm hst h, dnup _ _ _ (by omega)]
      unfold Xp; rw [ite_eq_left h]
      have h1 : m - m / 2 = (m + 1) / 2 := by omega
      rw [h1]; congr 1
      rw [sgv_sg, sgv_sg, sgv_sg, smul_smul]; congr 1
      have h2 : sg ((m / 2 : ℕ) : ℤ) * sg ((m / 2 : ℕ) : ℤ) = 1 := sg_sq _
      have h3 : (m : ℤ) = ((m / 2 : ℕ) : ℤ) + (((m + 1) / 2 : ℕ) : ℤ) := by omega
      rw [show sg (m : ℤ) = sg (((m / 2 : ℕ) : ℤ) + (((m + 1) / 2 : ℕ) : ℤ)) by rw [← h3], sg_add]
      linear_combination (sg (((m + 1) / 2 : ℕ) : ℤ)) * h2
    · rw [vO_eq]; unfold Xp LINKM.va; rw [ite_eq_right h]; simp [h, sgv]
  exact ⟨e ▸ vp_inj hM χ hm2 hst 0 _ (Nat.zero_le _) (by omega), e⟩

include hM hst hm2 in
/-- **the ring of facets round `D ∖ v_k`**, `D` the facet of `C`, `k ∈ I_1`: `m + 1` previous flips from `D` to `s_k D`; one flip has the numbers `Γ_lk`, the others `0` -/
theorem ringC {k : B} (hk : χ.colour k = true) :
    aC cs χ st m k 0 = lC cs χ st m ∧ (∀ l, aC cs χ st m k (m + 1) l = Wa cs (cs.simple k) (lC cs χ st m l)) ∧
    ∀ p ≤ m, ∃ c : Cl → ℝ, (∀ l, l ≠ k → c (lC cs χ st m l) = if m / 2 + p = m then Gam M l k else 0) ∧
      vs (aC cs χ st m k p) ∈ (PP).F ∧ Lst (vs (aC cs χ st m k p)) (aC cs χ st m k p) ∧ vs (aC cs χ st m k (p + 1)) ∈ (PP).F ∧ Lst (vs (aC cs χ st m k (p + 1))) (aC cs χ st m k (p + 1)) ∧
      FANVM.Flp PP true (vs (aC cs χ st m k p)) (aC cs χ st m k p k) (aC cs χ st m k (p + 1) k) (vs (aC cs χ st m k (p + 1))) c := by
  classical
  have hm : 1 ≤ m := by omega
  have hh := PERC.two_h hM χ
  have hL : Lp χ m = (m : ℤ) * χ.order + 2 := rfl
  have csh : ∀ x y, cl χ st m (shk χ st m 1 x) (sgv (m : ℤ) y) = cl χ st m x y := fun x y => by have := cl_sh hM χ hst (m := m) 1 x y; rwa [mul_one] at this
  have dnsh : ∀ p x, shk χ st m 1 ((dn χ st)^[p] x) = (dn χ st)^[p] (shk χ st m 1 x) := fun p => by
    induction p with
    | zero => intro x; rfl
    | succ p ih => intro x; rw [Function.iterate_succ_apply', sh_dn hM χ hst, ih, Function.iterate_succ_apply']
  have dnup : ∀ p q x, p ≤ q → (dn χ st)^[p] ((up χ st)^[q] x) = (up χ st)^[q - p] x := fun p q x h => by
    rw [show (up χ st)^[q] x = (up χ st)^[p] ((up χ st)^[q - p] x) by rw [← Function.iterate_add_apply]; congr 2; omega]
    exact (Function.LeftInverse.iterate (dn_up hM χ hst) p) _
  have ssq : ∀ x, ρ cs (cs.simple k) (ρ cs (cs.simple k) x) = x := fun x => by rw [← Module.End.mul_apply, ← map_mul, cs.simple_mul_simple_self, map_one]; rfl
  have sfix : ∀ l, l ≠ k → ρ cs (cs.simple k) (ω l) = ω l := fun l hl => by rw [om_si hM χ, ite_eq_right hl.symm]
  have hdm : m / 2 < m := by omega
  have v0 : ∀ l, lv χ (0, l) = ω l := fun l => LINKM.lv0 χ l
  have vm : ∀ l, χ.colour l = true → lv χ (-1, l) = ρ cs (cs.simple l) (ω l) := fun l hl => by
    rw [lvd]
    have : Fw χ (-1) = (χ.prod true)⁻¹ := by unfold Fw; norm_num
    rw [this, prod_inv_om hM χ true l hl]
  have vp : ∀ l, χ.colour l = true → lv χ (1, l) = ω l := fun l hl => by rw [LINKM.lv1, prod_om hM χ, ite_eq_right (by rw [hl]; decide)]
  have g1w : ∀ l, ρ cs (g1 χ) (ω l) = if χ.colour l = true then ρ cs (cs.simple l) (ω l) else ω l := fun l => by unfold g1; rw [prod_om hM χ]
  have g1m : ∀ l, χ.colour l = true → ρ cs (g1 χ) (lv χ (-1, l)) = ω l := fun l hl => g_lv χ (Or.inr ⟨rfl, hl⟩) hM
  have vO0 : ∀ l, χ.colour l = false → vO cs χ st m l = cl χ st m (0, l) (ω l) := fun l hl => by rw [vO_eq]; unfold LINKM.va; rw [hl]; rfl
  have lCf : ∀ l, χ.colour l = false → lC cs χ st m l = cl χ st m (0, l) (ω l) := fun l hl => by unfold lC; rw [hl, ← vO0 l hl]; rfl
  have lCt : ∀ l, χ.colour l = true → lC cs χ st m l = cl χ st m ((dn χ st)^[m / 2] (-1, l)) (sgv (m / 2 : ℕ) (ω l)) := fun l hl => by unfold lC; rw [ite_eq_left hl]
  have lCt' : ∀ l, χ.colour l = true → lC cs χ st m l = cl χ st m ((up χ st)^[m - m / 2] (1, l)) (sgv (m - m / 2 : ℕ) (ω l)) := fun l hl => by
    rw [lCt l hl, ← csh ((dn χ st)^[m / 2] (-1, l)), dnsh, LINKM.sh_m1 hM χ hm hst hl, dnup _ _ _ hdm.le]
    congr 1
    rw [sgv_sg, sgv_sg, sgv_sg, smul_smul]; congr 1
    have h2 : sg ((m / 2 : ℕ) : ℤ) * sg ((m / 2 : ℕ) : ℤ) = 1 := sg_sq _
    rw [show sg (m : ℤ) = sg (((m / 2 : ℕ) : ℤ) + ((m - m / 2 : ℕ) : ℤ)) by congr 1; omega, sg_add]
    linear_combination (sg ((m - m / 2 : ℕ) : ℤ)) * h2
  have hkl : ∀ l, χ.colour l = false → l ≠ k := fun l hl e => by rw [e, hk] at hl; exact Bool.noConfusion hl
  have tE : ∀ (a : ℕ) l, ((dn χ st)^[a] (-1, l)).1 = -1 - (a : ℤ) * χ.order := fun a l => by rw [(TUBE.dn_it hM χ hst a (-1, l)).1]
  have tU : ∀ (a : ℕ) l, ((up χ st)^[a] (1, l)).1 = 1 + (a : ℤ) * χ.order := fun a l => by rw [(LINKM.up_it hM χ hst a (1, l)).1]
  refine ⟨?_, ?_, fun p hp => ?_⟩
  · funext l; unfold aC; split_ifs with h
    · subst h; rw [lCt l hk]; unfold wC'; rw [ite_eq_left (by omega)]; rfl
    · rfl
  · intro l; unfold aC; split_ifs with h
    · subst h; rw [lCt l hk, Wa_cl]; unfold wC'
      rw [ite_eq_right (by omega), show m / 2 + (m + 1) - (m + 1) = m / 2 by omega, sgv_sg, sgv_sg, map_smul]
    · cases hc : χ.colour l
      · rw [lCf l hc, Wa_cl, sfix l h]
      · rw [lCt l hc, Wa_cl, sgv_sg, map_smul, sfix l h]
  have key : ∀ (s : ℤ) (x x' : B → ℤ × B) (g : W) (c : B → ℝ), IsP χ st x → IsP χ st x' → (∀ l, s ≤ (x l).1 ∧ (x l).1 ≤ s + Lp χ m - 1) → (∀ l, s ≤ (x' l).1 ∧ (x' l).1 ≤ s + Lp χ m - 1) → (∀ l, l ≠ k → x' l = x l) → (x k).1 = s → (x' k).1 ≤ s + χ.order →
      dv χ (x' k) = -dv χ (x k) + ∑ i ∈ Finset.univ.filter (· ∉ ({k} : Finset B)), c i • dv χ (x i) → (∀ i, i ≠ k → c i ≠ 0 → (x i).1 ≤ (x' k).1) → pv cs χ st m g x = aC cs χ st m k (p + 1) → pv cs χ st m g x' = aC cs χ st m k p →
      (∀ l, l ≠ k → c l = if m / 2 + p = m then Gam M l k else 0) → ∃ c : Cl → ℝ, (∀ l, l ≠ k → c (lC cs χ st m l) = if m / 2 + p = m then Gam M l k else 0) ∧
      vs (aC cs χ st m k p) ∈ (PP).F ∧ Lst (vs (aC cs χ st m k p)) (aC cs χ st m k p) ∧ vs (aC cs χ st m k (p + 1)) ∈ (PP).F ∧ Lst (vs (aC cs χ st m k (p + 1))) (aC cs χ st m k (p + 1)) ∧
      FANVM.Flp PP true (vs (aC cs χ st m k p)) (aC cs χ st m k p k) (aC cs χ st m k (p + 1) k) (vs (aC cs χ st m k (p + 1))) c := by
    intro s x x' g c h1 h2 h3 h4 h5 h6 h7 h8 h9 e1 e2 h10
    obtain ⟨z1, z2⟩ := pl_cmp hM χ hst h1 h3
    obtain ⟨z3, z4⟩ := pl_cmp hM χ hst h2 h4
    let c' : Cl → ℝ := fun v => ∑ l, if lC cs χ st m l = v then c l else 0
    have hc' : ∀ l, c' (lC cs χ st m l) = c l := fun l => by
      show ∑ l', (if lC cs χ st m l' = lC cs χ st m l then c l' else 0) = c l
      rw [Finset.sum_eq_single l (fun i _ hi => ite_eq_right fun e => hi ((lC_inj hM χ hm2 hst).1 e)) fun h => absurd (Finset.mem_univ l) h, ite_eq_left rfl]
    have hal : ∀ l, l ≠ k → pv cs χ st m g x l = lC cs χ st m l := fun l hl => by rw [e1]; unfold aC; rw [ite_eq_right hl]
    obtain ⟨f1, f2, f3, f4, f5⟩ := pl_flp hM χ hm2 hst z1 z2 z3 z4 g h5 h6 h7 h8 h9 (c' := c') fun l hl => by rw [hal l hl, hc']
    rw [e1] at f1 f2 f5; rw [e2] at f3 f4 f5
    exact ⟨c', fun l hl => by rw [hc', h10 l hl], f3, f4, f1, f2, f5⟩
  have rel0 : ∀ (q : ℕ) (x : B → ℤ × B), dv χ ((dn χ st)^[q] (-1, k)) = -dv χ ((dn χ st)^[q + 1] (-1, k)) + ∑ i ∈ Finset.univ.filter (· ∉ ({k} : Finset B)), (0 : ℝ) • dv χ (x i) := fun q x => by
    simp only [zero_smul, Finset.sum_const_zero, add_zero]; rw [Function.iterate_succ_apply', dv_dn hM χ hst, neg_neg]
  let xE : ℤ × B → B → ℤ × B := fun b l => if l = k then b else if χ.colour l = true then (dn χ st)^[m / 2] (-1, l) else (0, l)
  let xL : ℤ × B → B → ℤ × B := fun b l => if l = k then b else if χ.colour l = true then (up χ st)^[m - m / 2] (1, l) else (0, l)
  have bk0 : ∀ q : ℕ, (∃ a : ℕ, (dn χ st)^[q] (-1, k) = (dn χ st)^[a] (-1, k)) ∨ ∃ b : ℕ, (dn χ st)^[q] (-1, k) = (up χ st)^[b] (1, k) := fun q => Or.inl ⟨q, rfl⟩
  have pE : ∀ b, ((∃ a : ℕ, b = (dn χ st)^[a] (-1, k)) ∨ ∃ a : ℕ, b = (up χ st)^[a] (1, k)) → IsP χ st (xE b) := fun b hb l => by
    have e0 : xE b l = if l = k then b else if χ.colour l = true then (dn χ st)^[m / 2] (-1, l) else (0, l) := rfl
    rw [e0]
    by_cases h : l = k
    · subst h; right; simp only [ite_true]; exact ⟨hk, hb⟩
    · cases hc : χ.colour l
      · left; simp [h]
      · right; simp only [h, ite_false, ite_true, true_and]; exact Or.inl ⟨_, rfl⟩
  have pL : ∀ b, ((∃ a : ℕ, b = (dn χ st)^[a] (-1, k)) ∨ ∃ a : ℕ, b = (up χ st)^[a] (1, k)) → IsP χ st (xL b) := fun b hb l => by
    have e0 : xL b l = if l = k then b else if χ.colour l = true then (up χ st)^[m - m / 2] (1, l) else (0, l) := rfl
    rw [e0]
    by_cases h : l = k
    · subst h; right; simp only [ite_true]; exact ⟨hk, hb⟩
    · cases hc : χ.colour l
      · left; simp [h]
      · right; simp only [h, ite_false, ite_true, true_and]; exact Or.inr ⟨_, rfl⟩
  have wE : ∀ (b : ℤ × B) (s : ℤ), s ≤ b.1 ∧ b.1 ≤ s + Lp χ m - 1 → s ≤ -1 - ((m / 2 : ℕ) : ℤ) * χ.order → 0 ≤ s + Lp χ m - 1 → ∀ l, s ≤ (xE b l).1 ∧ (xE b l).1 ≤ s + Lp χ m - 1 := fun b s h1 h2 h3 l => by
    have h4 : (0 : ℤ) ≤ ((m / 2 : ℕ) : ℤ) * χ.order := by positivity
    show s ≤ (if _ then _ else _ : ℤ × B).1 ∧ (if _ then _ else _ : ℤ × B).1 ≤ _
    split_ifs
    · exact h1
    · rw [tE]; omega
    · dsimp only; omega
  have wL : ∀ (b : ℤ × B) (s : ℤ), s ≤ b.1 ∧ b.1 ≤ s + Lp χ m - 1 → s ≤ 0 → 1 + ((m - m / 2 : ℕ) : ℤ) * χ.order ≤ s + Lp χ m - 1 → ∀ l, s ≤ (xL b l).1 ∧ (xL b l).1 ≤ s + Lp χ m - 1 := fun b s h1 h2 h3 l => by
    have h4 : (0 : ℤ) ≤ ((m - m / 2 : ℕ) : ℤ) * χ.order := by positivity
    show s ≤ (if _ then _ else _ : ℤ × B).1 ∧ (if _ then _ else _ : ℤ × B).1 ≤ _
    split_ifs
    · exact h1
    · rw [tU]; omega
    · dsimp only; omega
  have oE : ∀ (g : W) (b : ℤ × B) (q : ℕ), (∀ l, l ≠ k → χ.colour l = true → ρ cs g (lv χ (-1, l)) = ω l) → (∀ l, χ.colour l = false → ρ cs g (ω l) = ω l) → cl χ st m b (ρ cs g (lv χ b)) = wC' cs χ st m k q → pv cs χ st m g (xE b) = aC cs χ st m k q := fun g b q h1 h2 h3 => by
    funext l; unfold pv aC; show cl χ st m (if _ then _ else _) (ρ cs g (lv χ (if _ then _ else _))) = _
    split_ifs with h h'
    · exact h3
    · rw [lCt l h', lv_dnit hM χ hst, sgv_sg, sgv_sg, map_smul, h1 l h h']
    · rw [lCf l (by simpa using h'), v0, h2 l (by simpa using h')]
  have oL : ∀ (b : ℤ × B) (q : ℕ), cl χ st m b (lv χ b) = wC' cs χ st m k q → pv cs χ st m (1 : W) (xL b) = aC cs χ st m k q := fun b q h3 => by
    have h1 : ∀ x, ρ cs (1 : W) x = x := fun x => by rw [map_one]; rfl
    funext l; unfold pv aC; rw [h1]; show cl χ st m (if _ then _ else _) (lv χ (if _ then _ else _)) = _
    split_ifs with h h'
    · exact h3
    · rw [lCt' l h', LINKM.lv_it hM χ hst, vp l h']
    · rw [lCf l (by simpa using h'), v0]
  have sE : ∀ b b' l, l ≠ k → xE b' l = xE b l := fun b b' l h => by show (if _ then _ else _) = (if _ then _ else _); rw [ite_eq_right h, ite_eq_right h]
  have sL : ∀ b b' l, l ≠ k → xL b' l = xL b l := fun b b' l h => by show (if _ then _ else _) = (if _ then _ else _); rw [ite_eq_right h, ite_eq_right h]
  have kE : ∀ b, xE b k = b := fun b => ite_eq_left rfl
  have kL : ∀ b, xL b k = b := fun b => ite_eq_left rfl
  have hmh : ∀ a b : ℕ, a ≤ b → (a : ℤ) * χ.order ≤ b * χ.order := fun a b h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have j0 : (0 : ℤ) ≤ m * χ.order := by positivity
  have hnn : ∀ a : ℕ, (0 : ℤ) ≤ (a : ℤ) * χ.order := fun a => by positivity
  have hsu : ∀ a : ℕ, ((a + 1 : ℕ) : ℤ) * χ.order = a * χ.order + χ.order := fun a => by push_cast; ring
  rcases Nat.lt_trichotomy (m / 2 + p) m with hn | hn | hn
  ·
    set n := m / 2 + p with hnd
    have j1 := hmh (m / 2) (n + 1) (by omega)
    have j2 := hmh (n + 1) m (by omega)
    have j3 := hsu n
    have j4 := hnn n
    refine key (-1 - ((n + 1 : ℕ) : ℤ) * χ.order) (xE ((dn χ st)^[n + 1] (-1, k))) (xE ((dn χ st)^[n] (-1, k))) (g1 χ) (fun _ => 0) (pE _ (bk0 _)) (pE _ (bk0 _)) (wE _ _ (by rw [tE]; omega) (by omega) (by omega)) (wE _ _ (by rw [tE]; omega) (by omega) (by omega))
      (sE _ _) (by rw [kE, tE]) (by rw [kE, tE]; omega) (by rw [kE, kE]; exact rel0 n _) (fun i _ h => absurd rfl h) (oE _ _ _ (fun l _ h => g1m l h) (fun l h => by rw [g1w, ite_eq_right (by rw [h]; decide)]) ?_) (oE _ _ _ (fun l _ h => g1m l h) (fun l h => by rw [g1w, ite_eq_right (by rw [h]; decide)]) ?_) (fun l _ => by rw [ite_eq_right (by omega)])
    · unfold wC'; rw [← add_assoc, ← hnd, ite_eq_left (by omega), lv_dnit hM χ hst, sgv_sg, sgv_sg, map_smul, g1m k hk]
    · unfold wC'; rw [← hnd, ite_eq_left (by omega), lv_dnit hM χ hst, sgv_sg, sgv_sg, map_smul, g1m k hk]
  ·
    have j1 := hmh (m - m / 2 + 1) m (by omega)
    have j2 := hsu (m - m / 2)
    have j3 := hnn (m - m / 2)
    refine key (-1) (xL (-1, k)) (xL (1, k)) 1 (fun i => if χ.colour i = false then Gam M i k else 0) (pL _ (Or.inl ⟨0, rfl⟩)) (pL _ (Or.inr ⟨0, rfl⟩)) (wL _ _ (by dsimp only; omega) (by norm_num) (by omega)) (wL _ _ (by dsimp only; omega) (by norm_num) (by omega))
      (sL _ _) (by rw [kL]) (by rw [kL]; dsimp only; omega) ?_ (fun i hi h => ?_) (oL _ _ ?_) (oL _ _ ?_) (fun l hl => ?_)
    · rw [kL, kL, rel_G hM χ hm2 hst hk]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≠ k := by simpa using hi
      by_cases hc : χ.colour i = false
      · have : xL (-1, k) i = (0, i) := by show (if _ then _ else _) = _; rw [ite_eq_right hi', ite_eq_right (by rw [hc]; decide)]
        rw [this]
      · rw [ite_eq_right hc, zero_smul, zero_smul]
    · have hc : χ.colour i = false := by by_contra hc; exact h (ite_eq_right hc)
      have : xL (-1, k) i = (0, i) := by show (if _ then _ else _) = _; rw [ite_eq_right hi, ite_eq_right (by rw [hc]; decide)]
      rw [this, kL]; norm_num
    · unfold wC'; rw [ite_eq_right (by omega), show m / 2 + (p + 1) - (m + 1) = 0 by omega, vm k hk]; simp [sgv]
    · unfold wC'; rw [ite_eq_left (by omega), hn, vp k hk, ← csh ((dn χ st)^[m] (-1, k)), dnsh, LINKM.sh_m1 hM χ hm hst hk, dnup _ _ _ le_rfl, Nat.sub_self]
      rw [sgv_sg, sgv_sg, smul_smul, sg_sq, one_smul]; rfl
    · rw [ite_eq_left hn]
      cases hc : χ.colour l
      · rfl
      · rw [gam_col χ l k hl (hc.trans hk.symm)]; rfl
  ·
    obtain ⟨r, hr⟩ : ∃ r, m / 2 + p = m + 1 + r := ⟨_, (Nat.add_sub_cancel' hn).symm⟩
    have hr1 : m / 2 + p - (m + 1) = r := by omega
    have hr2 : m / 2 + (p + 1) - (m + 1) = r + 1 := by omega
    have j2 := hmh (r + 1) (m / 2) (by omega)
    have j3 := hsu r
    have j9 := hnn r
    have j10 := hnn (m - m / 2)
    have j4 := hmh (m / 2) m (by omega)
    have w1 : wC' cs χ st m k (p + 1) = cl χ st m ((dn χ st)^[r + 1] (-1, k)) (sgv (r + 1 : ℕ) (ρ cs (cs.simple k) (ω k))) := by unfold wC'; rw [ite_eq_right (by omega), hr2]
    have w0 : wC' cs χ st m k p = cl χ st m ((dn χ st)^[r] (-1, k)) (sgv (r : ℕ) (ρ cs (cs.simple k) (ω k))) := by unfold wC'; rw [ite_eq_right (by omega), hr1]
    rcases Nat.lt_or_ge (r + 1) (m / 2) with hr3 | hr3
    · have j5 := hmh (m - m / 2 + 1) (m - (r + 1)) (by omega)
      have j6 := hsu (m - m / 2)
      have j7 : ((m - (r + 1) : ℕ) : ℤ) * χ.order = m * χ.order - ((r + 1 : ℕ) : ℤ) * χ.order := by rw [Nat.cast_sub (by omega)]; ring
      have j8 : (0 : ℤ) ≤ ((r + 1 : ℕ) : ℤ) * χ.order := by positivity
      refine key (-1 - ((r + 1 : ℕ) : ℤ) * χ.order) (xL ((dn χ st)^[r + 1] (-1, k))) (xL ((dn χ st)^[r] (-1, k))) 1 (fun _ => 0) (pL _ (bk0 _)) (pL _ (bk0 _)) (wL _ _ (by rw [tE]; omega) (by omega) (by omega)) (wL _ _ (by rw [tE]; omega) (by omega) (by omega))
        (sL _ _) (by rw [kL, tE]) (by rw [kL, tE]; omega) (by rw [kL, kL]; exact rel0 r _) (fun i _ h => absurd rfl h) (oL _ _ ?_) (oL _ _ ?_) (fun l _ => by rw [ite_eq_right (by omega)])
      · rw [w1, lv_dnit hM χ hst, vm k hk]
      · rw [w0, lv_dnit hM χ hst, vm k hk]
    · have hr4 : m / 2 = r + 1 := by omega
      have g3 : ∀ l, l ≠ k → χ.colour l = true → ρ cs (cs.simple k * g1 χ) (lv χ (-1, l)) = ω l := fun l hl h => by rw [map_mul, Module.End.mul_apply, g1m l h, sfix l hl]
      have g4 : ∀ l, χ.colour l = false → ρ cs (cs.simple k * g1 χ) (ω l) = ω l := fun l h => by rw [map_mul, Module.End.mul_apply, g1w, ite_eq_right (by rw [h]; decide), sfix l (hkl l h)]
      have g5 : ρ cs (cs.simple k * g1 χ) (lv χ (-1, k)) = ρ cs (cs.simple k) (ω k) := by rw [map_mul, Module.End.mul_apply, g1m k hk]
      refine key (-1 - ((r + 1 : ℕ) : ℤ) * χ.order) (xE ((dn χ st)^[r + 1] (-1, k))) (xE ((dn χ st)^[r] (-1, k))) (cs.simple k * g1 χ) (fun _ => 0) (pE _ (bk0 _)) (pE _ (bk0 _)) (wE _ _ (by rw [tE]; omega) (by rw [hr4]) (by omega)) (wE _ _ (by rw [tE]; omega) (by rw [hr4]) (by omega))
        (sE _ _) (by rw [kE, tE]) (by rw [kE, tE]; omega) (by rw [kE, kE]; exact rel0 r _) (fun i _ h => absurd rfl h) (oE _ _ _ g3 g4 ?_) (oE _ _ _ g3 g4 ?_) (fun l _ => by rw [ite_eq_right (by omega)])
      · rw [w1, lv_dnit hM χ hst, sgv_sg, sgv_sg, map_smul, g5]
      · rw [w0, lv_dnit hM χ hst, sgv_sg, sgv_sg, map_smul, g5]

end A

end PLZ5
