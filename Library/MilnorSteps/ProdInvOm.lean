/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.LoopsExist
public import Library.MilnorSteps.NxtShift

@[expose] public section

/-!
# The ring of facets round `O ∖ v_j`

HAND PROOF. (1) The simple reflection `s_j` changes the weight `ω_i` only for `j = i`, and the product of the reflections of one colour acts on `ω_l` as `s_l` if `l` has this colour, and trivially if not (`om_si`, `prod_om`, `prod_inv_om`). So the vectors of the places of the times `0`, `-1`, `-2` are known (`g_lv`, `g_m2`), and a whole turn changes a vector only by a sign (`lv_dnit`). (2) `mk_wall`: a wall between two clusters, with lists of the places, gives the wall between the two facets with the same numbers. (3) `ring`: start with the facet `O = {v_l}` and move the vertex over
`j` step by step; the other vertices stay. The `m + 1` steps are walls of facets. One wall has the numbers `Γ_lj`, from the relation of a flip over two time steps, and the others have the numbers 0. The last vertex is `s_j v_j`, and `s_j` fixes the other vertices. The proof goes by the colour of `j` and by the position of the step.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/


open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM FIVEFLIPS PERC FNUM

open TUBE (WallC WallF)

section Lab

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ω" => TWM.fundW M

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B} (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM χ in
theorem gf_om (i j : B) : 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0 := by rw [← LINKM.ip_om hM χ i j, ip_gf]

theorem om_si (hM : IsIrreducible M) (χ : Bicolouring cs) (i j : B) : ρ cs (cs.simple j) (ω i) = if j = i then ω i - simpleRoot i else ω i := by
  rw [F16.Glue.geometricRepresentation_simple_apply, gf_om hM χ i j]
  split_ifs with h
  · subst h; rw [one_smul]
  · rw [zero_smul, sub_zero]

theorem prod_om (hM : IsIrreducible M) (χ : Bicolouring cs) (c : Bool) (l : B) : ρ cs (χ.prod c) (ω l) = if χ.colour l = c then ρ cs (cs.simple l) (ω l) else ω l := by
  classical
  rw [om_si hM χ l l, ite_eq_left rfl]
  ext j
  rw [F59.OppAux.prod_coeff, gf_om hM χ l j]
  by_cases hj : j = l
  · subst hj; split_ifs <;> simp_all [simpleRoot]
  · split_ifs <;> simp_all [simpleRoot, Finsupp.single_apply, Ne.symm hj]

theorem prod_inv_om (hM : IsIrreducible M) (χ : Bicolouring cs) (c : Bool) (l : B) (h : χ.colour l = c) : ρ cs (χ.prod c)⁻¹ (ω l) = ρ cs (cs.simple l) (ω l) := by
  classical
  have h1 : ρ cs (χ.prod c) (ρ cs (cs.simple l) (ω l)) = ω l := by
    have h2 : ρ cs (χ.prod c) (simpleRoot l) = -simpleRoot l := by
      ext j
      rw [F59.OppAux.prod_coeff]
      by_cases hj : j = l
      · subst hj; rw [ite_eq_left h, F16.Glue.geometricForm_simpleRoot_self]; simp [simpleRoot]; norm_num
      · have e : (if χ.colour j = c then 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot l) else 0) = 0 := by
          split_ifs with h3
          · rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ hj (h3.trans h.symm)]; simp
          · rfl
        rw [e]; simp [simpleRoot, Finsupp.single_apply, Ne.symm hj]
    rw [om_si hM χ l l, ite_eq_left rfl, map_sub, prod_om hM χ, ite_eq_left h, om_si hM χ l l, ite_eq_left rfl, h2]; abel
  have h3 := congrArg (ρ cs (χ.prod c)⁻¹) h1
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one] at h3
  exact h3.symm

/-- the group element of the walls -/
noncomputable def g1 (χ : Bicolouring cs) : W := χ.prod true

theorem lvd (t : ℤ) (l : B) : lv χ (t, l) = ρ cs (Fw χ t) (ω l) := rfl

theorem g_lv {t : ℤ} {l : B} (h : (t = 0 ∧ χ.colour l = false) ∨ (t = -1 ∧ χ.colour l = true)) (hM : IsIrreducible M) : ρ cs (g1 χ) (lv χ (t, l)) = ω l := by
  rw [lvd, ← Module.End.mul_apply, ← map_mul]
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have : Fw χ 0 = 1 := by unfold Fw; simp
    rw [this, mul_one]; unfold g1; rw [prod_om hM χ, ite_eq_right (by rw [h]; decide)]
  · have : Fw χ (-1) = (χ.prod true)⁻¹ := by unfold Fw; norm_num
    rw [this]; unfold g1; rw [mul_inv_cancel, map_one]; rfl

theorem g_m2 (hM : IsIrreducible M) {i : B} (h : χ.colour i = false) : ρ cs (g1 χ) (lv χ (-2, i)) = ρ cs (cs.simple i) (ω i) := by
  rw [lvd, ← Module.End.mul_apply, ← map_mul]
  have : Fw χ (-2) = (χ.prod true)⁻¹ * (χ.prod false)⁻¹ := by unfold Fw; norm_num
  rw [this]; unfold g1; rw [mul_inv_cancel_left, prod_inv_om hM χ false i h]

include hM hst in
theorem lv_dnit (p : ℕ) (x : ℤ × B) : lv χ ((dn χ st)^[p] x) = sgv p (lv χ x) := by
  have h := LINKM.lv_it hM χ hst p ((dn χ st)^[p] x)
  rw [show (up χ st)^[p] ((dn χ st)^[p] x) = x from (Function.LeftInverse.iterate (up_dn hM χ hst) p) x] at h
  rw [h, sgv_sg, sgv_sg, smul_smul, sg_sq, one_smul]

include hM hst hm2 in
/-- a wall of labels gives a wall of facets with given lists of the vertices -/
theorem mk_wall {C C' : Set (ℤ × B)} {b b' : ℤ × B} {c₀ : ℤ × B → ℝ} (h : WallC χ st m C C' b b' c₀) (g : W) {a a' : B → ℤ × B} (j : B) (hj : a j = b) (hj' : a' j = b') (he : ∀ l, l ≠ j → a' l = a l)
    (ha : ∀ l, a l ∈ Wn χ m C b.1) (ha' : ∀ l, a' l ∈ Wn χ m C' b.1) (hi : Function.Injective a) (hi' : Function.Injective a') {c : Cl → ℝ} (hc : ∀ l, l ≠ j → c (cl χ st m (a l) (ρ cs g (lv χ (a l)))) = c₀ (a l)) :
    WallF χ st m (Set.range fun l => cl χ st m (a l) (ρ cs g (lv χ (a l)))) (Set.range fun l => cl χ st m (a' l) (ρ cs g (lv χ (a' l)))) (cl χ st m b (ρ cs g (lv χ b))) (cl χ st m b' (ρ cs g (lv χ b'))) c := by
  classical
  have hm : 1 ≤ m := by omega
  have im : ∀ {C : Set (ℤ × B)} (hC : IsCl χ st m C) {s : ℤ} {a : B → ℤ × B}, (∀ l, a l ∈ Wn χ m C s) → Function.Injective a → ∀ x ∈ Wn χ m C s, ∃ l, a l = x := fun {C} hC {s} {a} h1 h2 x hx => by
    have e : Finset.univ.image a = Wn χ m C s := Finset.eq_of_subset_of_card_le (fun x hx => by obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx; exact h1 l) (by
      rw [Finset.card_image_of_injective _ h2]; exact card_le hM χ (Wn_Cmp hM χ hC.1 s))
    rw [← e] at hx; obtain ⟨l, -, hl⟩ := Finset.mem_image.1 hx; exact ⟨l, hl⟩
  have fa : ∀ {C : Set (ℤ × B)} (hC : IsCl χ st m C) {s : ℤ} {a : B → ℤ × B}, (∀ l, a l ∈ Wn χ m C s) → Function.Injective a → (Set.range fun l => cl χ st m (a l) (ρ cs g (lv χ (a l)))) = fac χ st m C g s := fun {C} hC {s} {a} h1 h2 => by
    ext v; constructor
    · rintro ⟨l, rfl⟩; exact ⟨a l, h1 l, rfl⟩
    · rintro ⟨x, hx, rfl⟩; obtain ⟨l, rfl⟩ := im hC h1 h2 x hx; exact ⟨l, rfl⟩
  refine ⟨C, C', b, b', c₀, g, h, fa h.clu ha hi, fa (TUBE.wc_facts hM χ hm hst h).1 ha' hi', rfl, rfl, fun e he => ?_⟩
  obtain ⟨h1, h2, h3⟩ := (mem_Wn χ).1 he
  obtain ⟨l, rfl⟩ := im h.clu ha hi e ((mem_Wn χ).2 ⟨h1.1, h2, h3⟩)
  exact hc l fun hl => h1.2 (by rw [hl, hj]; exact SL_refl χ _)

/-- the vertices of the ring at `v_j` -/
noncomputable def wR (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (j : B) (p : ℕ) : Cl :=
  if χ.colour j = true then (if p = m + 1 then cl χ st m (-1, j) (ρ cs (cs.simple j) (ω j)) else cl χ st m ((dn χ st)^[p] (-1, j)) (sgv p (ω j)))
  else (if p = 0 then cl χ st m (0, j) (ω j) else cl χ st m ((dn χ st)^[p - 1] (-2, j)) (sgv (p - 1 : ℕ) (ρ cs (cs.simple j) (ω j))))

/-- the facets of the ring at `v_j` -/
noncomputable def lR (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (j : B) (p : ℕ) (l : B) : Cl := if l = j then wR cs χ st m j p else vO cs χ st m l

/-- the numbers of the walls of the ring: `Γ_lj` at one wall, `0` at the others -/
noncomputable def cR (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (j : B) (p : ℕ) (v : Cl) : ℝ :=
  if p = (if χ.colour j = true then m else 0) then ∑ l, open Classical in if vO cs χ st m l = v then Gam M l j else 0 else 0

include hM hst hm2 in
theorem cR_at (j l : B) (p : ℕ) : cR cs χ st m j p (vO cs χ st m l) = if p = (if χ.colour j = true then m else 0) then Gam M l j else 0 := by
  classical
  unfold cR
  refine if_congr Iff.rfl ?_ rfl
  rw [Finset.sum_eq_single l (fun i _ hi => ite_eq_right fun e => hi ((of_fac hM χ hm2 hst).2 e)) fun h => absurd (Finset.mem_univ l) h, ite_eq_left rfl]

theorem gam_col (l j : B) (hlj : l ≠ j) (h : χ.colour l = χ.colour j) : Gam M l j = 0 := by
  rw [gam_cos, F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ hlj h]; simp

theorem vO_eq (l : B) : vO cs χ st m l = cl χ st m (LINKM.va χ l) (ω l) := by
  show cl χ st m _ (ρ cs 1 _) = _; rw [map_one]; rfl

include hM hst hm2 in
theorem ring (j : B) :
    (∀ p ≤ m, WallF χ st m (Set.range (lR cs χ st m j (p + 1))) (Set.range (lR cs χ st m j p)) (wR cs χ st m j (p + 1)) (wR cs χ st m j p) (cR cs χ st m j p)) ∧
    wR cs χ st m j 0 = vO cs χ st m j ∧ wR cs χ st m j (m + 1) = Wa cs (cs.simple j) (vO cs χ st m j) ∧ ∀ l, l ≠ j → Wa cs (cs.simple j) (vO cs χ st m l) = vO cs χ st m l := by
  classical
  have hm : 1 ≤ m := by omega
  have hh := PERC.two_h hM χ
  have hL : Lp χ m = (m : ℤ) * χ.order + 2 := rfl
  have hmh : (2 : ℤ) ≤ m * χ.order := by
    have : (1 : ℤ) ≤ m := by exact_mod_cast hm
    nlinarith
  have va1 : ∀ l, LINKM.va χ l = if χ.colour l = true then (-1, l) else (0, l) := fun l => by unfold LINKM.va; rfl
  have vat : ∀ l, (LINKM.va χ l).1 = -1 ∨ (LINKM.va χ l).1 = 0 := fun l => by rw [va1]; split_ifs <;> simp
  have va2 : ∀ l, (LINKM.va χ l).2 = l := fun l => by rw [va1]; split_ifs <;> rfl
  have glv : ∀ l, ρ cs (g1 χ) (lv χ (LINKM.va χ l)) = ω l := fun l => by
    rw [va1]; split_ifs with h
    · exact g_lv χ (Or.inr ⟨rfl, h⟩) hM
    · exact g_lv χ (Or.inl ⟨rfl, by simpa using h⟩) hM
  have sfix : ∀ l, l ≠ j → ρ cs (cs.simple j) (ω l) = ω l := fun l hl => by rw [om_si hM χ, ite_eq_right hl.symm]
  have ssq : ∀ x, ρ cs (cs.simple j) (ρ cs (cs.simple j) x) = x := fun x => by rw [← Module.End.mul_apply, ← map_mul, cs.simple_mul_simple_self, map_one]; rfl
  have sgm : ∀ x : V, sgv (m : ℤ) (sgv (m : ℤ) x) = x := fun x => by rw [sgv_sg, sgv_sg, smul_smul, sg_sq, one_smul]
  have csh : ∀ x y, cl χ st m (shk χ st m 1 x) (sgv (m : ℤ) y) = cl χ st m x y := fun x y => by have := cl_sh hM χ hst (m := m) 1 x y; rwa [mul_one] at this
  have dnsh : ∀ p x, shk χ st m 1 ((dn χ st)^[p] x) = (dn χ st)^[p] (shk χ st m 1 x) := fun p => by
    induction p with
    | zero => intro x; rfl
    | succ p ih => intro x; rw [Function.iterate_succ_apply', sh_dn hM χ hst, ih, Function.iterate_succ_apply']
  have dnup : ∀ p q x, p ≤ q → (dn χ st)^[p] ((up χ st)^[q] x) = (up χ st)^[q - p] x := fun p q x h => by
    rw [show (up χ st)^[q] x = (up χ st)^[p] ((up χ st)^[q - p] x) by rw [← Function.iterate_add_apply]; congr 2; omega]
    exact (Function.LeftInverse.iterate (dn_up hM χ hst) p) _
  have wsj : ∀ l, l ≠ j → Wa cs (cs.simple j) (vO cs χ st m l) = vO cs χ st m l := fun l hl => by rw [vO_eq, Wa_cl, sfix l hl]
  let J : Set (ℤ × B) := Joint χ st m (-1) ∅
  have hJ : IsCl χ st m J := joint_cl hM χ hm hst (-1) ∅
  have vaP : ∀ l, IsPl χ (LINKM.va χ l) := fun l => by rw [va1]; unfold IsPl; split_ifs with h <;> simp [h]
  have vaJ : ∀ l, LINKM.va χ l ∈ J := fun l => ⟨_, vaP l, by rcases vat l with h | h <;> rw [h]; exacts [Or.inr (Or.inl ⟨rfl, fun h => h⟩), Or.inl rfl], SL_refl χ _⟩
  have vaN : ∀ l, l ≠ j → ¬ SL χ st m (LINKM.va χ j) (LINKM.va χ l) := fun l hl h => by
    have := SL_win hM χ h (by rcases vat l with h1 | h1 <;> rcases vat j with h2 | h2 <;> rw [h1, h2] <;> omega) (by rcases vat l with h1 | h1 <;> rcases vat j with h2 | h2 <;> rw [h1, h2] <;> omega)
    exact hl (by rw [← va2 l, ← this, va2])
  have vaR : ∀ q l, l ≠ j → LINKM.va χ l ∈ Rpl χ st m J (LINKM.va χ j) q := fun q l hl => Or.inl ⟨vaJ l, vaN l hl⟩
  have injl : ∀ (f : B → ℤ × B) (x : ℤ × B), Function.Injective f → (∀ l, l ≠ j → f l ≠ x) → Function.Injective fun l => if l = j then x else f l := fun f x hf h l l' e => by
    dsimp only at e
    split_ifs at e with h1 h2 h2
    · rw [h1, h2]
    · exact absurd e.symm (h _ h2)
    · exact absurd e (h _ h1)
    · exact hf e
  have vai : Function.Injective (LINKM.va χ) := fun l l' e => by rw [← va2 l, ← va2 l', e]
  have rg : ∀ {f f' : B → Cl}, (∀ l, f l = f' l) → Set.range f = Set.range f' := fun h => congrArg Set.range (funext h)
  cases hj : χ.colour j
  ·
    have hvj : LINKM.va χ j = (0, j) := by rw [va1, hj]; rfl
    obtain ⟨-, h1, h2, c, h3, h4, h5⟩ := (FNUM.unitProof_F5 B W M cs hM χ m hm st hst (-1) j).2 (by unfold IsPl; simp [hj])
    norm_num only at h1 h2 h3 h4 h5
    rw [← hvj] at h2 h3
    have hw0 : wR cs χ st m j 0 = vO cs χ st m j := by unfold wR; rw [hj, vO_eq, hvj]; simp
    have hwp : ∀ p, 1 ≤ p → wR cs χ st m j p = cl χ st m ((dn χ st)^[p - 1] (-2, j)) (sgv (p - 1 : ℕ) (ρ cs (cs.simple j) (ω j))) := fun p hp => by
      unfold wR; rw [hj, ite_eq_right (by decide), ite_eq_right (by omega)]
    have hsj : shk χ st m 1 (-2, j) = (up χ st)^[m] (0, j) := by
      have e0 : (-2, j) = shk χ st m (-1) ((up χ st)^[m] (0, j)) := by rw [sh_up_m hM χ hst]; exact Prod.ext (by norm_num) rfl
      rw [e0, sh_sh' hM χ hst, add_neg_cancel, sh_zero']
    have hdn : ∀ p ≤ m, shk χ st m 1 ((dn χ st)^[p] (-2, j)) = (up χ st)^[m - p] (0, j) := fun p hp => by rw [dnsh, hsj, dnup p m _ hp]
    have hwm : wR cs χ st m j (m + 1) = Wa cs (cs.simple j) (vO cs χ st m j) := by
      rw [hwp _ (by omega), Nat.add_sub_cancel, ← csh, hdn m le_rfl, Nat.sub_self, sgm, vO_eq, Wa_cl, hvj]; rfl
    refine ⟨fun p hp => ?_, hw0, hwm, wsj⟩
    have cr : ∀ l, l ≠ j → cR cs χ st m j p (vO cs χ st m l) = if p = 0 then Gam M l j else 0 := fun l _ => by rw [cR_at hM χ hm2 hst, hj]; rfl
    have lRe : ∀ q l, lR cs χ st m j q l = if l = j then wR cs χ st m j q else vO cs χ st m l := fun q l => rfl
    have hvO : ∀ l, cl χ st m (LINKM.va χ l) (ρ cs (g1 χ) (lv χ (LINKM.va χ l))) = vO cs χ st m l := fun l => by rw [glv, vO_eq]
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    ·
      have hJ2 : (-2, j) ∈ Rpl χ st m J (LINKM.va χ j) ((up χ st)^[m] (LINKM.va χ j)) := Or.inr (by rw [hvj]; exact h1)
      have := mk_wall hM χ hm2 hst h3 (g1 χ) (a := fun l => if l = j then (-2, j) else LINKM.va χ l) (a' := LINKM.va χ) j (ite_eq_left rfl) rfl (fun l hl => (ite_eq_right hl).symm)
        (fun l => by
          (try dsimp only); split_ifs with h
          · exact (mem_Wn χ).2 ⟨hJ2, le_rfl, by dsimp only; omega⟩
          · exact (mem_Wn χ).2 ⟨vaR _ l h, by rcases vat l with h | h <;> rw [h] <;> norm_num, by rcases vat l with h | h <;> rw [h] <;> (try dsimp only) <;> omega⟩)
        (fun l => (mem_Wn χ).2 ⟨vaJ l, by rcases vat l with h | h <;> rw [h] <;> norm_num, by rcases vat l with h | h <;> rw [h] <;> (try dsimp only) <;> omega⟩)
        (injl _ _ vai fun l _ e => by have := congrArg Prod.fst e; dsimp only at this; rcases vat l with h | h <;> omega) vai (c := cR cs χ st m j 0) (fun l hl => by
          rw [ite_eq_right hl, hvO, cr l hl, ite_eq_left rfl]
          cases hc : χ.colour l
          · rw [gam_col χ l j hl (hc.trans hj.symm), va1, hc]; exact (h5 l (by unfold IsPl; simp [hc]) hl).symm
          · rw [gam_cos, va1, hc]; exact (h4 l (by unfold IsPl; simp [hc])).symm)
      rw [g_m2 χ hM hj, hvO] at this
      have e1 : wR cs χ st m j (0 + 1) = cl χ st m (-2, j) (ρ cs (cs.simple j) (ω j)) := by rw [hwp _ (by omega)]; simp [sgv]
      rw [e1, hw0]
      convert this using 1
      · refine rg fun l => ?_
        rw [lRe]; split_ifs with h
        · rw [e1, g_m2 χ hM hj]
        · exact (hvO l).symm
      · refine rg fun l => ?_
        rw [lRe]; split_ifs with h
        · rw [hw0, h, hvO]
        · exact (hvO l).symm
    ·
      have c0 : ∀ l, l ≠ j → cR cs χ st m j p (vO cs χ st m l) = 0 := fun l hl => by rw [cr l hl, ite_eq_right (by omega)]
      have hW := h2 (m - p) (by omega)
      rw [hvj] at hW
      have upt : ∀ q, ((up χ st)^[q] (0, j)).1 = (q : ℤ) * χ.order := fun q => by rw [(LINKM.up_it hM χ hst q _).1]; simp
      rcases Nat.lt_or_ge p m with hpm | hpm
      ·
        let γ : W := Bicolouring.prod χ false * Bicolouring.prod χ true
        have key : ∀ x, cl χ st m (shk χ st m 1 x) (ρ cs (g1 χ * γ⁻¹) (lv χ (shk χ st m 1 x))) = cl χ st m x (ρ cs (g1 χ) (lv χ x)) := fun x => by
          have e1 : lv χ (shk χ st m 1 x) = sgv (m : ℤ) (ρ cs γ (lv χ x)) := by have := lv_sh hM χ hm hst 1 x; rwa [mul_one, zpow_one] at this
          rw [e1, sgv_sg, map_smul, ← sgv_sg, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, csh]
        have hq : (2 : ℤ) ≤ ((m - p : ℕ) : ℤ) * χ.order := by
          have : (1 : ℤ) ≤ ((m - p : ℕ) : ℤ) := by omega
          nlinarith
        have hqm : ((m - p : ℕ) : ℤ) * χ.order + χ.order ≤ m * χ.order := by
          have : ((m - p : ℕ) : ℤ) + 1 ≤ m := by omega
          nlinarith
        have shJ : ∀ q l, l ≠ j → shk χ st m 1 (LINKM.va χ l) ∈ Rpl χ st m J (0, j) q := fun q l hl => Or.inl ⟨hJ.1.sh _ (vaJ l) 1, fun ⟨k, hk⟩ => vaN l hl (by
          refine ⟨k - 1, ?_⟩
          rw [hvj]
          have := congrArg (shk χ st m (-1)) hk
          rw [sh_sh' hM χ hst, sh_sh' hM χ hst, neg_add_cancel, sh_zero'] at this
          rw [this]; congr 1; ring)⟩
        have shi : Function.Injective fun l => shk χ st m 1 (LINKM.va χ l) := fun l l' e => vai (by
          have := congrArg (shk χ st m (-1)) e
          dsimp only at this
          rwa [sh_sh' hM χ hst, sh_sh' hM χ hst, neg_add_cancel, sh_zero', sh_zero'] at this)
        have sht : ∀ l, (shk χ st m 1 (LINKM.va χ l)).1 = m * χ.order + 1 ∨ (shk χ st m 1 (LINKM.va χ l)).1 = m * χ.order + 2 := fun l => by
          have : (shk χ st m 1 (LINKM.va χ l)).1 = (LINKM.va χ l).1 + 1 * (m * χ.order + 2) := rfl
          rcases vat l with h | h <;> rw [this, h] <;> [left; right] <;> ring
        have upt' : ((up χ st)^[m - p + 1] (0, j)).1 = ((m - p : ℕ) : ℤ) * χ.order + χ.order := by rw [upt]; push_cast; ring
        have := mk_wall hM χ hm2 hst hW (g1 χ * γ⁻¹) (a := fun l => if l = j then (up χ st)^[m - p] (0, j) else shk χ st m 1 (LINKM.va χ l)) (a' := fun l => if l = j then (up χ st)^[m - p + 1] (0, j) else shk χ st m 1 (LINKM.va χ l)) j (ite_eq_left rfl) (ite_eq_left rfl) (fun l hl => by rw [ite_eq_right hl, ite_eq_right hl])
          (fun l => by
            split_ifs with h
            · exact (mem_Wn χ).2 ⟨Or.inr (SL_refl χ _), le_rfl, by omega⟩
            · exact (mem_Wn χ).2 ⟨shJ _ l h, by rw [upt]; rcases sht l with h | h <;> rw [h] <;> omega, by rw [upt]; rcases sht l with h | h <;> rw [h] <;> omega⟩)
          (fun l => by
            split_ifs with h
            · exact (mem_Wn χ).2 ⟨Or.inr (SL_refl χ _), by rw [upt', upt]; omega, by rw [upt', upt]; omega⟩
            · exact (mem_Wn χ).2 ⟨shJ _ l h, by rw [upt]; rcases sht l with h | h <;> rw [h] <;> omega, by rw [upt]; rcases sht l with h | h <;> rw [h] <;> omega⟩)
          (injl _ _ shi fun l _ e => by have := congrArg Prod.fst e; rw [upt] at this; rcases sht l with h | h <;> omega)
          (injl _ _ shi fun l _ e => by have := congrArg Prod.fst e; rw [upt'] at this; rcases sht l with h | h <;> omega) (c := cR cs χ st m j p) (fun l hl => by
            rw [ite_eq_right hl, key, hvO, c0 l hl])
        have kw : ∀ q, 1 ≤ q → q ≤ m + 1 → cl χ st m ((up χ st)^[m - (q - 1)] (0, j)) (ρ cs (g1 χ * γ⁻¹) (lv χ ((up χ st)^[m - (q - 1)] (0, j)))) = wR cs χ st m j q := fun q h1 h2 => by
          rw [← hdn (q - 1) (by omega), key, hwp q h1, lv_dnit hM χ hst, sgv_sg, map_smul, g_m2 χ hM hj, ← sgv_sg]
        have k1 := kw (p + 1) (by omega) (by omega)
        have k2 := kw p hp0 (by omega)
        rw [show m - (p + 1 - 1) = m - p by omega] at k1
        rw [show m - (p - 1) = m - p + 1 by omega] at k2
        rw [k1, k2] at this
        convert this using 1
        · refine rg fun l => ?_
          rw [lRe]; split_ifs with h
          · exact k1.symm
          · rw [key, hvO]
        · refine rg fun l => ?_
          rw [lRe]; split_ifs with h
          · exact k2.symm
          · rw [key, hvO]
      ·
        obtain rfl : p = m := le_antisymm hp hpm
        have e0 : (up χ st)^[p - p] (0, j) = (0, j) := by rw [Nat.sub_self]; rfl
        have e1 : (up χ st)^[p - p + 1] (0, j) = up χ st (0, j) := by rw [Nat.sub_self]; rfl
        have t1 : (up χ st (0, j)).1 = χ.order := by show (0 : ℤ) + χ.order = _; ring
        let f : B → ℤ × B := fun l => if χ.colour l = true then shk χ st p 1 (LINKM.va χ l) else LINKM.va χ l
        have hhm : (χ.order : ℤ) ≤ p * χ.order := by
          have : (1 : ℤ) ≤ p := by exact_mod_cast hm
          nlinarith
        have ft : ∀ l, (χ.colour l = true ∧ (f l).1 = p * χ.order + 1 ∧ f l = (up χ st)^[p] (1, l)) ∨ (χ.colour l = false ∧ f l = (0, l)) := fun l => by
          cases hc : χ.colour l
          · right; refine ⟨rfl, ?_⟩; show (if _ then _ else _) = _; rw [hc, va1, hc]; rfl
          · left
            have e2 : f l = shk χ st p 1 (-1, l) := by show (if _ then _ else _) = _; rw [hc, va1, hc]; rfl
            refine ⟨rfl, ?_, by rw [e2, LINKM.sh_m1 hM χ hm hst hc]⟩
            rw [e2]; show (-1 : ℤ) + 1 * (p * χ.order + 2) = _; ring
        have ff : ∀ l, l ≠ j → cl χ st p (f l) (ρ cs (cs.simple j) (lv χ (f l))) = vO cs χ st p l := fun l hl => by
          rcases ft l with ⟨hc, -, e⟩ | ⟨hc, e⟩
          · have e3 : lv χ (f l) = sgv (p : ℤ) (ω l) := by rw [e, LINKM.lv_it hM χ hst, LINKM.lv1, prod_om hM χ, ite_eq_right (by rw [hc]; decide)]
            rw [e3, sgv_sg, map_smul, ← sgv_sg, sfix l hl, e, ← LINKM.sh_m1 hM χ hm hst hc, csh, vO_eq, va1, hc]; rfl
          · rw [e, LINKM.lv0, sfix l hl, vO_eq, va1, hc]; rfl
        have fi : Function.Injective f := fun l l' e => by
          rcases ft l with ⟨hc, h7, e3⟩ | ⟨hc, e3⟩ <;> rcases ft l' with ⟨hc', h7', e3'⟩ | ⟨hc', e3'⟩
          · rw [e3, e3'] at e
            exact congrArg Prod.snd ((Function.LeftInverse.injective (dn_up hM χ hst)).iterate _ e)
          · have := congrArg Prod.fst e; rw [h7, e3'] at this; dsimp only at this; omega
          · have := congrArg Prod.fst e; rw [h7', e3] at this; dsimp only at this; omega
          · rw [e3, e3'] at e; exact congrArg Prod.snd e
        have fJ : ∀ q l, l ≠ j → f l ∈ Rpl χ st p J (0, j) q := fun q l hl => by
          have h8 := vaR q l hl
          rw [hvj] at h8
          show (if _ then _ else _) ∈ _
          split_ifs with hc
          · refine Or.inl ⟨hJ.1.sh _ (vaJ l) 1, fun ⟨k, hk⟩ => vaN l hl ⟨k - 1, ?_⟩⟩
            rw [hvj]
            have := congrArg (shk χ st p (-1)) hk
            rw [sh_sh' hM χ hst, sh_sh' hM χ hst, neg_add_cancel, sh_zero'] at this
            rw [this]; congr 1; ring
          · exact h8
        have ftt : ∀ l, 0 ≤ (f l).1 ∧ (f l).1 ≤ p * χ.order + 1 := fun l => by
          rcases ft l with ⟨-, h7, -⟩ | ⟨-, h7⟩
          · omega
          · rw [h7]; dsimp only; omega
        rw [e0, e1] at hW
        have t0 : f j ≠ up χ st (0, j) := fun e => by
          rcases ft j with ⟨h8, -⟩ | ⟨-, h7⟩
          · rw [hj] at h8; exact Bool.noConfusion h8
          · rw [h7] at e; have := congrArg Prod.fst e; rw [t1] at this; dsimp only at this; omega
        have fne : ∀ l, l ≠ j → f l ≠ up χ st (0, j) := fun l hl e => by
          have h9 : (up χ st (0, j)) ∈ Rpl χ st p J (0, j) (up χ st (0, j)) := Or.inr (SL_refl χ _)
          rcases ft l with ⟨-, h7, -⟩ | ⟨-, h7⟩
          · have := congrArg Prod.fst e; rw [t1, h7] at this; omega
          · rw [h7] at e; have := congrArg Prod.fst e; rw [t1] at this; dsimp only at this; omega
        have := mk_wall hM χ hm2 hst hW (cs.simple j) (a := fun l => if l = j then (0, j) else f l) (a' := fun l => if l = j then up χ st (0, j) else f l) j (ite_eq_left rfl) (ite_eq_left rfl) (fun l hl => by rw [ite_eq_right hl, ite_eq_right hl])
          (fun l => by
            split_ifs with h
            · exact (mem_Wn χ).2 ⟨Or.inr (SL_refl χ _), le_rfl, by dsimp only; omega⟩
            · exact (mem_Wn χ).2 ⟨fJ _ l h, (ftt l).1, by dsimp only; have := (ftt l).2; omega⟩)
          (fun l => by
            split_ifs with h
            · exact (mem_Wn χ).2 ⟨Or.inr (SL_refl χ _), by rw [t1]; dsimp only; omega, by rw [t1]; dsimp only; omega⟩
            · exact (mem_Wn χ).2 ⟨fJ _ l h, (ftt l).1, by dsimp only; have := (ftt l).2; omega⟩)
          (injl _ _ fi fun l hl e => by
            have h9 : f l = f j := by rw [e]; rcases ft j with ⟨h8, -⟩ | ⟨-, h7⟩; exacts [absurd h8 (by rw [hj]; decide), h7.symm]
            exact hl (fi h9))
          (injl _ _ fi fne) (c := cR cs χ st p j p) (fun l hl => by
            rw [ite_eq_right hl, ff l hl, c0 l hl])
        have k1 : cl χ st p (0, j) (ρ cs (cs.simple j) (lv χ (0, j))) = wR cs χ st p j (p + 1) := by rw [hwm, vO_eq, Wa_cl, LINKM.lv0, hvj]
        have k2 : cl χ st p (up χ st (0, j)) (ρ cs (cs.simple j) (lv χ (up χ st (0, j)))) = wR cs χ st p j p := by
          rw [hwp p hp0, ← csh ((dn χ st)^[p - 1] (-2, j)), hdn (p - 1) (by omega), show p - (p - 1) = 1 by omega, lv_up hM χ hst, LINKM.lv0, map_neg]
          congr 1
          have : ∀ x : V, sgv (p : ℤ) (sgv ((p - 1 : ℕ) : ℤ) x) = -x := fun x => by
            rw [sgv_sg, sgv_sg, smul_smul, ← sg_add]; unfold sg; rw [ite_eq_right (by rw [Int.not_even_iff_odd]; exact ⟨p - 1, by push_cast [Nat.cast_sub hm]; ring⟩)]; simp
          exact (this _).symm
        rw [k1, k2] at this
        convert this using 1
        · refine rg fun l => ?_
          rw [lRe]; split_ifs with h
          · exact k1.symm
          · exact (ff l h).symm
        · refine rg fun l => ?_
          rw [lRe]; split_ifs with h
          · exact k2.symm
          · exact (ff l h).symm
  ·
    have hvj : LINKM.va χ j = (-1, j) := by rw [va1, hj]; rfl
    obtain ⟨-, -, h2, c, h3, h4, h5⟩ := (FNUM.unitProof_F5 B W M cs hM χ m hm st hst (-1) j).1 (by unfold IsPl; simp [hj])
    norm_num only at h2 h3 h4 h5
    have hwp : ∀ p, p ≤ m → wR cs χ st m j p = cl χ st m ((dn χ st)^[p] (-1, j)) (sgv p (ω j)) := fun p hp => by
      unfold wR; rw [hj, ite_eq_left rfl, ite_eq_right (by omega)]
    have hw0 : wR cs χ st m j 0 = vO cs χ st m j := by rw [hwp 0 (by omega), vO_eq, hvj]; simp [sgv]
    have hwm : wR cs χ st m j (m + 1) = Wa cs (cs.simple j) (vO cs χ st m j) := by unfold wR; rw [hj, ite_eq_left rfl, ite_eq_left rfl, vO_eq, Wa_cl, hvj]
    refine ⟨fun p hp => ?_, hw0, hwm, wsj⟩
    have cr : ∀ l, l ≠ j → cR cs χ st m j p (vO cs χ st m l) = if p = m then Gam M l j else 0 := fun l _ => by rw [cR_at hM χ hm2 hst, hj]; rfl
    have lRe : ∀ q l, lR cs χ st m j q l = if l = j then wR cs χ st m j q else vO cs χ st m l := fun q l => rfl
    have hvO : ∀ l, cl χ st m (LINKM.va χ l) (ρ cs (g1 χ) (lv χ (LINKM.va χ l))) = vO cs χ st m l := fun l => by rw [glv, vO_eq]
    have g1j : ρ cs (g1 χ) (lv χ (-1, j)) = ω j := by rw [← hvj]; exact glv j
    rcases Nat.lt_or_ge p m with hpm | hpm
    · have hW := h2 p hpm
      have dnt : ∀ q, ((dn χ st)^[q] (-1, j)).1 = -1 - (q : ℤ) * χ.order := fun q => by rw [(TUBE.dn_it hM χ hst q _).1]
      have hq : ((p : ℤ) + 1) * χ.order ≤ m * χ.order := mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hq0 : (2 : ℤ) ≤ ((p : ℤ) + 1) * χ.order := by nlinarith [Int.natCast_nonneg p]
      have hq1 : (0 : ℤ) ≤ (p : ℤ) * χ.order := by positivity
      have d1 := dnt (p + 1)
      have d0 := dnt p
      push_cast at d1
      have hq2 : ((p : ℤ) + 1) * χ.order = p * χ.order + χ.order := by ring
      have := mk_wall hM χ hm2 hst hW (g1 χ) (a := fun l => if l = j then (dn χ st)^[p + 1] (-1, j) else LINKM.va χ l) (a' := fun l => if l = j then (dn χ st)^[p] (-1, j) else LINKM.va χ l) j (ite_eq_left rfl) (ite_eq_left rfl) (fun l hl => by rw [ite_eq_right hl, ite_eq_right hl])
        (fun l => by
          split_ifs with h
          · exact (mem_Wn χ).2 ⟨Or.inr (SL_refl χ _), le_rfl, by omega⟩
          · have := vaR ((dn χ st)^[p + 1] (-1, j)) l h; rw [hvj] at this
            exact (mem_Wn χ).2 ⟨this, by rcases vat l with h | h <;> omega, by rcases vat l with h | h <;> omega⟩)
        (fun l => by
          split_ifs with h
          · exact (mem_Wn χ).2 ⟨Or.inr (SL_refl χ _), by omega, by omega⟩
          · have := vaR ((dn χ st)^[p] (-1, j)) l h; rw [hvj] at this
            exact (mem_Wn χ).2 ⟨this, by rcases vat l with h | h <;> omega, by rcases vat l with h | h <;> omega⟩)
        (injl _ _ vai fun l _ e => by have := congrArg Prod.fst e; rcases vat l with h | h <;> omega)
        (injl _ _ vai fun l hl e => by
          have := congrArg Prod.fst e
          rcases Nat.eq_zero_or_pos p with rfl | h9
          · exact hl (by rw [← va2 l, e]; rfl)
          · have : (0 : ℤ) < (p : ℤ) * χ.order := by positivity
            rcases vat l with h | h <;> omega) (c := cR cs χ st m j p) (fun l hl => by
          rw [ite_eq_right hl, hvO, cr l hl, ite_eq_right (by omega)])
      have kw : ∀ q, q ≤ m → cl χ st m ((dn χ st)^[q] (-1, j)) (ρ cs (g1 χ) (lv χ ((dn χ st)^[q] (-1, j)))) = wR cs χ st m j q := fun q hq => by
        rw [hwp q hq, lv_dnit hM χ hst, sgv_sg, map_smul, g1j, ← sgv_sg]
      rw [kw _ (by omega), kw _ hp] at this
      convert this using 1
      · refine rg fun l => ?_
        rw [lRe]; split_ifs with h
        · exact (kw _ (by omega)).symm
        · exact (hvO l).symm
      · refine rg fun l => ?_
        rw [lRe]; split_ifs with h
        · exact (kw _ hp).symm
        · exact (hvO l).symm
    · obtain rfl : p = m := le_antisymm hp hpm
      have hvO' : ∀ l, l ≠ j → cl χ st p (LINKM.va χ l) (ρ cs (cs.simple j * g1 χ) (lv χ (LINKM.va χ l))) = vO cs χ st p l := fun l hl => by rw [map_mul, Module.End.mul_apply, glv, sfix l hl, vO_eq]
      have hJ1 : ∀ l, l ≠ j → LINKM.va χ l ∈ Joint χ st p (-1) {j} := fun l hl => ⟨_, vaP l, by rcases vat l with h | h <;> rw [h]; exacts [Or.inr (Or.inl ⟨rfl, by rw [va2]; exact hl⟩), Or.inl rfl], SL_refl χ _⟩
      have hJ2 : (1, j) ∈ Joint χ st p (-1) {j} := ⟨(1, j), by unfold IsPl; simp [hj], Or.inr (Or.inr ⟨rfl, rfl⟩), SL_refl χ _⟩
      have := mk_wall hM χ hm2 hst h3 (cs.simple j * g1 χ) (a := LINKM.va χ) (a' := fun l => if l = j then (1, j) else LINKM.va χ l) j hvj (ite_eq_left rfl) (fun l hl => ite_eq_right hl)
        (fun l => (mem_Wn χ).2 ⟨vaJ l, by rcases vat l with h | h <;> rw [h] <;> norm_num, by rcases vat l with h | h <;> rw [h] <;> (try dsimp only) <;> omega⟩)
        (fun l => by
          split_ifs with h
          · exact (mem_Wn χ).2 ⟨hJ2, by norm_num, by dsimp only; omega⟩
          · exact (mem_Wn χ).2 ⟨hJ1 l h, by rcases vat l with h | h <;> rw [h] <;> norm_num, by rcases vat l with h | h <;> rw [h] <;> (try dsimp only) <;> omega⟩)
        vai (injl _ _ vai fun l _ e => by have := congrArg Prod.fst e; dsimp only at this; rcases vat l with h | h <;> omega) (c := cR cs χ st p j p) (fun l hl => by
          rw [hvO' l hl, cr l hl, ite_eq_left rfl]
          cases hc : χ.colour l
          · rw [gam_cos, va1, hc]; exact (h5 l (by unfold IsPl; simp [hc])).symm
          · rw [gam_col χ l j hl (hc.trans hj.symm), va1, hc]; exact (h4 l (by unfold IsPl; simp [hc]) hl).symm)
      have k1 : cl χ st p (-1, j) (ρ cs (cs.simple j * g1 χ) (lv χ (-1, j))) = wR cs χ st p j (p + 1) := by rw [hwm, map_mul, Module.End.mul_apply, g1j, vO_eq, Wa_cl, hvj]
      have k2 : cl χ st p (1, j) (ρ cs (cs.simple j * g1 χ) (lv χ (1, j))) = wR cs χ st p j p := by
        have e1 : lv χ (1, j) = ω j := by rw [LINKM.lv1, prod_om hM χ, ite_eq_right (by rw [hj]; decide)]
        have e2 : ρ cs (g1 χ) (ω j) = ρ cs (cs.simple j) (ω j) := by unfold g1; rw [prod_om hM χ, ite_eq_left hj]
        rw [e1, map_mul, Module.End.mul_apply, e2, ssq, hwp p le_rfl, ← csh ((dn χ st)^[p] (-1, j)), sgm, dnsh, LINKM.sh_m1 hM χ hm hst hj, dnup p p _ le_rfl, Nat.sub_self]; rfl
      rw [k1, k2] at this
      convert this using 1
      · refine rg fun l => ?_
        rw [lRe]; split_ifs with h
        · rw [h, hvj]; exact k1.symm
        · exact (hvO' l h).symm
      · refine rg fun l => ?_
        rw [lRe]; split_ifs with h
        · exact k2.symm
        · exact (hvO' l h).symm

end Lab

end PLZ5
