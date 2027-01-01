/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FormNonnegOfNonneg
public import Library.MilnorTools.EGamGam
public import Library.MilnorTools.GammaPEqGammaMSwap

@[expose] public section

/-!
# An explicit criterion for the compatibility of two coloured almost positive roots

HAND PROOF. (1) `compat_rel`, for an irreducible group: write each label as a code (a root and a level from `0` to `m + 1`; the negative simple roots have the level `0` or `m + 1`, by the colour of the node). The rotation of the labels is a rotation of the codes (`cod_rot`), and it does not change the
explicit relation `Rel` (`rc_rel`). A power of the rotation carries each label to a negative simple root (`reach`). For a negative simple root `-α_i` both relations say that the coordinate `i` of the other root is `0` (`rel_zero`, `rel_last`). So the compatibility relation is `Rel`.
(2) `swapC_prod`, `RP_eq_Rphi_swap`, `rotP_eq_rotM_swap`, `compat_swap`: the two conventions for the rotation in the library differ by the exchange of the two colours, so their compatibility relations differ in the same way.
(3) `criterion_irr`: (1) in terms of a form on the labels. If the levels are different, the labels are compatible exactly if the form of the ordered pair is `0`; if the levels are equal, exactly if both forms are `≥ 0`. `neg_criterion` is the case of a negative simple root.
(4) `criterion_all`, for each finite group: each label is in one component of the diagram (`label_cover`), and the rotation acts on each component (`block_iter`). For two labels of one component the relation is the one of the component (`compat_same`). Two labels of different components are always compatible
(`compat_different`), and their form is `0` (`form_different`).

FIDELITY. This is a support file. It states no printed result of the paper. The criterion holds for `m ≥ 1`; it is written with the levels `0` to `m + 1` of this file.
-/

namespace HXP1L43AAux

open F1 F16 F18 FUSS P1OF

open P1F1 (swapC)

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

namespace Criterion

open HXRF DIMC F16.Glue Classical

open HXFUSS

variable (Q : CoxFactor) (m : ℕ)

theorem compat_rel (hm : 1 ≤ m) {a b x y : (Q.B →₀ ℝ) × ℕ} (ha : Cod Q m a x) (hb : Cod Q m b y) (hne : a ≠ b) : CompatM Q.chi m a b ↔ Rel Q true x y := by
  have it (n : ℕ) : Cod Q m ((rotM Q.chi m)^[n] a) ((Rc Q m true)^[n] x) ∧ Cod Q m ((rotM Q.chi m)^[n] b) ((Rc Q m true)^[n] y) ∧
      (rotM Q.chi m)^[n] a ≠ (rotM Q.chi m)^[n] b ∧ (Rel Q true x y ↔ Rel Q true ((Rc Q m true)^[n] x) ((Rc Q m true)^[n] y)) := by
    induction n with
    | zero => exact ⟨ha, hb, hne, Iff.rfl⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      simp only [Function.iterate_succ_apply']
      refine ⟨cod_rot Q m hm h1, cod_rot Q m hm h2, fun h => h3 (rot_inj Q m h1 h2 h), h4.trans ?_⟩
      exact rc_rel Q m hm (cod_lab Q m h1) (cod_lab Q m h2) fun h => h3 (cod_inj Q m h1 (h ▸ h2))
  have crit (n : ℕ) (i : Q.B) (hn : (rotM Q.chi m)^[n] a = (-simpleRoot i, 1)) : Rel Q true x y ↔ ((rotM Q.chi m)^[n] b).1 i = 0 := by
    obtain ⟨h1, h2, h3, h4⟩ := it n
    rw [h4, cod_root Q m h2]
    have hd : (Rc Q m true)^[n] y ≠ (Rc Q m true)^[n] x := fun h => h3 (cod_inj Q m h1 (h ▸ h2))
    have h1' := h1
    rw [hn] at h1'
    rcases cod_neg Q m h1' with ⟨hi, he⟩ | ⟨hi, he⟩
    · rw [he] at hd ⊢
      exact rel_zero Q m hi (cod_lab Q m h2) hd
    · rw [he] at hd ⊢
      exact rel_last Q m hi (cod_lab Q m h2) hd
  constructor
  · rintro ⟨n, i, h1, h2⟩
    exact (crit n i h1).2 h2
  · intro h
    obtain ⟨n, i, hn⟩ := reach Q m hm ha
    exact ⟨n, i, hn, (crit n i hn).1 h⟩

end Criterion

section Bridge

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (the swapped colouring) its class products are those of the other colour. -/
theorem swapC_prod [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    (swapC χ).prod b = χ.prod (!b) := by
  unfold Bicolouring.prod
  refine Finset.noncommProd_congr ?_ (fun _ _ => rfl) _
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapC]
  cases h : χ.colour i <;> cases b <;> simp [h]

open Classical in
theorem RP_eq_Rphi_swap [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : RP χ = Rphi (swapC χ) := by
  funext x
  have h1 : (∃ i, (swapC χ).colour i = false ∧ x = simpleRoot i) ↔ (∃ j, χ.colour j = true ∧ x = simpleRoot j) := by
    simp [swapC]
  have h2 : (∃ i, (swapC χ).colour i = true ∧ x = -simpleRoot i) ↔ (∃ i, χ.colour i = false ∧ x = -simpleRoot i) := by
    simp [swapC]
  unfold RP Rphi
  rw [swapC_prod, swapC_prod]
  by_cases a : ∃ j, χ.colour j = true ∧ x = simpleRoot j
  · rw [ite_eq_left a, ite_eq_left (h1.2 a)]
  · rw [ite_eq_right a, ite_eq_right (fun h => a (h1.1 h))]
    by_cases b : ∃ i, χ.colour i = false ∧ x = -simpleRoot i
    · rw [ite_eq_left b, ite_eq_left (h2.2 b)]
    · rw [ite_eq_right b, ite_eq_right (fun h => b (h2.1 h))]
      rfl

/-- (BRIDGE, the rotation of the labels) the paper's `R` is `FUSS.rotM` of the swapped colouring. -/
theorem rotP_eq_rotM_swap [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) :
    rotP χ m = rotM (swapC χ) m := by
  funext a
  unfold rotP rotM
  rw [RP_eq_Rphi_swap]

theorem compat_swap [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (a b : (B →₀ ℝ) × ℕ) :
    CompatP χ m a b ↔ CompatM (swapC χ) m a b := by
  unfold CompatP CompatM
  rw [rotP_eq_rotM_swap]

end Bridge

open F49.ProdApiAuxBlock

section Coordinates

variable {B D : Type}

noncomputable def liftLab (e : D → B) (a : (D →₀ ℝ) × ℕ) : (B →₀ ℝ) × ℕ :=
  (Finsupp.mapDomain e a.1, a.2)

theorem lift_injective {e : D → B} (he : Function.Injective e) : Function.Injective (liftLab e) := by
  intro a b h
  have k := congrArg Prod.snd h
  exact Prod.ext (Finsupp.mapDomain_injective he (congrArg Prod.fst h)) k

noncomputable def coefficient (M : CoxeterMatrix B) (c : B → Bool) (a : B →₀ ℝ) (i : B) : ℝ :=
  a i - if c i = true then 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) a else 0

noncomputable def form [Fintype B] (M : CoxeterMatrix B) (c : B → Bool) (a b : B →₀ ℝ) : ℝ :=
  ∑ i, coefficient M c a i * (if c i = true then -(b i / 2) else b i / 2)

theorem form_eq (Q : CoxFactor) (a b : Q.B →₀ ℝ) :
    HXFUSS.E Q true a b = form Q.M Q.chi.colour a b := by
  unfold HXFUSS.E
  rw [← HXFUSS.bf_col, HXFUSS.bf_expand]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [HXFUSS.L_pair]
  congr 1
  change HXRF.grp Q (Q.chi.prod true) a i = _
  rw [HXRF.U09b2Aux.colour_act]
  unfold coefficient
  rw [show HXRF.bf Q a (simpleRoot i) = F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) a from
    F16.Glue.geometricForm_comm a (simpleRoot i)]

theorem form_map [Fintype B] [Fintype D] (M : CoxeterMatrix B) (N : CoxeterMatrix D)
    (c : B → Bool) (d : D → Bool) (e : D → B) (he : Function.Injective e)
    (hM : ∀ i j, N i j = M (e i) (e j)) (hc : ∀ i, d i = c (e i)) (a b : D →₀ ℝ) :
    form M c (Finsupp.mapDomain e a) (Finsupp.mapDomain e b) = form N d a b := by
  classical
  unfold form
  let S := Finset.univ.image e
  symm
  calc
    _ = ∑ i ∈ S, coefficient M c (Finsupp.mapDomain e a) i *
          (if c i = true then -((Finsupp.mapDomain e b) i / 2) else (Finsupp.mapDomain e b) i / 2) := by
      rw [show S = Finset.univ.image e from rfl, Finset.sum_image (fun x _ y _ h => he h)]
      exact Finset.sum_congr rfl fun k _ => by
        simp only [coefficient, ← hc, Finsupp.mapDomain_apply_of_injective he, F49.BaseApi.form_mapDomain e hM]
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have ho : i ∉ Set.range e := by
        rintro ⟨k, rfl⟩
        exact hi (Finset.mem_image_of_mem e (Finset.mem_univ k))
      simp [Finsupp.mapDomain_of_notMem_range b i ho]

open Classical in
noncomputable def encode (c : B → Bool) (m : ℕ) (a : (B →₀ ℝ) × ℕ) : (B →₀ ℝ) × ℕ :=
  if ∃ i, c i = true ∧ a.1 = -simpleRoot i then (-a.1, 0)
  else if ∃ i, a.1 = -simpleRoot i then (-a.1, m + 1) else a

theorem encode_map (c : B → Bool) (d : D → Bool) (e : D → B) (he : Function.Injective e)
    (hc : ∀ i, d i = c (e i)) (m : ℕ) (a : (D →₀ ℝ) × ℕ) :
    encode c m (liftLab e a) = liftLab e (encode d m a) := by
  classical
  have neg (i : B) := mapDomain_eq_neg_simpleRoot_iff he a.1 i
  have h1 : (∃ i, c i = true ∧ Finsupp.mapDomain e a.1 = -simpleRoot i) ↔
      ∃ i, d i = true ∧ a.1 = -simpleRoot i := by
    constructor
    · rintro ⟨i, hi, h⟩
      obtain ⟨k, rfl, hk⟩ := (neg i).1 h
      exact ⟨k, (hc k).trans hi, hk⟩
    · rintro ⟨k, hk, h⟩
      exact ⟨e k, (hc k).symm.trans hk, (neg _).2 ⟨k, rfl, h⟩⟩
  have h2 : (∃ i, Finsupp.mapDomain e a.1 = -simpleRoot i) ↔ ∃ i, a.1 = -simpleRoot i := by
    constructor
    · rintro ⟨i, h⟩
      obtain ⟨k, _, hk⟩ := (neg i).1 h
      exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨e k, (neg _).2 ⟨k, rfl, hk⟩⟩
  unfold encode
  simp only [liftLab, h1, h2]
  split <;> (first | simp [mapDomain_neg'] | split <;> simp [mapDomain_neg'])

def related [Fintype B] (M : CoxeterMatrix B) (c : B → Bool) (x y : (B →₀ ℝ) × ℕ) : Prop :=
  (x.2 < y.2 → form M c x.1 y.1 = 0) ∧ (y.2 < x.2 → form M c y.1 x.1 = 0) ∧
  (x.2 = y.2 → 0 ≤ form M c x.1 y.1 ∧ 0 ≤ form M c y.1 x.1)

theorem related_map [Fintype B] [Fintype D] (M : CoxeterMatrix B) (N : CoxeterMatrix D)
    (c : B → Bool) (d : D → Bool) (e : D → B) (he : Function.Injective e)
    (hM : ∀ i j, N i j = M (e i) (e j)) (hc : ∀ i, d i = c (e i)) (x y : (D →₀ ℝ) × ℕ) :
    related M c (liftLab e x) (liftLab e y) ↔ related N d x y := by
  simp only [related, liftLab, form_map M N c d e he hM hc]

theorem criterion_irr (Q : CoxFactor) (m : ℕ) (hm : 1 ≤ m) {a b : (Q.B →₀ ℝ) × ℕ}
    (ha : a ∈ labelsM Q.cs m) (hb : b ∈ labelsM Q.cs m) (hn : a ≠ b) :
    CompatM Q.chi m a b ↔ related Q.M Q.chi.colour (encode Q.chi.colour m a) (encode Q.chi.colour m b) := by
  rw [Criterion.compat_rel Q m hm ((HXFUSS.mem_labels Q m hm).1 ha) ((HXFUSS.mem_labels Q m hm).1 hb) hn]
  unfold HXFUSS.Rel related
  have eq (u : (Q.B →₀ ℝ) × ℕ) : HXFUSS.code Q m u = encode Q.chi.colour m u := by
    unfold HXFUSS.code encode
    by_cases h : ∃ i, Q.chi.colour i = true ∧ u.1 = -simpleRoot i
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h]
      by_cases h' : ∃ i, u.1 = -simpleRoot i
      · simp only [ite_eq_left h']
      · simp only [ite_eq_right h']
  simp only [form_eq, eq]

theorem neg_criterion (Q : CoxFactor) (m : ℕ) (hm : 1 ≤ m) (i : Q.B) {a : (Q.B →₀ ℝ) × ℕ}
    (ha : a ∈ labelsM Q.cs m) (hn : a ≠ (-simpleRoot i, 1)) :
    CompatM Q.chi m (-simpleRoot i, 1) a ↔ a.1 i = 0 := by
  have ca := (HXFUSS.mem_labels Q m hm).1 ha
  have hneg : (-simpleRoot i, 1) ∈ labelsM Q.cs m := by
    classical
    simp [labelsM, (F16.mem_aPos Q.cs _).2 (Or.inr ⟨i, rfl⟩), hm]
  have cn := (HXFUSS.mem_labels Q m hm).1 hneg
  have hne : HXFUSS.code Q m a ≠ HXFUSS.code Q m (-simpleRoot i, 1) :=
    fun h => hn (HXFUSS.cod_inj Q m ca (h.symm ▸ cn))
  rw [Criterion.compat_rel Q m hm cn ca hn.symm, HXFUSS.cod_root Q m ca i]
  rcases HXFUSS.cod_neg Q m cn with ⟨hi, hx⟩ | ⟨hi, hx⟩
  · rw [hx] at hne ⊢
    exact HXFUSS.rel_zero Q m hi (HXFUSS.cod_lab Q m ca) hne
  · rw [hx] at hne ⊢
    exact HXFUSS.rel_last Q m hi (HXFUSS.cod_lab Q m ca) hne

end Coordinates

section Labels

variable {B D W V : Type} [Fintype B] [Fintype D] [Group W] [Finite W] [Group V] [Finite V]
    {M : CoxeterMatrix B} {N : CoxeterMatrix D}

theorem label_iff (cs : CoxeterSystem M W) (m : ℕ) (a : (B →₀ ℝ) × ℕ) :
    a ∈ labelsM cs m ↔ a.1 ∈ aPos cs ∧ (1 ≤ a.2 ∧ a.2 ≤ m) ∧
        (a.1 ∈ positiveRoots cs ∨ a.2 = 1) := by
  classical
  simp only [labelsM, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  tauto

omit [Fintype B] [Finite W] in
theorem neg_not_positive (cs : CoxeterSystem M W) (i : B) : -simpleRoot i ∉ positiveRoots cs := by
  intro h
  have hi := h.2 i
  norm_num [simpleRoot] at hi

theorem pos_map_iff (cs : CoxeterSystem M W) (s : CoxeterSystem N V) (e : D → B)
    (he : Function.Injective e) (hM : ∀ k l, N k l = M (e k) (e l))
    {a : D →₀ ℝ} (ha : a ∈ aPos s) : Finsupp.mapDomain e a ∈ positiveRoots cs ↔ a ∈ positiveRoots s := by
  have hbig := F49.BaseApi.mapDomain_mem_aPos cs s e hM a ha
  constructor
  · intro h
    rcases (F16.mem_aPos s a).1 ha with h' | ⟨i, rfl⟩
    · exact h'
    · rw [mapDomain_neg_simpleRoot] at h
      exact (neg_not_positive cs _ h).elim
  · intro h
    rcases (F16.mem_aPos cs _).1 hbig with h' | ⟨i, hi⟩
    · exact h'
    · obtain ⟨k, _, hk⟩ := (mapDomain_eq_neg_simpleRoot_iff he a i).1 hi
      exact (neg_not_positive s k (hk ▸ h)).elim

theorem lift_label_iff (cs : CoxeterSystem M W) (s : CoxeterSystem N V) (e : D → B)
    (he : Function.Injective e) (hM : ∀ k l, N k l = M (e k) (e l))
    (m : ℕ) (a : (D →₀ ℝ) × ℕ) (ha : a.1 ∈ aPos s) :
    liftLab e a ∈ labelsM cs m ↔ a ∈ labelsM s m := by
  simp only [label_iff, liftLab, ha, F49.BaseApi.mapDomain_mem_aPos cs s e hM _ ha,
    pos_map_iff cs s e he hM ha, true_and]

end Labels

section Components

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} {χ : Bicolouring cs} {P : ParaPres B W}
    (h : PD cs χ P)

include h

theorem label_cover (m : ℕ) {a : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m) :
    ∃ (j : Fin P.r) (x : ((P.Q j).B →₀ ℝ) × ℕ), x ∈ labelsM (P.Q j).cs m ∧ liftLab (P.e j) x = a := by
  obtain ⟨j, u, hu, he⟩ := aPos_cover h ((label_iff cs m a).1 ha).1
  have eq : liftLab (P.e j) (u, a.2) = a := Prod.ext he rfl
  exact ⟨j, (u, a.2), (lift_label_iff cs (P.Q j).cs (P.e j) (h.e_inj j) (h.mat j) m _ hu).1
    (eq ▸ ha), eq⟩

theorem block_iter (j : Fin P.r) (m : ℕ) (hm : 1 ≤ m) (n : ℕ)
    {a x : ((P.Q j).B →₀ ℝ) × ℕ} (ha : HXFUSS.Cod (P.Q j) m a x) :
    (rotM χ m)^[n] (liftLab (P.e j) a) = liftLab (P.e j) ((rotM (P.Q j).chi m)^[n] a) := by
  induction n generalizing a x with
  | zero => rfl
  | succ n ih =>
    have hstep : rotM χ m (liftLab (P.e j) a) = liftLab (P.e j) (rotM (P.Q j).chi m a) := by
      classical
      unfold rotM
      simp only [liftLab, pos_map_iff cs (P.Q j).cs _ (h.e_inj j) (h.mat j)
        (HXFUSS.cod_aPos (P.Q j) m ha)]
      split
      · rfl
      · simp only [rphi_block h]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep]
    exact ih (HXFUSS.cod_rot (P.Q j) m hm ha)

theorem compat_same (j : Fin P.r) (m : ℕ) (hm : 1 ≤ m) {a b : ((P.Q j).B →₀ ℝ) × ℕ}
    (ha : a ∈ labelsM (P.Q j).cs m) (hb : b ∈ labelsM (P.Q j).cs m) :
    CompatM χ m (liftLab (P.e j) a) (liftLab (P.e j) b) ↔ CompatM (P.Q j).chi m a b := by
  have ca := (HXFUSS.mem_labels (P.Q j) m hm).1 ha
  have cb := (HXFUSS.mem_labels (P.Q j) m hm).1 hb
  constructor
  · rintro ⟨n, i, hi, hz⟩
    rw [block_iter h j m hm n ca] at hi
    rw [block_iter h j m hm n cb] at hz
    obtain ⟨k, rfl, hk⟩ := (mapDomain_eq_neg_simpleRoot_iff (h.e_inj j) _ i).1 (congrArg Prod.fst hi)
    have hcolour := congrArg Prod.snd hi
    exact ⟨n, k, Prod.ext hk hcolour, by
      simpa only [liftLab, Finsupp.mapDomain_apply_of_injective (h.e_inj j)] using hz⟩
  · rintro ⟨n, k, hk, hz⟩
    refine ⟨n, P.e j k, ?_, ?_⟩
    · rw [block_iter h j m hm n ca, hk]
      exact Prod.ext (mapDomain_neg_simpleRoot _ _) rfl
    · rw [block_iter h j m hm n cb]
      simpa only [liftLab, Finsupp.mapDomain_apply_of_injective (h.e_inj j)] using hz

theorem compat_different {j k : Fin P.r} (hjk : j ≠ k) (m : ℕ) (hm : 1 ≤ m)
    {a : ((P.Q j).B →₀ ℝ) × ℕ} {b : ((P.Q k).B →₀ ℝ) × ℕ}
    (ha : a ∈ labelsM (P.Q j).cs m) (hb : b ∈ labelsM (P.Q k).cs m) :
    CompatM χ m (liftLab (P.e j) a) (liftLab (P.e k) b) := by
  have ca := (HXFUSS.mem_labels (P.Q j) m hm).1 ha
  have cb := (HXFUSS.mem_labels (P.Q k) m hm).1 hb
  obtain ⟨n, i, hn⟩ := HXFUSS.reach (P.Q j) m hm ca
  refine ⟨n, P.e j i, ?_, ?_⟩
  · rw [block_iter h j m hm n ca, hn]
    exact Prod.ext (mapDomain_neg_simpleRoot _ _) rfl
  · rw [block_iter h k m hm n cb]
    exact Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨l, hl⟩ => h.e_ne hjk i l hl.symm)

omit [Finite W] in
theorem form_different {j k : Fin P.r} (hjk : j ≠ k) (a : (P.Q j).B →₀ ℝ) (b : (P.Q k).B →₀ ℝ) :
    form M χ.colour (Finsupp.mapDomain (P.e j) a) (Finsupp.mapDomain (P.e k) b) = 0 := by
  classical
  unfold form
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ Set.range (P.e k)
  · obtain ⟨l, rfl⟩ := hi
    have ho : P.e k l ∉ Set.range (P.e j) := fun ⟨u, hu⟩ => h.e_ne hjk u l hu
    simp [coefficient, Finsupp.mapDomain_of_notMem_range a _ ho, form_cross h hjk.symm l a]
  · simp [Finsupp.mapDomain_of_notMem_range b i hi]

end Components

theorem criterion_all {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m)
    {a b : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m) (hb : b ∈ labelsM cs m) (hn : a ≠ b) :
    CompatM χ m a b ↔ related M χ.colour (encode χ.colour m a) (encode χ.colour m b) := by
  obtain ⟨P, h, _⟩ := HXRF.U22tAux.component_presentation cs χ
  obtain ⟨j, x, hx, rfl⟩ := label_cover h m ha
  obtain ⟨k, y, hy, rfl⟩ := label_cover h m hb
  rw [encode_map χ.colour _ (P.e j) (h.e_inj j) (h.col j), encode_map χ.colour _ (P.e k) (h.e_inj k) (h.col k)]
  by_cases hjk : j = k
  · subst k
    rw [compat_same h j m hm hx hy, related_map M _ χ.colour _ (P.e j) (h.e_inj j) (h.mat j) (h.col j)]
    exact criterion_irr (P.Q j) m hm hx hy (fun g => hn (congrArg _ g))
  · refine iff_of_true (compat_different h hjk m hm hx hy) ?_
    simp [related, liftLab, form_different h hjk, form_different h (Ne.symm hjk)]

end HXP1L43AAux
