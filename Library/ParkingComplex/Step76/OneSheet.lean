/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step76.XiBase
public import Library.ParkingComplex.Step60.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Mathlib

@[expose] public section

/-!
# Each wall of the doubled complex lies in exactly two facets

HAND PROOF. Hypothesis: for each two clusters `C`, `C'` there is exactly one group element `r` (the sheet) such that all vertices `(a, x_a)`, `a ∈ C`,
are adjacent to all `(b, r x_b)`, `b ∈ C'`. A facet of the doubled complex consists of `{(a, u_1 x_a) : a ∈ f_1}` in the first copy and `{(b, u_2 x_b)
: b ∈ f_2}` in the second, for clusters `f_1`, `f_2` such that `u_1⁻¹ u_2` is the sheet of `(f_1, f_2)` (`mem_xiFacets_iff`). The theorem
`xiClosed_of_oneSheet` says that if one vertex is removed from a facet, exactly one other facet contains the rest. Let the vertex be `(a, u_1 x_a)`;
the other copy is similar. (1) The second half does not change, so `f_2` and `u_2` stay. (2) A cluster has exactly one other cluster `f'` that
contains `f_1 \ {a}` (`flip_exists`), and by the hypothesis it has exactly one sheet, so there is exactly one candidate over `f'`, and none other over
`f_1`. (3) The candidate contains the other vertices of the first half: over one root `b` at most one point of an orbit is adjacent to all vertices of
a facet on the other side (`plus_label_unique`). This holds because the product `B(y, z)` for an adjacent pair depends only on the roots and the
orbits (`form_eq_of_adj`), because a closed chamber meets an orbit once, and because the `x_b` of a cluster span `V`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F76.OneSheet

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Internal

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem mem_erase_inst {α : Type*} {inst : DecidableEq α} {s : Finset α} {a b : α} :
    a ∈ @Finset.erase α inst s b ↔ a ≠ b ∧ a ∈ s := by
  exact Finset.mem_erase

/-- A reflection is not `1`. -/
theorem isReflection_ne_one' (cs : CoxeterSystem M W) {t : W} (ht : cs.IsReflection t) : t ≠ 1 := by
  intro h
  have h1 := ht.length_mul_left_ne 1
  rw [h] at h1
  exact h1 (by rw [mul_one])

/-- The rule is `W`-invariant: moving both points of a pair by one `σ(u)` keeps `mixedAdj`. -/
theorem mixedAdj_act (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (u : W) (a b y z : B →₀ ℝ) :
    mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs u y⟩
        ⟨b, CoxeterSystem.geometricRepresentation cs u z⟩ ↔
      mixedAdj cs χ ω k ⟨a, y⟩ ⟨b, z⟩ := by
  constructor
  · rintro ⟨g, i, j, t, s, ht, hs, h1, h2⟩
    refine ⟨g * u, i, j, t, s, ht, hs, ?_, ?_⟩
    · rw [F16.Glue.geometricRepresentation_mul_apply]; exact h1
    · rw [F16.Glue.geometricRepresentation_mul_apply]; exact h2
  · rintro ⟨g, i, j, t, s, ht, hs, h1, h2⟩
    refine ⟨g * u⁻¹, i, j, t, s, ht, hs, ?_, ?_⟩
    · show CoxeterSystem.geometricRepresentation cs (g * u⁻¹) (CoxeterSystem.geometricRepresentation cs u y) = _
      rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply]
      exact h1
    · show CoxeterSystem.geometricRepresentation cs (g * u⁻¹) (CoxeterSystem.geometricRepresentation cs u z) = _
      rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply]
      exact h2

/-- The pair `(F(f1, u1), F(f2, u2))` of faces of `X` is completely adjacent iff `(f1, f2)` has the sheet `u1⁻¹ u2`. -/
theorem adj_FF_iff (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (f1 f2 : Finset (B →₀ ℝ)) (u1 u2 : W) :
    (∀ v ∈ F60.Ridge.FF cs χ f1 u1, ∀ w ∈ F60.Ridge.FF cs χ f2 u2, mixedAdj cs χ ω k v w) ↔
      SheetAdj cs χ ω k f1 f2 (u1⁻¹ * u2) := by
  have e : ∀ b : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs u1
      (CoxeterSystem.geometricRepresentation cs (u1⁻¹ * u2) (xv χ b)) =
        CoxeterSystem.geometricRepresentation cs u2 (xv χ b) := by
    intro b
    rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel_left]
  constructor
  · intro h a ha b hb
    have h1 := h _ ((F60.Ridge.mem_FF cs χ f1 u1 _).2 ⟨a, ha, rfl⟩) _
      ((F60.Ridge.mem_FF cs χ f2 u2 _).2 ⟨b, hb, rfl⟩)
    rw [← e b] at h1
    exact (mixedAdj_act cs χ ω k u1 a b (xv χ a) _).1 h1
  · intro h v hv w hw
    obtain ⟨a, ha, rfl⟩ := (F60.Ridge.mem_FF cs χ f1 u1 v).1 hv
    obtain ⟨b, hb, rfl⟩ := (F60.Ridge.mem_FF cs χ f2 u2 w).1 hw
    have h1 := (mixedAdj_act cs χ ω k u1 a b (xv χ a) _).2 (h a ha b hb)
    rw [e b] at h1
    exact h1

theorem mem_xiFacets_iff (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (c : Finset (XiVtx B)) :
    c ∈ xiFacets cs χ ω k ↔ ∃ f1 ∈ gammaC χ, f1.card = Fintype.card B ∧ ∃ f2 ∈ gammaC χ,
      f2.card = Fintype.card B ∧ ∃ u1 u2 : W, SheetAdj cs χ ω k f1 f2 (u1⁻¹ * u2) ∧
        c = (F60.Ridge.FF cs χ f1 u1).image (XiVtx.mk false) ∪
          (F60.Ridge.FF cs χ f2 u2).image (XiVtx.mk true) := by
  rw [xiFacets, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [F76.XiBase.mem_filter_inst, Finset.mem_product] at hp
    obtain ⟨⟨hp1, hp2⟩, hadj⟩ := hp
    obtain ⟨f1, hf1, hc1, u1, h1⟩ := (F60.Ridge.facet_iff cs χ p.1).1 hp1
    obtain ⟨f2, hf2, hc2, u2, h2⟩ := (F60.Ridge.facet_iff cs χ p.2).1 hp2
    rw [h1, h2] at hadj
    exact ⟨f1, hf1, hc1, f2, hf2, hc2, u1, u2, (adj_FF_iff cs χ ω k f1 f2 u1 u2).1 hadj, by rw [h1, h2]⟩
  · rintro ⟨f1, hf1, hc1, f2, hf2, hc2, u1, u2, hS, rfl⟩
    refine ⟨(F60.Ridge.FF cs χ f1 u1, F60.Ridge.FF cs χ f2 u2), ?_, rfl⟩
    rw [F76.XiBase.mem_filter_inst, Finset.mem_product]
    exact ⟨⟨(F60.Ridge.facet_iff cs χ _).2 ⟨f1, hf1, hc1, u1, rfl⟩,
      (F60.Ridge.facet_iff cs χ _).2 ⟨f2, hf2, hc2, u2, rfl⟩⟩, (adj_FF_iff cs χ ω k f1 f2 u1 u2).2 hS⟩

theorem isCluster_iff (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) :
    IsCluster χ f ↔ f ∈ gammaC χ ∧ f.card = Fintype.card B := by
  constructor
  · rintro ⟨hf, hmax⟩
    obtain ⟨-, g, hg, hfg, hgc⟩ := F60.gamma_pure cs χ f hf
    refine ⟨hf, ?_⟩
    rw [hmax g hg hfg]
    exact hgc
  · rintro ⟨hf, hc⟩
    refine ⟨hf, fun D hD hfD => Finset.eq_of_subset_of_card_le hfD ?_⟩
    rw [hc]
    exact (F60.gamma_pure cs χ D hD).1

/-- `⟨a, p⟩ ∈ F(f, u)` iff `a ∈ f` and `p = σ(u) x_a`. -/
theorem mk_mem_FF (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) (u : W)
    (a p : B →₀ ℝ) :
    (⟨a, p⟩ : CPFVtx B) ∈ F60.Ridge.FF cs χ f u ↔
      a ∈ f ∧ CoxeterSystem.geometricRepresentation cs u (xv χ a) = p := by
  rw [F60.Ridge.mem_FF]
  constructor
  · rintro ⟨a', ha', he⟩
    obtain ⟨h1, h2⟩ := CPFVtx.mk.inj he
    subst h1
    exact ⟨ha', h2⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨a, ha, rfl⟩

/-- Membership in the two halves `A+ ∪ A'-` of a rule facet. -/
theorem mk_mem_halves (A A' : Finset (CPFVtx B)) (h : Bool) (y : CPFVtx B) :
    XiVtx.mk h y ∈ A.image (XiVtx.mk false) ∪ A'.image (XiVtx.mk true) ↔
      (h = false ∧ y ∈ A) ∨ (h = true ∧ y ∈ A') := by
  cases h <;> simp

/-- The two halves of a rule facet determine it. -/
theorem halves_eq_iff (A A' D D' : Finset (CPFVtx B)) :
    A.image (XiVtx.mk false) ∪ A'.image (XiVtx.mk true) =
        D.image (XiVtx.mk false) ∪ D'.image (XiVtx.mk true) ↔ A = D ∧ A' = D' := by
  constructor
  · intro h
    refine ⟨Finset.ext fun y => ?_, Finset.ext fun y => ?_⟩
    · have h2 := mk_mem_halves A A' false y
      rw [h, mk_mem_halves] at h2
      simpa using h2.symm
    · have h2 := mk_mem_halves A A' true y
      rw [h, mk_mem_halves] at h2
      simpa using h2.symm
  · rintro ⟨rfl, rfl⟩
    rfl

theorem FF_eq_of_subset (cs : CoxeterSystem M W) (χ : Bicolouring cs) {f e : Finset (B →₀ ℝ)} {u w : W}
    (hf : f ∈ gammaC χ) (hc : f.card = Fintype.card B) (hce : e.card = Fintype.card B)
    (h : F60.Ridge.FF cs χ f u ⊆ F60.Ridge.FF cs χ e w) : e = f ∧ w = u := by
  have heq : F60.Ridge.FF cs χ f u = F60.Ridge.FF cs χ e w :=
    Finset.eq_of_subset_of_card_le h (le_of_eq (by rw [F60.Ridge.card_FF, F60.Ridge.card_FF, hc, hce]))
  have hfe : f = e := F60.Ridge.FF_inj_f cs χ heq
  subst e
  exact ⟨rfl, (F60.Ridge.FF_inj_u cs χ (F60.cluster_stab cs χ f hf hc).1 heq).symm⟩

theorem flip_exists (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset (B →₀ ℝ))
    (hf : f ∈ gammaC χ) (hc : f.card = Fintype.card B) (a : B →₀ ℝ) (ha : a ∈ f) :
    ∃ f' ∈ gammaC χ, f'.card = Fintype.card B ∧ f' ≠ f ∧ (∀ b ∈ f, b ≠ a → b ∈ f') ∧
      ∀ e ∈ gammaC χ, e.card = Fintype.card B → (∀ b ∈ f, b ≠ a → b ∈ e) → e = f ∨ e = f' := by
  classical
  have herase : f.erase a ∈ gammaC χ :=
    (F16.CpfApi.gammaC_isComplex cs χ).2 f hf _ (Finset.erase_subset a f)
  have hcard : (f.erase a).card + 1 = Fintype.card B := by
    rw [Finset.card_erase_add_one ha, hc]
  obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.1 (F60.gamma_ridge2 cs χ (f.erase a) herase hcard)
  have hmem : ∀ e, e ∈ ({x, y} : Finset (Finset (B →₀ ℝ))) ↔
      (e ∈ gammaC χ ∧ e.card = Fintype.card B ∧ ∀ b ∈ f, b ≠ a → b ∈ e) := by
    intro e
    rw [← hS, F76.XiBase.mem_filter_inst]
    constructor
    · rintro ⟨he, hsub, hec⟩
      exact ⟨he, hec, fun b hb hba => hsub (mem_erase_inst.2 ⟨hba, hb⟩)⟩
    · rintro ⟨he, hec, hsub⟩
      exact ⟨he, fun b hb => hsub b (mem_erase_inst.1 hb).2 (mem_erase_inst.1 hb).1, hec⟩
  have hxS := (hmem x).1 (by simp)
  have hyS := (hmem y).1 (by simp)
  have hin : ∀ e ∈ gammaC χ, e.card = Fintype.card B → (∀ b ∈ f, b ≠ a → b ∈ e) → e = x ∨ e = y := by
    intro e he hec hsub
    have := (hmem e).2 ⟨he, hec, hsub⟩
    simpa using this
  rcases hin f hf hc (fun b hb _ => hb) with hfx | hfy
  · refine ⟨y, hyS.1, hyS.2.1, fun h => hxy (hfx.symm.trans h.symm), hyS.2.2, fun e he hec hsub => ?_⟩
    rcases hin e he hec hsub with h | h
    · exact Or.inl (h.trans hfx.symm)
    · exact Or.inr h
  · refine ⟨x, hxS.1, hxS.2.1, fun h => hxy (h.trans hfy), hxS.2.2, fun e he hec hsub => ?_⟩
    rcases hin e he hec hsub with h | h
    · exact Or.inr h
    · exact Or.inl (h.trans hfy.symm)

theorem ridge_stab (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset (B →₀ ℝ))
    (hf : f ∈ gammaC χ) (hc : f.card = Fintype.card B) (a : B →₀ ℝ) (ha : a ∈ f) :
    ∃ t : W, t ≠ 1 ∧ t⁻¹ = t ∧ ∀ u : W,
      (∀ b ∈ f, b ≠ a → CoxeterSystem.geometricRepresentation cs u (xv χ b) = xv χ b) ↔ (u = 1 ∨ u = t) := by
  obtain ⟨-, h2⟩ := F60.cluster_stab cs χ f hf hc
  obtain ⟨t, ht, htiff⟩ := h2 a ha
  refine ⟨t, isReflection_ne_one' cs ht, ht.inv, fun u => ?_⟩
  rw [← htiff u]
  constructor
  · intro h b hb
    exact h b (mem_erase_inst.1 hb).2 (mem_erase_inst.1 hb).1
  · intro h b hb hba
    exact h b (mem_erase_inst.2 ⟨hba, hb⟩)

theorem span_xv_eq_top (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset (B →₀ ℝ))
    (hf : f ∈ gammaC χ) (hc : f.card = Fintype.card B) :
    Submodule.span ℝ (Set.range fun a : f => xv χ (a : B →₀ ℝ)) = ⊤ := by
  have h1 := (F60.cluster_stab cs χ f hf hc).1
  have hli : LinearIndependent ℝ (fun a : f => xv χ (a : B →₀ ℝ)) := by
    rw [linearIndependent_iff_notMem_span]
    rintro ⟨a, ha⟩ hspan
    obtain ⟨t, ht1, -, htiff⟩ := ridge_stab cs χ f hf hc a ha
    have htfix : ∀ b ∈ f, b ≠ a → CoxeterSystem.geometricRepresentation cs t (xv χ b) = xv χ b :=
      (htiff t).2 (Or.inr rfl)
    have hle : Submodule.span ℝ ((fun a : f => xv χ (a : B →₀ ℝ)) '' (Set.univ \ {⟨a, ha⟩})) ≤
        LinearMap.ker (CoxeterSystem.geometricRepresentation cs t - LinearMap.id) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨b, hb⟩, hbmem, rfl⟩
      have hne : b ≠ a := fun hba => hbmem.2 (by rw [Set.mem_singleton_iff]; exact Subtype.ext hba)
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      exact htfix b hb hne
    have hxa := hle hspan
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hxa
    apply ht1
    apply h1
    intro b hb
    by_cases hba : b = a
    · rw [hba]; exact hxa
    · exact htfix b hb hba
  exact hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_coe, hc, Module.finrank_finsupp_self])

theorem eq_zero_of_form (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset (B →₀ ℝ))
    (hf : f ∈ gammaC χ) (hc : f.card = Fintype.card B) (d : B →₀ ℝ)
    (hd : ∀ b ∈ f, CoxeterMatrix.geometricForm M d (xv χ b) = 0) : d = 0 := by
  have hle : Submodule.span ℝ (Set.range fun a : f => xv χ (a : B →₀ ℝ)) ≤
      LinearMap.ker (CoxeterMatrix.geometricForm M d) := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨b, hb⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    exact hd b hb
  rw [span_xv_eq_top cs χ f hf hc] at hle
  have hdd : CoxeterMatrix.geometricForm M d d = 0 := LinearMap.mem_ker.1 (hle Submodule.mem_top)
  by_contra hne
  have := F16.Glue.geometricForm_pos cs d hne
  rw [hdd] at this
  exact lt_irrefl 0 this

/-- `σ(v) x = c σ(U) ω_m` gives `σ(U⁻¹ v) x = c ω_m`. -/
theorem act_inv_of_eq (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (U v : W) (x : B →₀ ℝ) (c : ℝ) (m : B)
    (hx : CoxeterSystem.geometricRepresentation cs v x = c • CoxeterSystem.geometricRepresentation cs U (ω m)) :
    CoxeterSystem.geometricRepresentation cs (U⁻¹ * v) x = c • ω m := by
  rw [F16.Glue.geometricRepresentation_mul_apply, hx, map_smul,
    F16.Glue.geometricRepresentation_inv_apply_apply]

theorem chamber_rep (cs : CoxeterSystem M W) [DecidableEq B] (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (x : B →₀ ℝ) (v v' : W) (c c' : ℝ) (m m' : B) (hc : 0 < c) (hc' : 0 < c')
    (h : CoxeterSystem.geometricRepresentation cs v x = c • ω m)
    (h' : CoxeterSystem.geometricRepresentation cs v' x = c' • ω m') :
    c' • ω m' = c • ω m ∧ m = m' := by
  have hwC : ∀ (d : ℝ) (q : B), 0 < d → d • ω q ∈ F9.closedChamber M := by
    intro d q hd
    show ∀ l, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot l) (d • ω q)
    intro l
    rw [map_smul, hω q l, smul_eq_mul]
    split_ifs <;> simp [hd.le]
  have hmove : CoxeterSystem.geometricRepresentation cs (v' * v⁻¹) (c • ω m) = c' • ω m' := by
    rw [← h, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right, h']
  have hfix : CoxeterSystem.geometricRepresentation cs (v' * v⁻¹) (c • ω m) = c • ω m :=
    F9.Glue.eq_of_mem_closedChamber cs (x := c • ω m) (w := v' * v⁻¹) (hwC c m hc) (by
      show CoxeterSystem.geometricRepresentation cs (v' * v⁻¹) (c • ω m) ∈ F9.closedChamber M
      rw [hmove]
      exact hwC c' m' hc')
  have he : c' • ω m' = c • ω m := hmove.symm.trans hfix
  refine ⟨he, ?_⟩
  by_contra hne
  have h3 := congrArg (CoxeterMatrix.geometricForm M (simpleRoot m)) he
  rw [map_smul, map_smul, hω m' m, hω m m, if_pos rfl, if_neg hne] at h3
  simp only [smul_eq_mul, mul_one, mul_zero] at h3
  linarith

/-- THE PAIRING ON A MIXED EDGE DEPENDS ON THE ROOTS AND THE ORBITS ONLY ("AT MOST ONE IS
AUTOMATIC": `B(y, x_a) = β(a, b)`): if `(a, y)+ ~ (b, z)-` and `(a, σ(w1) y)+ ~ (b, σ(w2) z)-`, then
`B(y, z) = B(σ(w1) y, σ(w2) z)`.  The witnesses `t ω_i`, `s ω_j` are the chamber representatives of the two orbits
(`chamber_rep`), so `i`, `j`, `t`, `s` and the element `u` of the rule agree. -/
theorem form_eq_of_adj (cs : CoxeterSystem M W) [DecidableEq B] (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (a b y z y' z' : B →₀ ℝ) (w1 w2 : W)
    (hy' : y' = CoxeterSystem.geometricRepresentation cs w1 y)
    (hz' : z' = CoxeterSystem.geometricRepresentation cs w2 z)
    (h : mixedAdj cs χ ω k ⟨a, y⟩ ⟨b, z⟩) (h' : mixedAdj cs χ ω k ⟨a, y'⟩ ⟨b, z'⟩) :
    CoxeterMatrix.geometricForm M y z = CoxeterMatrix.geometricForm M y' z' := by
  subst hy' hz'
  obtain ⟨g, i, j, t, s, ht, hs, h1, h2⟩ := h
  obtain ⟨g', i', j', t', s', ht', hs', h1', h2'⟩ := h'
  change CoxeterSystem.geometricRepresentation cs g y = t • ω i at h1
  change CoxeterSystem.geometricRepresentation cs g' (CoxeterSystem.geometricRepresentation cs w1 y) =
    t' • ω i' at h1'
  have h1'' : CoxeterSystem.geometricRepresentation cs (g' * w1) y = t' • ω i' := by
    rw [F16.Glue.geometricRepresentation_mul_apply]; exact h1'
  obtain ⟨e1, hii⟩ := chamber_rep cs ω hω y g (g' * w1) t t' i i' ht ht' h1 h1''
  subst i'
  change CoxeterSystem.geometricRepresentation cs g z = s • CoxeterSystem.geometricRepresentation cs
    (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (absDk χ k ⟨a, y⟩ ⟨b, z⟩ - 2)) (ω j) at h2
  change CoxeterSystem.geometricRepresentation cs g' (CoxeterSystem.geometricRepresentation cs w2 z) =
    s' • CoxeterSystem.geometricRepresentation cs
      (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (absDk χ k ⟨a, y⟩ ⟨b, z⟩ - 2)) (ω j') at h2'
  have hz1 := act_inv_of_eq cs ω
    (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (absDk χ k ⟨a, y⟩ ⟨b, z⟩ - 2)) g z s j h2
  have hz2 := act_inv_of_eq cs ω
    (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (absDk χ k ⟨a, y⟩ ⟨b, z⟩ - 2)) (g' * w2) z s' j'
    (by rw [F16.Glue.geometricRepresentation_mul_apply]; exact h2')
  obtain ⟨e2, -⟩ := chamber_rep cs ω hω z _ _ s s' j j' hs hs' hz1 hz2
  have hg : CoxeterSystem.geometricRepresentation cs g z = CoxeterSystem.geometricRepresentation cs
      (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (absDk χ k ⟨a, y⟩ ⟨b, z⟩ - 2)) (s • ω j) := by
    rw [h2, map_smul]
  have hg' : CoxeterSystem.geometricRepresentation cs g' (CoxeterSystem.geometricRepresentation cs w2 z) =
      CoxeterSystem.geometricRepresentation cs
        (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (absDk χ k ⟨a, y⟩ ⟨b, z⟩ - 2)) (s' • ω j') := by
    rw [h2', map_smul]
  rw [← F16.Glue.geometricForm_geometricRepresentation cs g y z, h1, hg,
    ← F16.Glue.geometricForm_geometricRepresentation cs g' (CoxeterSystem.geometricRepresentation cs w1 y)
      (CoxeterSystem.geometricRepresentation cs w2 z), h1', hg', e1, e2]

/-- ONE LABEL, `X+` SIDE: over a root `a`, at most one label of an orbit is adjacent to the whole facet
`F(f, 1)-` of `X-` (dual form "r⁻¹ x_a depends only on (a, C')"). -/
theorem plus_label_unique (cs : CoxeterSystem M W) [DecidableEq B] (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (f : Finset (B →₀ ℝ)) (hf : f ∈ gammaC χ) (hc : f.card = Fintype.card B) (a y y' : B →₀ ℝ) (w : W)
    (hw : y' = CoxeterSystem.geometricRepresentation cs w y)
    (hy : ∀ b ∈ f, mixedAdj cs χ ω k ⟨a, y⟩ ⟨b, xv χ b⟩)
    (hy' : ∀ b ∈ f, mixedAdj cs χ ω k ⟨a, y'⟩ ⟨b, xv χ b⟩) : y' = y := by
  have hd : y' - y = 0 := by
    refine eq_zero_of_form cs χ f hf hc (y' - y) (fun b hb => ?_)
    have h3 := form_eq_of_adj cs χ ω hω k a b y (xv χ b) y' (xv χ b) w 1 hw
      (F16.Glue.geometricRepresentation_one_apply cs (xv χ b)).symm (hy b hb) (hy' b hb)
    rw [map_sub, LinearMap.sub_apply, ← h3, sub_self]
  exact sub_eq_zero.1 hd

/-- ONE LABEL, `X-` SIDE: over a root `b`, at most one label of an orbit is adjacent to the whole facet
`F(f, 1)+` of `X+` ("for every C and b there is exactly one label over b adjacent to (C, 1)+"). -/
theorem minus_label_unique (cs : CoxeterSystem M W) [DecidableEq B] (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (f : Finset (B →₀ ℝ)) (hf : f ∈ gammaC χ) (hc : f.card = Fintype.card B) (b z z' : B →₀ ℝ) (w : W)
    (hw : z' = CoxeterSystem.geometricRepresentation cs w z)
    (hz : ∀ a ∈ f, mixedAdj cs χ ω k ⟨a, xv χ a⟩ ⟨b, z⟩)
    (hz' : ∀ a ∈ f, mixedAdj cs χ ω k ⟨a, xv χ a⟩ ⟨b, z'⟩) : z' = z := by
  have hd : z' - z = 0 := by
    refine eq_zero_of_form cs χ f hf hc (z' - z) (fun a ha => ?_)
    have h3 := form_eq_of_adj cs χ ω hω k a b (xv χ a) z (xv χ a) z' 1 w
      (F16.Glue.geometricRepresentation_one_apply cs (xv χ a)).symm hw (hz a ha) (hz' a ha)
    rw [F16.Glue.geometricForm_comm (M := M) (z' - z), map_sub, ← h3, sub_self]
  exact sub_eq_zero.1 hd

end Internal

theorem xiClosed_of_oneSheet {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k)
    (hU1 : XiOneSheet cs χ ω k) : XiClosed cs χ ω k := by
  intro c hc v hv
  rw [F76.XiBase.facets_xi cs χ ω k] at hc ⊢
  obtain ⟨f1, hf1, hc1, f2, hf2, hc2, u1, u2, hS, rfl⟩ := (mem_xiFacets_iff cs χ ω k c).1 hc
  have hU : ∀ e1 ∈ gammaC χ, e1.card = Fintype.card B → ∀ e2 ∈ gammaC χ, e2.card = Fintype.card B →
      ∀ r r' : W, SheetAdj cs χ ω k e1 e2 r → SheetAdj cs χ ω k e1 e2 r' → r = r' := by
    intro e1 he1 hce1 e2 he2 hce2 r r' h h'
    exact (hU1 e1 e2 ((isCluster_iff cs χ e1).2 ⟨he1, hce1⟩)
      ((isCluster_iff cs χ e2).2 ⟨he2, hce2⟩)).unique h h'
  have hEx : ∀ e1 ∈ gammaC χ, e1.card = Fintype.card B → ∀ e2 ∈ gammaC χ, e2.card = Fintype.card B →
      ∃ r : W, SheetAdj cs χ ω k e1 e2 r := by
    intro e1 he1 hce1 e2 he2 hce2
    exact (hU1 e1 e2 ((isCluster_iff cs χ e1).2 ⟨he1, hce1⟩)
      ((isCluster_iff cs χ e2).2 ⟨he2, hce2⟩)).exists
  obtain ⟨vh, vw⟩ := v
  rw [mk_mem_halves] at hv
  rcases hv with ⟨rfl, hv0⟩ | ⟨rfl, hv0⟩
  ·
    obtain ⟨a0, ha0, rfl⟩ := (F60.Ridge.mem_FF cs χ f1 u1 vw).1 hv0
    obtain ⟨f1', hf1', hc1', hne1, hsub1, hor1⟩ := flip_exists cs χ f1 hf1 hc1 a0 ha0
    obtain ⟨t, ht1, -, htiff⟩ := ridge_stab cs χ f1 hf1 hc1 a0 ha0
    obtain ⟨r1, hr1⟩ := hEx f1' hf1' hc1' f2 hf2 hc2
    have hfix : ∀ a ∈ f1, a ≠ a0 →
        CoxeterSystem.geometricRepresentation cs (u1⁻¹ * u2 * r1⁻¹) (xv χ a) = xv χ a := by
      intro a ha hne
      have hplus : ∀ (e : Finset (B →₀ ℝ)) (r : W), SheetAdj cs χ ω k e f2 r → a ∈ e → ∀ b ∈ f2,
          mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs r⁻¹ (xv χ a)⟩ ⟨b, xv χ b⟩ := by
        intro e r hr hae b hb
        have h1 := (mixedAdj_act cs χ ω k r⁻¹ a b (xv χ a) _).2 (hr a hae b hb)
        rw [F16.Glue.geometricRepresentation_inv_apply_apply] at h1
        exact h1
      have heq := plus_label_unique cs χ ω hω k f2 hf2 hc2 a
        (CoxeterSystem.geometricRepresentation cs (u1⁻¹ * u2)⁻¹ (xv χ a))
        (CoxeterSystem.geometricRepresentation cs r1⁻¹ (xv χ a)) (r1⁻¹ * (u1⁻¹ * u2))
        (by rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel_right])
        (hplus f1 _ hS ha) (hplus f1' r1 hr1 (hsub1 a ha hne))
      rw [F16.Glue.geometricRepresentation_mul_apply, heq, F16.Glue.geometricRepresentation_apply_inv_apply]
    obtain ⟨w', hw'1, hw'2⟩ : ∃ w' : W, (w' = u1 ∨ w' = u1 * t) ∧ w'⁻¹ * u2 = r1 := by
      rcases (htiff (u1⁻¹ * u2 * r1⁻¹)).1 hfix with h | h
      · exact ⟨u1, Or.inl rfl, mul_inv_eq_one.1 h⟩
      · refine ⟨u1 * t, Or.inr rfl, ?_⟩
        have h' : u1⁻¹ * u2 = t * r1 := mul_inv_eq_iff_eq_mul.1 h
        rw [mul_inv_rev, mul_assoc, h', inv_mul_cancel_left]
    have hS' : SheetAdj cs χ ω k f1' f2 (w'⁻¹ * u2) := by rw [hw'2]; exact hr1
    have hw'fix : ∀ a ∈ f1, a ≠ a0 → CoxeterSystem.geometricRepresentation cs w' (xv χ a) =
        CoxeterSystem.geometricRepresentation cs u1 (xv χ a) := by
      intro a ha hne
      rcases hw'1 with hw | hw
      · rw [hw]
      · rw [hw, F16.Glue.geometricRepresentation_mul_apply, (htiff t).2 (Or.inr rfl) a ha hne]
    refine ⟨(F60.Ridge.FF cs χ f1' w').image (XiVtx.mk false) ∪
        (F60.Ridge.FF cs χ f2 u2).image (XiVtx.mk true),
      ⟨(mem_xiFacets_iff cs χ ω k _).2 ⟨f1', hf1', hc1', f2, hf2, hc2, w', u2, hS', rfl⟩, ?_, ?_⟩, ?_⟩
    · intro heq
      exact hne1 (F60.Ridge.FF_inj_f cs χ ((halves_eq_iff _ _ _ _).1 heq).1)
    · rintro ⟨xh, xw⟩ hx
      rw [mem_erase_inst, mk_mem_halves] at hx
      rw [mk_mem_halves]
      obtain ⟨hxv, ⟨rfl, hxA⟩ | ⟨rfl, hxB⟩⟩ := hx
      · obtain ⟨a, ha, rfl⟩ := (F60.Ridge.mem_FF cs χ f1 u1 xw).1 hxA
        have hne : a ≠ a0 := by
          rintro rfl
          exact hxv rfl
        exact Or.inl ⟨rfl, (mk_mem_FF cs χ f1' w' a _).2 ⟨hsub1 a ha hne, hw'fix a ha hne⟩⟩
      · exact Or.inr ⟨rfl, hxB⟩
    · rintro c'' ⟨hc'', hne'', hsub''⟩
      obtain ⟨e1, he1, hce1, e2, he2, hce2, w1, w2, hS'', rfl⟩ := (mem_xiFacets_iff cs χ ω k c'').1 hc''
      have hB2 : F60.Ridge.FF cs χ f2 u2 ⊆ F60.Ridge.FF cs χ e2 w2 := by
        intro y hy
        have hmem := hsub'' (mem_erase_inst.2 ⟨by simp, (mk_mem_halves _ _ true y).2 (Or.inr ⟨rfl, hy⟩)⟩)
        rcases (mk_mem_halves _ _ true y).1 hmem with ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd h (by simp)
        · exact h
      obtain ⟨he2', hw2'⟩ := FF_eq_of_subset cs χ hf2 hc2 hce2 hB2
      subst e2
      subst w2
      have hA : ∀ a ∈ f1, a ≠ a0 → a ∈ e1 ∧ CoxeterSystem.geometricRepresentation cs w1 (xv χ a) =
          CoxeterSystem.geometricRepresentation cs u1 (xv χ a) := by
        intro a ha hne
        have hin : XiVtx.mk false ⟨a, CoxeterSystem.geometricRepresentation cs u1 (xv χ a)⟩ ∈
            (F60.Ridge.FF cs χ f1 u1).image (XiVtx.mk false) ∪ (F60.Ridge.FF cs χ f2 u2).image (XiVtx.mk true) :=
          (mk_mem_halves _ _ false _).2 (Or.inl ⟨rfl, (mk_mem_FF cs χ f1 u1 a _).2 ⟨ha, rfl⟩⟩)
        have hne' : XiVtx.mk false ⟨a, CoxeterSystem.geometricRepresentation cs u1 (xv χ a)⟩ ≠
            XiVtx.mk false ⟨a0, CoxeterSystem.geometricRepresentation cs u1 (xv χ a0)⟩ :=
          fun h => hne (congrArg CPFVtx.root (XiVtx.mk.inj h).2)
        have hmem := hsub'' (mem_erase_inst.2 ⟨hne', hin⟩)
        rcases (mk_mem_halves _ _ false _).1 hmem with ⟨-, h⟩ | ⟨h, -⟩
        · exact (mk_mem_FF cs χ e1 w1 a _).1 h
        · exact absurd h (by simp)
      have hw1 : w1 = u1 ∨ w1 = u1 * t := by
        rcases (htiff (u1⁻¹ * w1)).1 (fun a ha hne => by
          rw [F16.Glue.geometricRepresentation_mul_apply, (hA a ha hne).2,
            F16.Glue.geometricRepresentation_inv_apply_apply]) with h | h
        · exact Or.inl (inv_mul_eq_one.1 h).symm
        · exact Or.inr (inv_mul_eq_iff_eq_mul.1 h)
      rcases hor1 e1 he1 hce1 (fun a ha hne => (hA a ha hne).1) with he | he
      · subst e1
        rcases hw1 with hw | hw
        · subst w1
          exact absurd rfl hne''
        · subst w1
          exfalso
          have h3 := hU f1 hf1 hc1 f2 hf2 hc2 _ _ hS hS''
          rw [mul_inv_rev, mul_assoc] at h3
          have h4 : (1 : W) * (u1⁻¹ * u2) = t⁻¹ * (u1⁻¹ * u2) := by rw [one_mul]; exact h3
          exact ht1 (inv_eq_one.1 (mul_right_cancel h4).symm)
      · subst e1
        have h3 := hU f1' hf1' hc1' f2 hf2 hc2 _ _ hS' hS''
        have h4 : w' = w1 := inv_injective (mul_right_cancel h3)
        rw [h4]
  ·
    obtain ⟨b0, hb0, rfl⟩ := (F60.Ridge.mem_FF cs χ f2 u2 vw).1 hv0
    obtain ⟨f2', hf2', hc2', hne2, hsub2, hor2⟩ := flip_exists cs χ f2 hf2 hc2 b0 hb0
    obtain ⟨t, ht1, -, htiff⟩ := ridge_stab cs χ f2 hf2 hc2 b0 hb0
    obtain ⟨r2, hr2⟩ := hEx f1 hf1 hc1 f2' hf2' hc2'
    have hfix : ∀ b ∈ f2, b ≠ b0 →
        CoxeterSystem.geometricRepresentation cs ((u1⁻¹ * u2)⁻¹ * r2) (xv χ b) = xv χ b := by
      intro b hb hne
      have heq := minus_label_unique cs χ ω hω k f1 hf1 hc1 b
        (CoxeterSystem.geometricRepresentation cs (u1⁻¹ * u2) (xv χ b))
        (CoxeterSystem.geometricRepresentation cs r2 (xv χ b)) (r2 * (u1⁻¹ * u2)⁻¹)
        (by rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right])
        (fun a ha => hS a ha b hb) (fun a ha => hr2 a ha b (hsub2 b hb hne))
      rw [F16.Glue.geometricRepresentation_mul_apply, heq, F16.Glue.geometricRepresentation_inv_apply_apply]
    obtain ⟨w', hw'1, hw'2⟩ : ∃ w' : W, (w' = u2 ∨ w' = u2 * t) ∧ u1⁻¹ * w' = r2 := by
      rcases (htiff ((u1⁻¹ * u2)⁻¹ * r2)).1 hfix with h | h
      · exact ⟨u2, Or.inl rfl, inv_mul_eq_one.1 h⟩
      · refine ⟨u2 * t, Or.inr rfl, ?_⟩
        rw [← mul_assoc]
        exact (inv_mul_eq_iff_eq_mul.1 h).symm
    have hS' : SheetAdj cs χ ω k f1 f2' (u1⁻¹ * w') := by rw [hw'2]; exact hr2
    have hw'fix : ∀ b ∈ f2, b ≠ b0 → CoxeterSystem.geometricRepresentation cs w' (xv χ b) =
        CoxeterSystem.geometricRepresentation cs u2 (xv χ b) := by
      intro b hb hne
      rcases hw'1 with hw | hw
      · rw [hw]
      · rw [hw, F16.Glue.geometricRepresentation_mul_apply, (htiff t).2 (Or.inr rfl) b hb hne]
    refine ⟨(F60.Ridge.FF cs χ f1 u1).image (XiVtx.mk false) ∪
        (F60.Ridge.FF cs χ f2' w').image (XiVtx.mk true),
      ⟨(mem_xiFacets_iff cs χ ω k _).2 ⟨f1, hf1, hc1, f2', hf2', hc2', u1, w', hS', rfl⟩, ?_, ?_⟩, ?_⟩
    · intro heq
      exact hne2 (F60.Ridge.FF_inj_f cs χ ((halves_eq_iff _ _ _ _).1 heq).2)
    · rintro ⟨xh, xw⟩ hx
      rw [mem_erase_inst, mk_mem_halves] at hx
      rw [mk_mem_halves]
      obtain ⟨hxv, ⟨rfl, hxA⟩ | ⟨rfl, hxB⟩⟩ := hx
      · exact Or.inl ⟨rfl, hxA⟩
      · obtain ⟨b, hb, rfl⟩ := (F60.Ridge.mem_FF cs χ f2 u2 xw).1 hxB
        have hne : b ≠ b0 := by
          rintro rfl
          exact hxv rfl
        exact Or.inr ⟨rfl, (mk_mem_FF cs χ f2' w' b _).2 ⟨hsub2 b hb hne, hw'fix b hb hne⟩⟩
    · rintro c'' ⟨hc'', hne'', hsub''⟩
      obtain ⟨e1, he1, hce1, e2, he2, hce2, w1, w2, hS'', rfl⟩ := (mem_xiFacets_iff cs χ ω k c'').1 hc''
      have hA1 : F60.Ridge.FF cs χ f1 u1 ⊆ F60.Ridge.FF cs χ e1 w1 := by
        intro y hy
        have hmem := hsub'' (mem_erase_inst.2 ⟨by simp, (mk_mem_halves _ _ false y).2 (Or.inl ⟨rfl, hy⟩)⟩)
        rcases (mk_mem_halves _ _ false y).1 hmem with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · exact absurd h (by simp)
      obtain ⟨he1', hw1'⟩ := FF_eq_of_subset cs χ hf1 hc1 hce1 hA1
      subst e1
      subst w1
      have hB : ∀ b ∈ f2, b ≠ b0 → b ∈ e2 ∧ CoxeterSystem.geometricRepresentation cs w2 (xv χ b) =
          CoxeterSystem.geometricRepresentation cs u2 (xv χ b) := by
        intro b hb hne
        have hin : XiVtx.mk true ⟨b, CoxeterSystem.geometricRepresentation cs u2 (xv χ b)⟩ ∈
            (F60.Ridge.FF cs χ f1 u1).image (XiVtx.mk false) ∪ (F60.Ridge.FF cs χ f2 u2).image (XiVtx.mk true) :=
          (mk_mem_halves _ _ true _).2 (Or.inr ⟨rfl, (mk_mem_FF cs χ f2 u2 b _).2 ⟨hb, rfl⟩⟩)
        have hne' : XiVtx.mk true ⟨b, CoxeterSystem.geometricRepresentation cs u2 (xv χ b)⟩ ≠
            XiVtx.mk true ⟨b0, CoxeterSystem.geometricRepresentation cs u2 (xv χ b0)⟩ :=
          fun h => hne (congrArg CPFVtx.root (XiVtx.mk.inj h).2)
        have hmem := hsub'' (mem_erase_inst.2 ⟨hne', hin⟩)
        rcases (mk_mem_halves _ _ true _).1 hmem with ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd h (by simp)
        · exact (mk_mem_FF cs χ e2 w2 b _).1 h
      have hw2 : w2 = u2 ∨ w2 = u2 * t := by
        rcases (htiff (u2⁻¹ * w2)).1 (fun b hb hne => by
          rw [F16.Glue.geometricRepresentation_mul_apply, (hB b hb hne).2,
            F16.Glue.geometricRepresentation_inv_apply_apply]) with h | h
        · exact Or.inl (inv_mul_eq_one.1 h).symm
        · exact Or.inr (inv_mul_eq_iff_eq_mul.1 h)
      rcases hor2 e2 he2 hce2 (fun b hb hne => (hB b hb hne).1) with he | he
      · subst e2
        rcases hw2 with hw | hw
        · subst w2
          exact absurd rfl hne''
        · subst w2
          exfalso
          have h3 := hU f1 hf1 hc1 f2 hf2 hc2 _ _ hS hS''
          have h4 : u2 * 1 = u2 * t := by rw [mul_one]; exact mul_left_cancel h3
          exact ht1 (mul_left_cancel h4).symm
      · subst e2
        have h3 := hU f1 hf1 hc1 f2' hf2' hc2' _ _ hS' hS''
        have h4 : w' = w2 := mul_left_cancel h3
        rw [h4]

end F76.OneSheet
