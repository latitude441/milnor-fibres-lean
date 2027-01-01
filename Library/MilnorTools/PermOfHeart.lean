/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.GoodOfBig

@[expose] public section

/-!
# The group of the spherical twists acts freely on the stability conditions

HAND PROOF of `unitProof_GEN`. `C` is a triangulated category with a finite basis of `K_0`, with a connected space of stability conditions, in which each stability condition has the upper half of a reachable simple-minded collection. The hypothesis `PLACEG` says: if a functor of the twist group permutes the members of a reachable collection up to isomorphism, the permutation is the identity.
1. (`near`) Let `σ` be a stability condition, `Y` its collection, and `V` a small neighbourhood of `σ` in which the heart of `Y` is the heart of the same interval of phases. Let `τ` and `gτ` be in `V`, and let the functor `Θ` give `g`. Then `Θ` keeps the heart of `Y`, so it permutes the members of `Y` (`perm_of_heart`: they are determined by the heart). By `PLACEG` the permutation is the identity.
2. So `Θ` keeps the class of each member of `Y`, and by extension each charge (`Z_keep`). Two stability conditions with the same charge and a distance less than `1` are equal, so `gτ = τ`.
3. (`one_of_fix`) An element that keeps all charges and has a fixed point is the identity: by the same uniqueness and because `g` keeps the distance, the set of the fixed points is open and closed, and the space is connected.
4. So near `σ` only `g = 1` has a point `τ` with `τ` and `gτ` near `σ`. With `τ = σ` the action is free, and the quotient map is the quotient covering of the group.
HAND PROOF of `place_of_free` (the converse). Let `Θ` permute the members of `Y` by `q`. The stability condition with the heart of `Y` and all charges `i` is fixed by `Θ`. If the action is free, `Θ` acts as the identity on all stability conditions. Take one with different charges on the members of `Y`; it shows `q = 1`.
`unitProof_FREEN` and `unitProof_CONV` apply this to the categories of Calabi-Yau dimension `N ≥ 3` of the simply laced diagrams. `unitProof_THREE` is the case `N = 3`, where the free action is known from `unitProof_REDUC`; so there `PLACE` has no hypothesis.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

section

open Topology CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open SMCD KTWIST VIII10C.CatStab

namespace FREEN

universe v u w

section Defs

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type w}

/-- **the one input from the fan** (section 5.6 of the plan): a functor `Θ` that is made from the spherical twists in the objects with the property `s`, and that permutes the members of a collection `Y`
reachable from `S`, keeps each label. -/
def PLACEG (s : C → Prop) (S : B → C) : Prop :=
  ∀ Θ : C ⥤ C, TwGen s Θ → ∀ Y : B → C, Rch S Y → ∀ q : B ≃ B, (∀ i, Nonempty (Θ.obj (Y i) ≅ Y (q i))) → q = 1

variable (C) in
/-- **the three clauses**: the group of the twists acts freely on the space of the stability conditions; each `σ` has a neighbourhood `V` such that `gV` meets `V` only for `g = 1`; the class map is the quotient
covering of the group. -/
def FreeCov (s : C → Prop) : Prop :=
  (∀ (g : Br s) (σ : Cond C), g • σ = σ → g = 1) ∧
  (∀ σ : Cond C, ∃ V ∈ 𝓝 σ, ∀ g : Br s, ((fun τ => g • τ) '' V ∩ V).Nonempty → g = 1) ∧
  IsQuotientCoveringMap (Quotient.mk'' : Cond C → Quo s) (Br s)

end Defs

/-- **The general theorem.** `C` is a `ℂ`-linear triangulated category with `K_0(C)` free with a basis labelled by the finite set `B`. The reachable collections are simple-minded, each `U_σ` is the class of a reachable
collection (G5 (b)), the space of the stability conditions is connected, and `PLACEG` holds. Then the three clauses hold. -/
def UNIT_GEN : Prop := ∀ (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C] [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ]
  (B : Type w) [Finite B] (_ : Module.Basis B ℤ (K0 C)) (s : C → Prop) (S : B → C), (∀ Y, Rch S Y → SMC Y) → HEARTS.G5b S → ConnectedSpace (Cond C) → PLACEG s S → FreeCov C s

open DN HEARTN

/-- the group `Br(D_N)`, as a group of permutations of `Stab(D_N)` -/
abbrev BrN (B : Type) [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (N : ℤ) := ↥(Br (C := DQN B N) fun X => ∃ i : B, IsSimpleAtN N i X)

/-- the one input from the fan, for `D_N` -/
def PLACE (N : ℤ) (B : Type) [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (S : B → DQN B N) : Prop :=
  ∀ Θ : DQN B N ⥤ DQN B N, TwGen (fun X => ∃ i : B, IsSimpleAtN N i X) Θ → ∀ Y : B → DQN B N, Rch S Y → ∀ q : B ≃ B, (∀ i, Nonempty (Θ.obj (Y i) ≅ Y (q i))) → q = 1

/-- **section 6.2 for each `N ≥ 3`** and each orientation of the diagram of a finite simply laced Coxeter group (irreducible or not), with `PLACE` as a named hypothesis -/
def UNIT_FREEN : Prop := ∀ N : ℤ, 3 ≤ N → ∀ (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], REDUC.DynR B → ∀ S : B → DQN B N, Simples N B S → PLACE N B S →
  (∀ (g : BrN B N) (σ : StabN B N), g • σ = σ → g = 1) ∧
  (∀ σ : StabN B N, ∃ V ∈ 𝓝 σ, ∀ g : BrN B N, ((fun τ => g • τ) '' V ∩ V).Nonempty → g = 1) ∧
  IsQuotientCoveringMap (Quotient.mk'' : StabN B N → StabBrN B N) (BrN B N)

/-- `PLACE` is not stronger than the first clause: it follows from it. So nothing weaker than `PLACE` can prove the theorem. -/
def UNIT_CONV : Prop := ∀ N : ℤ, 3 ≤ N → ∀ (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], REDUC.DynR B → ∀ S : B → DQN B N, Simples N B S →
  (∀ (g : BrN B N) (σ : StabN B N), g • σ = σ → g = 1) → PLACE N B S

/-- **the case `N = 3`, without a hypothesis from the fan**: the three clauses hold for the category `D` of `VIII10C` (this contains clause (B) of `REDUC.UNIT_STAB_RED`) and for `D_3`, and `PLACE` holds for `N = 3`. -/
def UNIT_THREE : Prop := ∀ (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], REDUC.DynR B →
  FreeCov (VIII10C.DG.DQ B) (fun X => ∃ i : B, VIII10C.DG.IsSimpleAt i X) ∧ FreeCov (DQN B 3) (fun X => ∃ i : B, IsSimpleAtN 3 i X) ∧ ∀ S : B → DQN B 3, Simples 3 B S → PLACE 3 B S

end FREEN

end

section

open Topology CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open SMCD KTWIST VIII10C.CatStab

namespace FREEN

universe v u w

section Gen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type w} {Θ : C ⥤ C}

/-- the heart of the phases `[a, a+1)` is carried -/
theorem hw_carry (h : Aut3 Θ) {τ ρ : Cond C} (hc : Carries Θ τ ρ) (a : ℝ) (E : C) : S5LOC.Hw ρ a (Θ.obj E) ↔ S5LOC.Hw τ a E := by
  obtain ⟨h1, -, h2, h3⟩ := h
  constructor
  · rintro ⟨l, hl, hp⟩
    obtain ⟨l', h4, h5⟩ := STABZ.hn_lift hc hl E (Iso.refl _)
    refine ⟨l', h4, fun p hp' => ?_⟩
    have h6 : (p.1, τ.Z p.2) ∈ l.map fun p => (p.1, ρ.Z p.2) := h5 ▸ List.mem_map_of_mem (f := fun p => (p.1, τ.Z p.2)) hp'
    obtain ⟨q, hq, h7⟩ := List.mem_map.1 h6
    have h8 : q.1 = p.1 := (Prod.mk.inj h7).1
    exact h8 ▸ hp q hq
  · rintro ⟨l, hl, hp⟩
    refine ⟨_, STABZ.hn_map hc hl, fun p hp' => ?_⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp'
    exact hp q hq

/-- extensions of the `X_i` go to extensions of the `Θ X_i` -/
theorem hrt_map (h : Aut3 Θ) {X : B → C} {E : C} (hE : Hrt X E) : Hrt (fun i => Θ.obj (X i)) (Θ.obj E) := by
  obtain ⟨_, ⟨_, _⟩, _, _⟩ := h
  exact REACH.extCl_map Θ (fun _ ⟨i, ⟨e⟩⟩ => .base ⟨i, ⟨Θ.mapIso e⟩⟩) hE

/-- a class of shifts is inside another one if the hearts are -/
theorem up_of_hrt [IsTriangulated C] {X Y : B → C} (h : ∀ i, Hrt Y (X i)) {E : C} (hE : Up X 0 E) : Up Y 0 E := SMCD.up_le_up (fun i => SMCD.hrt_up (h i)) hE

/-- **the functor permutes the collection** if it keeps the heart -/
theorem perm_of_heart [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] (h : Aut3 Θ) {Y : B → C} (hY : SMC Y) (hh : ∀ E, Hrt Y (Θ.obj E) ↔ Hrt Y E) : ∃ q : B ≃ B, ∀ i, Nonempty (Θ.obj (Y i) ≅ Y (q i)) := by
  refine SMCD.m1e _ Y (TOPN.smc_aut h hY) hY fun E => ⟨up_of_hrt fun i => (hh _).2 (SMCD.hrt_gen Y i), up_of_hrt fun i => ?_⟩
  have := h.1
  have h1 : Hrt Y (Θ.objPreimage (Y i)) := (hh _).1 (ExtCl.iso (SMCD.hrt_gen Y i) (Θ.objObjPreimageIso (Y i)))
  exact ExtCl.iso (hrt_map h h1) (Θ.objObjPreimageIso (Y i)).symm

/-- a functor that keeps each member of `Y` up to isomorphism keeps each charge -/
theorem Z_keep [IsTriangulated C] (h : Aut3 Θ) {Y : B → C} (hY : SMC Y) (hq : ∀ i, Nonempty (Θ.obj (Y i) ≅ Y i)) (ρ : Cond C) (E : C) : ρ.Z (Θ.obj E) = ρ.Z E := by
  obtain ⟨-, ⟨_, _⟩, _, _⟩ := h
  have hρ : SMCD.Addv ρ.Z := ρ.add
  have hf : SMCD.Addv fun E => ρ.Z (Θ.obj E) - ρ.Z E := fun T hT => by
    have h1 : ρ.Z (Θ.obj T.obj₂) = ρ.Z (Θ.obj T.obj₁) + ρ.Z (Θ.obj T.obj₃) := ρ.add _ (Θ.map_distinguished _ hT)
    show ρ.Z (Θ.obj T.obj₂) - ρ.Z T.obj₂ = (ρ.Z (Θ.obj T.obj₁) - ρ.Z T.obj₁) + (ρ.Z (Θ.obj T.obj₃) - ρ.Z T.obj₃)
    rw [h1, ρ.add _ hT]; ring
  obtain ⟨m, hm⟩ := hY.gen E
  refine sub_eq_zero.1 (SMCD.ExtCl.ind (R := fun E => ρ.Z (Θ.obj E) - ρ.Z E = 0) (fun E hE => hf.zero hE) ?_ (fun A E D t h1 h2 => by have := hf.tri t; rw [this, h1, h2, add_zero]) hm)
  rintro E ⟨i, n, -, ⟨e⟩⟩
  have h0 : ρ.Z (Θ.obj (Y i)) - ρ.Z (Y i) = 0 := sub_eq_zero.2 (hρ.iso (hq i).some)
  have h1 := hf.iso e
  rcases hf.sh' (Y i) n with h2 | h2
  · exact h1.trans (h2.trans h0)
  · exact h1.trans (h2.trans (by rw [h0, neg_zero]))

variable {s : C → Prop}

/-- a permutation of the twist group that keeps all charges and has a fixed point is the identity on a connected space -/
theorem one_of_fix [ConnectedSpace (Cond C)] (g : Br s) (hZ : ∀ τ : Cond C, (g • τ).Z = τ.Z) {σ : Cond C} (h : g • σ = σ) : g = 1 := by
  have hle : (1 / 2 : ENNReal) < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
  have key : ∀ τ ρ : Cond C, g • τ = τ → dst τ ρ < 1 / 2 → g • ρ = ρ := fun τ ρ h1 h2 => by
    refine STABZ.uniq (hZ ρ) ((STABZ.dst_tri (g • ρ) τ ρ).trans_lt ?_)
    have h3 : dst (g • ρ) τ = dst τ ρ := by
      conv_lhs => rw [← h1]
      rw [STABZ.dst_symm]; exact STABZ.br_dst g.2 τ ρ
    rw [h3]; exact (ENNReal.add_lt_add h2 h2).trans_eq (ENNReal.add_halves 1)
  have hop : ∀ τ : Cond C, STABZ.Bl τ (1 / 2) ∈ 𝓝 τ := fun τ => (STABZ.bl_open τ (ENNReal.half_pos one_ne_zero)).mem_nhds (Or.inl rfl)
  have h1 : IsClopen {τ : Cond C | g • τ = τ} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun τ hτ => Filter.mem_of_superset (hop τ) ?_⟩, isOpen_iff_mem_nhds.2 fun τ hτ => Filter.mem_of_superset (hop τ) ?_⟩
    · rintro ρ (rfl | h2)
      · exact hτ
      · exact fun h3 => hτ (key ρ τ h3 (by rw [STABZ.dst_symm]; exact h2))
    · rintro ρ (rfl | h2)
      · exact hτ
      · exact key τ ρ hτ h2
  have h2 := h1.eq_univ ⟨σ, h⟩
  exact Subtype.ext (Equiv.ext fun τ => (h2 ▸ Set.mem_univ τ : τ ∈ {τ : Cond C | g • τ = τ}))

variable [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] [Finite B] {S : B → C}

/-- **the second clause**: near `σ` only the identity of the twist group has a point `τ` with `τ` and `gτ` near `σ` -/
theorem near (b : Module.Basis B ℤ (K0 C)) (hr : ∀ Y, Rch S Y → SMC Y) (h5 : HEARTS.G5b S) [ConnectedSpace (Cond C)] (hP : PLACEG s S) (σ : Cond C) :
    ∃ V ∈ 𝓝 σ, ∀ g : Br s, ((fun τ => g • τ) '' V ∩ V).Nonempty → g = 1 := by
  obtain ⟨Y, hY, hU⟩ := h5 σ
  have hS := hr Y hY
  obtain ⟨α, e, -, -, he, -, hw⟩ := (NALL.s145 C B).2.2 b Y hS σ hU
  refine ⟨e.source ∩ STABZ.Bl σ (1 / 2), Filter.inter_mem (e.open_source.mem_nhds he) ((STABZ.bl_open σ (ENNReal.half_pos one_ne_zero)).mem_nhds (Or.inl rfl)), ?_⟩
  rintro g ⟨_, ⟨τ, ⟨h1, h2⟩, rfl⟩, h3, h4⟩
  have h3 : g • τ ∈ e.source := h3
  have h4 : g • τ ∈ STABZ.Bl σ (1 / 2) := h4
  obtain ⟨Θ, hΘ, hc⟩ := KTWIST.of_mem_br g.2
  have hA := hΘ.aut
  have hh : ∀ E, Hrt Y (Θ.obj E) ↔ Hrt Y E := fun E => ((hw _ h3 _).trans (hw_carry hA (hc τ) (-α) E)).trans (hw _ h1 _).symm
  obtain ⟨q, hq⟩ := perm_of_heart hA hS hh
  have hq1 := hP Θ hΘ Y hY q hq
  subst hq1
  have hZ : ∀ τ : Cond C, (g • τ).Z = τ.Z := fun τ => funext fun E => (Z_keep hA hS hq (g • τ) E).symm.trans ((hc τ).1 E)
  refine one_of_fix g hZ (σ := τ) ?_
  have hd : ∀ ρ ∈ STABZ.Bl σ (1 / 2), ∀ ρ' ∈ STABZ.Bl σ (1 / 2), ρ.Z = ρ'.Z → ρ = ρ' := by
    have hle : (1 / 2 : ENNReal) < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
    rintro ρ hρ ρ' hρ' h
    rcases hρ with rfl | hρ
    · rcases hρ' with rfl | hρ'
      · rfl
      · exact STABZ.uniq h (lt_trans hρ' hle)
    · rcases hρ' with rfl | hρ'
      · exact (STABZ.uniq h.symm (lt_trans hρ hle)).symm
      · refine STABZ.uniq h ((STABZ.dst_tri ρ σ ρ').trans_lt ?_)
        rw [STABZ.dst_symm ρ σ]
        exact (ENNReal.add_lt_add hρ hρ').trans_eq (ENNReal.add_halves 1)
  exact hd _ h4 _ h2 (hZ τ)

theorem unitProof_GEN : UNIT_GEN.{v, u, w} := by
  intro C _ _ _ _ _ _ _ _ _ B _ b s S hr h5 hcon hP
  have hn := near b hr h5 hP
  have hf : ∀ (g : Br s) (σ : Cond C), g • σ = σ → g = 1 := fun g σ h => by
    obtain ⟨V, h1, h2⟩ := hn σ
    exact h2 g ⟨σ, ⟨σ, mem_of_mem_nhds h1, h⟩, mem_of_mem_nhds h1⟩
  refine ⟨hf, hn, ?_⟩
  exact
  { toIsQuotientMap := (STABZ.quo_open s).isQuotientMap continuous_quotient_mk' Quotient.mk''_surjective
    toContinuousConstSMul := inferInstance
    apply_eq_iff_mem_orbit := fun {σ τ} => Quotient.eq''.trans MulAction.orbitRel_apply
    disjoint := hn }

/-- **the converse**: if the twist group acts freely, then `PLACEG` holds -/
theorem place_of_free (b : Module.Basis B ℤ (K0 C)) (hr : ∀ Y, Rch S Y → SMC Y) (hf : ∀ (g : Br s) (σ : Cond C), g • σ = σ → g = 1) : PLACEG s S := by
  intro Θ hΘ Y hY q hq
  have hS := hr Y hY
  have hA := hΘ.aut
  obtain ⟨π, hπ, -⟩ := hA.perm
  have hm := KTWIST.mem_br hΘ π hπ
  have hI : ∀ t : ℝ, ((t : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) ∈ CLCHART.Hhalf := fun t => (CLCHART.mem_Hhalf t 1).2 (Or.inl one_pos)
  obtain ⟨σ, ⟨h1, h2⟩, h3⟩ := (NALL.s145 C B).1 b Y hS (fun _ => ((0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) fun _ => hI 0
  have hZq : ∀ (τ : Cond C) (i : B), (π τ).Z (Y (q i)) = τ.Z (Y i) := fun τ i => (STABZ.add_iso (π τ).add (hq i).some).symm.trans ((hπ τ).1 (Y i))
  have h4 : π σ = σ := by
    refine (h3 (π σ) ⟨fun j => ?_, fun E => (OMEGA.uc_carry hA (hπ σ) h2 E).trans ?_⟩)
    · obtain ⟨i, rfl⟩ := q.surjective j
      exact (hZq σ i).trans (h1 i)
    · constructor
      · exact SMCD.up_le_up fun i => SMCD.ExtCl.iso (SMCD.up_gen Y (q i)) (hq i).some
      · refine SMCD.up_le_up fun j => ?_
        obtain ⟨i, rfl⟩ := q.surjective j
        exact SMCD.ExtCl.iso (SMCD.up_gen (fun i => Θ.obj (Y i)) i) (hq i).some.symm
  have h5 : (⟨π, hm⟩ : Br s) = 1 := hf _ σ h4
  have h6 : ∀ τ, π τ = τ := fun τ => congrArg (fun g : Br s => g • τ) h5
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin B
  obtain ⟨τ, ⟨h7, -⟩, -⟩ := (NALL.s145 C B).1 b Y hS (fun i => ((((f i : Fin n) : ℕ) : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) fun _ => hI _
  refine Equiv.ext fun i => ?_
  have h8 := hZq τ i
  rw [h6, h7, h7] at h8
  have h9 : ((f (q i) : Fin n) : ℕ) = (f i : ℕ) := by exact_mod_cast add_right_cancel h8
  exact f.injective (Fin.ext h9)

end Gen

section Inst

open DN HEARTN

theorem unitProof_FREEN : UNIT_FREEN := by
  intro N hN B _ _ _ _ hB S hS hP
  obtain ⟨-, -, -, h, -⟩ := unitProof_HEARTN N hN B
  obtain ⟨b, -⟩ := ((h (REDUC.dyn_circ hB)).1.2 S hS).2.1
  obtain ⟨-, h1, h2, -⟩ := TOPN.unitProof_TOPN N hN B hB
  obtain ⟨r, -, -, g, -⟩ := h1 S hS
  exact unitProof_GEN (DQN B N) B b _ S (fun Y hY => (r Y hY).1) g h2 hP

theorem unitProof_CONV : UNIT_CONV := by
  intro N hN B _ _ _ _ hB S hS hf
  obtain ⟨-, -, -, h, -⟩ := unitProof_HEARTN N hN B
  obtain ⟨b, -⟩ := ((h (REDUC.dyn_circ hB)).1.2 S hS).2.1
  obtain ⟨-, h1, -, -⟩ := TOPN.unitProof_TOPN N hN B hB
  obtain ⟨r, -⟩ := h1 S hS
  exact place_of_free b (fun Y hY => (r Y hY).1) hf

/-- the three clauses for any dg algebra of the form of `DN.Dat` -/
def FCDat {B : Type} [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (t : Dat B) : Prop := FreeCov (VIII10C.DG.D t.h) fun X => ∃ i : B, t.simp i X

theorem fc_three (B : Type) [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (h : FreeCov (VIII10C.DG.DQ B) (fun X => ∃ i : B, VIII10C.DG.IsSimpleAt i X)) :
    FreeCov (DQN B 3) (fun X => ∃ i : B, IsSimpleAtN 3 i X) := by
  exact (congrArg FCDat (dat3 B)).mpr h

theorem unitProof_THREE : UNIT_THREE := by
  intro B _ _ _ _ hB
  have h0 : FreeCov (VIII10C.DG.DQ B) (fun X => ∃ i : B, VIII10C.DG.IsSimpleAt i X) := by
    obtain ⟨M, W, _, _, cs, hs, hQ⟩ := hB
    obtain ⟨χ⟩ := VIII10C.colouring cs
    obtain ⟨⟨S, hS⟩, h⟩ := REDUC.unitProof_REDUC.{0}.2 B W M cs hs χ hQ
    obtain ⟨-, -, -, -, ⟨h1, h2⟩, -⟩ := h S hS
    exact ⟨h1, h2.disjoint, h2⟩
  have h3 := fc_three B h0
  exact ⟨h0, h3, fun S hS => unitProof_CONV 3 le_rfl B hB S hS h3.1⟩

end Inst

end FREEN

end
