/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PlanOddRest
public import Library.MilnorTools.GermOfGood
public import Library.MilnorTools.FrameSymm
public import Library.MilnorTools.SinSmall
public import Library.MilnorTools.SectionEEx
public import Library.MilnorTools.BeltFull

@[expose] public section

/-!
# The induction on the rank for the period theorem

HAND PROOF. A package at the level `m` (`IsPkg`) is: tubes over the belt clusters with an extra property `X`, a chart at each vertex place, a period map `Φ` on the regular part, and an extension of `Φ` to the whole complex space with all properties of the period theorem.
1. `pair_of` puts together belts, vertex charts and the case of rank two into one statement `UNIT_PAIR`; `rank2P_of` shows that the extra property may be ignored in rank two.
2. `plan_pkg` is an induction on the rank `n`. Rank `0` does not occur, because an irreducible group has a node. Rank one is a hypothesis.
3. Let the rank be at least two. `UNIT_PAIR`, with the packages of the smaller ranks, gives belts and vertex charts. Then there are full tubes over all clusters that agree with the belts: in rank two by `UNIT_PAIR`; in rank at least three by the star statement `UNIT_STAR`, which uses the period theorem of the smaller ranks, and `ODDEND.unitProof_ODDEND`.
4. The tubes over the clusters give tubes over the facets (`family_of_clusters`), and these give a flat covering of the regular orbit space (`cover_ge_two`). By `UNIT_LIFT` the covering is the orbit map after a period map `Φ` on the regular part.
5. `Φ` has a germ at each fundamental weight, mirrors included (`germ_ge_two`), so it extends to the whole space (`EXTENDM.unitProof_EXTENDM`). The flat coordinates of `Φ` form a frame, by the flatness of the covering and the continuity of `Φ`. This is the package.
6. `goal_pkg` reads the period theorem from the package. `beltsP_std` constructs the belts for odd `m`, and `pkg_odd_pair`, `goal_odd_pair` are `plan_pkg`, `goal_pkg` for these belts, with the star and the lifting statements proved.

FIDELITY. This is a support file. It states no printed result: rank one, the vertex charts and rank two are hypotheses of `pkg_odd_pair` and `goal_odd_pair`.
-/

namespace HOLM
end HOLM

set_option linter.unusedVariables false

set_option linter.style.longLine false

namespace ODDPLAN

open Topology Filter Set

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M (IsCl Fcs Fct Enu cl rv)

open PERC (Joint)

open TUBE (Vx Lab FamC FamF InvF Same RotM)

open HOLM (FlatCo HolFormm)

/-- A property of a pair `(R, Hb)` (a real form and belt tubes), for every group, colouring, `st` and level. In a plan it is the extra fact that one knows about the belts that one has CONSTRUCTED. -/
def BProp : Type 1 := ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ),
  (Reg cs → Set ((B → ℂ) → ℂ)) → (Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs) → Prop

/-- THE PACKAGE of the period theorem at the level `m`: belts with the anchor and the extra property `X`; a vertex chart at each place; a period map `Φ` on the regular part, whose flat coordinates are a frame of `R` (`perR`), that is the given belts over the belt clusters (`sees`); and `Φ` extends to the period map of the goal on all of `V_ℂ` (`ext`). -/
structure IsPkg (X : BProp) {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs)
    (Φ : Reg cs ≃ₜ Reg cs) : Prop where
  belts : IsBelts cs χ st m R Hb
  extra : X B W M cs χ st m R Hb
  chart : ∀ v, IsPl χ v → ∃ Θ, VChart cs χ st m R Hb v Θ
  per : IsPerReg cs χ st m Φ
  perR : ∀ (e : Reg cs) C y f A x, Fct χ st m C y f A → Enu χ st m C x → (∃ w, FlatCo cs χ st m C y A x (Φ e).1 w) →
    ∃ g, ORTHM.IsFramem cs χ m g e ∧ (∀ i, (fun z => g z i) ∈ R e) ∧ ∀ᶠ e' : Reg cs in 𝓝 e, ∀ w, FlatCo cs χ st m C y A x (Φ e').1 w → w = g (vc cs e'.1)
  sees : SeesBelts cs χ st m Hb Φ
  ext : ∃ Φ' : VC cs ≃ₜ VC cs, (∀ e : Reg cs, Φ' e.1 = (Φ e).1) ∧ EXTENDM.IsHolForm cs χ st m Φ'

/-- **THE STRONGER INDUCTION HYPOTHESIS**: for all irreducible groups of rank `< n` (rank one included) and all colourings the package of the level `m`. It contains the period theorem (`PTP.hol`). -/
def PTP (X : BProp) (m n : ℕ) : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → Fintype.card B < n → ∀ (χ : Bicolouring cs) (st : B → B), IsSt cs χ st →
    ∃ R Hb Φ, IsPkg X cs χ st m R Hb Φ

/-- **RANK ONE**: the package for the groups with one simple reflection. -/
def UNIT_ONE (X : BProp) (E : ℕ → Prop) : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), Fintype.card B = 1 → ∀ (χ : Bicolouring cs) (m : ℕ), E m →
    ∀ st : B → B, IsSt cs χ st → ∃ R Hb Φ, IsPkg X cs χ st m R Hb Φ

/-- **BELTS with the extra property**: one pair `(R, Hb)`. -/
def UNIT_BELTSP (X : BProp) (E : ℕ → Prop) : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (m : ℕ), E m →
    ∀ st : B → B, IsSt cs χ st → ∃ R Hb, IsBelts cs χ st m R Hb ∧ X B W M cs χ st m R Hb

/-- **VERTEX, the weaker form**: only for belts with the extra property `X`, and with the package for the smaller ranks as hypothesis. -/
def UNIT_VERTEXP (X : BProp) (E : ℕ → Prop) : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (m : ℕ), E m →
    ∀ st : B → B, IsSt cs χ st → PTP X m (Fintype.card B) → ∀ R Hb, IsBelts cs χ st m R Hb → X B W M cs χ st m R Hb → ∀ v, IsPl χ v → ∃ Θ, VChart cs χ st m R Hb v Θ

/-- **RANK2, the weaker form**: only for belts with the extra property `X`. -/
def UNIT_RANK2P (X : BProp) (E : ℕ → Prop) : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → Fintype.card B = 2 → ∀ (χ : Bicolouring cs) (m : ℕ), E m →
    ∀ st : B → B, IsSt cs χ st → ∀ R Hb, IsBelts cs χ st m R Hb → X B W M cs χ st m R Hb →
      ∃ H, FamC χ st m (RotM cs χ m) (ODDEND.FullT cs χ m R) {C | IsCl χ st m C} H ∧ ∀ s, H (Joint χ st m s ∅) = Hb (Joint χ st m s ∅)

/-- **The hypothesis of the induction, in its weakest form**: from the package for the smaller ranks, for SOME pair `(R, Hb)` of belts with the anchor and the property `X`: a chart at each vertex ray, and in rank 2 full tubes on all clusters. -/
def UNIT_PAIR (X : BProp) (E : ℕ → Prop) : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (m : ℕ), E m →
    ∀ st : B → B, IsSt cs χ st → PTP X m (Fintype.card B) → ∃ R Hb, IsBelts cs χ st m R Hb ∧ X B W M cs χ st m R Hb ∧ (∀ v, IsPl χ v → ∃ Θ, VChart cs χ st m R Hb v Θ) ∧
      (Fintype.card B = 2 → ∃ H, FamC χ st m (RotM cs χ m) (ODDEND.FullT cs χ m R) {C | IsCl χ st m C} H ∧ ∀ s, H (Joint χ st m s ∅) = Hb (Joint χ st m s ∅))

theorem IsPkg.hol {X : BProp} {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {st : B → B} {m : ℕ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs}
    {Φ : Reg cs ≃ₜ Reg cs} (h : IsPkg X cs χ st m R Hb Φ) : HolFormm cs χ st m := by
  obtain ⟨Φ', -, h'⟩ := h.ext
  exact ⟨Φ', h'⟩

theorem PTP.lt {X : BProp} {m n : ℕ} (h : PTP X m n) : PTlt m n := fun B W _ _ M _ _ cs hM hn χ st hst => by
  obtain ⟨R, Hb, Φ, h'⟩ := h B W M cs hM hn χ st hst
  exact h'.hol

theorem pair_of {X : BProp} {E : ℕ → Prop} (h3 : UNIT_BELTSP X E) (h4 : UNIT_VERTEXP X E) (h6 : UNIT_RANK2P X E) : UNIT_PAIR X E := fun B W _ _ M _ _ cs hM h2 χ m hm st hst IH => by
  obtain ⟨R, Hb, hB, hX⟩ := h3 B W M cs hM h2 χ m hm st hst
  exact ⟨R, Hb, hB, hX, h4 B W M cs hM h2 χ m hm st hst IH R Hb hB hX, fun h => h6 B W M cs hM h χ m hm st hst R Hb hB hX⟩

theorem rank2P_of (X : BProp) {E : ℕ → Prop} (h2 : UNIT_BASE E) (h : UNIT_RANK2 E) : UNIT_RANK2P X E := fun B W _ _ M _ _ cs hM hc χ m hm st hst R Hb hB _ =>
  h B W M cs hM hc χ m hm st hst (fun χ' => h2 B W M cs hM (by omega) χ' m hm) R Hb hB

/-- **The induction on the rank.** For the levels in `E` (all at least 2) and any property `X`: UNIT_PAIR gives the package in every rank `≥ 2` and the period theorem in every rank. COVER, GERM and EXTEND are theorems; STAR, LIFT and the package in rank one are hypotheses here and are filled in below. -/
theorem plan_pkg (X : BProp) (E : ℕ → Prop) (hE : ∀ m, E m → 2 ≤ m) (h1 : UNIT_ONE X E) (h5 : UNIT_STAR E) (h8 : UNIT_LIFT E) (hP : UNIT_PAIR X E) : ∀ (n m : ℕ), E m → PTP X m n := by
  intro n
  induction n with
  | zero => intro m _ B W _ _ M _ _ cs _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro m hm B W _ _ M _ _ cs hM hn χ st hst
    have IH : PTP X m (Fintype.card B) := fun B' W' _ _ M' _ _ cs' hM' h' χ' st' hst' => ih m hm B' W' M' cs' hM' (by omega) χ' st' hst'
    have hm2 := hE m hm
    have hm1 : 1 ≤ m := by omega
    rcases (show Fintype.card B = 0 ∨ Fintype.card B = 1 ∨ 2 ≤ Fintype.card B by omega) with h | h | h
    · exact absurd h (haveI := hM.1; Fintype.card_ne_zero)
    · exact h1 B W M cs h χ m hm st hst
    · obtain ⟨R, Hb, hB, hX, hV, h6⟩ := hP B W M cs hM h χ m hm st hst IH
      have hfam : ∃ H, FamC χ st m (RotM cs χ m) (ODDEND.FullT cs χ m R) {C | IsCl χ st m C} H ∧ ∀ s, H (Joint χ st m s ∅) = Hb (Joint χ st m s ∅) := by
        rcases (show Fintype.card B = 2 ∨ 3 ≤ Fintype.card B by omega) with h' | h'
        · exact h6 h'
        · obtain ⟨d, Γ, hS, hs⟩ := h5 B W M cs hM h' χ m hm st hst IH.lt R Hb hB hV
          obtain ⟨ω, p, c, x, hω, hp, -, hR, -⟩ := hB.anch
          have hu : ∀ j, uS χ m j ≠ 0 := fun j => by unfold uS; split_ifs <;> simp
          obtain ⟨⟨H, G, a1, a2, -⟩, -⟩ := ODDEND.unitProof_ODDEND B W M cs hM h' χ m hm1 st hst ω hω p hp (uS χ m) hu R hB.real hR d Γ Hb hS ⟨hB.tube, hB.fit, hs⟩
          exact ⟨H, a1, a2⟩
      obtain ⟨H, a1, a2⟩ := hfam
      obtain ⟨T, t1, t2, t3⟩ := family_of_clusters cs hM χ hm1 hst a1 a2
      obtain ⟨G, hG⟩ := cover_ge_two B W M cs hM h χ m hm2 st hst R hB.real T t1 t2
      obtain ⟨Φ, f1, f3, f2⟩ := h8 B W M cs hM h χ m hm st hst R Hb hB hV T G hG t3
      obtain ⟨Φ', ⟨k1, k2⟩, -⟩ := EXTENDM.unitProof_EXTENDM B W M cs hM χ m hm2 st hst Φ ⟨f1.winv, f1.per⟩ (fun e he => (f1.cham e).1 he) (germ_ge_two B W M cs hM h χ m hm2 st hst R Hb hB hV Φ f1 f2)
      refine ⟨R, Hb, Φ, hB, hX, hV, f1, fun e C y f A x hA hx hw => ?_, f2, Φ', k1, k2⟩
      obtain ⟨g, g1, g2, g3⟩ := hG.flat (Φ e) e (f3 e) C y f A x hA hx hw
      have hc : Tendsto (fun e' : Reg cs => (Φ e', e')) (𝓝 e) (𝓝 (Φ e, e)) := (Φ.continuous.prodMk continuous_id).continuousAt
      exact ⟨g, g1, g2, (hc.eventually g3).mono fun e' h' w hw' => h' (f3 e') w hw'⟩

/-- **The induction from the hypothesis `UNIT_PAIR` alone** -/
theorem goal_pkg (X : BProp) (E : ℕ → Prop) (hE : ∀ m, E m → 2 ≤ m) (h1 : UNIT_ONE X E) (h5 : UNIT_STAR E) (h8 : UNIT_LIFT E) (hP : UNIT_PAIR X E) : GOAL E := fun B W _ _ M _ _ cs hM χ m hm st hst => by
  obtain ⟨R, Hb, Φ, h⟩ := plan_pkg X E hE h1 h5 h8 hP (Fintype.card B + 1) m hm B W M cs hM (Nat.lt_succ_self _) χ st hst
  exact h.hol

/-- BELTS for the constructed pair, `m` odd -/
theorem beltsP_std : UNIT_BELTSP IsStd fun m => Odd m ∧ 2 ≤ m := fun B W _ _ M _ _ cs hM h2 χ m hm st hst => by
  obtain ⟨R, Hb, h1, h⟩ := BELTM.belts_std (cs := cs) (χ := χ) (st := st) hM h2 hm.1 hst
  exact ⟨R, Hb, h1, fun _ => h⟩

/-- **THE WEAK FORM**: VERTEX and RANK2 for the constructed belts, with the package for the smaller ranks as hypothesis, give the package in every rank at all odd levels `m ≥ 3`. -/
theorem pkg_odd_pair (h1 : UNIT_ONE IsStd fun m => Odd m ∧ 2 ≤ m) (h4 : UNIT_VERTEXP IsStd fun m => Odd m ∧ 2 ≤ m) (h6 : UNIT_RANK2P IsStd fun m => Odd m ∧ 2 ≤ m) : ∀ n m : ℕ, Odd m ∧ 2 ≤ m → PTP IsStd m n :=
  plan_pkg IsStd _ (fun m h => h.2) h1 star_odd LIFTM.unitProof_LIFTM_odd (pair_of beltsP_std h4 h6)

/-- the weak form, for the goal -/
theorem goal_odd_pair (h1 : UNIT_ONE IsStd fun m => Odd m ∧ 2 ≤ m) (h4 : UNIT_VERTEXP IsStd fun m => Odd m ∧ 2 ≤ m) (h6 : UNIT_RANK2P IsStd fun m => Odd m ∧ 2 ≤ m) : GOAL fun m => Odd m ∧ 2 ≤ m :=
  goal_pkg IsStd _ (fun m h => h.2) h1 star_odd LIFTM.unitProof_LIFTM_odd (pair_of beltsP_std h4 h6)

end ODDPLAN
