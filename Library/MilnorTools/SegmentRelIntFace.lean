/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.BasicPair
public import Library.MilnorTools.FaceOfCone
public import Library.MilnorTools.ExistsAvoidingCover
public import Library.MilnorTools.RealIffPartner

@[expose] public section

/-!
# The cells of a complex in one component of the complement of the walls

HAND PROOF. The theorem `unitProof_TPIECE` describes the part `X` of a complex of cells that a chart carries into one component of the complement of the walls.
(1) `face_new_iff`, `newIn_eq`: a face of the cone is new, that is, in no earlier part, exactly if it is not in a wall of a negative root. So the new points are the cone without these walls.
(2) `ambient_forms`: a component of the complement of finitely many hyperplanes is convex and is given by finitely many strict linear inequalities. `component_inter`: the component of the set of the new points is the cone cut with such a component, because this intersection is convex, so connected.
(3) `xset_pullback`: the inequalities, pulled back by the chart, are linear on each cell. So `X` is given on each cell by strict linear inequalities.
(4) `absorb`: a cell whose relative interior meets `X` has its relative interior in `X`, because it is connected. `cell_of_realised`: each point of `X` is in a cell.
(5) `segment_relInt_face`: on the segment from a point of a face to a point in the relative interior of a cell all points but the first are in the relative interior. With the strict inequalities this puts a new face of a cell of `X` into `X`.

FIDELITY. This is a support file. It states no printed result of the paper. `unitProof_TPIECE` is conditional: the facts on the walls, the faces, the realisation, the convexity and the unit of the chart are named hypotheses of the statement (`WAL_A`, `FRC_A`, `FRC_B`, `REA_A`, `REA_B`, `REA_C`, `CVX_A`, `UNIT_THALF`).
-/

namespace THMT

open F1 F16 F18 HXRF

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The vector `Σ s_i r_i`. -/
noncomputable def comb (Q : CoxFactor) {n : ℕ} (r : Fin n → (Q.B →₀ ℝ)) (s : Fin n → ℝ) : Q.B →₀ ℝ := ∑ i, s i • r i

/-- The point `h⁻¹ Σ s_i r_i`, written as a function (the space that carries the topology). -/
noncomputable def ptc (Q : CoxFactor) (h : Q.G) {n : ℕ} (r : Fin n → (Q.B →₀ ℝ)) (s : Fin n → ℝ) : Q.B → ℝ := ⇑(grp Q h⁻¹ (comb Q r s))

/-- `K_A = h⁻¹ C`: the points `h⁻¹ Σ s_i r_i` with all `s_i ≥ 0`. -/
def KA (Q : CoxFactor) (h : Q.G) {n : ℕ} (r : Fin n → (Q.B →₀ ℝ)) : Set (Q.B → ℝ) := {y | ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i) ∧ y = ptc Q h r s}

/-- A CHART with the rays `r_1, ..., r_n` and the chart map `h⁻¹`: `q_J = 0`, `g0` elliptic, `h` fixes `q`; the rays are linearly independent vectors of
`E = Fix(-g0)` with `h⁻¹ r_i` in `D_q` and in `C_0`; and a cell realised at `h` with a relative interior point in the cone of the rays lies in that cone. -/
def IsChart (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (g0 h : Q.G) {n : ℕ} (r : Fin n → (Q.B →₀ ℝ)) : Prop :=
  FRC.QJ0 Q F q ∧ FRC.Ell Q q g0 ∧ grp Q h q = q ∧ LinearIndependent ℝ r ∧
    (∀ i, grp Q g0 (r i) = -r i ∧ grp Q h⁻¹ (r i) ∈ RSD.Dq Q F q ∧ grp Q h⁻¹ (r i) ∈ FRC.C0v Q F) ∧
    ∀ T, RealCell Q F q g0 h T → ∀ k : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ T, 0 < k a) →
      (∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i) ∧ ∑ a ∈ T, k a • grp Q h (Mv Q F a) = comb Q r s) →
        ∀ a ∈ T, ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i) ∧ grp Q h (Mv Q F a) = comb Q r s

/-- `S` is the CELL of `T` in the coordinates of the chart: `T` is realised at `h`, the vectors of `S` have coordinates `≥ 0`, and they are the coordinate vectors
of the `h M_a`, `a ∈ T`. -/
def IsCell (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (g0 h : Q.G) {n : ℕ} (r : Fin n → (Q.B →₀ ℝ)) (S : Finset (Fin n → ℝ))
    (T : Finset (Q.B →₀ ℝ)) : Prop :=
  RealCell Q F q g0 h T ∧ (∀ s ∈ S, ∀ i, 0 ≤ s i) ∧ comb Q r '' (S : Set (Fin n → ℝ)) = (fun a => grp Q h (Mv Q F a)) '' (T : Set (Q.B →₀ ℝ))

open Classical in
/-- The walls of the chart: the coordinate forms. -/
noncomputable def walls (n : ℕ) : Finset ((Fin n → ℝ) →ₗ[ℝ] ℝ) := Finset.univ.image fun i => LinearMap.proj i

end THMT

namespace TPIECE

open F1 F16 F18 HXRF THMT

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Let `Kc` be the set of all cells of a chart and `S0` the cell of a new `T0`; `N(q)` is not empty. There are finitely many linear forms `Ls` such that
`X = {s ≥ 0, l(s) > 0 for l ∈ Ls}` has the properties: (1) `Kc`, the walls, any set of descent walls and `Ls` are a setting of the base-point step;
(2) `S0` is a cell of `X`; (3) the cells of `X` are new; (4) a new face of a cell of `X` is a cell of `X`; (5) `X` is, in coordinates, the connected component of the new
points of `K_A` that contains the relative interior of `S0`. -/
def PIECE : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (g0 h : Q.G) (n : ℕ) (r : Fin n → (Q.B →₀ ℝ)), IsChart Q F q g0 h r → (HXU06.Nq Q q).Nonempty →
    ∀ Kc : Finset (Finset (Fin n → ℝ)), (∀ S, S ∈ Kc ↔ ∃ T, IsCell Q F q g0 h r S T) →
      ∀ S0 T0, IsCell Q F q g0 h r S0 T0 → REA.NewT Q q T0 →
        ∃ Ls : Finset ((Fin n → ℝ) →ₗ[ℝ] ℝ),
          (∀ Ds ⊆ walls n, BASEPT.Setting Kc (walls n) Ds Ls) ∧ BASEPT.CellX Kc (walls n) Ls S0 ∧
          (∀ S T, IsCell Q F q g0 h r S T → BASEPT.CellX Kc (walls n) Ls S → REA.NewT Q q T) ∧
          (∀ S' S T, BASEPT.CellX Kc (walls n) Ls S' → S ⊆ S' → IsCell Q F q g0 h r S T → REA.NewT Q q T → BASEPT.CellX Kc (walls n) Ls S) ∧
          ∀ s0 ∈ BASEPT.RelInt S0, BASEPT.Xset (walls n) Ls =
            {s | (∀ i, 0 ≤ s i) ∧ ptc Q h r s ∈ connectedComponentIn (REA.NewIn Q F q (KA Q h r)) (ptc Q h r s0)}

def UNIT_TPIECE : Prop :=
  WAL.WAL_A → FRC.FRC_A → FRC.FRC_B → REA.REA_A → REA.REA_B → REA.REA_C → CVX.CVX_A → THALF.UNIT_THALF.{0} → PIECE

end TPIECE

namespace HXTPIECEAux

open F1 F16 F18 HXRF THMT BASEPT

open scoped BigOperators

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section Sums

variable {E D : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup D] [Module ℝ D]

theorem relInt_image_iff {ι : Type*} [DecidableEq E] (T : Finset ι) (f : ι → E) (v : E) :
    v ∈ RelInt (T.image f) ↔ ∃ k : ι → ℝ, (∀ i ∈ T, 0 < k i) ∧ v = ∑ i ∈ T, k i • f i := by
  classical
  let B (e : E) := T.filter (fun i => f i = e)
  have bn {e} (he : e ∈ T.image f) : (B e).Nonempty := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun i => c (f i) / ((B (f i)).card : ℝ), fun i hi =>
      div_pos (hc _ (Finset.mem_image_of_mem _ hi))
        (Nat.cast_pos.mpr (Finset.card_pos.mpr (bn (Finset.mem_image_of_mem _ hi)))), ?_⟩
    rw [Finset.sum_comp (s := T) (fun e => (c e / ((B e).card : ℝ)) • e) f]
    apply Finset.sum_congr rfl
    intro e he
    change c e • e = (B e).card • ((c e / ((B e).card : ℝ)) • e)
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp [Nat.ne_of_gt (Finset.card_pos.mpr (bn he))]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun e => ∑ i ∈ B e, c i, fun e he => Finset.sum_pos
      (fun i hi => hc i (Finset.mem_filter.mp hi).1) (bn he), ?_⟩
    symm
    calc
      _ = ∑ e ∈ T.image f, ∑ i ∈ B e, c i • f i := by
        apply Finset.sum_congr rfl
        intro e he
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      _ = _ := Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem f hi) _

theorem relInt_map [DecidableEq D] (L : E →ₗ[ℝ] D) (S : Finset E) :
    L '' RelInt S = RelInt (S.image L) := by
  ext y
  rw [relInt_image_iff]
  constructor
  · rintro ⟨x, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, by simp⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨_, ⟨k, hk, rfl⟩, by simp⟩

theorem relInt_nonempty (S : Finset E) : (RelInt S).Nonempty :=
  ⟨_, fun _ => 1, fun _ _ => one_pos, rfl⟩

theorem convex_relInt (S : Finset E) : Convex ℝ (RelInt S) := by
  rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ a b ha hb hab
  refine ⟨fun e => a * c e + b * d e, fun e he => ?_, ?_⟩
  · rcases lt_or_eq_of_le ha with h|rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos h (hc _ he)) (mul_nonneg hb (hd _ he).le)
    · simpa [show b = 1 by linarith] using hd e he
  · simp [Finset.smul_sum, add_smul, Finset.sum_add_distrib, smul_smul]

theorem relInt_nonneg {n : ℕ} {S : Finset (Fin n → ℝ)} (h : ∀ s ∈ S, ∀ i, 0 ≤ s i)
    {s} (hs : s ∈ RelInt S) : ∀ i, 0 ≤ s i := by
  obtain ⟨c, hc, rfl⟩ := hs
  intro i
  simpa [Finset.sum_apply] using Finset.sum_nonneg
    (s := S) (fun e he => mul_nonneg (hc e he).le (h e he i))

end Sums

section Chart

variable {Q : CoxFactor} {F : Refl} {q : Q.B →₀ ℝ} {g0 h : Q.G} {n : ℕ}
  {r : Fin n → (Q.B →₀ ℝ)} {S S' : Finset (Fin n → ℝ)} {T : Finset (Q.B →₀ ℝ)}

noncomputable abbrev chartVec (Q : CoxFactor) (h : Q.G) {n : ℕ} (r : Fin n → (Q.B →₀ ℝ)) :=
  (grp Q h⁻¹).comp (Fintype.linearCombination ℝ r)

noncomputable abbrev chartPt (Q : CoxFactor) (h : Q.G) {n : ℕ} (r : Fin n → (Q.B →₀ ℝ)) :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).toLinearMap.comp (chartVec Q h r)

theorem vec_inj (hr : LinearIndependent ℝ r) : Function.Injective (chartVec Q h r) :=
  (HXU06.U06sAux.grp_injective Q h⁻¹).comp hr.fintypeLinearCombination_injective

theorem cell_image (hc : IsCell Q F q g0 h r S T) :
    chartVec Q h r '' (S : Set _) = Mv Q F '' (T : Set _) := by
  have eq := congrArg (Set.image (grp Q h⁻¹)) hc.2.2
  change (fun x => grp Q h⁻¹ (comb Q r x)) '' (S : Set _) = _
  simpa only [Set.image_image, Function.comp_def,
    show ∀ x, grp Q h⁻¹ (grp Q h x) = x from fun x => by
      simpa using grp_inv_apply Q h⁻¹ x] using eq

theorem cell_relInt (hc : IsCell Q F q g0 h r S T) (hr : LinearIndependent ℝ r) (s : Fin n → ℝ) :
    s ∈ RelInt S ↔ ∃ k : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ T, 0 < k a) ∧
      chartVec Q h r s = ∑ a ∈ T, k a • Mv Q F a := by
  classical
  have hi : S.image (chartVec Q h r) = T.image (Mv Q F) := by
    apply Finset.coe_injective
    simpa only [Finset.coe_image] using cell_image hc
  rw [← relInt_image_iff, ← hi, ← relInt_map]
  exact ((vec_inj hr).mem_set_image).symm

theorem point_face (hf : FRC.FRC_A) (hc : IsCell Q F q g0 h r S T) (hr : LinearIndependent ℝ r)
    {s} (hs : s ∈ RelInt S) : FRC.Cell Q F T (chartVec Q h r s) := by
  obtain ⟨k,hk,he⟩ := (cell_relInt hc hr s).mp hs
  rw [he]
  exact ((hf Q F).2 T hc.1.2.1 k hk).2

theorem face_new_iff (hw : WAL.WAL_A) {v} (hc : FRC.Cell Q F T v) :
    REA.NewT Q q T ↔ ⇑v ∉ HXU06.ZN Q (HXU06.Nq Q q) := by
  obtain ⟨om,k,hk,rfl⟩ := hc
  have key (g) (hg : g ∈ HXU06.Nq Q q) :
      FRC.PerpT Q T g ↔ WAL.pt Q T k ∈ HXU06.SigmaT Q g := by
    have hp : IsPosRoot Q g := hg.1
    rw [(hw Q F g hp).1]
    exact (hw Q F g hp).2 T om.1 k hk
  exact ⟨fun hn ⟨g,hg,hs⟩ => hn g hg ((key g hg).2 hs),
    fun hn g hg hh => hn ⟨g,hg,(key g hg).1 hh⟩⟩

theorem ambient_forms (hw : WAL.WAL_A) (hv : CVX.CVX_A) (half : THALF.UNIT_THALF.{0})
    (y : Q.B → ℝ) (hy : y ∉ HXU06.ZN Q (HXU06.Nq Q q)) :
    ∃ A : Finset ((Q.B → ℝ) →ₗ[ℝ] ℝ),
      connectedComponentIn (HXU06.ZN Q (HXU06.Nq Q q))ᶜ y = {x | ∀ l ∈ A, 0 < l x} := by
  classical
  let Z := HXU06.ZN Q (HXU06.Nq Q q)
  have hf : (HXU06.Nq Q q).Finite :=
    (F26.Glue.positiveRoots_finite Q.cs).subset fun _ hg => hg.1
  let A := hf.toFinset.image (HXU06.rootForm Q)
  have closed : IsClosed Z := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    exact ⟨_, connectedComponentIn_subset Zᶜ x, (hv Q q x hx).1, mem_connectedComponentIn hx⟩
  obtain ⟨L,_,eq⟩ := half _ A Z (by
    intro l hl
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hl
    have hneg := (hf.mem_toFinset.mp hg : g ∈ HXU06.Nq Q q).2
    intro hz
    have he := DFunLike.congr_fun hz (⇑q)
    change HXU06.gf Q g ((Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm
      ((Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B) q)) = 0 at he
    rw [LinearEquiv.symm_apply_apply] at he
    exact hneg.ne he) closed (by
      rintro x ⟨g,hg,hx⟩
      refine ⟨_, Finset.mem_image_of_mem _ (hf.mem_toFinset.mpr hg), ?_⟩
      rw [(hw Q .S g hg.1).1] at hx
      exact hx.1) y hy (hv Q q y hy).2
  exact ⟨L,eq⟩

theorem restrict_cell (hc : IsCell Q F q g0 h r S T) (inc : S' ⊆ S) :
    ∃ T', IsCell Q F q g0 h r S' T' := by
  classical
  let P (a : Q.B →₀ ℝ) := grp Q h (Mv Q F a) ∈ comb Q r '' (S' : Set _)
  let T' := T.filter P
  have memT {a} : a ∈ T' ↔ a ∈ T ∧ P a := Finset.mem_filter
  have act (a : Q.B →₀ ℝ) : grp Q (HXU06.cK Q F) a = cKb Q F a := by cases F <;> rfl
  have same (a) : Mv Q F (cKb Q F a) = Mv Q F a := by
    simp only [Mv, U09b2Aux.k_twice, add_comm (lam Q (cKb Q F a))]
  obtain ⟨hq, ⟨hg, hp, hi⟩, hreal⟩ := hc.1
  have stable {a} (ha : a ∈ T) : cKb Q F a ∈ T := by
    rw [← hi, ← act]
    exact Finset.mem_image_of_mem _ ha
  have step {a} (ha : a ∈ T') : cKb Q F a ∈ T' := by
    obtain ⟨ha,hp'⟩ := memT.mp ha
    exact memT.mpr ⟨stable ha, by simpa only [P, same] using hp'⟩
  refine ⟨T', ⟨hq, ⟨(gammaC_isComplex Q.cs Q.chi).2 T hg T' (Finset.filter_subset ..),
    fun a ha => hp a (memT.mp ha).1, ?_⟩, fun a ha => hreal a (memT.mp ha).1⟩,
    fun s hs => hc.2.1 s (inc hs), ?_⟩
  · ext a
    constructor
    · rintro ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      rw [act]
      exact step hb
    · intro ha
      exact Finset.mem_image.mpr ⟨_, step ha, (act _).trans (U09b2Aux.k_twice Q F a)⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨s,hs,rfl⟩
      have hm : comb Q r s ∈ (fun a => grp Q h (Mv Q F a)) '' (T : Set _) :=
        hc.2.2 ▸ Set.mem_image_of_mem _ (inc hs)
      obtain ⟨a,ha,he⟩ := hm
      exact ⟨a, memT.mpr ⟨ha,s,hs,he.symm⟩,he⟩
    · rintro _ ⟨a,ha,rfl⟩
      exact (memT.mp ha).2

theorem cone_complex (hf : FRC.FRC_A) (hl : REA.REA_C) (hr : LinearIndependent ℝ r)
    {K : Finset (Finset (Fin n → ℝ))}
    (hK : ∀ S, S ∈ K ↔ ∃ T, IsCell Q F q g0 h r S T) : IsConeComplex K := by
  constructor
  · intro S hS S' inc
    obtain ⟨T,hc⟩ := (hK S).mp hS
    exact (hK S').mpr (restrict_cell hc inc)
  constructor
  · intro S hS
    obtain ⟨T,hc⟩ := (hK S).mp hS
    have li := (hl Q F T hc.1.2.1).2
    rw [← cell_image hc] at li
    exact LinearIndependent.of_comp (chartVec Q h r) (li.comp_of_image (vec_inj hr).injOn)
  · rintro S hS S' hS' ⟨s,hs,hs'⟩
    obtain ⟨T,hc⟩ := (hK S).mp hS
    obtain ⟨T',hc'⟩ := (hK S').mp hS'
    have f := point_face hf hc hr hs
    have f' := point_face hf hc' hr hs'
    obtain ⟨k,hk,he⟩ := (cell_relInt hc hr s).mp hs
    have c0 := ((hf Q F).2 T hc.1.2.1 k hk).1
    rw [← he] at c0
    obtain rfl := ((hf Q F).1 _ c0).1.unique f f'
    exact Finset.coe_injective ((vec_inj hr).image_injective ((cell_image hc).trans (cell_image hc').symm))

theorem cell_of_realised (hf : FRC.FRC_A) (hc : IsChart Q F q g0 h r) {s : Fin n → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hv : chartVec Q h r s ∈ FRC.C0v Q F)
    (hfT : FRC.Cell Q F T (chartVec Q h r s)) (ht : FRC.RealAt Q F (h⁻¹ * g0 * h) T) :
    ∃ S, IsCell Q F q g0 h r S T ∧ s ∈ RelInt S := by
  classical
  obtain ⟨_,_,hq,hr,_,lift⟩ := hc
  obtain ⟨k,hk,he⟩ := (((hf Q F).1 _ hv).2 T hfT).1
  have realC : RealCell Q F q g0 h T := ⟨hq,hfT.1,ht⟩
  have eq := congrArg (grp Q h) he
  change grp Q h (grp Q h⁻¹ (comb Q r s)) = _ at eq
  rw [grp_inv_apply, map_sum] at eq
  simp only [map_smul] at eq
  have hex := lift T realC k hk ⟨s,hs,eq.symm⟩
  let f (a : Q.B →₀ ℝ) := if ha : a ∈ T then (hex a ha).choose else 0
  have spec (a) (ha : a ∈ T) : (∀ i, 0 ≤ f a i) ∧ grp Q h (Mv Q F a) = comb Q r (f a) := by
    simpa only [f,dite_eq_left ha] using (hex a ha).choose_spec
  let S := T.image f
  have cell : IsCell Q F q g0 h r S T := by
    refine ⟨realC, ?_, ?_⟩
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      exact (spec a ha).1
    · change comb Q r '' ((T.image f : Finset _) : Set _) = _
      rw [Finset.coe_image, Set.image_image]
      exact Set.image_congr fun a ha => (spec a ha).2.symm
  exact ⟨S,cell,(cell_relInt cell hr s).mpr ⟨k,hk,he⟩⟩

theorem ell_conj (hg : FRC.Ell Q q g0) (hh : grp Q h q = q) :
    FRC.Ell Q q (h⁻¹ * g0 * h) := by
  have inv (w : Q.G) (a b : Q.B →₀ ℝ) : bf Q (grp Q w a) (grp Q w b) = bf Q a b :=
    U07Aux.form_invariant Q w a b
  have cancel (v) : grp Q h⁻¹ (grp Q h v) = v := by simpa using grp_inv_apply Q h⁻¹ v
  have hi : grp Q h⁻¹ q = q := by simpa only [hh] using cancel q
  have maps {w : Q.G} (hw : grp Q w q = q) {a} (ha : a ∈ RSD.PhiG Q q) :
      grp Q w a ∈ RSD.PhiG Q q := by
    refine ⟨HXU06.U06sAux.grp_mem_roots Q w ha.1, ?_⟩
    simpa only [hw, ha.2] using inv w a q
  intro x
  rw [HXU06.U06sAux.grp_mul_apply, HXU06.U06sAux.grp_mul_apply]
  constructor
  · intro hfix a ha
    have e := congrArg (grp Q h) hfix
    rw [grp_inv_apply] at e
    exact (inv h a x).symm.trans ((hg _).mp e _ (maps hh ha))
  · intro orth
    apply (HXU06.U06sAux.grp_injective Q h)
    rw [grp_inv_apply]
    apply (hg _).mpr
    intro a ha
    have z := orth _ (maps hi ha)
    simpa only [grp_inv_apply, z] using inv h (grp Q h⁻¹ a) x

theorem chart_domain (hc : IsChart Q F q g0 h r) :
    ∀ v : Q.B →₀ ℝ, ⇑v ∈ KA Q h r →
      v ∈ RSD.Dq Q F q ∧ v ∈ FRC.C0v Q F ∧ grp Q (h⁻¹ * g0 * h) v = -v := by
  classical
  rintro v ⟨s, hs, he⟩
  have ev : v = grp Q h⁻¹ (comb Q r s) := DFunLike.coe_injective he
  subst v
  obtain ⟨_,_,_,_,rays,_⟩ := hc
  have expand : grp Q h⁻¹ (comb Q r s) = ∑ i, s i • grp Q h⁻¹ (r i) := by
    simp [comb]
  constructor
  · rw [expand]
    constructor
    · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (rays i).2.1.1
    · intro g hg hp
      change (RSIDE.InInv Q _ g → epsJ F * (HXU06.gf Q g) _ ≤ 0) ∧
        (¬ RSIDE.InInv Q _ g → 0 ≤ epsJ F * (HXU06.gf Q g) _)
      simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
      constructor
      · intro ha
        apply Finset.sum_nonpos
        intro i _
        rw [mul_left_comm]
        exact mul_nonpos_of_nonneg_of_nonpos (hs i) (((rays i).2.1.2 g hg hp).1 ha)
      · intro ha
        apply Finset.sum_nonneg
        intro i _
        rw [mul_left_comm]
        exact mul_nonneg (hs i) (((rays i).2.1.2 g hg hp).2 ha)
  constructor
  · choose x hpos hsupp heq using fun i => (rays i).2.2
    refine ⟨fun j => ∑ i, s i * x i j, fun j => Finset.sum_nonneg
      (fun i _ => mul_nonneg (hs i) (hpos i j)), fun j hj => by simp [hsupp _ j hj], ?_⟩
    rw [expand]
    calc
      _ = ∑ i, (epsJ F / 2) • ∑ j, (s i * x i j) • simpleRoot j := by
        apply Finset.sum_congr rfl
        intro i _
        rw [heq i, smul_comm (s i), Finset.smul_sum]
        simp only [smul_smul]
      _ = _ := by rw [← Finset.smul_sum, Finset.sum_comm]; simp_rw [Finset.sum_smul]
  · rw [HXU06.U06sAux.grp_mul_apply, HXU06.U06sAux.grp_mul_apply, grp_inv_apply,
      ← map_neg]
    congr 1
    simp [comb, fun i => (rays i).1, Finset.sum_neg_distrib]

theorem newIn_eq (hc : IsChart Q F q g0 h r) (hw : WAL.WAL_A) (hf : FRC.FRC_A) :
    REA.NewIn Q F q (KA Q h r) = KA Q h r ∩ (HXU06.ZN Q (HXU06.Nq Q q))ᶜ := by
  ext y
  constructor
  · rintro ⟨hy,hn⟩
    obtain ⟨s,hs,rfl⟩ := hy
    have hk : ptc Q h r s ∈ KA Q h r := ⟨s,hs,rfl⟩
    have dc := chart_domain hc (chartVec Q h r s) hk
    obtain ⟨T,hT,_⟩ := ((hf Q F).1 _ dc.2.1).1
    exact ⟨hk,(face_new_iff hw hT).mp (hn _ T rfl hT)⟩
  · rintro ⟨hy,hn⟩
    refine ⟨hy,?_⟩
    rintro v T rfl hT
    exact (face_new_iff hw hT).mpr hn

theorem convex_KA : Convex ℝ (KA Q h r) := by
  have eq : KA Q h r = chartPt Q h r '' (Set.Ici (0 : Fin n → ℝ)) := by
    ext y
    exact ⟨fun ⟨s,hs,he⟩ => ⟨s,hs,he.symm⟩, fun ⟨s,hs,he⟩ => ⟨s,hs,he.symm⟩⟩
  rw [eq]
  exact (convex_Ici _).linear_image _

theorem component_inter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K U : Set E} {x : E} (hK : Convex ℝ K) (hx : x ∈ K ∩ U)
    (hc : Convex ℝ (connectedComponentIn U x)) :
    connectedComponentIn (K ∩ U) x = K ∩ connectedComponentIn U x := by
  apply Set.Subset.antisymm
  · intro y hy
    exact ⟨(connectedComponentIn_subset _ _ hy).1, connectedComponentIn_mono x Set.inter_subset_right hy⟩
  · exact (hK.inter hc).isPreconnected.subset_connectedComponentIn
      ⟨hx.1, mem_connectedComponentIn hx.2⟩ (Set.inter_subset_inter_right _ (connectedComponentIn_subset U x))

open Classical in
theorem xset_pullback (A : Finset ((Q.B → ℝ) →ₗ[ℝ] ℝ)) (s : Fin n → ℝ) :
    s ∈ Xset (walls n) (A.image (fun l => l.comp (chartPt Q h r))) ↔
      (∀ i, 0 ≤ s i) ∧ ∀ l ∈ A, 0 < l (ptc Q h r s) := by
  classical
  change _ ↔ (∀ i, 0 ≤ s i) ∧ ∀ l ∈ A, 0 < l (chartPt Q h r s)
  simp [Xset, walls]

end Chart

theorem segment_relInt_face {E : Type*} [AddCommGroup E] [Module ℝ E] {S S' : Finset E}
    (inc : S ⊆ S') {x y : E} (hx : x ∈ RelInt S) (hy : y ∈ RelInt S') :
    segment ℝ x y ⊆ insert x (RelInt S') := by
  classical
  rintro z ⟨a,b,ha,hb,hab,rfl⟩
  rcases eq_or_lt_of_le hb with h|hb
  · simp [← h, show a = 1 by linarith]
  right
  obtain ⟨c,hc,hx⟩ := hx
  obtain ⟨d,hd,hy⟩ := hy
  let k (e : E) := if e ∈ S then c e else 0
  have eq : x = ∑ e ∈ S', k e • e := calc
    x = ∑ e ∈ S, k e • e := hx.trans (Finset.sum_congr rfl (fun e he => by simp [k,he]))
    _ = _ := Finset.sum_subset inc (fun e _ he => by simp [k,he])
  refine ⟨fun e => a * k e + b * d e, fun e he => ?_, ?_⟩
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (by
      by_cases hh : e ∈ S
      · simpa [k,hh] using (hc e hh).le
      · simp [k,hh])) (mul_pos hb (hd e he))
  · rw [eq,hy]
    simp [Finset.smul_sum, add_smul, Finset.sum_add_distrib, smul_smul]

theorem absorb {E : Type*} [TopologicalSpace E] {U D : Set E} {x y : E}
    (hD : IsPreconnected D) (sub : D ⊆ U) (hy : y ∈ D)
    (hit : y ∈ connectedComponentIn U x) : D ⊆ connectedComponentIn U x := by
  rw [connectedComponentIn_eq hit]
  exact hD.subset_connectedComponentIn hy sub

theorem piece (hw : WAL.WAL_A) (hf : FRC.FRC_A) (realise : REA.REA_A)
    (hli : REA.REA_C) (hv : CVX.CVX_A) (half : THALF.UNIT_THALF.{0}) : TPIECE.PIECE := by
  classical
  intro Q F q g0 h n r hc _ K hK S0 T0 hc0 hn0
  let P := chartPt Q h r
  let Z := HXU06.ZN Q (HXU06.Nq Q q)
  let NK := REA.NewIn Q F q (KA Q h r)
  have hNK : NK = KA Q h r ∩ Zᶜ := newIn_eq hc hw hf
  have hr := hc.2.2.2.1
  obtain ⟨s0,hs0⟩ := relInt_nonempty S0
  have start := point_face hf hc0 hr hs0
  have good {S T} (hS : IsCell Q F q g0 h r S T) {s} (hs : s ∈ RelInt S) :
      REA.NewT Q q T ↔ P s ∈ Zᶜ := face_new_iff hw (point_face hf hS hr hs)
  have h0 : P s0 ∉ Z := (good hc0 hs0).mp hn0
  let Y := connectedComponentIn Zᶜ (P s0)
  have ysub : Y ⊆ Zᶜ := connectedComponentIn_subset _ _
  have ka0 : P s0 ∈ KA Q h r := ⟨s0, relInt_nonneg hc0.2.1 hs0, rfl⟩
  have component : connectedComponentIn NK (P s0) = KA Q h r ∩ Y := by
    rw [hNK]
    exact component_inter convex_KA ⟨ka0,h0⟩ (hv Q q _ h0).2
  obtain ⟨A,hA⟩ := ambient_forms hw hv half (P s0) h0
  let L := A.image (fun l => l.comp P)
  let X := Xset (walls n) L
  have memX (s) : s ∈ X ↔ (∀ i, 0 ≤ s i) ∧ P s ∈ Y := by
    rw [show Y = {y | ∀ l ∈ A, 0 < l y} from hA]
    exact xset_pullback A s
  have startX : s0 ∈ X := (memX _).mpr ⟨relInt_nonneg hc0.2.1 hs0,mem_connectedComponentIn h0⟩
  have saturate {S T} (hS : IsCell Q F q g0 h r S T) {s}
      (hs : s ∈ RelInt S) (hx : s ∈ X) : RelInt S ⊆ X := by
    have meet := ((memX s).mp hx).2
    have hn := (good hS hs).mpr (ysub meet)
    have sub : P '' RelInt S ⊆ Zᶜ := by
      rintro _ ⟨z,hz,rfl⟩
      exact (good hS hz).mp hn
    have inside := absorb ((convex_relInt S).linear_image P).isPreconnected sub
      (Set.mem_image_of_mem P hs) meet
    intro z hz
    exact (memX z).mpr ⟨relInt_nonneg hS.2.1 hz,inside (Set.mem_image_of_mem P hz)⟩
  have sat0 := saturate hc0 hs0 startX
  have nk0 : P s0 ∈ NK := hNK ▸ ⟨ka0,h0⟩
  refine ⟨L, ?_, ⟨(hK _).mpr ⟨T0,hc0⟩,sat0⟩, ?_, ?_, ?_⟩
  · intro Ds hD
    refine ⟨cone_complex hf hli hr hK,hD,?_,?_⟩
    · rintro S hS ⟨s,hs,hx⟩
      obtain ⟨T,hT⟩ := (hK S).mp hS
      exact saturate hT hs hx
    · intro s hx
      obtain ⟨hs,hy⟩ := (memX s).mp hx
      have ka : P s ∈ KA Q h r := ⟨s,hs,rfl⟩
      have dc := chart_domain hc (chartVec Q h r s) ka
      obtain ⟨T,hT,_⟩ := ((hf Q F).1 _ dc.2.1).1
      have cc : P s ∈ connectedComponentIn NK (P s0) := component ▸ ⟨ka,hy⟩
      have ht := realise Q F q _ hc.1 (ell_conj hc.2.1 hc.2.2.1) _ (chart_domain hc)
        (P s0) nk0 _ T0 rfl start hc0.1.2.2 (P s) cc _ T rfl hT
      obtain ⟨S,hS,hz⟩ := cell_of_realised hf hc hs dc.2.1 hT ht
      exact ⟨S,(hK S).mpr ⟨T,hS⟩,hz⟩
  · intro S T hS cell
    obtain ⟨s,hs⟩ := relInt_nonempty S
    exact (good hS hs).mpr (ysub ((memX s).mp (cell.2 hs)).2)
  · intro S' S T cell inc hS hn
    refine ⟨(hK S).mpr ⟨T,hS⟩,?_⟩
    intro s hs
    obtain ⟨t,ht⟩ := relInt_nonempty S'
    have meet := ((memX t).mp (cell.2 ht)).2
    have sub : P '' segment ℝ s t ⊆ Zᶜ := by
      rintro _ ⟨z,hz,rfl⟩
      rcases segment_relInt_face inc hs ht hz with he|he
      · subst z
        exact (good hS hs).mp hn
      · exact ysub ((memX z).mp (cell.2 he)).2
    have inside := absorb ((convex_segment s t).linear_image P).isPreconnected sub
      (Set.mem_image_of_mem P (right_mem_segment ℝ s t)) meet
    exact (memX _).mpr ⟨relInt_nonneg hS.2.1 hs,inside (Set.mem_image_of_mem P (left_mem_segment ℝ s t))⟩
  · intro s hs
    have sx := (memX s).mp (sat0 hs)
    have ka : P s ∈ KA Q h r := ⟨s,sx.1,rfl⟩
    have cc : P s ∈ connectedComponentIn NK (P s0) := component ▸ ⟨ka,sx.2⟩
    change X = {t | (∀ i, 0 ≤ t i) ∧ P t ∈ connectedComponentIn NK (P s)}
    rw [← connectedComponentIn_eq cc, component]
    ext t
    exact (memX t).trans ⟨fun ⟨hn,hy⟩ => ⟨hn,⟨t,hn,rfl⟩,hy⟩,
      fun ⟨hn,_,hy⟩ => ⟨hn,hy⟩⟩

end HXTPIECEAux

theorem TPIECE.unitProof_TPIECE : TPIECE.UNIT_TPIECE := by
  intro walls faces _ real _ simplicial convex half
  exact HXTPIECEAux.piece walls faces real simplicial convex half
