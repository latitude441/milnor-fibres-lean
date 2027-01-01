/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PureMinusOneParts.Part2
public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step18.OptApi
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step16.Opt
public import Library.ParkingComplex.Step1.Sphere
public import Library.ParkingComplex.Step50.Faith
public import Library.ParkingComplex.Step50.Schur
public import Library.ParkingComplex.Step50.LemmaD
public import Library.ParkingComplex.Step16.MainOpt
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step18.MainOpt
public import Library.ParkingComplex.Step43.Main
public import Library.ParkingComplex.Step53.Shared
public import Library.ParkingComplex.Step61.RankApi
public import Library.MilnorBase.RootSystem.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step53.PresApi
public import Library.ParkingComplex.Step43.Shared
public import Library.ParkingComplex.Step43.Atom
public import Library.ParkingComplex.Step43.LinkOrbit
public import Library.ParkingComplex.Step18.JoinApi
public import Library.ParkingComplex.Step43.Transport
public import Library.ParkingComplex.Step44.MainOpt
public import Library.ParkingComplex.Step49.Main
public import Library.ParkingComplex.Step49.MainOpt
public import Library.ParkingComplex.Step58.Main
public import Library.ParkingComplex.Step53.EmbApi
public import Library.ParkingComplex.Step52.Shared
public import Library.ParkingComplex.Step60.Main
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Library.ParkingComplex.Step6.Main
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Library.ParkingComplex.Step2.Main
public import Library.ParkingComplex.Step5.CC
public import Library.ParkingComplex.Step5.Cone
public import Library.ParkingComplex.Step5.Defs
public import Library.ParkingComplex.Step1.Main
public import Mathlib.Tactic.Abel
public import Library.ParkingComplex.Step5.Cor
public import Library.ParkingComplex.Step58.MainOpt
public import Library.ParkingComplex.Step25.Dom
public import Library.ParkingComplex.Step25.PFD
public import Library.ParkingComplex.Step47.MainOpt
public import Library.ParkingComplex.Step32.Main
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Convex.Basic
public import Library.ParkingComplex.Step60.Rot
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Convex.Topology
public import Library.ParkingComplex.Step11.Main
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Tactic
public import Library.ParkingComplex.Step9.Main
public import Library.ParkingComplex.Step20.Main
public import Library.ParkingComplex.Step26.Main
public import Library.MilnorBase.RootSystem.FormB
public import Library.ParkingComplex.Step10.Glueing
public import Library.ParkingComplex.Step11.Iso
public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Library.ParkingComplex.Step6.Basic
public import Library.ParkingComplex.Step7.Basic
public import Library.ParkingComplex.Step10.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Library.ParkingComplex.Step6.LesMaps
public import Library.ParkingComplex.Step6.LesExact
public import Library.ParkingComplex.Step6.RelChain
public import Library.ParkingComplex.Step7.Defs
public import Library.ParkingComplex.Step2.CsContract
public import Library.ParkingComplex.Step10.Main
public import Library.ParkingComplex.Step2.Basic
public import Library.ParkingComplex.Step11.Basic
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step10.PureConn
public import Library.ParkingComplex.Step10.Stellar
public import Library.ParkingComplex.Step16.CpfApi
public import Library.ParkingComplex.Step16.OrbitApi
public import Library.ParkingComplex.Step39.Basic
public import Library.ParkingComplex.Step39.Shared
public import Library.ParkingComplex.Step39.SxSign
public import Library.ParkingComplex.Step24.Glue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Library.MilnorBase.CoxeterGroups.GeometricRepresentation
public import Library.ParkingComplex.Step72.Main
public import Library.ParkingComplex.Step73.Main
public import Library.ParkingComplex.Step73.RootApi
public import Library.ParkingComplex.Step73.Bridge
public import Library.MilnorBase.RootSystem.PositiveDefinite

@[expose] public section
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
namespace HXRF

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U22tAux

section Charts

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B)
  (tb : Q.G → ℕ) (b z : Q.G)

theorem parabolic_fixes {y : Q.B →₀ ℝ} (hy : ∀ i ∈ L, grp Q (Q.cs.simple i) y = y)
    {g : Q.G} (hg : g ∈ F16.parabolic Q.cs ↑L) : grp Q g y = y := by
  change g ∈ Subgroup.closure (Q.cs.simple '' (↑L : Set Q.B)) at hg
  induction hg using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i, hi, rfl⟩ := ha
    exact hy i hi
  | one => simp [grp]
  | mul a b _ _ ia ib =>
    change F16.CoxeterSystem.geometricRepresentation Q.cs (a * b) y = y
    rw [map_mul]
    change grp Q a (grp Q b y) = y
    rw [ib, ia]
  | inv a _ ia =>
    calc
      grp Q a⁻¹ y = grp Q a⁻¹ (grp Q a y) := congrArg (grp Q a⁻¹) ia.symm
      _ = grp Q (a⁻¹ * a) y := by simp only [grp, map_mul] <;> rfl
      _ = y := by simp [grp]

theorem neg_simple_ne_simple (i j : Q.B) : -simpleRoot i ≠ simpleRoot j := by
  intro h
  have hi := congrArg (fun a : Q.B →₀ ℝ => a i) h
  by_cases hij : i = j
  · subst j
    norm_num [simpleRoot] at hi
  · simp [simpleRoot, hij, Ne.symm hij] at hi

theorem fixed_N_label (k : Q.B) (hk : InJ Q F k) (x : CPFVtx Q.B) (hx : x.root = -simpleRoot k) :
    (pieceT Q (some F) u 1 x).root = x.root := by
  have hd : (dact (1 : Equiv.Perm Q.B) x).root = x.root := by
    change Finsupp.mapDomain id x.root = x.root
    simp
  cases F with
  | S =>
    change Sphi Q.chi (dact (1 : Equiv.Perm Q.B) x).root = x.root
    rw [hd, hx, Sphi, if_pos ⟨k, hk, rfl⟩]
  | SR =>
    change Sphi Q.chi (Rphi Q.chi (dact (1 : Equiv.Perm Q.B) x).root) = x.root
    have h₁ : ¬ ∃ i, Q.chi.colour i = false ∧ -simpleRoot k = simpleRoot i :=
      fun ⟨i, _, hi⟩ => neg_simple_ne_simple Q k i hi
    have h₂ : ¬ ∃ i, Q.chi.colour i = false ∧ simpleRoot k = -simpleRoot i :=
      fun ⟨i, _, hi⟩ => neg_simple_ne_simple Q i k hi.symm
    rw [hd, hx, Rphi, if_neg h₁, if_pos ⟨k, hk, rfl⟩, neg_neg, Sphi, if_neg h₂,
      if_pos ⟨k, hk, Or.inl rfl⟩]

noncomputable def complementWord : F16.Refl → Q.G
  | .S => Q.chi.prod false
  | .SR => Q.chi.prod false * Q.chi.prod true * Q.chi.prod false

theorem B_partner (x : CPFVtx Q.B) (hx : x ∈ verts (cpf Q.cs Q.chi))
    (hB : ¬ ∃ k, InJ Q F k ∧ x.root = -simpleRoot k) :
    let t := pieceT Q (some F) u 1 x
    t.pt = -grp Q u x.pt ∧ xv Q.chi t.root = -grp Q (complementWord Q F) (xv Q.chi x.root) := by
  classical
  have hid : dact (1 : Equiv.Perm Q.B) x = x := by cases x; simp [dact]
  have hy := F44.Vert.act_mem_verts Q.cs Q.chi u hx
  have ha := ((F44.Vert.mem_verts_cpf Q.cs Q.chi x).mp hx).1
  change (Fx Q.chi F (act Q.cs u (dact (1 : Equiv.Perm Q.B) x))).pt = _ ∧
    xv Q.chi (Fx Q.chi F (act Q.cs u (dact (1 : Equiv.Perm Q.B) x))).root = _
  rw [hid]
  cases F with
  | S =>
    change (Sx Q.chi _).pt = _ ∧ xv Q.chi (Sphi Q.chi x.root) = _
    have h₀ : ¬ ∃ i, Q.chi.colour i = false ∧ (act Q.cs u x).root = -simpleRoot i := hB
    have hτ : ¬ ∃ i, (F44.Bridge.to32 Q.chi).colour i ≠ true ∧ x.root = -F32.simpleRoot i := by
      rintro ⟨i,hi,he⟩
      exact hB ⟨i, by change Q.chi.colour i = false; simpa [F44.Bridge.to32] using hi, he⟩
    constructor
    · rw [F44.sx_eq Q.cs Q.chi _ hy, if_neg h₀] <;> rfl
    · rw [F44.Bridge.sphi_eq_tau Q.cs Q.chi, F32.tauC, if_neg hτ]
      exact (F44.Bridge.x_comm Q.cs Q.chi x.root).1
  | SR =>
    change (SRx Q.chi _).pt = _ ∧ xv Q.chi (Sphi Q.chi (Rphi Q.chi x.root)) = _
    have h₀ : ¬ ∃ i, Q.chi.colour i = true ∧ (act Q.cs u x).root = -simpleRoot i := hB
    constructor
    · rw [(F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) _ hy).2, if_neg h₀] <;> rfl
    · rw [F44.Vert.srphi_other Q.cs Q.chi ha hB]
      exact (F44.Bridge.x_comm Q.cs Q.chi x.root).2

noncomputable abbrev vec (g : Q.G) (x : Q.B →₀ ℝ) := grp Q g x

theorem vec_mul (g h : Q.G) (v : Q.B →₀ ℝ) :
    vec Q (g*h) v = vec Q g (vec Q h v) :=
  F16.Glue.geometricRepresentation_mul_apply Q.cs g h v

theorem vec_inv (g : Q.G) (v : Q.B →₀ ℝ) : vec Q g⁻¹ (vec Q g v) = v :=
  F16.Glue.geometricRepresentation_inv_apply_apply Q.cs g v

theorem fixed_conj (g w : Q.G) (x : Q.B →₀ ℝ) :
    vec Q (w⁻¹*g*w) x = x ↔ vec Q g (vec Q w x) = vec Q w x := by
  rw [mul_assoc,vec_mul,vec_mul]
  constructor
  · intro h
    calc
      vec Q g (vec Q w x) = vec Q w (vec Q w⁻¹ (vec Q g (vec Q w x))) :=
        (F16.Glue.geometricRepresentation_apply_inv_apply Q.cs w _).symm
      _ = vec Q w x := congrArg (vec Q w) h
  · intro h
    rw [h,vec_inv]

theorem component_presentation {B G : Type} [Fintype B] [DecidableEq B] [Group G] [Finite G]
    {D : CoxeterMatrix B} (cs : CoxeterSystem D G) (χ : Bicolouring cs) :
    ∃ P : ParaPres B G,
      F49.ProdApiAuxBlock.PD cs χ P ∧ Function.Bijective (pelt P) ∧
      rankP P = Fintype.card B ∧
      let f : PVtx P → CPFVtx B := fun x =>
        ⟨Finsupp.mapDomain (P.e (ofLex x).1) (ofLex x).2.root,
         Finsupp.mapDomain (P.e (ofLex x).1) (ofLex x).2.pt⟩
      Set.BijOn f ↑(verts (cpfP P)) ↑(verts (cpf cs χ)) ∧
      (∀ t ⊆ verts (cpfP P), t ∈ cpfP P ↔ t.image f ∈ cpf cs χ) ∧
      (∀ g, ∀ x ∈ verts (cpfP P), f (pact P g x) = act cs (pelt P g) (f x)) := by
  classical
  have hh : stabF cs (∅ : Finset (CPFVtx B)) =
      (parabolic cs (↑(Finset.univ : Finset B))).map (MulAut.conj (1 : G)).toMonoidHom := by
    rw [Finset.coe_univ,F16.Glue.parabolic_univ]
    ext g
    constructor
    · intro _
      exact ⟨g,Subgroup.mem_top _,by simp⟩
    · intro _
      change Finset.image (act cs g) ∅ = ∅
      exact Finset.image_empty _
  obtain ⟨R,hR,hr⟩ := F53.PresApi.pres_core cs χ ∅ 1 Finset.univ hh
  obtain ⟨hg,hm,hc,hin,hcross,hι,_⟩ := hR
  let P : ParaPres B G :=
    { R with
      y := 1
      iota := fun j => (MulAut.conj R.y⁻¹).toMonoidHom.comp (R.iota j) }
  have hg' (j) (i : (P.Q j).B) : P.iota j ((P.Q j).cs.simple i) = cs.simple (P.e j i) := by
    change R.y⁻¹ * R.iota j ((R.Q j).cs.simple i) * (R.y⁻¹)⁻¹ = cs.simple (R.e j i)
    rw [hg]; group
  have hr' : rankP P = Fintype.card B := by simpa only [P,rankP,Finset.card_univ] using hr
  let f := fun p : Σ j, (P.Q j).B => P.e p.1 p.2
  have all : Finset.univ.image f = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective _ (show Function.Injective f from hin),Finset.card_univ,
      Finset.card_univ,Fintype.card_sigma]
    exact hr'.ge
  have hsur (i : B) : ∃ p, f p = i := by
    have h : i ∈ Finset.univ.image f := all ▸ Finset.mem_univ _
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp h
    exact ⟨p,hp⟩
  have hcov (i : B) : ∃ j k, P.e j k = i := by
    obtain ⟨⟨j,k⟩,hh⟩ := hsur i
    exact ⟨j,k,hh⟩
  have hp : IsParaPres cs χ ∅ P := by
    refine ⟨?_,hm,hc,hin,hcross,?_,?_⟩
    · intro j i
      change P.iota j _ = (1 : G) * _ * 1⁻¹
      simpa only [one_mul,inv_one,mul_one] using hg' j i
    · intro j
      exact (MulAut.conj R.y⁻¹).injective.comp (hι j)
    · have heq : (⋃ j, Set.range (P.e j)) = Set.univ := by
        apply Set.eq_univ_of_forall
        intro i
        obtain ⟨j,k,hk⟩ := hcov i
        exact Set.mem_iUnion.mpr ⟨j,k,hk⟩
      rw [heq]
      simpa only [Finset.coe_univ] using hh
  have hsurG (g : G) : ∃ t, pelt P t = g := by
    change g ∈ Set.range (pelt P)
    rw [F53.Shared.range_pelt cs χ ∅ P hp]
    change Finset.image (act cs g) ∅ = ∅
    exact Finset.image_empty _
  exact ⟨P,⟨hg',hm,hc,hin,hcross,hcov⟩,⟨F53.Shared.pelt_injective cs χ ∅ P hp,hsurG⟩,hr',
    F49.prod_cpf cs χ P hg' hm hc hin hcross hcov⟩

def jColour (F : F16.Refl) : Bool := match F with | .S => false | .SR => true

def negLabel (a : Q.B →₀ ℝ) : Prop := ∃ i, InJ Q F i ∧ a = -simpleRoot i

open Classical in
theorem vertex_formula (x : CPFVtx Q.B) (hx : x ∈ verts (cpf Q.cs Q.chi)) :
    let T := pieceT Q (some F) u 1
    (T x).root = (if negLabel Q F x.root then x.root else vec Q (Q.chi.prod (!(jColour F))) x.root) ∧
    (T x).pt = (if negLabel Q F x.root then vec Q u x.pt else -(vec Q u x.pt)) := by
  classical
  have ha := ((F44.Vert.mem_verts_cpf Q.cs Q.chi x).mp hx).1
  have hy := F44.Vert.act_mem_verts Q.cs Q.chi u hx
  have hd : dact (1 : Equiv.Perm Q.B) x = x := by cases x; simp [dact]
  by_cases hn : negLabel Q F x.root
  · obtain ⟨i,hi,hr⟩ := hn
    have hp : negLabel Q F x.root := ⟨i,hi,hr⟩
    simp only [if_pos hp]
    refine ⟨fixed_N_label Q F u i hi x hr,?_⟩
    change (Fx Q.chi F (act Q.cs u (dact 1 x))).pt = _
    rw [hd]
    cases F with
    | S => rw [Fx,F44.sx_eq Q.cs Q.chi _ hy,if_pos ⟨i,hi,hr⟩]; rfl
    | SR => rw [Fx,(F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) _ hy).2,if_pos ⟨i,hi,hr⟩]; rfl
  · simp only [if_neg hn]
    refine ⟨?_,(B_partner Q F u x hx hn).1⟩
    change (Fx Q.chi F (act Q.cs u (dact 1 x))).root = _
    rw [hd]
    cases F with
    | S =>
      change Sphi Q.chi x.root = _
      have hτ : ¬ ∃ i, (F44.Bridge.to32 Q.chi).colour i ≠ true ∧ x.root = -F32.simpleRoot i := by
        rintro ⟨i,hi,he⟩
        exact hn ⟨i, by change Q.chi.colour i = false; simpa [F44.Bridge.to32] using hi,he⟩
      rw [F44.Bridge.sphi_eq_tau Q.cs Q.chi,F32.tauC,if_neg hτ] <;> rfl
    | SR => exact F44.Vert.srphi_other Q.cs Q.chi ha hn

theorem untwisted_T (x : CPFVtx Q.B) :
    pieceT Q (some F) u 1 x = Fx Q.chi F (act Q.cs u x) := by
  have he : dact (1 : Equiv.Perm Q.B) x = x := by cases x; simp [dact]
  change Fx Q.chi F (act Q.cs u _) = _
  rw [he]

theorem untwisted_maps_face {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi) :
    s.image (pieceT Q (some F) u 1) ∈ cpf Q.cs Q.chi := by
  have he : pieceT Q (some F) u 1 = Fx Q.chi F ∘ act Q.cs u := funext (untwisted_T Q F u)
  rw [he, ← Finset.image_image]
  exact (F18.isSimpAut_faces _ _ (F16.cpf_isComplex Q.cs Q.chi) (F44.jvtgt Q F).1).1 _ (F16.act_mem_cpf Q.cs Q.chi _ hs u)

section FactorChart

variable {D G : Type} [Group G] (P : ParaPres D G) (v : ∀ j, (P.Q j).G)

def familyPack {r : ℕ} {V : Fin r → Type} [∀ j, LinearOrder (V j)]
    (s : ∀ j, Finset (V j)) : Finset (Σₗ j, V j) := (Finset.univ.sigma s).map toLex.toEmbedding

theorem mem_familyPack {r : ℕ} {V : Fin r → Type} [∀ j, LinearOrder (V j)]
    (s : ∀ j, Finset (V j)) (j : Fin r) (x : V j) :
    toLex (⟨j,x⟩ : Σ j, V j) ∈ familyPack s ↔ x ∈ s j := by
  change toLex.toEmbedding ⟨j,x⟩ ∈ (Finset.univ.sigma s).map toLex.toEmbedding ↔ _
  rw [Finset.mem_map']
  simp

theorem familyPack_mem_iff {r : ℕ} {V : Fin r → Type} [∀ j, LinearOrder (V j)]
    (K : ∀ j, Finset (Finset (V j))) (s : ∀ j, Finset (V j)) :
    familyPack s ∈ joinF K ↔ ∀ j, s j ∈ K j := by
  rw [F18.mem_joinF_iff]
  constructor
  · intro h j
    obtain ⟨t,ht,hh⟩ := h j
    rwa [show s j = t from Finset.ext (fun x => (mem_familyPack s j x).symm.trans (hh x))]
  · exact fun h j => ⟨s j,h j,mem_familyPack s j⟩

end FactorChart

namespace Extreme

open U22tAux

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B)
  (tb : Q.G → ℕ) (b z : Q.G)

namespace HalfTurn

section Orbit

variable {V : Type*} [LinearOrder V] {Y : Finset (Finset V)} {T T' : V → V}

theorem face_subset_verts (hY : IsComplex Y) {s : Finset V} (hs : s ∈ Y) :
    s ⊆ verts Y := by
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨s, hs, hx⟩,
    hY.2 s hs {x} (Finset.singleton_subset_iff.mpr hx)⟩

theorem mem_atoms_image (hY : IsComplex Y) (e : Equiv.Perm V)
    (he : ∀ s : Finset V, s.image e ∈ Y ↔ s ∈ Y)
    (hT : ∀ x ∈ verts Y, e (T x) = T' (e x))
    {s : Finset V} (hs : s ∈ atoms Y T) : s.image e ∈ atoms Y T' := by
  classical
  obtain ⟨hsY, hne, hinv, hmin⟩ := Finset.mem_filter.mp hs
  have image_eq (t : Finset V) (ht : t ∈ Y) :
      (t.image e).image T' = (t.image T).image e := by
    simp only [Finset.image_image]
    exact Finset.image_congr fun x hx => (hT x (face_subset_verts hY ht hx)).symm
  refine Finset.mem_filter.mpr ⟨(he s).2 hsY, hne.image e, (image_eq s hsY).trans ?_, ?_⟩
  · rw [hinv]
  · intro t htY hts htn htinv
    let v := t.image e.symm
    have hv : v.image e = t := by simp [v, Finset.image_image]
    have hvY : v ∈ Y := (he v).mp (by simpa only [hv] using htY)
    have hvs : v ⊆ s := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hts hy)
      simpa using hz
    have hvi : v.image T = v := by
      apply Finset.image_injective e.injective
      rw [← image_eq v hvY, hv, htinv]
    rw [← hv, hmin v hvY hvs (htn.image _) hvi]

noncomputable def onAtom (e : Equiv.Perm V) (a : AtomOf V) : AtomOf V :=
  ⟨a.val.image e⟩

theorem mem_orbit_image (hY : IsComplex Y) (e : Equiv.Perm V)
    (he : ∀ s : Finset V, s.image e ∈ Y ↔ s ∈ Y)
    (hT : ∀ x ∈ verts Y, e (T x) = T' (e x))
    {s : Finset (AtomOf V)} (hs : s ∈ orbitC Y T) :
    s.image (onAtom e) ∈ orbitC Y T' := by
  classical
  obtain ⟨hsub, hunion⟩ := Finset.mem_filter.mp hs
  have hsub' := Finset.mem_powerset.mp hsub
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_powerset.mpr
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp (hsub' ha)
    exact Finset.mem_map.mpr ⟨_, mem_atoms_image hY e he hT ht, rfl⟩
  · have h : (s.image (onAtom e)).biUnion AtomOf.val = (s.biUnion AtomOf.val).image e := by
      ext x
      constructor
      · intro hx
        obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxb
        exact Finset.mem_image.mpr ⟨y, Finset.mem_biUnion.mpr ⟨a, ha, hy⟩, rfl⟩
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.mp hy
        exact Finset.mem_biUnion.mpr ⟨onAtom e a, Finset.mem_image_of_mem _ ha,
          Finset.mem_image_of_mem _ hya⟩
    rw [h]
    exact (he _).2 hunion

theorem orbit_complex (hY : IsComplex Y) (f : V → V) : IsComplex (orbitC Y f) := by
  classical
  refine ⟨Finset.mem_filter.mpr ⟨by simp, by simpa using hY.1⟩, ?_⟩
  intro s hs t hts
  obtain ⟨hs₁, hs₂⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hts.trans (Finset.mem_powerset.mp hs₁)),
    hY.2 _ hs₂ _ (by
      intro x hx
      obtain ⟨a, ha, hax⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨a, hts ha, hax⟩)⟩

theorem perm_iso {X Z : Finset (Finset V)} (hX : IsComplex X) (hZ : IsComplex Z)
    (p : Equiv.Perm V) (h : ∀ s : Finset V, s ∈ X ↔ s.image p ∈ Z) : SimpIso X Z := by
  classical
  have hv (x : V) : x ∈ verts X ↔ p x ∈ verts Z := by
    have sing (A : Finset (Finset V)) (a : V) : a ∈ verts A ↔ {a} ∈ A := by
      refine ⟨fun m => (Finset.mem_filter.mp m).2, fun m => Finset.mem_filter.mpr ⟨?_, m⟩⟩
      exact Finset.mem_biUnion.mpr ⟨{a}, m, Finset.mem_singleton_self a⟩
    simpa only [sing, Finset.image_singleton] using h {x}
  let e : verts X ≃ verts Z :=
    { toFun := fun x => ⟨p x, (hv x).mp x.property⟩
      invFun := fun y => ⟨p.symm y, (hv _).mpr (by simpa using y.property)⟩
      left_inv := by intro x; apply Subtype.ext; exact p.symm_apply_apply _
      right_inv := by intro y; apply Subtype.ext; exact p.apply_symm_apply _ }
  refine ⟨e, fun _ hs => face_subset_verts hX hs, fun _ hs => face_subset_verts hZ hs, ?_⟩
  intro s
  rw [h]
  have heq :
      (s.map (Function.Embedding.subtype (· ∈ verts X))).image p =
        (s.map e.toEmbedding).map (Function.Embedding.subtype (· ∈ verts Z)) := by
    simp only [Finset.map_eq_image, Finset.image_image] <;> rfl
  rw [heq]

theorem orbit_conjugacy (hY : IsComplex Y) (e : Equiv.Perm V)
    (he : ∀ s : Finset V, s.image e ∈ Y ↔ s ∈ Y)
    (hT : ∀ x ∈ verts Y, e (T x) = T' (e x)) :
    SimpIso (orbitC Y T) (orbitC Y T') := by
  classical
  have back (s : Finset V) : s.image e.symm ∈ Y ↔ s ∈ Y := by
    simpa [Finset.image_image] using (he (s.image e.symm)).symm
  have hback (x : V) (hx : x ∈ verts Y) : e.symm (T' x) = T (e.symm x) := by
    have hs : {x} ∈ Y := (Finset.mem_filter.mp hx).2
    have hs' : {e.symm x} ∈ Y := by simpa using (back _).2 hs
    have hv := face_subset_verts hY hs' (Finset.mem_singleton_self _)
    apply e.injective
    simpa using (hT _ hv).symm
  have inverse (q : Equiv.Perm V) (a : AtomOf V) : onAtom q.symm (onAtom q a) = a := by
    cases a
    simp [onAtom, Finset.image_image]
  let p : Equiv.Perm (AtomOf V) :=
    { toFun := onAtom e
      invFun := onAtom e.symm
      left_inv := inverse e
      right_inv := inverse e.symm }
  apply perm_iso (orbit_complex hY T) (orbit_complex hY T') p
  intro s
  refine ⟨mem_orbit_image hY e he hT, fun h => ?_⟩
  have hh := mem_orbit_image hY e.symm back hback h
  change (s.image p).image p.symm ∈ _ at hh
  simpa [Finset.image_image] using hh

end Orbit

abbrev V (Q : CoxFactor) := CPFVtx Q.B

theorem act_one_v (Q : CoxFactor) (x : V Q) : act Q.cs 1 x = x := by
  cases x
  simp [act]

theorem act_mul_v (Q : CoxFactor) (g h : Q.G) (x : V Q) :
    act Q.cs (g*h) x = act Q.cs g (act Q.cs h x) := by
  simp [act, map_mul]

noncomputable def actPerm (Q : CoxFactor) (g : Q.G) : Equiv.Perm (V Q) where
  toFun := act Q.cs g
  invFun := act Q.cs g⁻¹
  left_inv x := by rw [← act_mul_v, inv_mul_cancel, act_one_v]
  right_inv x := by rw [← act_mul_v, mul_inv_cancel, act_one_v]

theorem dact_one_v (Q : CoxFactor) (x : V Q) : dact (1 : Equiv.Perm Q.B) x = x := by
  cases x
  simp [dact]

end HalfTurn

theorem conjugate_piece (g : Q.G) : SimpIso (piece Q (some F) u 1) (piece Q (some F) (g*u*g⁻¹) 1) := by
  classical
  let e := HalfTurn.actPerm Q g
  apply HalfTurn.orbit_conjugacy (F16.cpf_isComplex Q.cs Q.chi) e
  · intro s
    have hface (v : Q.G) (s : Finset (CPFVtx Q.B)) (hs : s∈cpf Q.cs Q.chi) :
        s.image (HalfTurn.actPerm Q v) ∈ cpf Q.cs Q.chi := F16.act_mem_cpf Q.cs Q.chi _ hs v
    refine ⟨fun hs => ?_,hface g s⟩
    have hh := hface g⁻¹ _ hs
    have hcan (x : CPFVtx Q.B) : HalfTurn.actPerm Q g⁻¹ (e x) = x := by
      change act Q.cs g⁻¹ (act Q.cs g x)=x
      rw [← HalfTurn.act_mul_v,inv_mul_cancel,HalfTurn.act_one_v]
    simpa only [Finset.image_image,Function.comp_def,hcan,Finset.image_id'] using hh
  · intro x hx
    have ht (w : Q.G) (x : CPFVtx Q.B) : pieceT Q (some F) w 1 x = Fx Q.chi F (act Q.cs w x) := by
      change Fx Q.chi F (act Q.cs w (dact 1 x)) = _
      rw [HalfTurn.dact_one_v]
    rw [ht,ht]
    change act Q.cs g (Fx Q.chi F (act Q.cs u x)) = Fx Q.chi F (act Q.cs (g*u*g⁻¹) (act Q.cs g x))
    rw [← (F44.jvtgt Q F).2.1 g _ (F44.Vert.act_mem_verts Q.cs Q.chi u hx),← HalfTurn.act_mul_v,← HalfTurn.act_mul_v]
    rw [show (g*u*g⁻¹)*g=g*u from by group]

end Extreme

end Charts

section RootCounts

section ComponentCounts

theorem sum_domain_comp {B C D : Type} (f : B → C) (g : C → D) (x : B →₀ ℝ) :
    Finsupp.mapDomain g (Finsupp.mapDomain f x) = Finsupp.mapDomain (g ∘ f) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapDomain_add, ha, hb]
  | single i c => simp

variable (Q : CoxFactor) (L : Finset Q.B) {G : Type} [Group G] [Finite G]
  {M : CoxeterMatrix (↥L)} (cs : CoxeterSystem M G) (χ : Bicolouring cs)
  (ι : G →* Q.G) (hM : ∀ a b : L, M a b = Q.M a.val b.val)
  (hs : ∀ a : L, ι (cs.simple a) = Q.cs.simple a.val)
  (hcol : ∀ a : L, χ.colour a = Q.chi.colour a.val)
  (P : ParaPres (↥L) G) (hP : F49.ProdApiAuxBlock.PD cs χ P)
  (vs : ∀ j, (P.Q j).G) (y : Q.G) (hvs : ι (pelt P vs) = y)

abbrev sumEmbed (j : Fin P.r) : (P.Q j).B → Q.B :=
  Subtype.val ∘ P.e j

include hM hP in
theorem sum_pos_cover {a : Q.B →₀ ℝ} (hp : a ∈ positiveRoots Q.cs)
    (hsupp : ∀ i, i ∉ L → a i = 0) :
    ∃ (j : Fin P.r) (b : (P.Q j).B →₀ ℝ), b ∈ positiveRoots (P.Q j).cs ∧
      Finsupp.mapDomain (sumEmbed Q L P j) b = a := by
  classical
  let I := Finset.univ \ L
  have hrange (k : Q.B) : k ∉ I ↔ ∃ k' : L, k'.val = k := by simp [I]
  obtain ⟨b, hb, hba⟩ := F58.LinkJ0Api.descent_J0 Q.cs I cs Subtype.val Subtype.val_injective hrange
    hM a hp (fun i hi => hsupp i (Finset.mem_sdiff.mp hi).2)
  obtain ⟨⟨w,k,hw⟩, hpos⟩ := hb
  obtain ⟨j,i,hi⟩ := hP.cov k
  obtain ⟨g, hg⟩ := F49.ProdApiAuxBlock.tuple_exists hP w
  let v := grp (P.Q j) (g j) (simpleRoot i)
  have hv : Finsupp.mapDomain (P.e j) v = b := by
    rw [← hw, ← hi, ← F49.ProdApiAuxBlock.mapDomain_simpleRoot (P.e j) i, hg]
    rfl
  refine ⟨j,v,⟨⟨g j,i,rfl⟩,?_⟩,?_⟩
  · intro s
    have hn := hpos (P.e j s)
    rwa [← hv,Finsupp.mapDomain_apply_of_injective (hP.e_inj j)] at hn
  · rw [sumEmbed, ← sum_domain_comp, hv, hba]

end ComponentCounts

end RootCounts

section OrthogonalLabels

theorem orbit_of_fixed_singletons {V : Type*} [LinearOrder V] {Y : Finset (Finset V)}
    {T : V→V} (hY : IsComplex Y) {s : Finset (AtomOf V)} (hs : s.biUnion AtomOf.val∈Y)
    (h : ∀a∈s,∃x,a.val={x} ∧ T x=x) : s∈orbitC Y T := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,hs⟩
  intro a ha
  obtain ⟨x,hx,hf⟩ := h a ha
  have hv : {x}∈Y := hY.2 _ hs _ (Finset.singleton_subset_iff.mpr
    (Finset.mem_biUnion.mpr ⟨a,ha,hx ▸ Finset.mem_singleton_self _⟩))
  have hat : {x}∈atoms Y T := by
    refine Finset.mem_filter.mpr ⟨hv,Finset.singleton_nonempty _,by simp [hf],?_⟩
    intro t _ ht hn _
    obtain ⟨a,ha⟩ := hn
    exact Finset.Subset.antisymm ht (Finset.singleton_subset_iff.mpr ((Finset.mem_singleton.mp (ht ha)) ▸ ha))
  exact Finset.mem_map.mpr ⟨{x},hat,by cases a; exact congrArg AtomOf.mk hx.symm⟩

variable (Q : CoxFactor) (F : F16.Refl) (y : Q.G)

noncomputable def countedLabels (L : Finset Q.B) : Finset (Q.B →₀ ℝ) := by
  classical
  exact (aPos Q.cs).filter (fun a => a ∈ PhiKL Q F L ∧ grp Q y (partJ Q F a) = -partJ Q F a)

theorem mem_countedLabels (L : Finset Q.B) (a : Q.B →₀ ℝ) :
    a ∈ countedLabels Q F y L ↔ a ∈ PhiKL Q F L ∧ grp Q y (partJ Q F a) = -partJ Q F a := by
  classical
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  exact (F44.Bridge.mem_aPos Q.cs a).mpr (.inl h.1.1)

theorem nl_eq_card (L : Finset Q.B) : NL Q F L y = (countedLabels Q F y L).card := by
  have he : {a | a ∈ PhiKL Q F L ∧ grp Q y (partJ Q F a) = -partJ Q F a} =
      ↑(countedLabels Q F y L) := Set.ext fun a => (mem_countedLabels Q F y L a).symm
  rw [NL,he,Set.ncard_coe_finset]

noncomputable def sheetPt (s : Q.G) (a : Q.B →₀ ℝ) : CPFVtx Q.B :=
  ⟨a,grp Q s (xv Q.chi a)⟩

theorem count_of_fixed_sheet (L : Finset Q.B) (s : Q.G)
    (hc : ∀ a ∈ PhiKL Q F L, ∀ b ∈ PhiKL Q F L, a ≠ b → Compat Q.chi a b)
    (hf : ∀ a ∈ PhiKL Q F L, grp Q y (partJ Q F a) = -partJ Q F a →
        pieceT Q (some F) y 1 (sheetPt Q s a) = sheetPt Q s a) :
    NL Q F L y ≤ (piece Q (some F) y 1).sup Finset.card := by
  classical
  let R := countedLabels Q F y L
  let v := sheetPt Q s
  let A := fun a => AtomOf.mk ({v a} : Finset _)
  let σ := R.image A
  have hU : σ.biUnion AtomOf.val = R.image v := by ext x; simp [σ,A,eq_comm]
  have hΓ : R ∈ gammaC Q.chi := (F44.Bridge.mem_gammaC_iff _ _).mpr ⟨
    fun a ha => (Finset.mem_filter.mp ha).1,
    fun a ha b hb => hc a ((mem_countedLabels _ _ _ _ _).mp ha).1 b ((mem_countedLabels _ _ _ _ _).mp hb).1⟩
  have hcpf : σ.biUnion AtomOf.val ∈ cpf Q.cs Q.chi := by
    rw [hU]
    exact (F44.Bridge.mem_cpf_iff _ _ _).mpr ⟨R,hΓ,s,fun _ => Finset.mem_image⟩
  have hσ : σ ∈ piece Q (some F) y 1 := by
    apply orbit_of_fixed_singletons (F16.cpf_isComplex Q.cs Q.chi) hcpf
    intro A hA
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hp,hm⟩ := (mem_countedLabels Q F y L a).mp ha
    exact ⟨v a,rfl,hf a hp hm⟩
  have hi : Function.Injective A := by
    intro a b h
    have h' : ({v a} : Finset _) = {v b} := congrArg AtomOf.val h
    exact congrArg CPFVtx.root (Finset.singleton_inj.mp h')
  rw [nl_eq_card,← Finset.card_image_of_injective R hi]
  exact Finset.le_sup hσ

def jCol : Refl → Bool
  | .S => false
  | .SR => true

noncomputable def chosenSheet : Refl → Q.G
  | .S => 1
  | .SR => Q.chi.prod false

theorem ortho_fixed {a : Q.B →₀ ℝ} (ha : a ∈ PhiKL Q F Finset.univ) :
    grp Q (Q.chi.prod (!(jCol F))) a = a := by
  classical
  rw [grp,F44.Bridge.prod_apply,Finset.sum_eq_zero,sub_zero]
  intro i hi
  have hc := (Finset.mem_filter.mp hi).2
  have h : ¬InJ Q F i := by
    cases F <;> simp_all [InJ,jCol]
  rw [F16.Glue.geometricForm_comm,ha.2.2 i (Finset.mem_univ i) h]
  simp

theorem pos_not_neg {a : Q.B →₀ ℝ} (ha : a ∈ positiveRoots Q.cs) (i : Q.B) :
    a ≠ -simpleRoot i := by
  intro h
  have hd := ha.2 i
  rw [h] at hd
  norm_num [simpleRoot] at hd

theorem ortho_root_fixed {a : Q.B →₀ ℝ} (ha : a ∈ PhiKL Q F Finset.univ) :
    (Fx Q.chi F ⟨a,0⟩).root = a := by
  have h := ortho_fixed Q F ha
  cases F with
  | S =>
    change Sphi Q.chi a = a
    have hn : ¬∃ i, (F44.Bridge.to32 Q.chi).colour i ≠ true ∧ a = -F32.simpleRoot i := by
      rintro ⟨i,_,hi⟩; exact pos_not_neg Q ha.1 i hi
    rw [F44.Bridge.sphi_eq_tau Q.cs Q.chi,F32.tauC,if_neg hn]
    exact h
  | SR =>
    change Sphi Q.chi (Rphi Q.chi a)=a
    rw [F44.Vert.srphi_other Q.cs Q.chi ((F44.Bridge.mem_aPos _ _).2 (Or.inl ha.1)) (by
      rintro ⟨i,_,hi⟩; exact pos_not_neg Q ha.1 i hi)]
    exact h

theorem sum_colour (a : Q.B →₀ ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = jCol F), a i • simpleRoot i =
      partJ Q F a := by
  classical
  ext j
  rw [Finsupp.finsetSum_apply,partJ,Finsupp.filter_apply]
  by_cases h : InJ Q F j
  · rw [if_pos h,Finset.sum_eq_single j]
    · simp [simpleRoot]
    · intro i hi hij
      simp [simpleRoot,Finsupp.single_apply,hij]
    · intro hn
      exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ j,h⟩)).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    have hij : i ≠ j := by rintro rfl; exact h (Finset.mem_filter.mp hi).2
    simp [simpleRoot,Finsupp.single_apply,hij]

theorem sheet_double {a : Q.B →₀ ℝ} (ha : a ∈ PhiKL Q F Finset.univ) :
    (2:ℝ) • (sheetPt Q (chosenSheet Q F) a).pt = partJ Q F a := by
  classical
  have hk := ortho_fixed Q F ha
  let x := xv Q.chi a
  let z := grp Q (Q.chi.prod false) x
  cases F with
  | S =>
    change grp Q (Q.chi.prod true) a = a at hk
    have h := (F44.Bridge.x_comm Q.cs Q.chi a).1
    change xv Q.chi (grp Q (Q.chi.prod true) a) = -z at h
    rw [hk] at h
    have hz : z = -x := by change z = -xv Q.chi a; rw [h,neg_neg]
    have hp : z = x - partJ Q .S a := by
      rw [← sum_colour Q .S a]
      change F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) x = _
      rw [F44.Bridge.prod_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [(F44.form_xv Q.cs Q.chi a).1 i (Finset.mem_filter.mp hi).2]
      ring_nf
    change (2:ℝ) • grp Q 1 x = _
    rw [show grp Q 1 x = x from F16.Glue.geometricRepresentation_one_apply Q.cs x]
    rw [hz] at hp
    linear_combination (norm := module) -hp
  | SR =>
    change grp Q (Q.chi.prod false) a = a at hk
    let b := grp Q (Q.chi.prod true)
    let w := grp Q (Q.chi.prod false)
    have hw (p : Q.B →₀ ℝ) : w (w p) = p := by
      dsimp only [w,grp]
      rw [← F16.Glue.geometricRepresentation_mul_apply,F44.Bridge.prod_mul_self,
        F16.Glue.geometricRepresentation_one_apply]
    have h := (F44.Bridge.x_comm Q.cs Q.chi a).2
    change xv Q.chi (grp Q (Q.chi.prod false) a) = _ at h
    rw [hk,F16.Glue.geometricRepresentation_mul_apply,F16.Glue.geometricRepresentation_mul_apply] at h
    change x = -(w (b z)) at h
    have hh := congrArg w h
    change z = w (-(w (b z))) at hh
    rw [map_neg,hw] at hh
    have hb : b z = -z := by simpa using (congrArg Neg.neg hh).symm
    have hp : b z = z - partJ Q .SR a := by
      rw [← sum_colour Q .SR a]
      change F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod true) z = _
      rw [F44.Bridge.prod_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have hf := F44.Orth.form_selfAdj Q.cs (F44.Bridge.prod_mul_self Q.cs Q.chi false) (simpleRoot i) x
      change _ = F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) z at hf
      rw [← hf,(F44.form_xv Q.cs Q.chi a).2 i (Finset.mem_filter.mp hi).2]
      ring_nf
    change (2:ℝ) • z = _
    rw [hb] at hp
    linear_combination (norm := module) -hp

theorem sheet_fixed {a : Q.B →₀ ℝ} (ha : a ∈ PhiKL Q F Finset.univ)
    (hm : grp Q y (partJ Q F a) = -partJ Q F a) :
    pieceT Q (some F) y 1 (sheetPt Q (chosenSheet Q F) a) = sheetPt Q (chosenSheet Q F) a := by
  let p := sheetPt Q (chosenSheet Q F) a
  have hd := sheet_double Q F ha
  change (2:ℝ) • p.pt = _ at hd
  rw [← hd,map_smul] at hm
  have hy : -(grp Q y p.pt) = p.pt := by linear_combination (norm := module) (-1/2:ℝ) • hm
  have hv : p ∈ verts (cpf Q.cs Q.chi) := (F44.Vert.mem_verts_cpf Q.cs Q.chi p).2
    ⟨(F44.Bridge.mem_aPos _ _).2 (.inl ha.1),chosenSheet Q F,rfl⟩
  have ht := F44.Vert.act_mem_verts Q.cs Q.chi y hv
  have hf := ortho_root_fixed Q F ha
  have hδ : dact (1 : Equiv.Perm Q.B) p = p := by cases p; simp [dact]
  change Fx Q.chi F (act Q.cs y (dact 1 p)) = p
  rw [hδ]
  cases F with
  | S =>
    rw [Fx,F44.sx_eq Q.cs Q.chi _ ht,if_neg (by rintro ⟨i,_,he⟩; exact pos_not_neg Q ha.1 i he)]
    exact F58.ProjApi.cpfvtx_eq hf hy
  | SR =>
    rw [Fx,(F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) _ ht).2,if_neg (by
      rintro ⟨i,_,he⟩; exact pos_not_neg Q ha.1 i he)]
    exact F58.ProjApi.cpfvtx_eq hf hy

def OrthogonalPositiveCompat : Prop :=
  ∀ (Q : CoxFactor) (F : Refl), ∀ a ∈ PhiKL Q F Finset.univ, ∀ b ∈ PhiKL Q F Finset.univ,
    a ≠ b → Compat Q.chi a b

theorem factor_count_of_compat (hc : OrthogonalPositiveCompat) :
    NL Q F Finset.univ y ≤ (piece Q (some F) y 1).sup Finset.card :=
  count_of_fixed_sheet Q F y Finset.univ (chosenSheet Q F) (hc Q F) (fun _ => sheet_fixed Q F y)

theorem iterate_levels (i : ℕ) (hi : i < Q.chi.order+2) (n : ℕ) :
    (Rphi Q.chi)^[n] '' lev Q.chi i = lev Q.chi ((i+2*n)%(Q.chi.order+2)) := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt hi]
  | succ n ih =>
    rw [Function.iterate_succ',Function.comp_def,← Set.image_image (Rphi Q.chi) ((Rphi Q.chi)^[n]),ih]
    have hh := (F44.levels_L1 Q).2.2 ((i+2*n)%(Q.chi.order+2))
      (show (i+2*n)%(Q.chi.order+2) ≤ Q.chi.order+1 by
        have h := Nat.mod_lt (i+2*n) (show 0 < Q.chi.order+2 by omega)
        omega)
    rw [hh,Nat.mod_add_mod,Nat.mul_succ,Nat.add_assoc]

theorem same_level {i j : ℕ} (hi : i ≤ Q.chi.order+1) (hj : j ≤ Q.chi.order+1)
    {a : Q.B →₀ ℝ} (ha : a ∈ lev Q.chi i) (hb : a ∈ lev Q.chi j) : i=j := by
  have hp := (F44.levels_L1 Q).1 i hi ha
  exact ((F44.levels_L1 Q).2.1 a hp).unique ⟨hi,ha⟩ ⟨hj,hb⟩

theorem S_reverse {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (n : ℕ) :
    (Rphi Q.chi)^[n] (Sphi Q.chi ((Rphi Q.chi)^[n] a)) = Sphi Q.chi a := by
  have hr := F44.Bridge.rphi_bijOn Q.cs Q.chi
  have step {b : Q.B →₀ ℝ} (hb : b ∈ aPos Q.cs) :
      Rphi Q.chi (Sphi Q.chi (Rphi Q.chi b)) = Sphi Q.chi b := by
    have h := congrArg (Sphi Q.chi) (F44.Bridge.srphi_srphi Q.cs Q.chi hb)
    simpa only [F44.Bridge.sphi_sphi Q.cs Q.chi (hr.mapsTo (F44.Bridge.srphi_mem_aPos Q.cs Q.chi hb))] using h
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      _ = (Rphi Q.chi)^[n] (Rphi Q.chi (Sphi Q.chi ((Rphi Q.chi)^[n+1] a))) :=
        Function.iterate_succ_apply _ _ _
      _ = (Rphi Q.chi)^[n] (Sphi Q.chi ((Rphi Q.chi)^[n] a)) := by
        rw [Function.iterate_succ_apply',step (hr.mapsTo.iterate n ha)]
      _ = _ := ih

def shift : Refl → ℕ
  | .S => 0
  | .SR => 1

theorem double_lev {a : Q.B →₀ ℝ} (ha : a ∈ PhiKL Q F Finset.univ)
    {i : ℕ} (hi : i ≤ Q.chi.order + 1) (he : a ∈ lev Q.chi i) :
    2 * (i+shift F) = Q.chi.order+2 := by
  let d := Q.chi.order+2
  let s := shift F
  let n := i/2
  have hd : 0<d := by dsimp [d]; omega
  have hp : a ∈ aPos Q.cs := (F44.Bridge.mem_aPos _ _).2 (.inl ha.1)
  have hF := ortho_root_fixed Q F ha
  have hS : Sphi Q.chi a = (Rphi Q.chi)^[s] a := by
    cases F with
    | S => exact hF
    | SR =>
      have h' : Sphi Q.chi (Rphi Q.chi a) = a := hF
      exact ((congrArg (Sphi Q.chi) h').symm.trans
        (F44.Bridge.sphi_sphi Q.cs Q.chi ((F44.Bridge.rphi_bijOn _ _).mapsTo hp)))
  have hi' : i<d := by dsimp [d]; omega
  have hR := Set.mem_image_of_mem ((Rphi Q.chi)^[n+s]) he
  rw [iterate_levels Q i hi'] at hR
  have hh (k : Q.B) (b : Q.B →₀ ℝ) (hb : b ∈ aPos Q.cs)
      (he' : (Rphi Q.chi)^[n] b = a) :
      (Rphi Q.chi)^[n+s] a = Sphi Q.chi b := by
    have h := S_reverse Q hb n
    rw [he', hS] at h
    simpa [Function.iterate_add_apply] using h
  have hmod : (2*(i+s))%d = 0 := by
    by_cases hei : i%2=0
    · have hpar : i=2*n := by dsimp [n]; omega
      obtain ⟨_,⟨k,hk,rfl⟩,he'⟩ := (show a ∈ (Rphi Q.chi)^[n] '' {b | ∃ k,Q.chi.colour k=false ∧ b = -simpleRoot k} by
        simpa [lev,hei,n] using he)
      have hb := hh k _ (F44.Vert.neg_simpleRoot_mem_aPos Q.cs k) he'
      rw [F44.Vert.sphi_white Q.chi hk] at hb
      rw [hb] at hR
      have hl := same_level Q (show (i+2*(n+s))%d ≤ Q.chi.order+1 by
        have h := Nat.mod_lt (i+2*(n+s)) hd; dsimp [d] at *; omega)
        (by omega : 0 ≤ Q.chi.order+1) hR ((F44.Bridge.mem_lev_zero Q.chi _).2 ⟨k,hk,rfl⟩)
      rwa [show 2*(i+s)=i+2*(n+s) by omega]
    · have hpar : i=2*n+1 := by dsimp [n]; omega
      obtain ⟨_,⟨k,hk,rfl⟩,he'⟩ := (show a ∈ (Rphi Q.chi)^[n] '' {b | ∃ k,Q.chi.colour k=true ∧ b = simpleRoot k} by
        simpa [lev,hei,n] using he)
      have hb := hh k _ (F44.Vert.simpleRoot_mem_aPos Q.cs k) he'
      rw [F44.Vert.sphi_black_pos Q.chi hk] at hb
      rw [hb] at hR
      have hl := same_level Q (show (i+2*(n+s))%d ≤ Q.chi.order+1 by
        have h := Nat.mod_lt (i+2*(n+s)) hd; dsimp [d] at *; omega) (le_refl _) hR (by
        rw [(F44.top_levels Q.cs Q.chi (F44.levels_L1 Q)).2]; exact ⟨k,hk,rfl⟩)
      rw [show 2*(i+s)=(i+2*(n+s))+1 by omega,← Nat.mod_add_mod,hl]
      exact Nat.mod_self d
  have hmin : 0 < i+s := by
    cases F with
    | S =>
      suffices i ≠ 0 by change 0 < i + 0; omega
      rintro rfl
      obtain ⟨k,_,hk⟩ := (F44.Bridge.mem_lev_zero Q.chi a).1 he
      exact pos_not_neg Q ha.1 k hk
    | SR => change 0 < i + 1; omega
  have hmax : i+s<d := by
    cases F with
    | S => simpa [s,shift] using hi'
    | SR =>
      have htop : i ≠ Q.chi.order+1 := by
        rintro rfl
        rw [(F44.top_levels Q.cs Q.chi (F44.levels_L1 Q)).2] at he
        obtain ⟨k,_,hk⟩ := he
        exact pos_not_neg Q ha.1 k hk
      change i + 1 < Q.chi.order + 2; omega
  change 2*(i+s)=d
  by_cases hl : 2*(i+s)<d
  · rw [Nat.mod_eq_of_lt hl] at hmod; omega
  · rw [Nat.mod_eq_sub_mod (by omega : d ≤ 2*(i+s)),Nat.mod_eq_of_lt (by omega)] at hmod
    omega

theorem level_compat {a b : Q.B →₀ ℝ} {i : ℕ}
    (ha : a ∈ lev Q.chi i) (hb : b ∈ lev Q.chi i) (hne : a≠b) : Compat Q.chi a b := by
  have rotate (n : ℕ) {p q : Q.B →₀ ℝ} (hp : p ∈ aPos Q.cs) (hq : q ∈ aPos Q.cs)
      (hc : Compat Q.chi p q) : Compat Q.chi ((Rphi Q.chi)^[n] p) ((Rphi Q.chi)^[n] q) := by
    have hr := (F44.Bridge.rphi_bijOn Q.cs Q.chi).mapsTo
    induction n with
    | zero => exact hc
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact (F44.Bridge.compat_rphi Q.cs Q.irr Q.chi (hr.iterate n hp) (hr.iterate n hq)
        (fun h => (F44.Bridge.not_compat_self Q.cs Q.irr Q.chi _) (h ▸ ih))).2 ih
  by_cases he : i%2=0
  · rw [lev,if_pos he] at ha hb
    obtain ⟨_,⟨j,_,rfl⟩,rfl⟩ := ha
    obtain ⟨_,⟨k,_,rfl⟩,rfl⟩ := hb
    exact rotate _ (F44.Vert.neg_simpleRoot_mem_aPos _ _) (F44.Vert.neg_simpleRoot_mem_aPos _ _)
      (F44.Bridge.compat_neg_neg Q.cs Q.irr Q.chi (fun h => hne (h ▸ rfl)))
  · rw [lev,if_neg he] at ha hb
    obtain ⟨_,⟨j,hj,rfl⟩,rfl⟩ := ha
    obtain ⟨_,⟨k,hk,rfl⟩,rfl⟩ := hb
    apply rotate _ (F44.Vert.simpleRoot_mem_aPos _ _) (F44.Vert.simpleRoot_mem_aPos _ _)
    apply (F44.Bridge.compat_sphi Q.cs Q.irr Q.chi (F44.Vert.simpleRoot_mem_aPos _ _)
      (F44.Vert.simpleRoot_mem_aPos _ _) (fun h => hne (congrArg _ h))).1
    rw [F44.Vert.sphi_black_pos _ hj,F44.Vert.sphi_black_pos _ hk]
    exact F44.Bridge.compat_neg_neg Q.cs Q.irr Q.chi (fun h => hne (h ▸ rfl))

theorem orthogonalPositiveCompat : OrthogonalPositiveCompat := by
  intro Q F a ha b hb hn
  obtain ⟨i,⟨hi,hia⟩,_⟩ := (F44.levels_L1 Q).2.1 a ((F44.Bridge.mem_aPos Q.cs a).2 (.inl ha.1))
  obtain ⟨j,⟨hj,hjb⟩,_⟩ := (F44.levels_L1 Q).2.1 b ((F44.Bridge.mem_aPos Q.cs b).2 (.inl hb.1))
  have h := double_lev Q F ha hi hia
  have h' := double_lev Q F hb hj hjb
  have he : i=j := by omega
  exact level_compat Q hia (he ▸ hjb) hn

theorem factor_count : NL Q F Finset.univ y ≤ (piece Q (some F) y 1).sup Finset.card :=
  factor_count_of_compat Q F y orthogonalPositiveCompat

end OrthogonalLabels

section Dimension

theorem rho_eq_sup22 (Q : CoxFactor) (F : Refl) (u : Q.G) (L : Finset Q.B)
    (hJL : ∀ j, InJ Q F j → j ∈ L) : rhoL Q F L u = NstarL Q F L u := by
  classical
  unfold rhoL
  have hempty : (Finset.univ.filter (fun j => InJ Q F j ∧ j ∉ L)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hy,hn⟩ := (Finset.mem_filter.mp hj).2
    exact hn (hJL j hy)
  simp only [hempty,Finset.card_empty,zero_add]

theorem parabolic_presentation22 (Q : CoxFactor) (L : Finset Q.B) :
    ∃ (G : Type) (_ : Group G) (M : CoxeterMatrix L) (cs : CoxeterSystem M G)
      (χ : Bicolouring cs) (ι : G →* Q.G),
      (∀ i j, M i j = Q.M i.val j.val) ∧ (∀ i, χ.colour i = Q.chi.colour i.val) ∧
      (∀ i, ι (cs.simple i) = Q.cs.simple i.val) ∧ Function.Injective ι ∧
      ι.range = parabolic Q.cs (↑L) := by
  classical
  obtain ⟨G,inst,M,cs,ι,hM,hs,hinj⟩ := F53.EmbApi.restrict_embed Q.cs L
  let χ : Bicolouring cs :=
    { colour := fun i => Q.chi.colour i.val
      comm := fun i j h => by
        change cs.simple i * cs.simple j = cs.simple j * cs.simple i
        apply hinj
        rw [map_mul,map_mul,hs,hs]
        exact (Q.chi.comm i.val j.val h).eq }
  refine ⟨G,inst,M,cs,χ,ι,hM,fun _ => rfl,hs,hinj,?_⟩
  have he : ι '' Set.range cs.simple = Q.cs.simple '' (↑L : Set Q.B) := by
    ext v
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i.val,i.property,(hs i).symm⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨_,⟨⟨j,hj⟩,rfl⟩,hs ⟨j,hj⟩⟩
  change ι.range = Subgroup.closure _
  rw [← he,← MonoidHom.map_closure,cs.subgroup_closure_range_simple,MonoidHom.range_eq_map]

theorem nf_parabolic_conjugate22 (Q : CoxFactor) (L : Finset Q.B) {u g : Q.G}
    (hn : IsNF Q L u 1) (hg : g ∈ parabolic Q.cs ↑L) : IsNF Q L (g*u*g⁻¹) 1 := by
  let W := parabolic Q.cs (↑L : Set Q.B)
  have hi (x : Q.B →₀ ℝ) : dlin Q (1 : Equiv.Perm Q.B) x = x := by
    change Finsupp.mapDomain id x = x
    exact Finsupp.mapDomain_id
  have normal (x : Q.B →₀ ℝ) : vec Q u x = x ↔ ∀ i ∈ L, grp Q (Q.cs.simple i) x = x := by
    have h := hn.2.2 x
    change vec Q u (dlin Q 1 x) = x ↔ _ at h
    simpa only [hi,and_true] using h
  refine ⟨hn.1,W.mul_mem (W.mul_mem hg hn.2.1) (W.inv_mem hg),fun x => ?_⟩
  change vec Q (g*u*g⁻¹) (dlin Q 1 x) = x ↔ _
  simp only [hi,and_true]
  have conj := fixed_conj Q u g⁻¹ x
  rw [inv_inv] at conj
  rw [conj,normal]
  constructor
  · intro h
    have he : vec Q g⁻¹ x = x :=
      (parabolic_fixes Q L h hg).symm.trans (F16.Glue.geometricRepresentation_apply_inv_apply Q.cs g x)
    rwa [he] at h
  · intro h
    rwa [show vec Q g⁻¹ x = x from parabolic_fixes Q L h (W.inv_mem hg)]

theorem dimLowerAt22 (Q : CoxFactor) (F : Refl) (u : Q.G) (L : Finset Q.B)
    (hJL : ∀ j, InJ Q F j → j ∈ L)
    (hc : ∀ g ∈ parabolic Q.cs ↑L, NL Q F L (g*u*g⁻¹) ≤ (piece Q (some F) (g*u*g⁻¹) 1).sup Finset.card) :
    (rhoL Q F L u : ℤ) ≤ dim (piece Q (some F) u 1) + 1 := by
  classical
  rw [rho_eq_sup22 Q F u L hJL]
  have hlocal : ∀ g ∈ parabolic Q.cs ↑L,
      NL Q F L (g*u*g⁻¹) ≤ (piece Q (some F) u 1).sup Finset.card := by
    intro g hg
    have hd := (F11.simpIso_homIso _ _ (Extreme.conjugate_piece Q F u g)).1
    have hh := hc g hg
    unfold dim at hd
    omega
  have hsup : NstarL Q F L u ≤ (piece Q (some F) u 1).sup Finset.card := by
    apply csSup_le
    · exact ⟨_,1,(parabolic Q.cs ↑L).one_mem,rfl⟩
    · rintro n ⟨g,hg,rfl⟩
      exact hlocal g hg
  unfold dim
  omega

theorem of_pointwise22 (h : ∀ (Q : CoxFactor) (F : Refl) (u : Q.G) (L : Finset Q.B),
    IsNF Q L u 1 → (∀ j, InJ Q F j → j ∈ L) → NL Q F L u ≤ (piece Q (some F) u 1).sup Finset.card) :
    DimLowerJL := by
  intro Q F u L hn hJL
  exact dimLowerAt22 Q F u L hJL (fun g hg => h Q F _ L (nf_parabolic_conjugate22 Q L hn hg) hJL)

end Dimension

section Basis3

variable {B G : Type} [Fintype B] [Group G] [Finite G] {M : CoxeterMatrix B}

variable (cs : CoxeterSystem M G) (χ : Bicolouring cs)

theorem basis3WhiteSimple {j : B} (hj : χ.colour j = false) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot j) = -simpleRoot j := by
  classical
  rw [F44.Bridge.prod_apply, Finset.sum_eq_single j]
  · rw [F16.Glue.geometricForm_simpleRoot_self]
    module
  · intro k hk hkj
    rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hkj ((Finset.mem_filter.mp hk).2.trans hj.symm)]
    simp
  · simp [hj]

theorem basis3BlackCoord (v : B →₀ ℝ) {j : B} (hj : χ.colour j = false) :
    (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) v) j = v j := by
  classical
  rw [F44.Bridge.prod_apply,Finsupp.sub_apply,Finsupp.finsetSum_apply]
  have hz : ∀ k ∈ Finset.univ.filter (fun k => χ.colour k = true), k ≠ j := by
    intro k hk he
    subst k
    simp [hj] at hk
  rw [Finset.sum_eq_zero]
  · simp
  · intro k hk
    simp [simpleRoot, Finsupp.single_apply, hz k hk]

theorem basis3WhiteCoord (v : B →₀ ℝ) {j : B} (hj : χ.colour j = false)
    (hnb : ¬ ∃ k, χ.colour k = true ∧ v = -simpleRoot k) :
    (Rphi χ v) j = (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) v) j := by
  classical
  rw [Rphi]
  split
  · rename_i h
    obtain ⟨k,hk,rfl⟩ := h
    rw [basis3WhiteSimple cs χ hk]
  · rw [F16.Glue.geometricRepresentation_mul_apply,basis3BlackCoord cs χ _ hj]

/-- Compatibility with each rotated negative simple root detects one coefficient
of a face relation. This proves independence with reducible parabolic systems allowed. -/
theorem basis3Roots (f : Finset (B →₀ ℝ)) (hf : f ∈ gammaC χ) :
    LinearIndependent ℝ (fun a : ↥f => (a.val : B →₀ ℝ)) := by
  classical
  obtain ⟨hfA,hfc⟩ := Finset.mem_filter.mp hf
  have hmem (a : ↥f) : a.val ∈ aPos cs := Finset.mem_powerset.mp hfA a.property
  let x (n : ℕ) (a : ↥f) := (Rphi χ)^[n] a.val
  have next (n : ℕ) (a : ↥f) : x (n+1) a = Rphi χ (x n a) := Function.iterate_succ_apply' _ _ _
  have other {n : ℕ} {a : ↥f} {j : B} (ha : x n a = -simpleRoot j) (b : ↥f) (hba : b ≠ a) :
      x n b j = 0 :=
    ((F49.compat_c1 cs χ).2 a.val (hmem a) b.val (hmem b) n j ha).1
      (hfc _ a.property _ b.property (fun e => hba (Subtype.ext e.symm)))
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  let S (n : ℕ) := ∑ b : ↥f, c b • x n b
  have detect {n : ℕ} {j : B} {b : ↥f} (hb : x n b = -simpleRoot j) :
      (∑ d : ↥f, c d * (x n d j)) = -c b := by
    rw [Finset.sum_eq_single b]
    · simp [hb,simpleRoot]
    · intro d _ hdb
      rw [other hb d hdb,mul_zero]
    · simp
  have kill {n : ℕ} (hz : S n = 0) {b : ↥f} {j : B} (hb : x n b = -simpleRoot j) : c b = 0 := by
    have h := congrArg (fun v : B →₀ ℝ => v j) hz
    simp only [S,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.zero_apply] at h
    rw [detect hb] at h
    simpa using h
  have hz : ∀ n, S n = 0 := by
    intro n
    induction n with
    | zero => exact hc
    | succ n ih =>
      let w := F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)
      let g := F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
      have hw {b : ↥f} {j : B} (hj : χ.colour j = false) (hb : x n b = simpleRoot j) : c b = 0 := by
        have hneg : x (n+1) b = -simpleRoot j := by
          rw [next,Rphi,if_pos ⟨j,hj,hb⟩,hb]
        have ev : (∑ d : ↥f, c d * (x (n+1) d j)) = (w (S n)) j := by
          simp only [S,map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
          apply Finset.sum_congr rfl
          intro d _
          by_cases hbad : ∃ k, χ.colour k = true ∧ x n d = -simpleRoot k
          · obtain ⟨k,_,hd⟩ := hbad
            simp [kill ih hd]
          · rw [next,basis3WhiteCoord cs χ _ hj hbad]
        rw [detect hneg,ih,map_zero,Finsupp.zero_apply] at ev
        simpa using ev
      calc
        S (n+1) = ∑ b : ↥f, c b • (g (x n b)) := by
          apply Finset.sum_congr rfl
          intro b _
          rw [next,Rphi]
          split
          · rename_i he
            obtain ⟨j,hj,hb⟩ := he
            simp [hw hj hb]
          · split
            · rename_i he
              obtain ⟨j,_,hb⟩ := he
              simp [kill ih hb]
            · rfl
        _ = g (S n) := by simp [S]
        _ = 0 := by rw [ih,map_zero]
  obtain ⟨n,j,hn⟩ := (F49.rot_neg cs χ).1 a.val (hmem a)
  exact kill (hz n) hn

/-- A zero linear combination with compatible positive and negative supports has zero coefficients. -/
theorem basis3Signed (f : Finset (B →₀ ℝ)) (hf : f ⊆ aPos cs) (c : ↥f → ℝ)
    (hcompat : ∀ a b : ↥f, a ≠ b → 0 < c a * c b → Compat χ a.val b.val)
    (hc : ∑ a : ↥f, c a • a.val = 0) : ∀ a, c a = 0 := by
  classical
  let x (n : ℕ) (a : ↥f) := (Rphi χ)^[n] a.val
  have next (n : ℕ) (a : ↥f) : x (n+1) a = Rphi χ (x n a) := Function.iterate_succ_apply' _ _ _
  have hr := F44.Bridge.rphi_bijOn cs χ
  have hm (n : ℕ) (a : ↥f) : x n a ∈ aPos cs := hr.mapsTo.iterate n (hf a.property)
  have inj (n : ℕ) : Function.Injective (x n) := by
    induction n with
    | zero => exact Subtype.val_injective
    | succ n ih =>
      intro a b he
      rw [next,next] at he
      exact ih (hr.injOn (hm _ _) (hm _ _) he)
  let S (n : ℕ) := ∑ b : ↥f, c b • x n b
  have zeroAt {n : ℕ} {j : B} {a : ↥f} (hn : x n a = -simpleRoot j)
      (hcoord : (∑ b : ↥f, c b * x n b j) = 0) : c a = 0 := by
    by_contra hca
    have nonneg (b : ↥f) (hb : b ≠ a) : 0 ≤ x n b j := by
      rcases (F44.Bridge.mem_aPos cs _).1 (hm n b) with hh | ⟨k,hk⟩
      · exact hh.2 j
      · have hkj : k ≠ j := by
          rintro rfl
          exact hb (inj n (hk.trans hn.symm))
        simp [hk,simpleRoot,Finsupp.single_apply,hkj]
    have nonpos (b : ↥f) (_ : b ∈ Finset.univ) : c a * (c b * x n b j) ≤ 0 := by
      by_cases he : b=a
      · subst b
        simpa [hn,simpleRoot] using (mul_self_nonneg (c a))
      by_cases hsign : 0 < c a * c b
      · have hz' := ((F49.compat_c1 cs χ).2 a.val (hf a.property) b.val (hf b.property) n j hn).1
          (hcompat a b (Ne.symm he) hsign)
        change x n b j = 0 at hz'
        simp [hz']
      · rw [← mul_assoc]
        exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hsign) (nonneg b he)
    have strict : ∃ b ∈ (Finset.univ : Finset ↥f), c a * (c b * x n b j) < 0 := by
      refine ⟨a,Finset.mem_univ _,?_⟩
      simpa [hn,simpleRoot] using (mul_self_pos.mpr hca)
    have hh := Finset.sum_lt_sum nonpos strict
    rw [←Finset.mul_sum,hcoord,mul_zero,Finset.sum_const_zero] at hh
    exact (lt_irrefl 0) hh
  have kill {n : ℕ} (hz : S n = 0) {b : ↥f} {j : B} (hb : x n b = -simpleRoot j) : c b = 0 := by
    apply zeroAt hb
    have h := congrArg (fun v : B →₀ ℝ => v j) hz
    simpa only [S,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.zero_apply] using h
  have hz : ∀ n, S n = 0 := by
    intro n
    induction n with
    | zero => exact hc
    | succ n ih =>
      let w := F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)
      let g := F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
      have hw {b : ↥f} {j : B} (hj : χ.colour j = false) (hb : x n b = simpleRoot j) : c b = 0 := by
        have hneg : x (n+1) b = -simpleRoot j := by
          rw [next,Rphi,if_pos ⟨j,hj,hb⟩,hb]
        have ev : (∑ d : ↥f, c d * (x (n+1) d j)) = (w (S n)) j := by
          simp only [S,map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
          apply Finset.sum_congr rfl
          intro d _
          by_cases hbad : ∃ k, χ.colour k = true ∧ x n d = -simpleRoot k
          · obtain ⟨k,_,hd⟩ := hbad
            simp [kill ih hd]
          · rw [next,basis3WhiteCoord cs χ _ hj hbad]
        rw [ih,map_zero,Finsupp.zero_apply] at ev
        exact zeroAt hneg ev
      calc
        S (n+1) = ∑ b : ↥f, c b • (g (x n b)) := by
          apply Finset.sum_congr rfl
          intro b _
          rw [next,Rphi]
          split
          · rename_i he
            obtain ⟨j,hj,hb⟩ := he
            simp [hw hj hb]
          · split
            · rename_i he
              obtain ⟨j,_,hb⟩ := he
              simp [kill ih hb]
            · rfl
        _ = g (S n) := by simp [S]
        _ = 0 := by rw [ih,map_zero]
  intro a
  obtain ⟨n,j,hn⟩ := (F49.rot_neg cs χ).1 a.val (hf a.property)
  exact kill (hz n) hn

/-- Strictly positive combinations have a unique supporting cluster face. -/
theorem basis3Unique {f g : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) (hg : g ∈ gammaC χ)
    {v : B →₀ ℝ} (uf : (B →₀ ℝ) → ℝ) (ug : (B →₀ ℝ) → ℝ)
    (hfpos : ∀ a ∈ f, 0 < uf a) (hgpos : ∀ a ∈ g, 0 < ug a)
    (hfv : ∑ a ∈ f, uf a • a = v) (hgv : ∑ a ∈ g, ug a • a = v) : f = g := by
  classical
  let s := f ∪ g
  let df (x : B →₀ ℝ) := if x ∈ f then uf x else 0
  let dg (x : B →₀ ℝ) := if x ∈ g then ug x else 0
  let c (a : ↥s) := df a.val - dg a.val
  have dfpos (x : B →₀ ℝ) : 0 ≤ df x := by
    by_cases h : x ∈ f
    · simpa [df,h] using (hfpos x h).le
    · simp [df,h]
  have dgpos (x : B →₀ ℝ) : 0 ≤ dg x := by
    by_cases h : x ∈ g
    · simpa [dg,h] using (hgpos x h).le
    · simp [dg,h]
  have cf (a : ↥s) (h : 0 < c a) : a.val ∈ f := by
    by_contra hn
    have nz := dgpos a.val
    simp only [c,df,if_neg hn,zero_sub,neg_pos] at h
    exact (not_lt_of_ge nz) h
  have cg (a : ↥s) (h : c a < 0) : a.val ∈ g := by
    by_contra hn
    have nz := dfpos a.val
    simp only [c,dg,if_neg hn,sub_zero] at h
    exact (not_lt_of_ge nz) h
  have hsA : s ⊆ aPos cs := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_powerset.mp (Finset.mem_filter.mp hf).1 h
    · exact Finset.mem_powerset.mp (Finset.mem_filter.mp hg).1 h
  have hc : ∀ a : ↥s, c a = 0 := by
    apply basis3Signed cs χ s hsA c
    · intro a b hne h
      have hab : a.val ≠ b.val := fun e => hne (Subtype.ext e)
      rcases mul_pos_iff.mp h with hh | hh
      · exact (Finset.mem_filter.mp hf).2 _ (cf _ hh.1) _ (cf _ hh.2) hab
      · exact (Finset.mem_filter.mp hg).2 _ (cg _ hh.1) _ (cg _ hh.2) hab
    · change (∑ a ∈ s.attach, (df a.val - dg a.val) • a.val) = 0
      rw [Finset.sum_attach s (fun x => (df x - dg x) • x)]
      simp only [sub_smul,Finset.sum_sub_distrib]
      have h1 : (∑ a ∈ s, df a • a) = ∑ a ∈ f, uf a • a := by
        simp only [df,ite_smul,zero_smul,←Finset.sum_filter]
        congr 1
        ext x
        simp [s]
      have h2 : (∑ a ∈ s, dg a • a) = ∑ a ∈ g, ug a • a := by
        simp only [dg,ite_smul,zero_smul,←Finset.sum_filter]
        congr 1
        ext x
        simp [s]
      rw [h1,h2,hfv,hgv,sub_self]
  ext x
  constructor
  · intro hx
    by_contra hn
    have h := hc ⟨x,Finset.mem_union_left _ hx⟩
    simp [c,df,dg,hx,hn,ne_of_gt (hfpos x hx)] at h
  · intro hx
    by_contra hn
    have h := hc ⟨x,Finset.mem_union_right _ hx⟩
    simp [c,df,dg,hx,hn,ne_of_gt (hgpos x hx)] at h

end Basis3

section FirstBlockSheets

noncomputable def partner3 (Q : CoxFactor) (F : Refl) (a : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  grp Q (Q.chi.prod (!(jColour F))) a

noncomputable def sheetVertex3 (Q : CoxFactor) (p : Q.G) (a : Q.B →₀ ℝ) : CPFVtx Q.B :=
  ⟨a, grp Q p (lam Q a)⟩

open Classical in
noncomputable def sheetOrbitPairs3 (Q : CoxFactor) (F : Refl) (T : Finset (Q.B →₀ ℝ)) :=
  T.image (fun a => ({a,partner3 Q F a} : Finset _))

open Classical in
noncomputable def sheetOrbitFace3 (Q : CoxFactor) (F : Refl) (p : Q.G) (T : Finset (Q.B →₀ ℝ)) :=
  (sheetOrbitPairs3 Q F T).image (fun A => AtomOf.mk (A.image (sheetVertex3 Q p)))

theorem pair_atom3 {V : Type} [LinearOrder V] {X : Finset (Finset V)} {f : V → V}
    {x y : V} (hxy : f x = y) (hyx : f y = x) (hface : {x,y} ∈ X) : {x,y} ∈ atoms X f := by
  classical
  refine Finset.mem_filter.mpr ⟨hface,⟨x,by simp⟩,by simp [hxy,hyx,Finset.pair_comm],?_⟩
  intro t _ ht hn hft
  have hmap {k : V} (hk : k ∈ t) : f k ∈ t := hft ▸ Finset.mem_image_of_mem f hk
  obtain ⟨k,hk⟩ := hn
  have hk' := ht hk
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk'
  rcases hk' with rfl | rfl
  · have hy : y ∈ t := hxy ▸ hmap hk
    exact Finset.Subset.antisymm ht (Finset.insert_subset hk (Finset.singleton_subset_iff.mpr hy))
  · have hx : x ∈ t := hyx ▸ hmap hk
    exact Finset.Subset.antisymm ht (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hk))

theorem sheetOrbitFace3_card (Q : CoxFactor) (F : Refl) (p : Q.G) (T : Finset (Q.B →₀ ℝ)) :
    (sheetOrbitFace3 Q F p T).card = (sheetOrbitPairs3 Q F T).card := by
  apply Finset.card_image_of_injective
  intro A B h
  have hw := congrArg (fun A : AtomOf (CPFVtx Q.B) => A.val.image CPFVtx.root) h
  simpa [Finset.image_image,Function.comp_def,sheetVertex3] using hw

theorem sheetVertex3_pt (Q : CoxFactor) (p : Q.G) (a : Q.B →₀ ℝ) :
    (sheetVertex3 Q p a).pt = grp Q (p * (cw Q)⁻¹) (xv Q.chi a) := by
  have hi : (cw Q)⁻¹ = cw Q := inv_eq_of_mul_eq_one_left (F44.Bridge.prod_mul_self Q.cs Q.chi false)
  rw [hi]
  exact (vec_mul Q p (cw Q) (xv Q.chi a)).symm

theorem lam_partner3 (Q : CoxFactor) (F : Refl) (u : Q.G) (x : CPFVtx Q.B)
    (hx : x ∈ verts (cpf Q.cs Q.chi)) (hB : ¬ ∃ i, InJ Q F i ∧ x.root = -simpleRoot i) :
    (pieceT Q (some F) u 1 x).root = partner3 Q F x.root ∧
    lam Q (partner3 Q F x.root) = -(grp Q (Q.chi.prod (jColour F)) (lam Q x.root)) := by
  classical
  have hr := (vertex_formula Q F u x hx).1
  rw [if_neg (show ¬ negLabel Q F x.root from hB)] at hr
  have hv := (B_partner Q F u x hx hB).2
  change xv Q.chi (pieceT Q (some F) u 1 x).root = _ at hv
  rw [hr] at hv
  refine ⟨hr,?_⟩
  have hcc : cw Q * cw Q = 1 := F44.Bridge.prod_mul_self Q.cs Q.chi false
  have hw : cw Q * complementWord Q F = Q.chi.prod (jColour F) * cw Q := by
    cases F with
    | S => rfl
    | SR =>
      change cw Q * (cw Q * Q.chi.prod true * cw Q) = _
      rw [← mul_assoc,← mul_assoc,hcc,one_mul]
      rfl
  unfold lam
  rw [show xv Q.chi (partner3 Q F x.root) = _ from hv,map_neg]
  apply congrArg Neg.neg
  change vec Q (cw Q) (vec Q (complementWord Q F) _) = vec Q _ (vec Q _ _)
  rw [← vec_mul,← vec_mul,hw]

theorem sheet_face_of_carrier3 (Q : CoxFactor) (F : Refl) (u : Q.G) (L : Finset Q.B)
    (p : Q.G) (hp : p ∈ parabolic Q.cs ↑L) (T : Finset (Q.B →₀ ℝ)) (hΓ : T ∈ gammaC Q.chi)
    (hB : ∀ a ∈ T, ¬ ∃ i, InJ Q F i ∧ a = -simpleRoot i)
    (hclosed : ∀ a ∈ T, partner3 Q F a ∈ T)
    (heq : ∀ a ∈ T, grp Q (p⁻¹*u*p) (lam Q a) = grp Q (Q.chi.prod (jColour F)) (lam Q a)) :
    sheetOrbitFace3 Q F p T ∈ Ublk Q F u 1 L (cw Q)⁻¹ := by
  classical
  let v := sheetVertex3 Q p
  let f := partner3 Q F
  let S := T.image v
  let A (t : Finset (Q.B →₀ ℝ)) : AtomOf (CPFVtx Q.B) := ⟨t.image v⟩
  let σ := sheetOrbitFace3 Q F p T
  have hS : S ∈ cpf Q.cs Q.chi := by
    apply (F44.Bridge.mem_cpf_iff _ _ _).mpr
    refine ⟨T,hΓ,p*(cw Q)⁻¹,fun x => ?_⟩
    change x ∈ T.image v ↔ _
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a,ha,F58.ProjApi.cpfvtx_eq rfl (sheetVertex3_pt Q p a).symm⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a,ha,F58.ProjApi.cpfvtx_eq rfl (sheetVertex3_pt Q p a)⟩
  have hv (a) (ha : a ∈ T) : v a ∈ verts (cpf Q.cs Q.chi) :=
    F16.cpf_face_subset_verts Q.cs Q.chi S hS (Finset.mem_image_of_mem v ha)
  let g := pieceT Q (some F) u 1
  have hfv (a) (ha : a ∈ T) : g (v a) = v (f a) := by
    obtain ⟨hr,hpar⟩ := lam_partner3 Q F u (v a) (hv a ha) (hB a ha)
    have hpt := (B_partner Q F u (v a) (hv a ha) (hB a ha)).1
    apply F58.ProjApi.cpfvtx_eq hr
    change (pieceT Q (some F) u 1 (v a)).pt = grp Q p (lam Q (partner3 Q F a))
    change lam Q (partner3 Q F a) = -(grp Q (Q.chi.prod (jColour F)) (lam Q a)) at hpar
    rw [hpt,hpar,map_neg,← heq a ha]
    apply congrArg Neg.neg
    change vec Q u (vec Q p _) = vec Q p (vec Q (p⁻¹*u*p) _)
    rw [← vec_mul,← vec_mul,show p*(p⁻¹*u*p) = u*p by group]
  have hff (a) : f (f a) = a := by
    change vec Q (Q.chi.prod _) (vec Q (Q.chi.prod _) _) = _
    rw [← vec_mul,F44.Bridge.prod_mul_self]
    simp [vec,grp]
  have hpairval (a) : (A {a,f a}).val = {v a,v (f a)} := by simp [A]
  have hσ (b) : b ∈ σ ↔ ∃ a ∈ T, A {a,f a} = b := by
    simp [σ,sheetOrbitFace3,sheetOrbitPairs3,A,v,f]
  have hunion : σ.biUnion AtomOf.val = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨b,hb,hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨a,ha,rfl⟩ := (hσ _).mp hb
      rw [hpairval] at hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_image_of_mem v ha
      · exact Finset.mem_image_of_mem v (hclosed a ha)
    · rintro hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_biUnion.mpr ⟨_,(hσ _).mpr ⟨a,ha,rfl⟩,hpairval a ▸ Finset.mem_insert_self _ _⟩
  have hpiece : σ ∈ piece Q (some F) u 1 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,hunion ▸ hS⟩
    intro b hb
    obtain ⟨a,ha,rfl⟩ := (hσ _).mp hb
    let t := A {a,f a}
    have ht := (hσ _).mpr ⟨a,ha,rfl⟩
    have hs : {v a,v (f a)} ⊆ S := by
      rw [← hunion,← hpairval]
      exact Finset.subset_biUnion_of_mem AtomOf.val ht
    have hyx : g (v (f a)) = v a := (hfv _ (hclosed a ha)).trans (congrArg v (hff a))
    have hat := pair_atom3 (hfv a ha) hyx ((F16.cpf_isComplex Q.cs Q.chi).2 _ hS _ hs)
    exact Finset.mem_map.mpr ⟨_,hat,congrArg AtomOf.mk (hpairval a).symm⟩
  refine Finset.mem_filter.mpr ⟨hpiece,p,hp,?_⟩
  intro b hb x hx
  have hmem : x ∈ S := hunion ▸ Finset.mem_biUnion.mpr ⟨b,hb,hx⟩
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hmem
  exact sheetVertex3_pt Q p a

theorem partner3_involutive (Q : CoxFactor) (F : Refl) : Function.Involutive (partner3 Q F) := by
  intro x
  change vec Q (Q.chi.prod _) (vec Q (Q.chi.prod _) _) = _
  rw [← vec_mul,F44.Bridge.prod_mul_self]
  exact F16.Glue.geometricRepresentation_one_apply Q.cs x

theorem partner3_restrict (Q : CoxFactor) (F : Refl) (L : Finset Q.B) (d : Q.B →₀ ℝ)
    (hs : ∀ i, i ∉ L → d i = 0)
    (ho : ∀ i ∈ L, ¬InJ Q F i → F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) d = 0) :
    (partner3 Q F d).filter (·∈L) = d := by
  classical
  ext i
  rw [Finsupp.filter_apply]
  by_cases hi : i ∈ L
  · rw [if_pos hi]
    change (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod (!(jColour F))) d) i = _
    rw [F44.Bridge.prod_apply,Finsupp.sub_apply,Finsupp.finsetSum_apply,Finset.sum_eq_zero,sub_zero]
    intro j hj
    by_cases he : j = i
    · subst j
      have hnj : ¬ InJ Q F i := by
        have hc := (Finset.mem_filter.mp hj).2
        cases F <;> simp_all [jColour,InJ]
      simp [ho i hi hnj]
    · simp [simpleRoot,Finsupp.single_apply,he]
  · rw [if_neg hi,hs i hi]

theorem averagedLift3 (Q : CoxFactor) (F : Refl) (L : Finset Q.B) (d : Q.B →₀ ℝ)
    (hs : ∀ i, i ∉ L → d i = 0)
    (ho : ∀ i ∈ L, ¬InJ Q F i → F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) d = 0) :
    (d + partner3 Q F d).filter (·∈L) = d+d ∧
    partner3 Q F (d + partner3 Q F d) = d + partner3 Q F d := by
  classical
  constructor
  · have hd : d.filter (·∈L) = d := by
      ext i
      by_cases h : i∈L <;> simp [Finsupp.filter_apply,h,hs]
    rw [Finsupp.filter_add,hd,partner3_restrict Q F L d hs ho]
  · change grp Q _ (d+partner3 Q F d) = d+_
    rw [map_add]
    exact ((congrArg (fun x => partner3 Q F d + x) (partner3_involutive Q F d)).trans (add_comm ..))

def RootRelint3 {B : Type} (T : Finset (B →₀ ℝ)) (x : B →₀ ℝ) : Prop :=
  ∃ w : (B →₀ ℝ) → ℝ, (∀ a ∈ T, 0 < w a) ∧ ∑ a ∈ T, w a • a = x

theorem rootFace3 {Q : CoxFactor} {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi) :
    s.image CPFVtx.root ∈ gammaC Q.chi := by
  classical
  obtain ⟨f,hf,w,h⟩ := (F44.Bridge.mem_cpf_iff Q.cs Q.chi s).mp hs
  have he : s.image CPFVtx.root = f := by
    ext a
    constructor
    · intro ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨r,hr,rfl⟩ := (h x).mp hx
      exact hr
    · intro ha
      exact Finset.mem_image.mpr ⟨_,(h _).mpr ⟨a,ha,rfl⟩,rfl⟩
  rwa [he]

theorem carrier3_B (Q : CoxFactor) (F : Refl) (T : Finset (Q.B →₀ ℝ)) (x : Q.B →₀ ℝ)
    (hT : T ∈ gammaC Q.chi) (hx : RootRelint3 T x) (hn : ∀ i, InJ Q F i → 0 ≤ x i) :
    ∀ a ∈ T, ¬∃ i, InJ Q F i ∧ a = -simpleRoot i := by
  classical
  obtain ⟨w,hw,hs⟩ := hx
  intro a ha
  rintro ⟨i,hi,rfl⟩
  have hface := (F44.Bridge.mem_gammaC_iff Q.chi T).mp hT
  have hz (b) (hb : b ∈ T) (hne : b ≠ -simpleRoot i) : b i = 0 := by
    rcases (F44.Bridge.mem_aPos Q.cs b).mp (hface.1 hb) with hpos | ⟨j,rfl⟩
    · exact (F44.Bridge.compat_neg_simpleRoot Q.cs Q.irr Q.chi i hpos).mp
        (hface.2 _ ha _ hb hne.symm)
    · have hji : j ≠ i := by rintro rfl; exact hne rfl
      simp [simpleRoot,Finsupp.single_apply,hji]
  have hc := congrArg (fun z : Q.B →₀ ℝ => z i) hs
  rw [Finsupp.finsetSum_apply,Finset.sum_eq_single (-simpleRoot i)] at hc
  · have hwi := hw _ ha
    have hxi := hn i hi
    simp [simpleRoot] at hc hwi
    linarith
  · intro b hb hne
    simp [hz b hb hne]
  · exact fun h => (h ha).elim

theorem carrier3_closed (Q : CoxFactor) (F : Refl) (T : Finset (Q.B →₀ ℝ)) (x : Q.B →₀ ℝ)
    (hT : T ∈ gammaC Q.chi) (hx : RootRelint3 T x)
    (hB : ∀ a ∈ T, ¬∃ i, InJ Q F i ∧ a = -simpleRoot i)
    (hf : partner3 Q F x = x)
    (huniq : ∀ T' ∈ gammaC Q.chi, RootRelint3 T' x → T' = T) :
    ∀ a ∈ T, partner3 Q F a ∈ T := by
  classical
  let f := partner3 Q F
  let v (a : Q.B →₀ ℝ) : CPFVtx Q.B := ⟨a,grp Q 1 (xv Q.chi a)⟩
  let S := T.image v
  have hS : S ∈ cpf Q.cs Q.chi :=
    (F44.Bridge.mem_cpf_iff _ _ _).mpr ⟨T,hT,1,fun _ => Finset.mem_image⟩
  have he (a) (ha : a ∈ T) : (pieceT Q (some F) 1 1 (v a)).root = f a :=
    (lam_partner3 Q F 1 (v a) (F16.cpf_face_subset_verts Q.cs Q.chi S hS (Finset.mem_image_of_mem v ha)) (hB a ha)).1
  have hTf : T.image f ∈ gammaC Q.chi := by
    have hG := rootFace3 (untwisted_maps_face Q F 1 hS)
    change ((T.image v).image (pieceT Q (some F) 1 1)).image CPFVtx.root ∈ gammaC Q.chi at hG
    rw [Finset.image_image,Finset.image_image] at hG
    have hh := Finset.image_congr (s := T) (fun a ha => he a ha)
    rwa [← hh]
  obtain ⟨w,hw,hx⟩ := hx
  have hf2 := partner3_involutive Q F
  have hf' : RootRelint3 (T.image f) x := by
    refine ⟨w ∘ f,?_,?_⟩
    · rintro _ hb
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
      simpa [f,Function.comp_def,hf2 a] using hw a ha
    · rw [Finset.sum_image (fun a _ b _ h => hf2.injective h)]
      calc
        ∑ a ∈ T, (w ∘ f) (f a) • f a = grp Q (Q.chi.prod (!(jColour F))) (∑ a ∈ T, w a • a) := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i hi
          rw [Function.comp_apply,show f (f i) = i from hf2 i,map_smul]
          rfl
        _ = x := hx ▸ hf
  have hresult := huniq _ hTf hf'
  intro a ha
  exact hresult ▸ Finset.mem_image_of_mem f ha

end FirstBlockSheets

section CarrierProjection

variable (Q : CoxFactor) (F : Refl) (L : Finset Q.B)

noncomputable abbrev projection3_form := F16.CoxeterMatrix.geometricForm Q.M

theorem projection3_pairing (a : Q.B →₀ ℝ) (i : Q.B) :
    projection3_form Q (simpleRoot i) (lam Q a) = if Q.chi.colour i then a i / 2 else -(a i / 2) := by
  have H := F44.Orth.form_selfAdj Q.cs (F44.Bridge.prod_mul_self Q.cs Q.chi false) (simpleRoot i) (xv Q.chi a)
  change projection3_form Q (grp Q (cw Q) (simpleRoot i)) (xv Q.chi a) = projection3_form Q (simpleRoot i) (lam Q a) at H
  rw [← H]
  cases hi : Q.chi.colour i with
  | true => exact (F44.form_xv Q.cs Q.chi a).2 i hi
  | false =>
    have hw : grp Q (cw Q) (simpleRoot i) = -simpleRoot i := by
      change F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (simpleRoot i) = _
      rw [F44.Bridge.prod_apply,Finset.sum_eq_single i]
      · rw [F16.Glue.geometricForm_simpleRoot_self]
        module
      · intro j hj hji
        rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hji
          ((Finset.mem_filter.mp hj).2.trans hi.symm)]
        simp
      · simp [hi]
    rw [hw]
    change F16.CoxeterMatrix.geometricForm Q.M (-simpleRoot i) (xv Q.chi a) = -(a i / 2)
    rw [map_neg,LinearMap.neg_apply,(F44.form_xv Q.cs Q.chi a).1 i hi]

theorem projection3_sum_colour (a : Q.B →₀ ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = jColour F), a i • simpleRoot i =
      partJ Q F a := by
  classical
  ext j
  rw [Finsupp.finsetSum_apply,partJ,Finsupp.filter_apply]
  by_cases h : InJ Q F j
  · rw [if_pos h,Finset.sum_eq_single j]
    · simp [simpleRoot]
    · intro i hi hij
      simp [simpleRoot,Finsupp.single_apply,hij]
    · intro hn
      exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ j,h⟩)).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    have hij : i ≠ j := by rintro rfl; exact h (Finset.mem_filter.mp hi).2
    simp [simpleRoot,Finsupp.single_apply,hij]

theorem projection3_colour_pair (x : Q.B →₀ ℝ) (i : Q.B)
    (h : ∀ j, x j ≠ 0 → Q.chi.colour j = Q.chi.colour i) :
    projection3_form Q (simpleRoot i) x = x i := by
  classical
  rw [F16.Glue.geometricForm_comm]
  change F8.CoxeterMatrix.geometricForm Q.M x (simpleRoot i) = x i
  rw [F8.CH.form_eq_sum,Finset.sum_eq_single i]
  · change x i * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot i) = _
    rw [F16.Glue.geometricForm_simpleRoot_self,mul_one]
  · intro j hj hji
    change x j * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot i) = _
    rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hji
      (h j (Finsupp.mem_support_iff.mp hj)),mul_zero]
  · intro hi
    rw [Finsupp.notMem_support_iff.mp hi,zero_mul]

noncomputable def projection3_part : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) where
  toFun := partJ Q F
  map_add' x y := by
    ext i
    by_cases h : InJ Q F i <;> simp [partJ,Finsupp.filter_apply,h]
  map_smul' c x := by
    ext i
    by_cases h : InJ Q F i <;> simp [partJ,Finsupp.filter_apply,h]

theorem projection3_counted_span (u : Q.G) (z : Q.B →₀ ℝ)
    (hz : z ∈ Submodule.span ℝ {b | b ∈ PhiKL Q F L ∧ grp Q u (partJ Q F b) = -partJ Q F b}) :
    (∀ i ∈ L, ¬InJ Q F i → projection3_form Q (simpleRoot i) z = 0) ∧
      grp Q u (partJ Q F z) = -partJ Q F z := by
  let P := projection3_part Q F
  change (∀ i ∈ L, ¬InJ Q F i → projection3_form Q (simpleRoot i) z = 0) ∧ grp Q u (P z) = -P z
  induction hz using Submodule.span_induction with
  | mem x hx =>
    exact ⟨fun i hi hj => (F16.Glue.geometricForm_comm _ _).trans (hx.1.2.2 i hi hj),hx.2⟩
  | zero => simp
  | add x y hx hy ihx ihy =>
    refine ⟨fun i hi hj => by rw [map_add,ihx.1 i hi hj,ihy.1 i hi hj,add_zero], ?_⟩
    rw [map_add,map_add,ihx.2,ihy.2,neg_add]
  | smul c x hx ih =>
    refine ⟨fun i hi hj => by rw [map_smul,ih.1 i hi hj,smul_zero], ?_⟩
    rw [map_smul,map_smul,ih.2,smul_neg]

/-- Restricting an ambient label to the span of the counted parabolic labels makes
its first-block point satisfy the reflected sheet equation. -/
theorem firstBlockRay_of_counted_restriction (u : Q.G) (hu : u ∈ parabolic Q.cs ↑L)
    (hJL : ∀ i, InJ Q F i → i ∈ L) (a : Q.B →₀ ℝ)
    (hz : a.filter (· ∈ L) ∈ Submodule.span ℝ
      {b | b ∈ PhiKL Q F L ∧ grp Q u (partJ Q F b) = -partJ Q F b}) :
    grp Q u (lam Q a) = grp Q (Q.chi.prod (jColour F)) (lam Q a) := by
  classical
  let z := a.filter (· ∈ L)
  let p := partJ Q F z
  let c : ℝ := if jColour F then 1/2 else -(1/2)
  have hpa : p = partJ Q F a := by
    ext i
    by_cases h : InJ Q F i
    · simp [p,z,partJ,Finsupp.filter_apply,h,hJL i h]
    · simp [p,z,partJ,Finsupp.filter_apply,h]
  obtain ⟨hzero,hminus⟩ := projection3_counted_span Q F L u z hz
  change grp Q u p = -p at hminus
  have hdis : ∀ i ∈ L, projection3_form Q (simpleRoot i) (lam Q a - c • p) = 0 := by
    intro i hi
    have hzi : z i = a i := by simp [z,Finsupp.filter_apply,hi]
    rw [map_sub,map_smul,projection3_pairing]
    by_cases hj : InJ Q F i
    · have hp : projection3_form Q (simpleRoot i) p = a i := by
        rw [projection3_colour_pair]
        · simp [p,partJ,Finsupp.filter_apply,hj,hzi]
        · intro j h
          have hj' : InJ Q F j := by
            by_contra hn; exact h (by simp [p,partJ,Finsupp.filter_apply,hn])
          exact hj'.trans hj.symm
      rw [hp]
      change Q.chi.colour i = jColour F at hj
      rw [hj]; cases hd : jColour F <;> simp [c,hd] <;> ring
    · have hv : projection3_form Q (simpleRoot i) (z-p) = a i := by
        rw [projection3_colour_pair]
        · simp [p,partJ,Finsupp.filter_apply,hj,hzi]
        · intro j h
          have h' : ¬InJ Q F j := by
            intro hn; exact h (by simp [p,partJ,Finsupp.filter_apply,hn])
          change Q.chi.colour j ≠ jColour F at h'
          change Q.chi.colour i ≠ jColour F at hj
          cases h1 : Q.chi.colour i <;> cases h2 : Q.chi.colour j <;> cases h3 : jColour F <;> simp_all
      rw [map_sub,hzero i hi hj,zero_sub] at hv
      have hp : projection3_form Q (simpleRoot i) p = -(a i) := by linarith
      rw [hp]
      change Q.chi.colour i ≠ jColour F at hj
      cases h1 : Q.chi.colour i <;> cases h2 : jColour F <;> simp_all [c,h2] <;> ring
  have hfixed := parabolic_fixes Q L (y := lam Q a - c • p) (fun i hi => by
    change F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i) _ = _
    rw [F16.Glue.geometricRepresentation_simple_apply,hdis i hi]; simp) hu
  rw [map_sub,map_smul,hminus,smul_neg,sub_neg_eq_add] at hfixed
  have hprod : grp Q (Q.chi.prod (jColour F)) (lam Q a) = lam Q a - (2*c) • p := by
    change F16.CoxeterSystem.geometricRepresentation Q.cs _ (lam Q a) = _
    rw [F44.Bridge.prod_apply,hpa,← projection3_sum_colour Q F,Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hh := (Finset.mem_filter.mp hi).2
    rw [projection3_pairing,hh,smul_smul]
    cases hd : jColour F <;> simp [c,hd] <;> ring_nf
  rw [hprod]
  linear_combination (norm := module) hfixed

/-- Orthogonality to the opposite colour makes the J coordinates injective
on the linear span of the counted parabolic roots. -/
theorem partJ_injOn_counted_span (u : Q.G) :
    Set.InjOn (partJ Q F) (↑(Submodule.span ℝ
      {b | b ∈ PhiKL Q F L ∧ grp Q u (partJ Q F b) = -partJ Q F b}) :
      Set (Q.B →₀ ℝ)) := by
  classical
  intro x hx y hy hxy
  let z := x - y
  have hz : z ∈ Submodule.span ℝ
      {b | b ∈ PhiKL Q F L ∧ grp Q u (partJ Q F b) = -partJ Q F b} :=
    Submodule.sub_mem _ hx hy
  have hout' (t : Q.B →₀ ℝ) (ht : t ∈ Submodule.span ℝ
      {b | b ∈ PhiKL Q F L ∧ grp Q u (partJ Q F b) = -partJ Q F b}) :
      ∀ i ∉ L, t i = 0 := by
    induction ht using Submodule.span_induction with
    | mem w hw => exact hw.1.2.1
    | zero => simp
    | add a b ha hb ia ib =>
      intro i hi; simp only [Finsupp.add_apply,ia i hi,ib i hi,add_zero]
    | smul c a ha ih =>
      intro i hi; simp [Finsupp.smul_apply,ih i hi]
  have hout := hout' z hz
  have hzJ : partJ Q F z = 0 := by
    change projection3_part Q F (x-y) = 0
    rw [map_sub,sub_eq_zero]
    exact hxy
  have hperp := (projection3_counted_span Q F L u z hz).1
  by_contra hne
  have hp := F8.geometricForm_pos Q.cs z (sub_ne_zero.mpr hne)
  have hh : F8.CoxeterMatrix.geometricForm Q.M z z = 0 := by
    rw [F8.CH.form_eq_sum]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ L
    · by_cases hj : InJ Q F i
      · have hz' := congrArg (fun b : Q.B →₀ ℝ => b i) hzJ
        exact mul_eq_zero.mpr (Or.inl (by simpa [partJ,Finsupp.filter_apply,hj] using hz'))
      · exact mul_eq_zero.mpr (Or.inr (hperp i hi hj))
    · exact mul_eq_zero.mpr (Or.inl (hout i hi))
  exact hp.ne' hh

theorem partJ_independent_of_counted {ι : Type*} [Fintype ι]
    (u : Q.G) (b : ι → Q.B →₀ ℝ)
    (hb : ∀ i, b i ∈ PhiKL Q F L ∧ grp Q u (partJ Q F (b i)) = -partJ Q F (b i))
    (hli : LinearIndependent ℝ b) : LinearIndependent ℝ (fun i => partJ Q F (b i)) := by
  classical
  let S := Submodule.span ℝ {x | x ∈ PhiKL Q F L ∧ grp Q u (partJ Q F x) = -partJ Q F x}
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let x := ∑ i, c i • b i
  have hx : x ∈ S := S.sum_mem (fun i _ => S.smul_mem (c i) (Submodule.subset_span (hb i)))
  have hproj : partJ Q F x = partJ Q F 0 := by
    change projection3_part Q F (∑ i, c i • b i) = projection3_part Q F 0
    simp only [map_sum,map_smul,map_zero]
    exact hc
  have hz : x = 0 := partJ_injOn_counted_span Q F L u hx S.zero_mem hproj
  exact Fintype.linearIndependent_iff.mp hli c hz

end CarrierProjection

/-- Coordinate restriction of an ambient cluster fits inside a single closed cluster cone. -/
def RootConeRestriction3 : Prop :=
  ∀ (Q : CoxFactor) (L : Finset Q.B) (T : Finset (Q.B →₀ ℝ)), T ∈ gammaC Q.chi →
    ∃ C ∈ gammaC Q.chi, ∀ a ∈ T, ∃ p : (Q.B →₀ ℝ) → ℝ,
      (∀ b ∈ C, 0 ≤ p b) ∧ ∑ b ∈ C, p b • b = a.filter (·∈L)

/-- Each vector belongs to the relative interior of precisely one root cone. -/
def RootFanCarriers3 : Prop :=
  ∀ (Q : CoxFactor) (x : Q.B →₀ ℝ),
    ∃! T : Finset (Q.B →₀ ℝ), T ∈ gammaC Q.chi ∧ RootRelint3 T x

def ParabolicOrthogonalFamilies3 : Prop :=
  ∀ (Q : CoxFactor) (F : Refl) (L : Finset Q.B), (∀ i, InJ Q F i → i ∈ L) → ∀ S : Finset (Q.B →₀ ℝ),
    (∀ b ∈ S, b ∈ PhiKL Q F L) → S ∈ gammaC Q.chi

def ParabolicRootCarrier3 : Prop :=
  ∀ (Q : CoxFactor) (F : Refl) (L : Finset Q.B),
    (∀ i, InJ Q F i → i ∈ L) → L ≠ Finset.univ →
    ∀ S : Finset (Q.B →₀ ℝ), (∀ b ∈ S, b ∈ PhiKL Q F L) →
    ∀ d, RootRelint3 S d → ∃ T ∈ gammaC Q.chi,
      RootRelint3 T (d + partner3 Q F d) ∧
      ∀ a ∈ T, a.filter (·∈L) ∈ Submodule.span ℝ (↑S : Set (Q.B →₀ ℝ))

noncomputable def projection3_cut (Q : CoxFactor) (L : Finset Q.B) :
    (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) where
  toFun := fun a => a.filter (·∈L)
  map_add' x y := Finsupp.filter_add ..
  map_smul' c x := by
    ext i
    by_cases h : i ∈ L <;> simp [Finsupp.filter_apply,h]

/-- The positive support of a sum of nonnegative cone expansions contains every
individual support. Uniqueness of the carrier identifies that support. -/
theorem convex_restriction3 (Q : CoxFactor) (L : Finset Q.B)
    (S C T : Finset (Q.B →₀ ℝ)) (hC : C ∈ gammaC Q.chi)
    (v : (Q.B →₀ ℝ) → ℝ) (hv : ∀ a ∈ T, 0 < v a)
    (x : Q.B →₀ ℝ)
    (hx : ∑ a ∈ T, v a • a.filter (·∈L) = x)
    (hun : ∀ D ∈ gammaC Q.chi, RootRelint3 D x → D = S)
    (hr : ∀ a ∈ T, ∃ p : (Q.B →₀ ℝ) → ℝ,
      (∀ b ∈ C, 0 ≤ p b) ∧ ∑ b ∈ C, p b • b = a.filter (·∈L)) :
    ∀ a ∈ T, a.filter (·∈L) ∈ Submodule.span ℝ (↑S : Set (Q.B →₀ ℝ)) := by
  classical
  let p (a : Q.B →₀ ℝ) := if h : a ∈ T then (hr a h).choose else fun _ => 0
  have hp (a) (ha : a ∈ T) :
      (∀ b ∈ C, 0 ≤ p a b) ∧ ∑ b ∈ C, p a b • b = a.filter (·∈L) := by
    simpa only [p,dif_pos ha] using (hr a ha).choose_spec
  let g (b : Q.B →₀ ℝ) := ∑ a ∈ T, v a * p a b
  have hg (b) (hb : b ∈ C) : 0 ≤ g b := Finset.sum_nonneg fun a ha => mul_nonneg (hv a ha).le ((hp a ha).1 b hb)
  let D := C.filter (fun b => 0 < g b)
  have he : ∑ b ∈ D, g b • b = x := by
    calc
      _ = ∑ b ∈ C, g b • b := Finset.sum_subset (Finset.filter_subset _ _) (by
        intro b hb hd
        have hz : g b = 0 := le_antisymm (le_of_not_gt (fun h => hd (Finset.mem_filter.mpr ⟨hb,h⟩))) (hg b hb)
        rw [hz,zero_smul])
      _ = ∑ a ∈ T, v a • a.filter (·∈L) := by
        simp only [g,Finset.sum_smul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a ha
        rw [← (hp a ha).2,Finset.smul_sum]
        simp only [smul_smul]
      _ = x := hx
  have hDC : D ∈ gammaC Q.chi := by
    obtain ⟨hc,hcc⟩ := (F44.Bridge.mem_gammaC_iff _ _).mp hC
    exact (F44.Bridge.mem_gammaC_iff _ _).mpr ⟨fun a ha => hc (Finset.mem_filter.mp ha).1,
      fun a ha b hb => hcc a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1⟩
  have hDS := hun D hDC ⟨g,fun _ hb => (Finset.mem_filter.mp hb).2,he⟩
  intro a ha
  rw [← (hp a ha).2]
  apply Submodule.sum_mem
  intro b hb
  by_cases hz : p a b = 0
  · simp [hz]
  have hpos := mul_pos (hv a ha) (lt_of_le_of_ne ((hp a ha).1 b hb) (Ne.symm hz))
  have hle : v a * p a b ≤ g b := Finset.single_le_sum (fun i hi => mul_nonneg (hv i hi).le ((hp i hi).1 b hb)) ha
  apply Submodule.smul_mem
  apply Submodule.subset_span
  change b ∈ S
  rw [← hDS]
  exact Finset.mem_filter.mpr ⟨hb,hpos.trans_le hle⟩

theorem projection3_lift_family {Q : CoxFactor} {L : Finset Q.B}
    {G : Type} [Group G] [Finite G] {D : CoxeterMatrix L}
    (cs : CoxeterSystem D G) (χ : Bicolouring cs) {A : Finset (CPFVtx Q.B)}
    {φ : CPFVtx Q.B → CPFVtx L}
    (hbij : Set.BijOn φ ↑(verts (link (cpf Q.cs Q.chi) A)) ↑(verts (cpf cs χ)))
    (hfaces : ∀ s ⊆ verts (link (cpf Q.cs Q.chi) A),
      s ∈ link (cpf Q.cs Q.chi) A ↔ s.image φ ∈ cpf cs χ)
    (hroot : ∀ x ∈ verts (link (cpf Q.cs Q.chi) A), Finsupp.mapDomain Subtype.val (φ x).root = x.root)
    {U : Finset (CPFVtx L)} (hU : U ∈ cpf cs χ)
    (S : Finset (Q.B →₀ ℝ)) (hS : ∀ b ∈ S, ∃ x ∈ U, Finsupp.mapDomain Subtype.val x.root = b) :
    S ∈ gammaC Q.chi := by
  classical
  let X := link (cpf Q.cs Q.chi) A
  let t := (verts X).filter (fun y => φ y ∈ U)
  have ht : t.image φ = U := by
    ext x
    constructor
    · intro hm
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hm
      exact (Finset.mem_filter.mp hy).2
    · intro hx
      obtain ⟨y,hy,hyx⟩ := hbij.surjOn (F16.cpf_face_subset_verts cs χ U hU hx)
      exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,hyx ▸ hx⟩,hyx⟩
  have hX := (hfaces t (Finset.filter_subset _ _)).2 (ht ▸ hU)
  obtain ⟨f,hf,g,hg⟩ := (F44.Bridge.mem_cpf_iff Q.cs Q.chi t).mp (Finset.mem_filter.mp hX).1
  have inc : S ⊆ f := by
    intro b hb
    obtain ⟨x,hx,hb'⟩ := hS b hb
    rw [←ht] at hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have he := (hroot y (Finset.mem_filter.mp hy).1).symm.trans hb'
    obtain ⟨a,ha,hax⟩ := (hg y).mp hy
    have hag := congrArg CPFVtx.root hax
    change a = y.root at hag
    exact (hag.trans he) ▸ ha
  obtain ⟨hc,hcc⟩ := (F44.Bridge.mem_gammaC_iff _ _).mp hf
  exact (F44.Bridge.mem_gammaC_iff _ _).mpr ⟨fun a ha => hc (inc ha),
    fun a ha b hb => hcc a (inc ha) b (inc hb)⟩

theorem parabolicOrthogonalFamilies3 : ParabolicOrthogonalFamilies3 := by
  classical
  intro Q F L hJL S hS
  obtain ⟨G,inst,M,cs,χ,ι,hM,hc,hs,hi,_⟩ := parabolic_presentation22 Q L
  letI : Finite G := Finite.of_injective ι hi
  obtain ⟨P,hP,_,_,_,hfaces,_⟩ := component_presentation cs χ
  let mapV (x : PVtx P) : CPFVtx L :=
    ⟨Finsupp.mapDomain (P.e (ofLex x).1) (ofLex x).2.root,
     Finsupp.mapDomain (P.e (ofLex x).1) (ofLex x).2.pt⟩
  let R (j : Fin P.r) := (aPos (P.Q j).cs).filter (fun b => b ∈ PhiKL (P.Q j) F Finset.univ)
  let v (j : Fin P.r) (a : (P.Q j).B →₀ ℝ) : CPFVtx (P.Q j).B :=
    ⟨a,F16.CoxeterSystem.geometricRepresentation (P.Q j).cs 1 (xv (P.Q j).chi a)⟩
  let s (j) := (R j).image (v j)
  have hcoords (j) : s j ∈ cpf (P.Q j).cs (P.Q j).chi := by
    have hR : R j ∈ gammaC (P.Q j).chi :=
      (F44.Bridge.mem_gammaC_iff _ _).mpr ⟨fun a ha => (Finset.mem_filter.mp ha).1,
        fun a ha b hb => orthogonalPositiveCompat (P.Q j) F a (Finset.mem_filter.mp ha).2 b (Finset.mem_filter.mp hb).2⟩
    exact (F44.Bridge.mem_cpf_iff _ _ _).mpr ⟨R j,hR,1,fun _ => Finset.mem_image⟩
  have hpack : familyPack s ∈ cpfP P := (familyPack_mem_iff _ _).2 hcoords
  let U := (familyPack s).image mapV
  have hU : U ∈ cpf cs χ := (hfaces (familyPack s)
    (F18.JoinApi.face_subset_verts _ (F18.cpfP_isComplex P) _ hpack)).1 hpack
  let I := Finset.univ \ L
  have hr (i : Q.B) : i ∉ I ↔ ∃ j : L, j.val = i := by simp [I]
  have hcI (i : Q.B) (hi : i ∈ I) : Q.chi.colour i = !(jColour F) := by
    have hj : ¬InJ Q F i := fun h => (Finset.mem_sdiff.mp hi).2 (hJL i h)
    change Q.chi.colour i ≠ jColour F at hj
    cases H : Q.chi.colour i <;> cases H' : jColour F <;> simp_all
  have H := F58.psi_translate Q.cs Q.chi I (!(jColour F)) hcI cs χ Subtype.val Subtype.val_injective hr hM hc 1
  apply projection3_lift_family cs χ H.1 H.2.1 H.2.2 hU S
  intro a ha
  obtain ⟨j,b,hb,hba⟩ := sum_pos_cover Q L cs χ hM P hP (hS a ha).1 (hS a ha).2.1
  let e := sumEmbed Q L P j
  have hm (k l : (P.Q j).B) : (P.Q j).M k l = Q.M (e k) (e l) := (hP.mat j k l).trans (hM _ _)
  have Hc (k : (P.Q j).B) : (P.Q j).chi.colour k = Q.chi.colour (e k) := (hP.col j k).trans (hc _)
  have horth : b ∈ PhiKL (P.Q j) F Finset.univ := by
    refine ⟨hb,by simp,?_⟩
    intro k _ hk
    have hk' : ¬InJ Q F (e k) := by simpa only [InJ, ← Hc] using hk
    have hz := (hS a ha).2.2 _ (P.e j k).property hk'
    rw [F16.Glue.geometricForm_comm b,← F49.BaseApi.form_mapDomain e hm,
      F16.Glue.geometricForm_comm (simpleRoot (e k)),show Finsupp.mapDomain e b = a from hba]
    exact hz
  have hR : b ∈ R j := Finset.mem_filter.mpr ⟨(F44.Bridge.mem_aPos _ b).mpr (.inl hb),horth⟩
  let x := toLex (⟨j,v j b⟩ : Σ j, CPFVtx (P.Q j).B)
  refine ⟨mapV x,Finset.mem_image_of_mem mapV ((mem_familyPack s j _).mpr (Finset.mem_image_of_mem _ hR)),?_⟩
  change Finsupp.mapDomain Subtype.val (Finsupp.mapDomain (P.e j) b) = a
  rw [sum_domain_comp]
  exact hba

def carrierAt3 (Q : CoxFactor) (F : Refl) (L : Finset Q.B) : Prop :=
  ∀ S : Finset (Q.B →₀ ℝ), (∀ b ∈ S, b ∈ PhiKL Q F L) →
    ∀ d, RootRelint3 S d → ∃ T ∈ gammaC Q.chi,
      RootRelint3 T (d + partner3 Q F d) ∧
      ∀ a ∈ T, a.filter (·∈L) ∈ Submodule.span ℝ (↑S : Set (Q.B →₀ ℝ))

theorem carrierAt3_of_restriction (hfan : RootFanCarriers3) (Q : CoxFactor) (F : Refl) (L : Finset Q.B)
    (hJL : ∀ i, InJ Q F i → i ∈ L)
    (hRL : ∀ T ∈ gammaC Q.chi, ∃ C ∈ gammaC Q.chi, ∀ a ∈ T, ∃ p : (Q.B →₀ ℝ) → ℝ,
      (∀ b ∈ C, 0 ≤ p b) ∧ ∑ b ∈ C, p b • b = a.filter (·∈L)) : carrierAt3 Q F L := by
  classical
  intro S hS d hd
  obtain ⟨w,hw,hd⟩ := hd
  have hs (i) (hi : i ∉ L) : d i = 0 := by
    rw [← hd,Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero (fun b hb => by simp [Finsupp.smul_apply,(hS b hb).2.1 i hi])
  have ho (i) (hi : i ∈ L) (hj : ¬InJ Q F i) :
      F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) d = 0 := by
    rw [← hd,map_sum]
    apply Finset.sum_eq_zero
    intro b hb
    rw [map_smul,F16.Glue.geometricForm_comm,(hS b hb).2.2 i hi hj,smul_zero]
  obtain ⟨T,⟨hT,ht⟩,_⟩ := hfan Q (d + partner3 Q F d)
  refine ⟨T,hT,ht,?_⟩
  obtain ⟨v,hv,ht⟩ := ht
  obtain ⟨C,hC,hr⟩ := hRL T hT
  apply convex_restriction3 Q L S C T hC v hv (d+d) _ _ hr
  · have hx := congrArg (projection3_cut Q L) ht
    change (∑ a ∈ T, v a • projection3_cut Q L a) = d+d
    simpa only [map_sum,map_smul,show projection3_cut Q L (d + partner3 Q F d) = d+d from
      (averagedLift3 Q F L d hs ho).1] using hx
  · obtain ⟨P,_,hu⟩ := hfan Q (d+d)
    have hsd : RootRelint3 S (d+d) := by
      refine ⟨fun a => w a + w a,fun a ha => add_pos (hw a ha) (hw a ha),?_⟩
      simp [add_smul,Finset.sum_add_distrib,hd]
    exact fun D hD hDr => (hu D ⟨hD,hDr⟩).trans (hu S ⟨parabolicOrthogonalFamilies3 Q F L hJL S hS,hsd⟩).symm

theorem parabolicRootCarrier3_of_restriction (hfan : RootFanCarriers3)
    (hRL : RootConeRestriction3) : ParabolicRootCarrier3 := by
  intro Q F L hj _
  exact carrierAt3_of_restriction hfan Q F L hj (hRL Q L)

theorem line_eventually_avoids {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Submodule ℝ V) {x : V} (hx : x ∉ W) (y : V) :
    ∃ b : ℕ, ∀ k : ℕ, b ≤ k → x + (k : ℝ) • y ∉ W := by
  by_cases h : ∃ n : ℕ, x + (n : ℝ) • y ∈ W
  · obtain ⟨n, hn⟩ := h
    refine ⟨n+1, ?_⟩
    intro k hk hmem
    have hkn : (k : ℝ) - n ≠ 0 := by
      have hlt : n < k := by omega
      exact sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hlt))
    have hd : ((k : ℝ) - n) • y ∈ W := by
      rw [sub_smul]
      simpa only [add_sub_add_left_eq_sub] using W.sub_mem hmem hn
    have hy : y ∈ W := by
      simpa only [smul_smul, inv_mul_cancel₀ hkn, one_smul] using
        W.smul_mem ((k : ℝ) - n)⁻¹ hd
    exact hx (by simpa only [add_sub_cancel_right] using W.sub_mem hn (W.smul_mem (n : ℝ) hy))
  · exact ⟨0, fun k _ hmem => h ⟨k, hmem⟩⟩

/-- A finite cover of a positive cone by linear spans contains one span which contains the entire cone. -/
theorem cone_subspace_cover {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (C : Set V) (hc : C.Nonempty)
    (hadd : ∀ x ∈ C, ∀ y ∈ C, ∀ k : ℕ, 0 < k → x + (k : ℝ) • y ∈ C)
    (s : Finset ι) (W : ι → Submodule ℝ V)
    (hcover : ∀ x ∈ C, ∃ i ∈ s, x ∈ W i) :
    ∃ i ∈ s, C ⊆ W i := by
  classical
  by_contra h
  have witnesses (i : ι) (hi : i ∈ s) : ∃ y ∈ C, y ∉ W i := by
    by_contra hw
    exact h ⟨i, hi, fun y hy => by_contra fun hmem => hw ⟨y, hy, hmem⟩⟩
  have outside (t : Finset ι) (ht : t ⊆ s) : ∃ x ∈ C, ∀ i ∈ t, x ∉ W i := by
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨x, hx⟩ := hc
      exact ⟨x, hx, by simp⟩
    | @insert a t ha ih =>
      obtain ⟨x, hx, hxW⟩ := ih (fun i hi => ht (Finset.mem_insert_of_mem hi))
      by_cases hxa : x ∈ W a
      · obtain ⟨y, hy, hyW⟩ := witnesses a (ht (Finset.mem_insert_self _ _))
        let b (i : ι) : ℕ :=
          if hi : i ∈ t then (line_eventually_avoids (W i) (hxW i hi) y).choose else 0
        let k := t.sup b + 1
        have hpos : 0 < k := Nat.zero_lt_succ _
        refine ⟨x + (k : ℝ) • y, hadd x hx y hy k hpos, ?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · intro hmem
          have hky : (k : ℝ) • y ∈ W i := by
            simpa only [add_sub_cancel_left] using (W i).sub_mem hmem hxa
          have hn : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos)
          exact hyW (by simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using
            (W i).smul_mem (k : ℝ)⁻¹ hky)
        · apply (line_eventually_avoids (W i) (hxW i hi) y).choose_spec k
          have hb : b i ≤ t.sup b := Finset.le_sup hi
          simpa [b, hi] using (Nat.le_succ_of_le hb)
      · refine ⟨x, hx, ?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hxa
        · exact hxW i hi
  obtain ⟨x, hx, hout⟩ := outside s (fun _ hi => hi)
  obtain ⟨i, hi, hw⟩ := hcover x hx
  exact hout i hi hw

/-- If every strictly positive combination of the given vectors belongs to some face span,
one face span contains every vector. The face can vary with the combination. -/
theorem positive_combinations_face_span {V ι A : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] (r : ι → V) (faces : Finset (Finset A)) (W : Finset A → Submodule ℝ V)
    (hcover : ∀ w : ι → ℝ, (∀ i, 0 < w i) →
      ∃ f ∈ faces, (∑ i, w i • r i) ∈ W f) :
    ∃ f ∈ faces, ∀ i, r i ∈ W f := by
  classical
  let ev (w : ι → ℝ) := ∑ i, w i • r i
  let C : Set V := {x | ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ev w = x}
  have hbase : ev (fun _ => 1) ∈ C := ⟨_, fun _ => zero_lt_one, rfl⟩
  have addC : ∀ x ∈ C, ∀ y ∈ C, ∀ k : ℕ, 0 < k → x + (k : ℝ) • y ∈ C := by
    rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ k hk
    refine ⟨fun i => a i + (k : ℝ) * b i, fun i =>
      add_pos (ha i) (mul_pos (by exact_mod_cast hk) (hb i)), ?_⟩
    simp [ev, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  obtain ⟨f, hf, hC⟩ := cone_subspace_cover C ⟨_, hbase⟩ addC faces W (by
    rintro _ ⟨w, hw, rfl⟩
    exact hcover w hw)
  refine ⟨f, hf, fun i => ?_⟩
  have hbump (j : ι) : (0 : ℝ) < 1 + (if j = i then 1 else 0) := by split <;> norm_num
  have hi : ev (fun j => 1 + (if j = i then 1 else 0)) ∈ C := ⟨_, hbump, rfl⟩
  have hx := (W f).sub_mem (hC hi) (hC hbase)
  simpa [ev, add_smul, Finset.sum_add_distrib, ite_smul] using hx

theorem span_card_le3 {V I J : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype I] [Fintype J] (r : I → V) (hr : LinearIndependent ℝ r) (d : J → V)
    (h : ∀ i, r i ∈ Submodule.span ℝ (Set.range d)) : Fintype.card I ≤ Fintype.card J := by
  let W := Submodule.span ℝ (Set.range d)
  let r' (i : I) : W := ⟨r i,h i⟩
  have hr' : LinearIndependent ℝ r' := LinearIndependent.of_comp W.subtype hr
  letI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range d)
  have hh : Fintype.card I ≤ Module.finrank ℝ W := by
    exact hr'.fintype_card_le_finrank
  exact hh.trans (finrank_range_le_card d)

section PointCover

theorem part_partner3 (Q : CoxFactor) (F : Refl) (a : Q.B →₀ ℝ) :
    partJ Q F (partner3 Q F a) = partJ Q F a := by
  classical
  ext i
  by_cases hi : InJ Q F i
  · simp only [partJ,Finsupp.filter_apply,if_pos hi]
    change (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod (!(jColour F))) a) i = _
    rw [F44.Bridge.prod_apply, Finsupp.sub_apply,Finsupp.finsetSum_apply,Finset.sum_eq_zero,sub_zero]
    intro j hj
    have hji : j ≠ i := by
      rintro rfl
      have hk := (Finset.mem_filter.mp hj).2
      cases F <;> simp_all [InJ,jColour]
    simp [simpleRoot, Finsupp.single_apply,hji]
  · simp [partJ,Finsupp.filter_apply,hi]

noncomputable def pairDirection3 (Q : CoxFactor) (F : Refl) (A : Finset (Q.B →₀ ℝ)) :=
  if h : A.Nonempty then partJ Q F h.choose else 0

theorem pairDirection3_pair (Q : CoxFactor) (F : Refl) (a : Q.B →₀ ℝ) :
    pairDirection3 Q F {a,partner3 Q F a} = partJ Q F a := by
  classical
  let P : Finset _ := {a,partner3 Q F a}
  have h : P.Nonempty := ⟨a,Finset.mem_insert_self _ _⟩
  change pairDirection3 Q F P = _
  rw [pairDirection3,dif_pos h]
  have hh := h.choose_spec
  change h.choose ∈ ({a,partner3 Q F a} : Finset _) at hh
  rcases Finset.mem_insert.mp hh with e|e
  · rw [e]
  · rw [Finset.mem_singleton.mp e,part_partner3]

theorem counted_firstBlock_of_carrierAt3 (Q : CoxFactor) (F : Refl) (L : Finset Q.B) (u : Q.G)
    (hu : u ∈ parabolic Q.cs ↑L) (hJL : ∀ i, InJ Q F i → i ∈ L) (hc : carrierAt3 Q F L) :
    ∃ σ ∈ Ublk Q F u 1 L (cw Q)⁻¹, NL Q F L u ≤ σ.card := by
  classical
  let R := countedLabels Q F u L
  let P := projection3_part Q F
  have hR (a : ↥R) := (mem_countedLabels Q F u L a.val).1 a.property
  let D (A : Finset (Q.B →₀ ℝ)) := pairDirection3 Q F A
  let W (T : Finset (Q.B →₀ ℝ)) := Submodule.span ℝ
    (Set.range fun A : ↥(sheetOrbitPairs3 Q F T) => D A.val)
  let X := (gammaC Q.chi).filter (fun T => sheetOrbitFace3 Q F 1 T ∈ Ublk Q F u 1 L (cw Q)⁻¹)
  have lift (w : ↥R → ℝ) (hw : ∀ a, 0 < w a) :
      ∃ T ∈ X, (∑ b : ↥R, w b • partJ Q F b.val) ∈ W T := by
    let d := ∑ b : ↥R, w b • b.val
    have hd : RootRelint3 R d := by
      let c (a : Q.B →₀ ℝ) := if h : a ∈ R then w ⟨a,h⟩ else 0
      refine ⟨c,fun a ha => by simpa [c,ha] using hw ⟨a,ha⟩,?_⟩
      rw [← Finset.sum_attach R]
      change (∑ a : ↥R, c a.val • a.val) = d
      simp [c,d]
    obtain ⟨T,hT,hdT,hrest⟩ := hc R (fun a ha => (hR ⟨a,ha⟩).1) d hd
    have out (i) (hi : i ∉ L) : d i = 0 := by
      simp only [d,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
      exact Finset.sum_eq_zero (fun a _ => mul_eq_zero.mpr (.inr ((hR a).1.2.1 i hi)))
    have orth (i) (hi : i ∈ L) (hk : ¬InJ Q F i) :
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) d = 0 := by
      simp only [d,map_sum,map_smul]
      apply Finset.sum_eq_zero
      intro a _
      rw [F16.Glue.geometricForm_comm (simpleRoot i), (hR a).1.2.2 i hi hk,smul_zero]
    have hmean := averagedLift3 Q F L d out orth
    have coord (i) (hi : InJ Q F i) : 0 ≤ (d + partner3 Q F d) i := by
      have hh := congrArg (fun y : Q.B →₀ ℝ => y i) hmean.1
      simp only [Finsupp.filter_apply,if_pos (hJL i hi)] at hh
      rw [hh,Finsupp.add_apply]
      have hd0 : 0 ≤ d i := by
        simp only [d,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
        exact Finset.sum_nonneg fun a _ => mul_nonneg (hw a).le ((hR a).1.1.2 i)
      exact add_nonneg hd0 hd0
    have hB := carrier3_B Q F T _ hT hdT coord
    have hclosed := carrier3_closed Q F T _ hT hdT hB hmean.2
      (fun S hS hs => by
        obtain ⟨w,hw,he⟩ := hs
        obtain ⟨v,hv,hv'⟩ := hdT
        exact basis3Unique Q.cs Q.chi hS hT w v hw hv he hv')
    have hsub : (↑R : Set (Q.B →₀ ℝ)) ⊆ {b | b ∈ PhiKL Q F L ∧ grp Q u (partJ Q F b) = -partJ Q F b} :=
      fun a ha => hR ⟨a,ha⟩
    have hf := sheet_face_of_carrier3 Q F u L 1 (Subgroup.one_mem _) T hT hB hclosed (fun a ha => by
      simpa using firstBlockRay_of_counted_restriction Q F L u hu hJL a (Submodule.span_mono hsub (hrest a ha)))
    refine ⟨T,Finset.mem_filter.mpr ⟨hT,hf⟩,?_⟩
    obtain ⟨v,_,hv⟩ := hdT
    have hmem : P (d + partner3 Q F d) ∈ W T := by
      rw [←hv,map_sum]
      apply (W T).sum_mem
      intro a ha
      rw [map_smul]
      apply (W T).smul_mem
      apply Submodule.subset_span
      exact ⟨⟨{a,partner3 Q F a},Finset.mem_image_of_mem _ ha⟩,pairDirection3_pair Q F a⟩
    rw [map_add,show P (partner3 Q F d) = P d from part_partner3 Q F d] at hmem
    have hh := (W T).smul_mem (1/2 : ℝ) hmem
    have hh' : P d ∈ W T := by
      rwa [← two_smul ℝ,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul] at hh
    change (∑ b : ↥R, w b • P b.val) ∈ W T
    simpa only [d,map_sum,map_smul] using hh'
  obtain ⟨T,hT,ht⟩ := positive_combinations_face_span (fun a : ↥R => partJ Q F a.val) X W lift
  have hli := basis3Roots Q.cs Q.chi R (parabolicOrthogonalFamilies3 Q F L hJL R (fun a ha => (hR ⟨a,ha⟩).1))
  have hcard := span_card_le3 _ (partJ_independent_of_counted Q F L u _ hR hli)
    (fun a : ↥(sheetOrbitPairs3 Q F T) => D a.val) ht
  exact ⟨_,(Finset.mem_filter.mp hT).2,by
    simpa only [nl_eq_card,sheetOrbitFace3_card,Fintype.card_coe,R] using hcard⟩

theorem counted_firstBlock_of_rootCarrier3
    (hc : ParabolicRootCarrier3)
    (Q : CoxFactor) (F : Refl) (L : Finset Q.B) (u : Q.G)
    (hu : u ∈ parabolic Q.cs ↑L) (hJL : ∀ i, InJ Q F i → i ∈ L) (hL : L ≠ Finset.univ) :
    ∃ σ ∈ Ublk Q F u 1 L (cw Q)⁻¹, NL Q F L u ≤ σ.card :=
  counted_firstBlock_of_carrierAt3 Q F L u hu hJL (hc Q F L hJL hL)

theorem dimLowerJL_of_rootCarrier3 (hc : ParabolicRootCarrier3) : DimLowerJL := by
  classical
  apply of_pointwise22
  intro Q F u L hn hj
  by_cases hL : L = Finset.univ
  · subst L
    exact factor_count Q F u
  obtain ⟨σ,hσ,hm⟩ := counted_firstBlock_of_rootCarrier3 hc Q F L u hn.2.1 hj hL
  exact hm.trans (Finset.le_sup (Finset.mem_filter.mp hσ).1)

end PointCover

section AmbientCones

def ConeRepresentable3 (Q : CoxFactor) (x : Q.B →₀ ℝ) : Prop :=
  ∃ t ∈ gammaC Q.chi, RootRelint3 t x

theorem cone3_face_transport (Q : CoxFactor) (F : Refl) {T : Finset (Q.B →₀ ℝ)}
    (hT : T ∈ gammaC Q.chi) (hB : ∀ a ∈ T, ¬∃ i, InJ Q F i ∧ a = -simpleRoot i) :
    T.image (partner3 Q F) ∈ gammaC Q.chi := by
  classical
  let f := partner3 Q F
  let v (a : Q.B →₀ ℝ) : CPFVtx Q.B := ⟨a,grp Q 1 (xv Q.chi a)⟩
  let S := T.image v
  have hS : S ∈ cpf Q.cs Q.chi :=
    (F44.Bridge.mem_cpf_iff _ _ _).mpr ⟨T,hT,1,fun _ => Finset.mem_image⟩
  have he (a) (ha : a ∈ T) : (pieceT Q (some F) 1 1 (v a)).root = f a :=
    (lam_partner3 Q F 1 (v a) (F16.cpf_face_subset_verts Q.cs Q.chi S hS (Finset.mem_image_of_mem v ha)) (hB a ha)).1
  have hG := rootFace3 (untwisted_maps_face Q F 1 hS)
  change ((T.image v).image (pieceT Q (some F) 1 1)).image CPFVtx.root ∈ gammaC Q.chi at hG
  rw [Finset.image_image,Finset.image_image] at hG
  have hh := Finset.image_congr (s := T) (fun a ha => he a ha)
  rwa [← hh]

theorem cone3_back (Q : CoxFactor) (F : Refl) {x : Q.B →₀ ℝ}
    (hx : ∀ i, 0 ≤ x i) (hrep : ConeRepresentable3 Q (partner3 Q F x)) : ConeRepresentable3 Q x := by
  classical
  obtain ⟨t,ht,hs⟩ := hrep
  have hn (i : Q.B) (hi : InJ Q F i) : 0 ≤ partner3 Q F x i := by
    change 0 ≤ F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod (!(jColour F))) x i
    rw [F44.Bridge.prod_apply,Finsupp.sub_apply,Finsupp.finsetSum_apply,Finset.sum_eq_zero,sub_zero]
    · exact hx i
    · intro j hj
      have hn : j ≠ i := by
        rintro rfl
        have hc := (Finset.mem_filter.mp hj).2
        cases F <;> simp_all [jColour,InJ]
      simp [simpleRoot,Finsupp.single_apply,hn]
  have hb := carrier3_B Q F _ _ ht hs hn
  let f := partner3 Q F
  have hf := partner3_involutive Q F
  obtain ⟨w,hw,he⟩ := hs
  refine ⟨_,cone3_face_transport Q F ht hb,fun a => w (f a),?_,?_⟩
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    simpa only [show f (partner3 Q F a) = a from hf a] using hw a ha
  · rw [Finset.sum_image (fun a _ b _ h => hf.injective h)]
    calc
      ∑ a ∈ t, w (f (partner3 Q F a)) • partner3 Q F a = grp Q (Q.chi.prod (!(jColour F))) (∑ a ∈ t, w a • a) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro a ha
        rw [show f (partner3 Q F a) = a from hf a,map_smul]
        rfl
      _ = x := he ▸ hf x

/-- A nonnegative orbit under the linear Coxeter element is zero. -/
theorem cone3_nonnegative_orbit (Q : CoxFactor) (x : Q.B →₀ ℝ)
    (h : ∀ n : ℕ, ∀ i, 0 ≤ (grp Q ((Q.chi.prod true * Q.chi.prod false)^n) x) i) : x = 0 := by
  classical
  let c := Q.chi.prod true * Q.chi.prod false
  let r := xv Q.chi x
  have hr : r - grp Q c r = x := F44.Bridge.xv_sub Q.cs Q.chi x
  have tel (n : ℕ) : ∑ k ∈ Finset.range n, grp Q (c^k) x = r - grp Q (c^n) r := by
    induction n with
    | zero => simp [grp]
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,←hr,map_sub,pow_succ,
        show grp Q (c^n*c) r = grp Q (c^n) (grp Q c r) from vec_mul Q (c^n) c r]
      abel
  have hz := tel (orderOf c)
  rw [pow_orderOf_eq_one,show grp Q 1 r = r from F16.Glue.geometricRepresentation_one_apply Q.cs r,sub_self] at hz
  ext i
  have hh := congrArg (fun z : Q.B →₀ ℝ => z i) hz
  simp only [Finsupp.finsetSum_apply,Finsupp.zero_apply] at hh
  have hn : (0:ℕ) ∈ Finset.range (orderOf c) := Finset.mem_range.mpr (orderOf_pos c)
  have hl := Finset.single_le_sum (f := fun k : ℕ => (grp Q (c^k) x) i)
    (fun k _ => h k i) hn
  rw [hh] at hl
  have hr0 := h 0 i
  simp [c, grp] at hl hr0
  exact le_antisymm hl hr0

theorem cone3_all_of_negative (Q : CoxFactor)
    (H : ∀ x : Q.B →₀ ℝ, (∃ i, x i < 0) → ConeRepresentable3 Q x) :
    ∀ x, ConeRepresentable3 Q x := by
  classical
  intro x
  by_contra hn
  have nn (y) (hy : ¬ConeRepresentable3 Q y) : ∀ i, 0 ≤ y i :=
    fun i => le_of_not_gt fun hi => hy (H y ⟨i,hi⟩)
  have step (y) (hy : ¬ConeRepresentable3 Q y) (F : Refl) : ¬ConeRepresentable3 Q (partner3 Q F y) :=
    fun he => hy (cone3_back Q F (nn y hy) he)
  let c := Q.chi.prod true * Q.chi.prod false
  have hs (n : ℕ) : ¬ConeRepresentable3 Q (grp Q (c^n) x) := by
    induction n with
    | zero => simpa [grp] using hn
    | succ n ih =>
      rw [pow_succ',show grp Q (c*c^n) x = grp Q c (grp Q (c^n) x) from vec_mul Q c (c^n) x,
        show grp Q c (grp Q (c^n) x) = partner3 Q .S (partner3 Q .SR (grp Q (c^n) x)) from
          vec_mul Q (Q.chi.prod true) (Q.chi.prod false) _]
      exact step _ (step _ ih .SR) .S
  have he := cone3_nonnegative_orbit Q x (fun n => nn _ (hs n))
  subst x
  exact hn ⟨∅,(F44.Bridge.mem_gammaC_iff _ _).2 ⟨by simp,by simp⟩,fun _ => 0,by simp,by simp⟩

/-- Rank induction for the positive cluster expansion. -/
theorem cone3_induction (H : ∀ Q : CoxFactor,
    (∀ C : CoxFactor, Fintype.card C.B < Fintype.card Q.B → ∀ y, ConeRepresentable3 C y) →
    ∀ (x : Q.B →₀ ℝ) (i : Q.B), x i < 0 → ConeRepresentable3 Q x) :
    ∀ (Q : CoxFactor) (x : Q.B →₀ ℝ), ConeRepresentable3 Q x := by
  have allRanks (n : ℕ) : ∀ Q : CoxFactor, Fintype.card Q.B = n → ∀ x, ConeRepresentable3 Q x := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro Q hn
      apply cone3_all_of_negative Q
      rintro x ⟨i,hi⟩
      apply H Q _ x i hi
      intro C hc
      exact ih _ (hn ▸ hc) C rfl
  exact fun Q => allRanks _ Q rfl

end AmbientCones

section Boundary3

theorem boundary3_add {B : Type} [DecidableEq B] {f g : Finset (B →₀ ℝ)} {u v : B →₀ ℝ}
    (hf : RootRelint3 f u) (hg : RootRelint3 g v) : RootRelint3 (f ∪ g) (u+v) := by
  classical
  obtain ⟨p,hp,ep⟩ := hf
  obtain ⟨q,hq,eq⟩ := hg
  let w (x : B →₀ ℝ) := (if x ∈ f then p x else 0) + (if x ∈ g then q x else 0)
  refine ⟨w,?_,?_⟩
  · intro x hx
    by_cases a : x ∈ f <;> by_cases b : x ∈ g
    · simpa [w,a,b] using add_pos (hp x a) (hq x b)
    · simpa [w,a,b] using hp x a
    · simpa [w,a,b] using hq x b
    · simp [a,b] at hx
  · simp only [w,add_smul,ite_smul,zero_smul,Finset.sum_add_distrib,←Finset.sum_filter]
    rw [show (f ∪ g).filter (· ∈ f) = f by ext x; simp <;> tauto,
      show (f ∪ g).filter (· ∈ g) = g by ext x; simp <;> tauto,ep,eq]

theorem boundary3_map {B D : Type} [DecidableEq D] (e : B → D) (he : Function.Injective e)
    {s : Finset (B →₀ ℝ)} {u : B →₀ ℝ} (hu : RootRelint3 s u) :
    RootRelint3 (s.image (Finsupp.mapDomain e)) (Finsupp.mapDomain e u) := by
  classical
  obtain ⟨w,hw,hh⟩ := hu
  let m := Finsupp.lmapDomain ℝ ℝ e
  have inj : Function.Injective m := Finsupp.mapDomain_injective he
  let q := Function.invFun m
  have eq (b) : q (m b) = b := Function.leftInverse_invFun inj b
  refine ⟨fun a => w (q a),?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    change 0 < w (q (m b))
    rw [eq]
    exact hw b hb
  · change (∑ a ∈ s.image m, w (q a) • a) = m u
    rw [Finset.sum_image (fun a _ b _ hh => inj hh), ← hh, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [eq,map_smul]

theorem boundary3_joins {B G : Type} [Fintype B] [DecidableEq B] [Group G] [Finite G] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M G) (χ : Bicolouring cs) (P : ParaPres B G)
    (hP : F49.ProdApiAuxBlock.PD cs χ P)
    (f : ∀ j, Finset ((P.Q j).B →₀ ℝ)) (hf : ∀ j, f j ∈ gammaC (P.Q j).chi) :
    Finset.univ.biUnion (fun j => (f j).image (Finsupp.mapDomain (P.e j))) ∈ gammaC χ := by
  classical
  let z (j : Fin P.r) (a : (P.Q j).B →₀ ℝ) : CPFVtx (P.Q j).B :=
    ⟨a,F16.CoxeterSystem.geometricRepresentation (P.Q j).cs 1 (xv (P.Q j).chi a)⟩
  let S (j : Fin P.r) := (f j).image (z j)
  have hS (j) : S j ∈ cpf (P.Q j).cs (P.Q j).chi := by
    exact (F44.Bridge.mem_cpf_iff _ _ _).mpr ⟨f j,hf j,1,fun _ => Finset.mem_image⟩
  let p := familyPack S
  have hp : p ∈ cpfP P := (familyPack_mem_iff _ S).2 hS
  let E := F49.ProdApi.iotaMap P
  obtain ⟨_,H,_⟩ := F49.prod_cpf cs χ P hP.gen hP.mat hP.col hP.inj hP.cross hP.cov
  have hu : p.image E ∈ cpf cs χ := (H p (F18.JoinApi.face_subset_verts _ (F18.cpfP_isComplex P) _ hp)).1 hp
  obtain ⟨T,hT,g,hg⟩ := (F44.Bridge.mem_cpf_iff cs χ (p.image E)).1 hu
  have eq : Finset.univ.biUnion (fun j => (f j).image (Finsupp.mapDomain (P.e j))) = T := by
    ext x
    constructor
    · intro h
      obtain ⟨j,_,hh⟩ := Finset.mem_biUnion.mp h
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hh
      have hx : toLex (⟨j,z j w⟩ : Σ j, CPFVtx (P.Q j).B) ∈ p := (mem_familyPack _ _ _).2
        (Finset.mem_image_of_mem _ hw)
      obtain ⟨a,ha,he⟩ := (hg _).1 (Finset.mem_image_of_mem E hx)
      have hr : a = Finsupp.mapDomain (P.e j) w := congrArg CPFVtx.root he
      exact hr ▸ ha
    · intro hx
      let v : CPFVtx B := ⟨x,F16.CoxeterSystem.geometricRepresentation cs g (xv χ x)⟩
      have hv : v ∈ p.image E := (hg _).2 ⟨x,hx,rfl⟩
      obtain ⟨b,hb,he⟩ := Finset.mem_image.mp hv
      obtain ⟨j,y,rfl⟩ := F49.ProdApi.exists_toLex b
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ((mem_familyPack S j y).1 hb)
      exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_image.mpr ⟨a,ha,congrArg CPFVtx.root he⟩⟩
  exact eq.symm ▸ hT

theorem boundary3_product {B G : Type} [Fintype B] [DecidableEq B] [Group G] [Finite G] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M G) (χ : Bicolouring cs) (P : ParaPres B G)
    (hP : F49.ProdApiAuxBlock.PD cs χ P)
    (h : ∀ j, ∀ v : (P.Q j).B →₀ ℝ, ∃ f ∈ gammaC (P.Q j).chi, RootRelint3 f v)
    (x : B →₀ ℝ) : ∃ T ∈ gammaC χ, RootRelint3 T x := by
  classical
  let v (j : Fin P.r) := Finsupp.equivFunOnFinite.symm (fun k => x (P.e j k))
  choose f hf hfv using fun j => h j (v j)
  let t (j : Fin P.r) := (f j).image (Finsupp.mapDomain (P.e j))
  let z (j : Fin P.r) := Finsupp.mapDomain (P.e j) (v j)
  have hu (S : Finset (Fin P.r)) : RootRelint3 (S.biUnion t) (∑ j ∈ S, z j) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,by simp,by simp⟩
    | @insert i S hi ih =>
      rw [Finset.biUnion_insert,Finset.sum_insert hi]
      exact boundary3_add (boundary3_map (P.e i) (hP.e_inj i) (hfv i)) ih
  refine ⟨_,boundary3_joins cs χ P hP f hf,?_⟩
  have eq : ∑ j, z j = x := by
    ext b
    obtain ⟨j,k,rfl⟩ := hP.cov b
    rw [Finsupp.finsetSum_apply,Finset.sum_eq_single j]
    · change Finsupp.mapDomain (P.e j) (v j) (P.e j k) = _
      rw [Finsupp.mapDomain_apply_of_injective (hP.e_inj j)]
      rfl
    · intro l _ hlj
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨b,hb⟩
      have h : (⟨l,b⟩ : Σ s, (P.Q s).B) = ⟨j,k⟩ := hP.inj hb
      exact hlj (congrArg Sigma.fst h)
    · simp
  exact eq ▸ hu Finset.univ

set_option maxHeartbeats 800000 in
theorem basis3Boundary (Q : CoxFactor)
    (H : ∀ C : CoxFactor, Fintype.card C.B < Fintype.card Q.B →
      ∀ y : C.B →₀ ℝ, ∃ f ∈ gammaC C.chi, RootRelint3 f y)
    (x : Q.B →₀ ℝ) (i : Q.B) (hi : x i < 0) :
    ∃ f ∈ gammaC Q.chi, RootRelint3 f x := by
  classical
  let L := Finset.univ.erase i
  obtain ⟨G,inst,M,cs,χ,ι,hM,hc,hs,hinj,_⟩ := parabolic_presentation22 Q L
  letI : Finite G := Finite.of_injective ι hinj
  obtain ⟨P,hP,_⟩ := component_presentation cs χ
  have hsmall (j : Fin P.r) : Fintype.card (P.Q j).B < Fintype.card Q.B := by
    apply (Fintype.card_le_of_injective _ (hP.e_inj j)).trans_lt
    rw [Fintype.card_coe]
    simpa [L] using Finset.card_lt_card (Finset.erase_ssubset (Finset.mem_univ i))
  let y : ↥L →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun l => x l.val)
  obtain ⟨s,hs,hys⟩ := boundary3_product cs χ P hP (fun j => H _ (hsmall j)) y
  let e := fun l : ↥L => l.val
  let t := s.image (Finsupp.mapDomain e)
  have hr (k : Q.B) : k ≠ i ↔ ∃ l : ↥L, e l = k := by
    constructor
    · intro h
      exact ⟨⟨k,Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩⟩,rfl⟩
    · rintro ⟨l,rfl⟩
      exact (Finset.mem_erase.mp l.property).1
  have hface : insert (-simpleRoot i) t ∈ gammaC Q.chi := by
    obtain ⟨_,hpos,hcompat⟩ := F49.link_neg_restrict Q.cs Q.chi i cs χ e Subtype.val_injective hr hM hc
    have hn : -simpleRoot i ∈ aPos Q.cs := (F44.Bridge.mem_aPos _ _).2 (Or.inr ⟨i,rfl⟩)
    obtain ⟨hsa,hsc⟩ := (F44.Bridge.mem_gammaC_iff χ s).1 hs
    have htpos {b} (hb : b ∈ t) : b ∈ aPos Q.cs := by
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hb
      exact hpos _ (hsa hz)
    have negc {b} (hb : b ∈ t) : Compat Q.chi (-simpleRoot i) b := by
      apply ((F49.compat_c1 Q.cs Q.chi).2 _ hn _ (htpos hb) 0 i rfl).2
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hb
      exact Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨l,hl⟩ => (hr i).2 ⟨l,hl⟩ rfl)
    apply (F44.Bridge.mem_gammaC_iff _ _).2
    constructor
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hn
      · exact htpos ha
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha <;> rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (hab rfl).elim
    · exact negc hb
    · exact ((F49.compat_c1 Q.cs Q.chi).1 _ (htpos ha) _ hn).2 (negc ha)
    · obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b',hb',rfl⟩ := Finset.mem_image.mp hb
      exact (hcompat _ (hsa ha') _ (hsa hb')).2
        (hsc _ ha' _ hb' (fun h => hab (congrArg (Finsupp.mapDomain e) h)))
  have hone : RootRelint3 ({-simpleRoot i} : Finset (Q.B →₀ ℝ)) ((-(x i)) • (-simpleRoot i)) :=
    ⟨fun _ => -(x i),fun _ _ => neg_pos.mpr hi,by simp⟩
  have ht := boundary3_map e Subtype.val_injective hys
  have he : (-(x i)) • (-simpleRoot i) + Finsupp.mapDomain e y = x := by
    ext k
    by_cases hk : k=i
    · subst k
      have hn : i ∉ Set.range e := by rintro ⟨l,hl⟩; exact (hr i).mpr ⟨l,hl⟩ rfl
      simp [Finsupp.mapDomain_of_notMem_range _ _ hn,simpleRoot]
    · obtain ⟨l,rfl⟩ := (hr k).1 hk
      simp [simpleRoot,Finsupp.single_apply,Ne.symm hk,Finsupp.mapDomain_apply_of_injective Subtype.val_injective,e,y]
  refine ⟨_,hface,?_⟩
  rw [←he]
  simpa only [Finset.singleton_union] using boundary3_add hone ht

end Boundary3

theorem gammaC_positive_expansion3 (Q : CoxFactor) (x : Q.B →₀ ℝ) :
    ∃ T ∈ gammaC Q.chi, RootRelint3 T x :=
  cone3_induction basis3Boundary Q x

theorem rootFanCarriers3 : RootFanCarriers3 := by
  intro Q x
  obtain ⟨T,hT,ht⟩ := gammaC_positive_expansion3 Q x
  refine ⟨T,⟨hT,ht⟩,?_⟩
  rintro S ⟨hS,w,hw,he⟩
  obtain ⟨v,hv,hv'⟩ := ht
  exact basis3Unique Q.cs Q.chi hS hT w v hw hv he hv'

section NodeDeletion

/-- Compatibility after deleting one simple coordinate and expanding the two
resulting vectors in the ambient root fan. -/
def NodeDeletionCompat3 : Prop :=
  ∀ (Q : CoxFactor) (k : Q.B) (a b : Q.B →₀ ℝ), a ∈ aPos Q.cs → b ∈ aPos Q.cs →
    a ≠ b → Compat Q.chi a b →
    ∀ S ∈ gammaC Q.chi, RootRelint3 S (a.filter (· ≠ k)) →
      ∀ T ∈ gammaC Q.chi, RootRelint3 T (b.filter (· ≠ k)) →
        ∀ x ∈ S, ∀ y ∈ T, x ≠ y → Compat Q.chi x y

def nnRootCone3 {B : Type} (C : Finset (B →₀ ℝ)) (x : B →₀ ℝ) : Prop :=
  ∃ c : (B →₀ ℝ) → ℝ, (∀ a ∈ C, 0 ≤ c a) ∧ ∑ a ∈ C, c a • a = x

theorem nnRootCone3_mem {B : Type} {C : Finset (B →₀ ℝ)} {b : B →₀ ℝ} (hb : b ∈ C) :
    nnRootCone3 C b := by
  classical
  refine ⟨fun a => if a = b then 1 else 0, fun a _ => by by_cases h : a=b <;> simp [h], ?_⟩
  simp [ite_smul,hb]

theorem nnRootCone3_extend {B : Type} {S C : Finset (B →₀ ℝ)} (hs : S ⊆ C)
    {x : B →₀ ℝ} (hx : RootRelint3 S x) : nnRootCone3 C x := by
  classical
  obtain ⟨w,hw,hx⟩ := hx
  refine ⟨fun a => if a ∈ S then w a else 0,?_,?_⟩
  · intro a _
    by_cases ha : a ∈ S
    · simpa only [if_pos ha] using (hw a ha).le
    · simp [ha]
  · simp only [ite_smul,zero_smul,←Finset.sum_filter]
    rwa [show C.filter (·∈S) = S from Finset.ext (fun a => by simp only [Finset.mem_filter]; exact ⟨And.right, fun h => ⟨hs h,h⟩⟩)]

theorem nnRootCone3_sum {B I : Type} (C : Finset (B →₀ ℝ)) (D : Finset I)
    (v : I → B →₀ ℝ) (s : I → ℝ) (hs : ∀ i ∈ D, 0 ≤ s i)
    (hv : ∀ i ∈ D, nnRootCone3 C (v i)) : nnRootCone3 C (∑ i ∈ D, s i • v i) := by
  classical
  choose! c hc he using hv
  refine ⟨fun a => ∑ i ∈ D, s i * c i a,fun a ha => Finset.sum_nonneg fun i hi => mul_nonneg (hs i hi) (hc i hi a ha),?_⟩
  simp only [Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Finset.smul_sum,he i hi]

noncomputable def eraseMap3 {B : Type} [DecidableEq B] (k : B) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) where
  toFun a := a.filter (· ≠ k)
  map_add' := by intro a b; exact Finsupp.filter_add ..
  map_smul' := by intro c a; ext i; by_cases h : i ≠ k <;> simp [Finsupp.filter_apply,h]

theorem node_delete_face3 (hfan : RootFanCarriers3) (hc : NodeDeletionCompat3)
    (Q : CoxFactor) (k : Q.B) (T : Finset (Q.B →₀ ℝ)) (ht : T ∈ gammaC Q.chi) :
    ∃ C ∈ gammaC Q.chi, ∀ a ∈ T, nnRootCone3 C (eraseMap3 k a) := by
  classical
  choose f hf using (fun a : Q.B →₀ ℝ => (hfan Q (eraseMap3 k a)).exists)
  let C := T.biUnion f
  obtain ⟨htp,htc⟩ := (F44.Bridge.mem_gammaC_iff _ _).mp ht
  have hC : C ∈ gammaC Q.chi := by
    apply (F44.Bridge.mem_gammaC_iff _ _).mpr
    constructor
    · intro a ha
      obtain ⟨r,hr,har⟩ := Finset.mem_biUnion.mp ha
      exact ((F44.Bridge.mem_gammaC_iff _ _).mp (hf r).1).1 har
    · intro x hx y hy hxy
      obtain ⟨a,ha,hxa⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨b,hb,hyb⟩ := Finset.mem_biUnion.mp hy
      by_cases he : a=b
      · subst b
        exact ((F44.Bridge.mem_gammaC_iff _ _).mp (hf a).1).2 x hxa y hyb hxy
      exact hc Q k a b (htp ha) (htp hb) he (htc a ha b hb he)
        (f a) (hf a).1 (hf a).2 (f b) (hf b).1 (hf b).2 x hxa y hyb hxy
  exact ⟨C,hC,fun a ha => nnRootCone3_extend (Finset.subset_biUnion_of_mem f ha) (hf a).2⟩

theorem rootConeRestriction3_of_nodeDeletion (hfan : RootFanCarriers3)
    (hc : NodeDeletionCompat3) : RootConeRestriction3 := by
  classical
  intro Q L T ht
  have restricts (D : Finset Q.B) : ∃ C ∈ gammaC Q.chi, ∀ a ∈ T, nnRootCone3 C (a.filter (· ∉ D)) := by
    induction D using Finset.induction_on with
    | empty =>
      refine ⟨T,ht,fun a ha => ?_⟩
      have he : a.filter (· ∉ (∅ : Finset Q.B)) = a := by ext i; simp [Finsupp.filter_apply]
      rw [he]
      exact nnRootCone3_mem ha
    | @insert k D _ ih =>
      obtain ⟨C,hC,hrep⟩ := ih
      obtain ⟨C',hC',hdel⟩ := node_delete_face3 hfan hc Q k C hC
      refine ⟨C',hC',?_⟩
      intro a ha
      obtain ⟨p,hp,he⟩ := hrep a ha
      have hh := nnRootCone3_sum C' C (eraseMap3 k) p hp hdel
      rw [←show eraseMap3 k (∑ b ∈ C, p b • b) = ∑ b ∈ C, p b • eraseMap3 k b by simp only [map_sum,map_smul],he] at hh
      have heq : eraseMap3 k (a.filter (· ∉ D)) = a.filter (· ∉ insert k D) := by
        ext j
        by_cases hj : j=k <;> by_cases hm : j ∈ D <;> simp [eraseMap3,Finsupp.filter_apply,hj,hm]
      rwa [heq] at hh
  obtain ⟨C,hC,hrep⟩ := restricts (Finset.univ \ L)
  refine ⟨C,hC,fun a ha => ?_⟩
  change nnRootCone3 C (a.filter (· ∈ L))
  have hh : a.filter (· ∉ Finset.univ \ L) = a.filter (· ∈ L) := by
    ext i
    by_cases hi : i ∈ L <;> simp [Finsupp.filter_apply,hi]
  rw [←hh]
  exact hrep a ha

end NodeDeletion

theorem dimLowerJL_of_one_node_compatibility (h : NodeDeletionCompat3) : DimLowerJL :=
  dimLowerJL_of_rootCarrier3 (parabolicRootCarrier3_of_restriction rootFanCarriers3
     (rootConeRestriction3_of_nodeDeletion rootFanCarriers3 h))

section PositiveDeletion

/-- Positive-root case of the one-node compatibility test. Pairs with both
entries zero in the deleted coordinate are fixed by the projection. -/
def PositiveNodeDeletion3 : Prop :=
  ∀ (Q : CoxFactor) (k : Q.B) (a b : Q.B →₀ ℝ), a ∈ positiveRoots Q.cs → b ∈ positiveRoots Q.cs →
    a ≠ b → (a k ≠ 0 ∨ b k ≠ 0) → Compat Q.chi a b →
    ∀ S ∈ gammaC Q.chi, RootRelint3 S (a.filter (· ≠ k)) →
      ∀ T ∈ gammaC Q.chi, RootRelint3 T (b.filter (· ≠ k)) →
        ∀ x ∈ S, ∀ y ∈ T, x ≠ y → Compat Q.chi x y

theorem erase_eq_of_zero3 {B : Type} [DecidableEq B] (k : B) (a : B →₀ ℝ) (h : a k = 0) :
    a.filter (· ≠ k) = a := by
  classical
  ext i
  by_cases hi : i=k <;> simp [Finsupp.filter_apply,hi,h]

theorem singleton_support3 (Q : CoxFactor) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs)
    {S : Finset (Q.B →₀ ℝ)} (hS : S ∈ gammaC Q.chi) (h : RootRelint3 S a) : S = {a} := by
  classical
  obtain ⟨w,hw,he⟩ := h
  apply basis3Unique Q.cs Q.chi hS ((F44.Bridge.mem_gammaC_iff _ _).2 ⟨by simpa using ha,by simp⟩) w
    (fun _ => 1) hw (by simp) he
  simp

theorem absent_at_zero3 (Q : CoxFactor) (T : Finset (Q.B →₀ ℝ)) (hT : T ∈ gammaC Q.chi)
    (v : Q.B →₀ ℝ) (hrep : RootRelint3 T v) (i : Q.B) (hi : v i = 0) :
    ∀ a ∈ T, a i = 0 := by
  classical
  obtain ⟨w,hw,he⟩ := hrep
  have hΓ := (F44.Bridge.mem_gammaC_iff _ _).1 hT
  have hSum : ∑ a ∈ T, w a * a i = 0 := by
    simpa only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,hi] using congrArg (fun z : Q.B →₀ ℝ => z i) he
  have hn : -simpleRoot i ∉ T := by
    intro hm
    rw [Finset.sum_eq_single (-simpleRoot i)] at hSum
    · have wpos := hw _ hm
      simp only [Finsupp.neg_apply,F16.Glue.simpleRoot_apply_self,mul_neg,mul_one,neg_eq_zero] at hSum
      exact wpos.ne' hSum
    · intro a ha hne
      have hz := ((F49.compat_c1 Q.cs Q.chi).2 _ (hΓ.1 hm) _ (hΓ.1 ha) 0 i rfl).1 (hΓ.2 _ hm _ ha hne.symm)
      simpa only [Function.iterate_zero_apply] using mul_eq_zero.mpr (Or.inr hz : w a = 0 ∨ _)
    · exact fun h => (h hm).elim
  have nn (a) (ha : a ∈ T) : 0 ≤ a i := by
    rcases (F44.Bridge.mem_aPos _ _).1 (hΓ.1 ha) with hp | ⟨j,rfl⟩
    · exact hp.2 i
    · have hne : j ≠ i := fun h => hn (h ▸ ha)
      simp [simpleRoot,Finsupp.single_apply,hne]
  intro a ha
  have hle := Finset.single_le_sum (f := fun b => w b * b i)
    (fun b hb => mul_nonneg (hw b hb).le (nn b hb)) ha
  rw [hSum] at hle
  exact le_antisymm (nonpos_of_mul_nonpos_right hle (hw a ha)) (nn a ha)

theorem negative_deletion3 (Q : CoxFactor) (k j : Q.B) (b : Q.B →₀ ℝ)
    (hb : b ∈ aPos Q.cs) (hc : Compat Q.chi (-simpleRoot j) b)
    {S T : Finset (Q.B →₀ ℝ)} (hS : S ∈ gammaC Q.chi) (hs : RootRelint3 S ((-simpleRoot j).filter (· ≠ k)))
    (hT : T ∈ gammaC Q.chi) (ht : RootRelint3 T (b.filter (· ≠ k))) :
    ∀ x ∈ S, ∀ y ∈ T, Compat Q.chi x y := by
  classical
  by_cases hj : j=k
  · subst j
    have he : ((-simpleRoot k : Q.B →₀ ℝ).filter (· ≠ k)) = 0 := by
      ext i
      by_cases hi : i=k <;> simp [Finsupp.filter_apply,simpleRoot,hi,Ne.symm]
    rw [he] at hs
    obtain ⟨w,hw,h⟩ := hs
    have h0 : S = ∅ := basis3Unique Q.cs Q.chi hS ((F44.Bridge.mem_gammaC_iff _ _).2 ⟨by simp,by simp⟩)
      w (fun _ => 0) hw (by simp) h (by simp)
    simp [h0]
  have hdel := erase_eq_of_zero3 k (-simpleRoot j) (by simp [simpleRoot,Finsupp.single_apply,hj])
  rw [hdel] at hs
  rw [singleton_support3 Q (F44.Vert.neg_simpleRoot_mem_aPos Q.cs j) hS hs]
  intro x hx y hy
  obtain rfl := Finset.mem_singleton.mp hx
  have hz : b j = 0 := ((F49.compat_c1 Q.cs Q.chi).2 _ (F44.Vert.neg_simpleRoot_mem_aPos _ _) b hb 0 j rfl).1 hc
  exact ⟨0,j,rfl,absent_at_zero3 Q T hT _ ht j (by simp [Finsupp.filter_apply,hj,hz]) y hy⟩

theorem nodeDeletionCompat3_of_positive (hc : PositiveNodeDeletion3) : NodeDeletionCompat3 := by
  classical
  intro Q k a b ha hb hn h S hS hs T hT ht x hx y hy hxy
  rcases (F44.Bridge.mem_aPos _ _).1 ha with hap | ⟨j,rfl⟩
  · rcases (F44.Bridge.mem_aPos _ _).1 hb with hbp | ⟨j,rfl⟩
    · by_cases hcoord : a k ≠ 0 ∨ b k ≠ 0
      · exact hc Q k a b hap hbp hn hcoord h S hS hs T hT ht x hx y hy hxy
      push_neg at hcoord
      rw [erase_eq_of_zero3 k a hcoord.1] at hs
      rw [erase_eq_of_zero3 k b hcoord.2] at ht
      have hax := singleton_support3 Q ha hS hs ▸ hx
      have hby := singleton_support3 Q hb hT ht ▸ hy
      exact (Finset.mem_singleton.mp hax).symm ▸ (Finset.mem_singleton.mp hby).symm ▸ h
    · have h' := negative_deletion3 Q k j a ha ((F44.Bridge.compat_symm Q.cs Q.irr Q.chi ha hb hn).1 h)
        hT ht hS hs y hy x hx
      exact (F44.Bridge.compat_symm Q.cs Q.irr Q.chi ((F44.Bridge.mem_gammaC_iff _ _).1 hS |>.1 hx)
        ((F44.Bridge.mem_gammaC_iff _ _).1 hT |>.1 hy) hxy).2 h'
  · exact negative_deletion3 Q k j b hb h hS hs hT ht x hx y hy

end PositiveDeletion

/-- The positive support of an expansion in a closed cone lies in its generating face. -/
theorem support_subset_of_cone3 (Q : CoxFactor) {C S : Finset (Q.B →₀ ℝ)}
    (hC : C ∈ gammaC Q.chi) (hS : S ∈ gammaC Q.chi) {x : Q.B →₀ ℝ}
    (h : RootRelint3 S x) (hc : nnRootCone3 C x) : S ⊆ C := by
  classical
  obtain ⟨p,hp,he⟩ := hc
  let D := C.filter (fun b => 0 < p b)
  have hD : D ∈ gammaC Q.chi := by
    obtain ⟨hA,hcomp⟩ := (F44.Bridge.mem_gammaC_iff _ _).mp hC
    have hd : D ⊆ C := Finset.filter_subset _ _
    exact (F44.Bridge.mem_gammaC_iff _ _).mpr
      ⟨fun a ha => hA (hd ha),fun a ha b hb => hcomp a (hd ha) b (hd hb)⟩
  have hsum : ∑ b ∈ D, p b • b = x := by
    rw [←he]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro b hb hmiss
    have hzero : p b = 0 := le_antisymm (le_of_not_gt fun hpos => hmiss (Finset.mem_filter.mpr ⟨hb,hpos⟩)) (hp b hb)
    simp [hzero]
  obtain ⟨w,hw,hh⟩ := h
  have hSD := basis3Unique Q.cs Q.chi hS hD w p hw (fun b hb => (Finset.mem_filter.mp hb).2) hh hsum
  exact hSD ▸ Finset.filter_subset _ _

theorem dimLowerJL_of_positive_node_deletion (h : PositiveNodeDeletion3) : DimLowerJL :=
  dimLowerJL_of_one_node_compatibility (nodeDeletionCompat3_of_positive h)

section ChamberProjection4

variable {B G : Type} [Group G] {M : CoxeterMatrix B}

/-- The standard root-coordinate point lies in a given closed Coxeter chamber
when its lambda image pairs nonnegatively with the translated simple roots. -/
def rootChamber4 [Fintype B] (cs : CoxeterSystem M G) (χ : Bicolouring cs) (w : G)
    (a : B →₀ ℝ) : Prop :=
  ∀ i : B, 0 ≤ F16.CoxeterMatrix.geometricForm M
      (F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i))
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a))

/-- The parabolic part of w is characterized by the minimum-length left-coset tail. -/
def chartHead4 {B W : Type} [Group W] {m : CoxeterMatrix B} (A : CoxeterSystem m W) (ι : G →* W) (w : W) (p : G) : Prop :=
  ∀ h : G, A.length ((ι p)⁻¹ * w) ≤ A.length ((ι h)⁻¹ * w)

theorem exists_chartHead4 {B W : Type} [Group W] {m : CoxeterMatrix B} (A : CoxeterSystem m W) (ι : G →* W) (w : W) :
    ∃ p : G, chartHead4 A ι w p := by
  let R := Set.range fun h : G => A.length ((ι h)⁻¹ * w)
  have hA : R.Nonempty := ⟨_,1,rfl⟩
  obtain ⟨p,hp⟩ := Nat.sInf_mem hA
  refine ⟨p, fun h => ?_⟩
  exact hp.le.trans (Nat.sInf_le (show A.length ((ι h)⁻¹ * w) ∈ R from ⟨h,rfl⟩))

theorem chamber_simple_pair4 [Fintype B] [Finite G] (cs : CoxeterSystem M G)
    (χ : Bicolouring cs) (a : B →₀ ℝ) (i : B) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot i)
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a)) =
      if χ.colour i then a i / 2 else -(a i / 2) := by
  have H := F44.Orth.form_selfAdj cs (F44.Bridge.prod_mul_self cs χ false) (simpleRoot i) (xv χ a)
  rw [← H]
  cases hi : χ.colour i with
  | true => exact (F44.form_xv cs χ a).2 i hi
  | false =>
    have hw : F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot i) = -simpleRoot i := by
      rw [F44.Bridge.prod_apply,Finset.sum_eq_single i]
      · rw [F16.Glue.geometricForm_simpleRoot_self]
        module
      · intro j hj hji
        rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hji ((Finset.mem_filter.mp hj).2.trans hi.symm)]
        simp
      · simp [hi]
    rw [hw,map_neg,LinearMap.neg_apply,(F44.form_xv cs χ a).1 i hi]
    simp

section StandardChart

variable {B W : Type} [Fintype B] [Group W] [Finite W] {D : CoxeterMatrix B}
  (A : CoxeterSystem D W) (χA : Bicolouring A) (L : Finset B) {G : Type} [Group G] {m : CoxeterMatrix L}
  (cs : CoxeterSystem m G) (χ : Bicolouring cs) (ι : G →* W)
  (hM : ∀ i j : L, m i j = D i.val j.val)
  (hχ : ∀ i : L, χ.colour i = χA.colour i.val)
  (hs : ∀ i : L, ι (cs.simple i) = A.simple i.val)

include hχ in
theorem chamber_coord_pair4 [Finite G] (b : L →₀ ℝ) (a : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm m b
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ (a.subtypeDomain (·∈L)))) =
    F16.CoxeterMatrix.geometricForm D (Finsupp.mapDomain Subtype.val b) (F16.CoxeterSystem.geometricRepresentation A (χA.prod false) (xv χA a)) := by
  classical
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add b c hb hc => simp only [Finsupp.mapDomain_add,map_add,LinearMap.add_apply,hb,hc]
  | single i r =>
    have hsing {D : Type} (j : D) : Finsupp.single j r = r • (simpleRoot j : D →₀ ℝ) := by
      simp [simpleRoot]
    rw [Finsupp.mapDomain_single,hsing i,hsing i.val,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply]
    apply congrArg (fun z : ℝ => r • z)
    rw [chamber_simple_pair4,chamber_simple_pair4]
    simp only [hχ,Finsupp.subtypeDomain_apply]

include hs in
theorem head_simple_nonneg4 (w : W) (p : G) (hp : chartHead4 A ι w p)
    (j : L) : F8.IsNonneg (F16.CoxeterSystem.geometricRepresentation A (w⁻¹ * ι p) (simpleRoot j.val)) := by
  apply F8.nonneg_of_length_lt
  apply lt_of_le_of_ne _ (Ne.symm (A.length_mul_simple_ne _ _))
  have h := hp (p * cs.simple j)
  rw [←A.length_inv, ←A.length_inv (w⁻¹*ι p * A.simple j.val)]
  simpa [map_mul,hs,mul_assoc] using h

theorem simple_sum4 {A : Type} [Fintype A] (v : A →₀ ℝ) : ∑ i : A, v i • simpleRoot i = v := by
  classical
  ext j
  simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp [simpleRoot]
  · intro k _ h
    simp [simpleRoot,Finsupp.single_apply,h]
  · simp

include hM hχ hs in
theorem chamber_projection_chart4 [Finite G] (w : W) (p : G) (hp : chartHead4 A ι w p)
    (a : B →₀ ℝ) (ha : rootChamber4 A χA w a) :
    rootChamber4 cs χ p (a.subtypeDomain (·∈L)) := by
  intro j
  rw [chamber_coord_pair4 A χA L cs χ hχ]
  let b := F16.CoxeterSystem.geometricRepresentation A (w⁻¹*ι p) (simpleRoot j.val)
  have hb := head_simple_nonneg4 A L cs ι hs w p hp j
  have he : Finsupp.mapDomain Subtype.val (F16.CoxeterSystem.geometricRepresentation cs p (simpleRoot j)) =
      F16.CoxeterSystem.geometricRepresentation A w b := by
    rw [←F49.BaseApi.transport_apply A cs Subtype.val hM ι hs,F49.ProdApiAuxBlock.mapDomain_simpleRoot]
    change _ = (F16.CoxeterSystem.geometricRepresentation A w) ((F16.CoxeterSystem.geometricRepresentation A (w⁻¹*ι p)) _)
    rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel_left]
  rw [he,← simple_sum4 b,map_sum,map_sum,LinearMap.sum_apply]
  apply Finset.sum_nonneg
  intro i _
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact mul_nonneg (hb i) (ha i)

end StandardChart

end ChamberProjection4

section WeakOrder4

def negRoot4 {B G : Type} [Group G] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M G) (x : G) (a : B →₀ ℝ) : Prop :=
  ¬ F8.IsNonneg (F16.CoxeterSystem.geometricRepresentation cs x⁻¹ a)

def weakLe4 {B G : Type} [Group G] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M G) (x y : G) : Prop :=
  ∀ a ∈ positiveRoots cs, negRoot4 cs x a → negRoot4 cs y a

def isGlb4 {α : Type} (r : α → α → Prop) (x y z : α) : Prop :=
  r z x ∧ r z y ∧ ∀ t, r t x → r t y → r t z

def isLub4 {α : Type} (r : α → α → Prop) (x y z : α) : Prop :=
  r x z ∧ r y z ∧ ∀ t, r x t → r y t → r z t

end WeakOrder4

section ParabolicOrder

noncomputable abbrev σ4 {B G : Type} [Group G] {M : CoxeterMatrix B} (cs : CoxeterSystem M G) :=
  F16.CoxeterSystem.geometricRepresentation cs

theorem expandSimple4 {B : Type} [Fintype B] (v : B →₀ ℝ) : ∑ i, v i • simpleRoot i = v := by
  classical
  ext j
  simp [Finsupp.finsetSum_apply,simpleRoot,Finsupp.single_apply]

theorem linPos4 {B I : Type} [Fintype B] (f : (B →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ))
    (hf : ∀ i, F8.IsNonneg (f (simpleRoot i))) (a : B →₀ ℝ) (ha : F8.IsNonneg a) :
    F8.IsNonneg (f a) := by
  intro j
  have he := congrArg f (expandSimple4 a)
  rw [←he,map_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_nonneg
  intro i _
  rw [map_smul,Finsupp.smul_apply]
  exact mul_nonneg (ha i) (hf i j)

theorem linSign4 {B I : Type} [Fintype B] (f : (B →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ))
    (hf : ∀ i, F8.IsNonneg (f (simpleRoot i))) (hin : Function.Injective f) {a : B →₀ ℝ}
    (hs : F8.IsNonneg a ∨ F8.IsNonpos a) :
    F8.IsNonneg (f a) ↔ F8.IsNonneg a := by
  refine ⟨fun h => ?_,linPos4 f hf a⟩
  rcases hs with hpos | hneg
  · exact hpos
  have h' := linPos4 f hf (-a) (fun i => by simpa using neg_nonneg.mpr (hneg i))
  rw [map_neg] at h'
  have h0 : f a = 0 := by
    ext j
    simpa only [Finsupp.zero_apply] using le_antisymm (neg_nonneg.mp (h' j)) (h j)
  have he : a = 0 := hin (h0.trans f.map_zero.symm)
  exact he ▸ fun i => le_rfl

variable {B G : Type} [Fintype B] [Group G] [Finite G] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M G)

theorem reverseInv4 (w : G) (a : B →₀ ℝ) (ha : a ∈ positiveRoots cs) :
    negRoot4 cs (w * (longest cs Set.univ)⁻¹) a ↔ ¬ negRoot4 cs w a := by
  classical
  let l := longest cs Set.univ
  let f : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := -(σ4 cs l)
  let v := σ4 cs w⁻¹ a
  have hv : v ∈ roots cs := F16.Glue.geometricRepresentation_mem_roots cs w⁻¹ ha.1
  have hf (i : B) : F8.IsNonneg (f (simpleRoot i)) := by
    change F8.IsNonneg (-(σ4 cs l (simpleRoot i)))
    rw [show σ4 cs l (simpleRoot i) = -simpleRoot (opp cs Set.univ i) from F9.longest_simpleRoot cs i, neg_neg]
    exact (F8.Inv.simpleRoot_mem_positiveRoots cs _).2
  have hin : Function.Injective f := fun x y h => F16.Glue.geometricRepresentation_apply_injective cs l (neg_injective h)
  have hs := (F8.root_nonneg_or_nonpos cs v hv)
  have hneg : F8.IsNonneg (-v) ↔ ¬ F8.IsNonneg v := by
    constructor
    · exact fun h hn => hs.2 ⟨hn,fun i => neg_nonneg.mp (h i)⟩
    · intro hn i
      exact neg_nonneg.mpr ((hs.1.resolve_left hn) i)
  have hv' : F8.IsNonneg (-v) ∨ F8.IsNonpos (-v) := by
    rcases hs.1 with h | h
    · exact Or.inr (fun i => neg_nonpos.mpr (h i))
    · exact Or.inl (fun i => neg_nonneg.mpr (h i))
  change (¬ F8.IsNonneg (σ4 cs (w*l⁻¹)⁻¹ a)) ↔ ¬ ¬F8.IsNonneg v
  rw [mul_inv_rev,inv_inv,F16.Glue.geometricRepresentation_mul_apply]
  have he : σ4 cs l (σ4 cs w⁻¹ a) = f (-v) := by simp [f,v,σ4]
  rw [he,linSign4 f hf hin hv',hneg]

theorem reverseOrder4 (w v : G) :
    weakLe4 cs (w*(longest cs Set.univ)⁻¹) (v*(longest cs Set.univ)⁻¹) ↔ weakLe4 cs v w := by
  classical
  constructor <;> intro h a ha hx
  · by_contra hn
    exact (reverseInv4 cs v a ha).1 (h a ha ((reverseInv4 cs w a ha).2 hn)) hx
  · exact (reverseInv4 cs v a ha).2 (fun hh => (reverseInv4 cs w a ha).1 hx (h a ha hh))

theorem outside4 (Q : CoxFactor) (L : Finset Q.B) (i : Q.B) (hi : i ∉ L) {g : Q.G}
    (hg : g ∈ parabolic Q.cs ↑L) : ∀ x, grp Q g x i = x i := by
  change g ∈ Subgroup.closure (Q.cs.simple '' (↑L : Set Q.B)) at hg
  induction hg using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨j,hj,rfl⟩ := ha
    intro x
    change (σ4 Q.cs (Q.cs.simple j) x) i = _
    rw [F16.Glue.geometricRepresentation_simple_apply]
    simp [simpleRoot,Finsupp.single_apply,show j ≠ i from fun h => hi (h ▸ hj)]
  | one => intro x; simp [grp]
  | mul a b _ _ ia ib =>
    intro x
    change (σ4 Q.cs (a*b) x) i = _
    rw [F16.Glue.geometricRepresentation_mul_apply]
    exact (ia (grp Q b x)).trans (ib x)
  | inv a _ ih =>
    intro x
    have hh := ih (grp Q a⁻¹ x)
    simpa only [grp,F16.Glue.geometricRepresentation_apply_inv_apply] using hh.symm

section Chart

variable (Q : CoxFactor) (L : Finset Q.B) {H : Type} [Group H] [Finite H] {N : CoxeterMatrix L}
  (s : CoxeterSystem N H) (ι : H →* Q.G) (hM : ∀ i j, N i j = Q.M i.val j.val)
  (hι : ∀ i, ι (s.simple i) = Q.cs.simple i.val)
  (hrange : ι.range = parabolic Q.cs (↑L)) (η : Q.G → H)
  (hhead : ∀ (w : Q.G) (i : L), F8.IsNonneg (grp Q (w⁻¹ * ι (η w)) (simpleRoot i.val)))

noncomputable abbrev embedR4 := Finsupp.lmapDomain ℝ ℝ (Subtype.val : L → Q.B)

include hM hι in
theorem positive_embed4 {a : ↥L →₀ ℝ} (ha : a ∈ positiveRoots s) :
    embedR4 Q L a ∈ positiveRoots Q.cs := by
  obtain ⟨⟨g,i,he⟩,hp⟩ := ha
  refine ⟨⟨ι g,i.val,?_⟩,?_⟩
  · rw [←he]
    exact (F49.ProdApiAuxBlock.mapDomain_simpleRoot Subtype.val i) ▸
      (F49.BaseApi.transport_apply Q.cs s Subtype.val hM ι hι g (simpleRoot i))
  · intro j
    change 0 ≤ (Finsupp.mapDomain Subtype.val a) j
    by_cases hj : j ∈ L
    · let k : L := ⟨j,hj⟩
      change 0 ≤ (Finsupp.mapDomain Subtype.val a) (Subtype.val k)
      rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
      exact hp k
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (show j ∉ Set.range (Subtype.val : L → Q.B) by rintro ⟨i,rfl⟩; exact hj i.property)]

include hM hι hhead in
theorem headInv4 (w : Q.G) (a : ↥L →₀ ℝ) (ha : a ∈ positiveRoots s) :
    negRoot4 Q.cs w (embedR4 Q L a) ↔ negRoot4 s (η w) a := by
  let v := σ4 s (η w)⁻¹ a
  let f := (grp Q (w⁻¹ * ι (η w))).comp (embedR4 Q L)
  have hlin : grp Q w⁻¹ (embedR4 Q L a) = f v := by
    change _ = σ4 Q.cs (w⁻¹*ι (η w)) (Finsupp.mapDomain Subtype.val (σ4 s (η w)⁻¹ a))
    rw [←F49.BaseApi.transport_apply Q.cs s Subtype.val hM ι hι]
    simp [σ4,grp,map_mul,map_inv,Module.End.mul_apply]
  have hf (i : L) : F8.IsNonneg (f (simpleRoot i)) := by
    change F8.IsNonneg (grp Q _ (Finsupp.mapDomain Subtype.val (simpleRoot i)))
    rw [F49.ProdApiAuxBlock.mapDomain_simpleRoot]
    exact hhead w i
  have hi : Function.Injective f := (F16.Glue.geometricRepresentation_apply_injective Q.cs _).comp
    (Finsupp.mapDomain_injective Subtype.val_injective)
  change (¬ F8.IsNonneg (grp Q w⁻¹ (embedR4 Q L a))) ↔ ¬ F8.IsNonneg v
  rw [hlin,linSign4 f hf hi (F8.root_nonneg_or_nonpos s v
    (F16.Glue.geometricRepresentation_mem_roots s _ ha.1)).1]

include hM hι in
theorem embedInv4 (p : H) (a : ↥L →₀ ℝ) :
    negRoot4 Q.cs (ι p) (embedR4 Q L a) ↔ negRoot4 s p a := by
  change (¬ F8.IsNonneg (σ4 Q.cs (ι p)⁻¹ (Finsupp.mapDomain Subtype.val a))) ↔ _
  rw [←map_inv,F49.BaseApi.transport_apply Q.cs s Subtype.val hM ι hι]
  apply not_congr
  constructor
  · intro h i
    simpa only [Finsupp.mapDomain_apply_of_injective Subtype.val_injective] using h i.val
  · intro h j
    by_cases hj : j ∈ L
    · let k : L := ⟨j,hj⟩
      change 0 ≤ (Finsupp.mapDomain Subtype.val _) (Subtype.val k)
      rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
      exact h k
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (show j ∉ Set.range (Subtype.val : L → Q.B) by rintro ⟨i,rfl⟩; exact hj i.property)]

include hM hι hrange in
theorem inverted_root_lifts4 (p : H) {a : Q.B →₀ ℝ} (ha : a ∈ positiveRoots Q.cs)
    (hn : negRoot4 Q.cs (ι p) a) : ∃ b ∈ positiveRoots s, embedR4 Q L b = a := by
  classical
  let I := Finset.univ \ L
  have hnon := (F8.root_nonneg_or_nonpos Q.cs _ (F16.Glue.geometricRepresentation_mem_roots Q.cs (ι p)⁻¹ ha.1)).1.resolve_left hn
  have hg : (ι p)⁻¹ ∈ parabolic Q.cs (↑L) := by rw [←hrange]; exact ι.range.inv_mem ⟨p,rfl⟩
  have hz : ∀ i ∈ I, a i = 0 := by
    intro i hi
    exact le_antisymm ((outside4 Q L i (Finset.mem_sdiff.mp hi).2 hg a) ▸ hnon i) (ha.2 i)
  exact F58.LinkJ0Api.descent_J0 Q.cs I s Subtype.val Subtype.val_injective (by simp [I]) hM a ha hz

end Chart

end ParabolicOrder

section ChamberFanAssembly4

theorem extends_max4 {V : Type} (X : Finset (Finset V)) {C : Finset V} (hc : C ∈ X) :
    ∃ T ∈ X, C ⊆ T ∧ ∀ D ∈ X, T ⊆ D → D = T := by
  classical
  let Y := X.filter (C ⊆ ·)
  have hC : C ∈ Y := Finset.mem_filter.mpr ⟨hc,Finset.Subset.rfl⟩
  obtain ⟨T,hT,hm⟩ := Finset.exists_max_image Y Finset.card ⟨C,hC⟩
  obtain ⟨hTX,hCT⟩ := Finset.mem_filter.mp hT
  refine ⟨T,hTX,hCT,fun D hDX hTD => ?_⟩
  exact (Finset.eq_of_subset_of_card_le hTD (hm D (Finset.mem_filter.mpr ⟨hDX,hCT.trans hTD⟩))).symm

end ChamberFanAssembly4

section ChamberCoarsening4

noncomputable abbrev form4 (Q : CoxFactor) := F16.CoxeterMatrix.geometricForm Q.M

def coherent4 {I : Type} (Q : CoxFactor) (z : I → Q.B →₀ ℝ) : Prop :=
  ∀ r ∈ roots Q.cs, (∀ t, 0 ≤ form4 Q r (lam Q (z t))) ∨ (∀ t, form4 Q r (lam Q (z t)) ≤ 0)

def joint4 {I : Type} (Q : CoxFactor) (z : I → Q.B →₀ ℝ) : Prop :=
  ∃ C ∈ gammaC Q.chi, ∀ t, ∃ S ⊆ C, RootRelint3 S (z t)

theorem lam_ext4 (Q : CoxFactor) (a b : Q.B →₀ ℝ)
    (h : ∀ i, form4 Q (simpleRoot i) a = form4 Q (simpleRoot i) b) : a = b := by
  apply sub_eq_zero.mp
  apply F58.BaseApi.form_eq_zero Q.cs
  intro i
  rw [map_sub,sub_eq_zero]
  exact h i

noncomputable def lamLin4 (Q : CoxFactor) : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) where
  toFun := lam Q
  map_add' a b := by
    apply lam_ext4
    intro i
    rw [map_add,projection3_pairing,projection3_pairing,projection3_pairing]
    cases Q.chi.colour i <;> simp <;> ring
  map_smul' c a := by
    apply lam_ext4
    intro i
    rw [map_smul,projection3_pairing,projection3_pairing]
    cases Q.chi.colour i <;> simp <;> ring

theorem lam_partner_linear4 (Q : CoxFactor) (F : Refl) (a : Q.B →₀ ℝ) :
    lam Q (partner3 Q F a) = -(grp Q (Q.chi.prod (jColour F)) (lam Q a)) := by
  classical
  let f := grp Q (Q.chi.prod (!(jColour F)))
  let g := grp Q (Q.chi.prod (jColour F))
  let h := lamLin4 Q
  have eq (i : Q.B) : h (f (simpleRoot i)) = -g (h (simpleRoot i)) := by
    let v : CPFVtx Q.B := ⟨simpleRoot i,grp Q 1 (xv Q.chi (simpleRoot i))⟩
    have hv : v ∈ verts (cpf Q.cs Q.chi) := (F44.Vert.mem_verts_cpf Q.cs Q.chi v).2
      ⟨F44.Vert.simpleRoot_mem_aPos Q.cs i,1,rfl⟩
    exact (lam_partner3 Q F 1 v hv (fun ⟨j,_,he⟩ => neg_simple_ne_simple Q j i he.symm)).2
  have hmap : h.comp f = -(g.comp h) := by
    apply LinearMap.ext
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add,hu,hv]
    | single i c =>
      have hc : Finsupp.single i c = c • (simpleRoot i : Q.B →₀ ℝ) := by simp [simpleRoot,Finsupp.smul_single']
      rw [hc,map_smul,map_smul]
      exact congrArg (c • ·) (eq i)
  exact LinearMap.congr_fun hmap a

theorem coherent_partner4 {I : Type} (Q : CoxFactor) (F : Refl) (z : I → Q.B →₀ ℝ)
    (hz : coherent4 Q z) : coherent4 Q (fun t => partner3 Q F (z t)) := by
  intro r hr
  let s := Q.chi.prod (jColour F)
  have hs : grp Q s r ∈ roots Q.cs := by
    obtain ⟨w,i,rfl⟩ := hr
    exact ⟨s*w,i,vec_mul Q s w _⟩
  have he (t) : form4 Q r (lam Q (partner3 Q F (z t))) = -form4 Q (grp Q s r) (lam Q (z t)) := by
    rw [lam_partner_linear4,map_neg]
    exact congrArg Neg.neg (F44.Orth.form_selfAdj Q.cs (F44.Bridge.prod_mul_self Q.cs Q.chi _) r _).symm
  rcases hz _ hs with h | h
  · exact Or.inr (fun t => (he t).trans_le (neg_nonpos.mpr (h t)))
  · exact Or.inl (fun t => (neg_nonneg.mpr (h t)).trans_eq (he t).symm)

theorem coherent_coord4 {I : Type} (Q : CoxFactor) (z : I → Q.B →₀ ℝ)
    (hz : coherent4 Q z) (i : Q.B) : (∀ t, 0 ≤ z t i) ∨ (∀ t, z t i ≤ 0) := by
  have hs := hz (simpleRoot i) (F8.Inv.simpleRoot_mem_positiveRoots Q.cs i).1
  simp only [projection3_pairing] at hs
  cases he : Q.chi.colour i <;> simp only [he,Bool.false_eq_true,if_false,if_true] at hs
  · rcases hs with h | h
    · exact Or.inr fun t => by linarith [h t]
    · exact Or.inl fun t => by linarith [h t]
  · rcases hs with h | h
    · exact Or.inl fun t => by linarith [h t]
    · exact Or.inr fun t => by linarith [h t]

theorem gamma_sub4 {Q : CoxFactor} {D S : Finset (Q.B →₀ ℝ)} (h : D ⊆ S)
    (hs : S ∈ gammaC Q.chi) : D ∈ gammaC Q.chi := by
  obtain ⟨hp,hc⟩ := (F44.Bridge.mem_gammaC_iff _ _).mp hs
  exact (F44.Bridge.mem_gammaC_iff _ _).mpr ⟨fun a ha => hp (h ha), fun a ha b hb => hc _ (h ha) _ (h hb)⟩

theorem joint_back4 {I : Type} (Q : CoxFactor) (F : Refl) (z : I → Q.B →₀ ℝ)
    (hz : ∀ t i, 0 ≤ z t i) (hc : joint4 Q (fun t => partner3 Q F (z t))) : joint4 Q z := by
  classical
  obtain ⟨C,hC,H⟩ := hc
  let D := C.filter fun a => ¬∃ i, InJ Q F i ∧ a = -simpleRoot i
  have hD := gamma_sub4 (Finset.filter_subset _ C) hC (D := D)
  refine ⟨_,cone3_face_transport Q F hD (fun _ h => (Finset.mem_filter.mp h).2),?_⟩
  intro t
  obtain ⟨S,hSC,hS⟩ := H t
  have hn (i : Q.B) (hi : InJ Q F i) : 0 ≤ partner3 Q F (z t) i := by
    change 0 ≤ F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod (!(jColour F))) (z t) i
    rw [F44.Bridge.prod_apply,Finsupp.sub_apply,Finsupp.finsetSum_apply,Finset.sum_eq_zero,sub_zero]
    · exact hz t i
    · intro j hj
      have hne : j ≠ i := by
        rintro rfl
        have hcol := (Finset.mem_filter.mp hj).2
        cases F <;> simp_all [jColour,InJ]
      simp [simpleRoot,Finsupp.single_apply,hne]
  have hB := carrier3_B Q F S _ (gamma_sub4 hSC hC) hS hn
  have hSD : S ⊆ D := fun a ha => Finset.mem_filter.mpr ⟨hSC ha,hB a ha⟩
  refine ⟨_,Finset.image_subset_image hSD,?_⟩
  let f := partner3 Q F
  have hf := partner3_involutive Q F
  obtain ⟨w,hw,he⟩ := hS
  refine ⟨fun a => w (f a),?_,?_⟩
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    simpa only [show f (partner3 Q F a) = a from hf a] using hw a ha
  · rw [Finset.sum_image (fun a _ b _ h => hf.injective h)]
    calc
      ∑ a ∈ S, w (f (partner3 Q F a)) • partner3 Q F a = grp Q (Q.chi.prod (!(jColour F))) (∑ a ∈ S, w a • a) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro a ha
        rw [show f (partner3 Q F a) = a from hf a,map_smul]
        rfl
      _ = z t := he ▸ hf (z t)

noncomputable def restrict4 {B D : Type} [Fintype D] (e : D → B) (v : B →₀ ℝ) : D →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm (fun i => v (e i))

theorem restrict_coherent4 {I : Type} (Q C : CoxFactor) (e : C.B → Q.B)
    (ι : C.G →* Q.G) (hM : ∀ i j, C.M i j = Q.M (e i) (e j))
    (hc : ∀ i, C.chi.colour i = Q.chi.colour (e i))
    (hs : ∀ i, ι (C.cs.simple i) = Q.cs.simple (e i))
    (z : I → Q.B →₀ ℝ) (hz : coherent4 Q z) : coherent4 C (fun t => restrict4 e (z t)) := by
  classical
  have pair (r : C.B →₀ ℝ) (a : Q.B →₀ ℝ) :
      form4 C r (lam C (restrict4 e a)) = form4 Q (Finsupp.mapDomain e r) (lam Q a) := by
    induction r using Finsupp.induction_linear with
    | zero => simp
    | add b c hb hc => simp only [Finsupp.mapDomain_add,map_add,LinearMap.add_apply,hb,hc]
    | single i c =>
      have sing {D : Type} (j : D) : Finsupp.single j c = c • (simpleRoot j : D →₀ ℝ) := by simp [simpleRoot]
      rw [Finsupp.mapDomain_single,sing i,sing (e i),map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply]
      apply congrArg (fun x : ℝ => c • x)
      rw [projection3_pairing,projection3_pairing,hc]
      rfl
  intro r hr
  have hr' : Finsupp.mapDomain e r ∈ roots Q.cs := by
    obtain ⟨w,i,rfl⟩ := hr
    refine ⟨ι w,e i,?_⟩
    rw [← F49.ProdApiAuxBlock.mapDomain_simpleRoot e i,F49.BaseApi.transport_apply Q.cs C.cs e hM ι hs]
  simpa only [pair] using hz _ hr'

theorem joint_product4 {I B G : Type} [Fintype B] [DecidableEq B] [Group G] [Finite G] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M G) (χ : Bicolouring cs) (P : ParaPres B G) (hP : F49.ProdApiAuxBlock.PD cs χ P)
    (X : I → B →₀ ℝ) (H : ∀ j, joint4 (P.Q j) (fun t => restrict4 (P.e j) (X t))) :
    ∃ C ∈ gammaC χ, ∀ t, ∃ S ⊆ C, RootRelint3 S (X t) := by
  classical
  choose C hC hsubs using H
  refine ⟨_,boundary3_joins cs χ P hP C hC,?_⟩
  intro u
  let x := X u
  let v (j : Fin P.r) := restrict4 (P.e j) x
  choose f hsub hfv using (fun j => hsubs j u)
  let t (j : Fin P.r) := (f j).image (Finsupp.mapDomain (P.e j))
  let z (j : Fin P.r) := Finsupp.mapDomain (P.e j) (v j)
  have hu (S : Finset (Fin P.r)) : RootRelint3 (S.biUnion t) (∑ j ∈ S, z j) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,by simp,by simp⟩
    | @insert i S hi ih =>
      rw [Finset.biUnion_insert,Finset.sum_insert hi]
      exact boundary3_add (boundary3_map (P.e i) (hP.e_inj i) (hfv i)) ih
  refine ⟨Finset.univ.biUnion t,?_,?_⟩
  · intro a ha
    obtain ⟨j,hj,hh⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.image_subset_image (hsub j) hh⟩
  · have eq : ∑ j, z j = x := by
      ext b
      obtain ⟨j,k,rfl⟩ := hP.cov b
      rw [Finsupp.finsetSum_apply,Finset.sum_eq_single j]
      · change Finsupp.mapDomain (P.e j) (v j) (P.e j k) = _
        rw [Finsupp.mapDomain_apply_of_injective (hP.e_inj j)]
        rfl
      · intro l _ hlj
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨b,hb⟩
        have h : (⟨l,b⟩ : Σ s, (P.Q s).B) = ⟨j,k⟩ := hP.inj hb
        exact hlj (congrArg Sigma.fst h)
      · simp
    change RootRelint3 (Finset.univ.biUnion t) x
    rw [← eq]
    exact hu Finset.univ

theorem joint_boundary4 {I : Type} (Q : CoxFactor) (z : I → Q.B →₀ ℝ)
    (hz : coherent4 Q z) (i : Q.B) (hh : ∀ t, z t i ≤ 0)
    (H : ∀ C : CoxFactor, Fintype.card C.B < Fintype.card Q.B → ∀ f : I → C.B →₀ ℝ, coherent4 C f → joint4 C f) :
    joint4 Q z := by
  classical
  let L := Finset.univ.erase i
  obtain ⟨G,inst,M,cs,χ,ι,hM,hc,hg,hinj,_⟩ := parabolic_presentation22 Q L
  letI : Finite G := Finite.of_injective ι hinj
  obtain ⟨P,hP,_⟩ := component_presentation cs χ
  have hsmall (j : Fin P.r) : Fintype.card (P.Q j).B < Fintype.card Q.B := by
    apply (Fintype.card_le_of_injective _ (hP.e_inj j)).trans_lt
    rw [Fintype.card_coe]
    simpa [L] using Finset.card_lt_card (Finset.erase_ssubset (Finset.mem_univ i))
  let e := fun l : ↥L => l.val
  let X (u : I) := restrict4 e (z u)
  have Hcomp (j : Fin P.r) : joint4 (P.Q j) (fun u => restrict4 (P.e j) (X u)) := by
    apply H _ (hsmall j)
    let d := fun a => (P.e j a).val
    exact restrict_coherent4 Q (P.Q j) d (ι.comp (P.iota j))
      (fun a b => (hP.mat j a b).trans (hM _ _)) (fun k => (hP.col j k).trans (hc _))
      (fun k => (congrArg ι (hP.gen j k)).trans (hg _)) z hz
  obtain ⟨s,hs,hsX⟩ := joint_product4 cs χ P hP X Hcomp
  let t := s.image (Finsupp.mapDomain e)
  have hr (k : Q.B) : k ≠ i ↔ ∃ l : ↥L, e l = k := by
    constructor
    · intro h
      exact ⟨⟨k,Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩⟩,rfl⟩
    · rintro ⟨l,rfl⟩
      exact (Finset.mem_erase.mp l.property).1
  have hface : insert (-simpleRoot i) t ∈ gammaC Q.chi := by
    obtain ⟨_,hpos,hcompat⟩ := F49.link_neg_restrict Q.cs Q.chi i cs χ e Subtype.val_injective hr hM hc
    have hn : -simpleRoot i ∈ aPos Q.cs := (F44.Bridge.mem_aPos _ _).2 (Or.inr ⟨i,rfl⟩)
    obtain ⟨hsa,hsc⟩ := (F44.Bridge.mem_gammaC_iff χ s).1 hs
    have htpos {b} (hb : b ∈ t) : b ∈ aPos Q.cs := by
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hb
      exact hpos _ (hsa hz)
    have negc {b} (hb : b ∈ t) : Compat Q.chi (-simpleRoot i) b := by
      apply ((F49.compat_c1 Q.cs Q.chi).2 _ hn _ (htpos hb) 0 i rfl).2
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hb
      exact Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨l,hl⟩ => (hr i).2 ⟨l,hl⟩ rfl)
    apply (F44.Bridge.mem_gammaC_iff _ _).2
    constructor
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hn
      · exact htpos ha
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha <;> rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (hab rfl).elim
    · exact negc hb
    · exact ((F49.compat_c1 Q.cs Q.chi).1 _ (htpos ha) _ hn).2 (negc ha)
    · obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b',hb',rfl⟩ := Finset.mem_image.mp hb
      exact (hcompat _ (hsa ha') _ (hsa hb')).2
        (hsc _ ha' _ hb' (fun h => hab (congrArg (Finsupp.mapDomain e) h)))
  refine ⟨_,hface,?_⟩
  intro u
  let x := z u
  let y := X u
  obtain ⟨q,hq,hys⟩ := hsX u
  have ht := boundary3_map e Subtype.val_injective hys
  have hqt : q.image (Finsupp.mapDomain e) ⊆ t := Finset.image_subset_image hq
  have he : (-(x i)) • (-simpleRoot i) + Finsupp.mapDomain e y = x := by
    ext k
    by_cases hk : k=i
    · subst k
      have hn : i ∉ Set.range e := by rintro ⟨l,hl⟩; exact (hr i).mpr ⟨l,hl⟩ rfl
      simp [Finsupp.mapDomain_of_notMem_range _ _ hn,simpleRoot]
    · obtain ⟨l,rfl⟩ := (hr k).1 hk
      simp [simpleRoot,Finsupp.single_apply,Ne.symm hk,Finsupp.mapDomain_apply_of_injective Subtype.val_injective,e,y,X,x,restrict4]
  by_cases hi : x i < 0
  · have hone : RootRelint3 ({-simpleRoot i} : Finset (Q.B →₀ ℝ)) ((-(x i)) • (-simpleRoot i)) :=
      ⟨fun _ => -(x i),fun _ _ => neg_pos.mpr hi,by simp⟩
    refine ⟨_,Finset.insert_subset_insert _ hqt,?_⟩
    rw [show z u = _ from he.symm]
    simpa only [Finset.singleton_union] using boundary3_add hone ht
  · have hzero : x i = 0 := le_antisymm (hh u) (le_of_not_gt hi)
    rw [hzero,neg_zero,zero_smul,zero_add] at he
    refine ⟨_,Finset.Subset.trans hqt (Finset.subset_insert _ _),?_⟩
    change RootRelint3 _ x
    rw [←he]
    exact ht

/-- Root-sign coherence suffices for a family to have a common cluster cone. -/
theorem coherent_joint4 {I : Type} (Q : CoxFactor) (z : I → Q.B →₀ ℝ) (hz : coherent4 Q z) :
    joint4 Q z := by
  classical
  have allRanks (n : ℕ) : ∀ Q : CoxFactor, Fintype.card Q.B = n → ∀ z : I → Q.B →₀ ℝ, coherent4 Q z → joint4 Q z := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A hA f hf
      have small (C : CoxFactor) (hc : Fintype.card C.B < Fintype.card A.B) :=
        ih _ (hA ▸ hc) C rfl
      have nonneg (g : I → A.B →₀ ℝ) (hg : coherent4 A g) (hn : ¬ joint4 A g) (t : I) (i : A.B) :
          0 ≤ g t i := by
        rcases coherent_coord4 A g hg i with h | h
        · exact h t
        · exact (hn (joint_boundary4 A g hg i h small)).elim
      by_contra hc
      have step (g : I → A.B →₀ ℝ) (p : coherent4 A g ∧ ¬joint4 A g) (F : Refl) :
          coherent4 A (fun t => partner3 A F (g t)) ∧ ¬joint4 A (fun t => partner3 A F (g t)) :=
        ⟨coherent_partner4 A F g p.1, fun h => p.2 (joint_back4 A F g (nonneg g p.1 p.2) h)⟩
      let c := A.chi.prod true * A.chi.prod false
      have iter (n : ℕ) : coherent4 A (fun t => grp A (c^n) (f t)) ∧ ¬joint4 A (fun t => grp A (c^n) (f t)) := by
        induction n with
        | zero => simpa [grp] using (And.intro hf hc)
        | succ n hn =>
          have he (t : I) : grp A (c^(n+1)) (f t) = partner3 A .S (partner3 A .SR (grp A (c^n) (f t))) := by
            rw [pow_succ',show grp A (c*c^n) (f t) = grp A c (grp A (c^n) (f t)) from vec_mul A _ _ _]
            exact vec_mul A _ _ _
          simp only [he]
          exact step _ (step _ hn .SR) .S
      have zero (t : I) : f t = 0 := cone3_nonnegative_orbit A _ (fun n i => nonneg _ (iter n).1 (iter n).2 t i)
      apply hc
      refine ⟨∅,(F44.Bridge.mem_gammaC_iff _ _).2 ⟨by simp,by simp⟩,fun t => ⟨∅,by simp,?_⟩⟩
      rw [zero]
      exact ⟨fun _ => 0,by simp,by simp⟩
  exact allRanks _ Q rfl z hz

theorem simple_decomp4 {B : Type} [Fintype B] (v : B →₀ ℝ) : ∑ i : B, v i • simpleRoot i = v := by
  classical
  ext j
  simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp [simpleRoot]
  · intro k _ h
    simp [simpleRoot,Finsupp.single_apply,h]
  · simp

section GenericCoarsening4

variable {B G : Type} [Group G] {M : CoxeterMatrix B} [Fintype B] [Finite G]
  (cs : CoxeterSystem M G) (χ : Bicolouring cs)

noncomputable abbrev formC17 := F16.CoxeterMatrix.geometricForm M

noncomputable abbrev gC17 := F16.CoxeterSystem.geometricRepresentation cs

noncomputable abbrev wtC17 (a : B →₀ ℝ) := gC17 cs (χ.prod false) (xv χ a)

def chamberC17 (w : G) (a : B →₀ ℝ) := ∀ i : B, 0 ≤ formC17 (M:=M) (gC17 cs w (simpleRoot i)) (wtC17 cs χ a)

theorem chamber_simple_pair_c17 [Fintype B] [Finite G] (cs : CoxeterSystem M G)
    (χ : Bicolouring cs) (a : B →₀ ℝ) (i : B) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot i)
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a)) =
      if χ.colour i then a i / 2 else -(a i / 2) := by
  have H := F44.Orth.form_selfAdj cs (F44.Bridge.prod_mul_self cs χ false) (simpleRoot i) (xv χ a)
  rw [← H]
  cases hi : χ.colour i with
  | true => exact (F44.form_xv cs χ a).2 i hi
  | false =>
    have hw : F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot i) = -simpleRoot i := by
      rw [F44.Bridge.prod_apply,Finset.sum_eq_single i]
      · rw [F16.Glue.geometricForm_simpleRoot_self]
        module
      · intro j hj hji
        rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hji ((Finset.mem_filter.mp hj).2.trans hi.symm)]
        simp
      · simp [hi]
    rw [hw,map_neg,LinearMap.neg_apply,(F44.form_xv cs χ a).1 i hi]
    simp

theorem gn_coarsens4 (w : G) :
    ∃ C ∈ gammaC χ, ∀ a, chamberC17 cs χ w a → ∃ S ⊆ C, RootRelint3 S a := by
  classical
  let I := {a : B →₀ ℝ // chamberC17 cs χ w a}
  let X (t : I) := t.val
  have white (r : B →₀ ℝ) (hr : r ∈ roots cs) :
      (∀ t : I, 0 ≤ formC17 (M:=M) r (wtC17 cs χ (X t))) ∨ (∀ t : I, formC17 (M:=M) r (wtC17 cs χ (X t)) ≤ 0) := by
    let v := gC17 cs w⁻¹ r
    have he : gC17 cs w v = r := F16.Glue.geometricRepresentation_apply_inv_apply cs w r
    have hval (t : I) : formC17 (M:=M) r (wtC17 cs χ (X t)) =
        ∑ i : B, v i * formC17 (M:=M) (gC17 cs w (simpleRoot i)) (wtC17 cs χ (X t)) := by
      conv_lhs => rw [←he,←simple_decomp4 v,map_sum,map_sum,LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    rcases (F8.root_nonneg_or_nonpos cs v (F16.Glue.geometricRepresentation_mem_roots cs w⁻¹ hr)).1 with hp | hn
    · exact Or.inl fun t => (Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (t.property i))).trans_eq (hval t).symm
    · exact Or.inr fun t => (hval t).trans_le (Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonpos_of_nonneg (hn i) (t.property i)))
  obtain ⟨P,hP,_⟩ := component_presentation cs χ
  have Hcomp (j : Fin P.r) : joint4 (P.Q j) (fun t => restrict4 (P.e j) (X t)) := by
    apply coherent_joint4
    intro r hr
    have hm : Finsupp.mapDomain (P.e j) r ∈ roots cs := by
      obtain ⟨g,i,rfl⟩ := hr
      refine ⟨P.iota j g,P.e j i,?_⟩
      rw [←F49.ProdApiAuxBlock.mapDomain_simpleRoot (P.e j) i,F49.BaseApi.transport_apply cs (P.Q j).cs (P.e j) (hP.mat j) (P.iota j) (hP.gen j)]
    have pair (a : B →₀ ℝ) (b : (P.Q j).B →₀ ℝ) :
        form4 (P.Q j) b (lam (P.Q j) (restrict4 (P.e j) a)) =
        formC17 (M:=M) (Finsupp.mapDomain (P.e j) b) (wtC17 cs χ a) := by
      induction b using Finsupp.induction_linear with
      | zero => simp
      | add b c hb hc => simp only [Finsupp.mapDomain_add,map_add,LinearMap.add_apply,hb,hc]
      | single i k =>
        have sing {D : Type} (v : D) : Finsupp.single v k = k • (simpleRoot v : D →₀ ℝ) := by simp [simpleRoot]
        rw [Finsupp.mapDomain_single,sing i,sing (P.e j i),map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply]
        apply congrArg (fun x : ℝ => k • x)
        rw [projection3_pairing,chamber_simple_pair_c17,hP.col]
        rfl
    simpa only [pair] using white _ hm
  obtain ⟨C,hC,H⟩ := joint_product4 cs χ P hP X Hcomp
  exact ⟨C,hC,fun a ha => H ⟨a,ha⟩⟩

theorem chamber_cover_c17 (a : B →₀ ℝ) : ∃ w, chamberC17 cs χ w a := by
  classical
  let E : B →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun i => if χ.colour i then 2 else -2)
  let d := wtC17 cs χ E
  have hp (i : B) : formC17 (M:=M) (simpleRoot i) d = 1 := by
    rw [chamber_simple_pair_c17]
    cases h : χ.colour i <;> norm_num [E,h]
  let m (w : G) := formC17 (M:=M) (gC17 cs w d) (wtC17 cs χ a)
  letI := Fintype.ofFinite G
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image (Finset.univ : Finset G) m ⟨1,Finset.mem_univ _⟩
  refine ⟨w,fun i => ?_⟩
  have hi := hw (w * cs.simple i) (Finset.mem_univ _)
  dsimp only [m] at hi
  rw [F16.Glue.geometricRepresentation_mul_apply,F16.Glue.geometricRepresentation_simple_apply,hp,
    mul_one,map_sub,map_smul,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at hi
  linarith

theorem support_subset_c17 {C S : Finset (B →₀ ℝ)}
    (hC : C ∈ gammaC χ) (hS : S ∈ gammaC χ) {x : B →₀ ℝ}
    (h : RootRelint3 S x) (hc : nnRootCone3 C x) : S ⊆ C := by
  classical
  obtain ⟨p,hp,he⟩ := hc
  let D := C.filter (fun b => 0 < p b)
  have hD : D ∈ gammaC χ := by
    obtain ⟨hA,hcomp⟩ := (F44.Bridge.mem_gammaC_iff _ _).mp hC
    have hd : D ⊆ C := Finset.filter_subset _ _
    exact (F44.Bridge.mem_gammaC_iff _ _).mpr
      ⟨fun a ha => hA (hd ha),fun a ha b hb => hcomp a (hd ha) b (hd hb)⟩
  have hsum : ∑ b ∈ D, p b • b = x := by
    rw [←he]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro b hb hmiss
    have hzero : p b = 0 := le_antisymm (le_of_not_gt fun hpos => hmiss (Finset.mem_filter.mpr ⟨hb,hpos⟩)) (hp b hb)
    simp [hzero]
  obtain ⟨w,hw,hh⟩ := h
  have hSD := basis3Unique cs χ hS hD w p hw (fun b hb => (Finset.mem_filter.mp hb).2) hh hsum
  exact hSD ▸ Finset.filter_subset _ _

noncomputable def wtLinC17 : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) where
  toFun := wtC17 cs χ
  map_add' a b := by
    apply sub_eq_zero.mp
    apply F58.BaseApi.form_eq_zero cs
    intro i
    rw [map_sub,map_add,chamber_simple_pair_c17,chamber_simple_pair_c17,chamber_simple_pair_c17]
    cases χ.colour i <;> simp <;> ring
  map_smul' c a := by
    apply sub_eq_zero.mp
    apply F58.BaseApi.form_eq_zero cs
    intro i
    rw [map_sub,map_smul,chamber_simple_pair_c17,chamber_simple_pair_c17]
    cases χ.colour i <;> simp <;> ring

theorem shiftC17 {J : Type} [Fintype J] (x y : J → ℝ) :
    ∃ n : ℝ, 0 < n ∧ ∀ j, 0 ≤ n*x j + y j → 0 ≤ x j := by
  classical
  let n := 1 + ∑ j, |y j / x j|
  have hs : 0 ≤ ∑ j, |y j / x j| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨n,by dsimp [n]; linarith,?_⟩
  intro j hj
  by_contra! h
  have hj' := Finset.single_le_sum (f := fun j => |y j / x j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have hpos : 0 < n + y j / x j := by dsimp [n]; linarith [neg_abs_le (y j / x j)]
  have hneg := mul_neg_of_neg_of_pos h hpos
  have he : x j * (y j / x j) = y j := by field_simp [ne_of_lt h] <;> ring
  rw [mul_add,he] at hneg
  linarith only [hj, hneg]

/-- Every maximal cluster cone is the union of exactly the closed chambers contained in it. -/
theorem maximal_cone_chamber_union4 {C : Finset (B →₀ ℝ)} (hC : C ∈ gammaC χ)
    (hm : ∀ D ∈ gammaC χ, C ⊆ D → D=C) (x : B →₀ ℝ) :
    nnRootCone3 C x ↔ ∃ w : G, chamberC17 cs χ w x ∧
      ∀ a, chamberC17 cs χ w a → nnRootCone3 C a := by
  classical
  refine ⟨fun hx => ?_,fun ⟨w,hw,hsub⟩ => hsub _ hw⟩
  let b : B →₀ ℝ := ∑ a ∈ C, a
  let p (j : G × B) := (formC17 (M:=M) (gC17 cs j.1 (simpleRoot j.2))).comp (wtLinC17 cs χ)
  letI := Fintype.ofFinite G
  obtain ⟨n,hn,H⟩ := shiftC17 (fun j => p j x) (fun j => p j b)
  let y := n • x + b
  obtain ⟨w,hw⟩ := chamber_cover_c17 cs χ y
  have hwx : chamberC17 cs χ w x := by
    intro i
    apply H (w,i)
    have hi : 0 ≤ p (w,i) y := hw i
    simpa only [y,map_add,map_smul,smul_eq_mul] using hi
  obtain ⟨D,hD,HD⟩ := gn_coarsens4 cs χ w
  obtain ⟨s,hsd,hs⟩ := HD y hw
  have hrel : RootRelint3 C y := by
    obtain ⟨u,hu,he⟩ := hx
    refine ⟨fun a => n * u a + 1,fun a ha => by linarith [mul_nonneg hn.le (hu a ha)],?_⟩
    simp only [add_smul,one_smul,mul_smul,Finset.sum_add_distrib,←Finset.smul_sum,he,b,y]
  have eq := hm D hD (support_subset_c17 cs χ hD hC hrel (nnRootCone3_extend hsd hs))
  refine ⟨w,hwx,fun a ha => ?_⟩
  obtain ⟨f,hf,he⟩ := HD a ha
  exact eq ▸ nnRootCone3_extend hf he

theorem interior_chamber4 (w : G) :
    ∃ a : B →₀ ℝ, ∀ z : G, chamberC17 cs χ z a ↔ w=z := by
  classical
  let f (v : B →₀ ℝ) := ∑ i : B, gC17 cs w⁻¹ v i
  let a := Finsupp.equivFunOnFinite.symm fun i => if χ.colour i then 2 * f (simpleRoot i) else -(2 * f (simpleRoot i))
  have eq (v : B →₀ ℝ) : formC17 (M:=M) v (wtC17 cs χ a) = f v := by
    induction v using Finsupp.induction_linear with
    | zero => simp [f]
    | add u v hu hv => simp only [map_add,LinearMap.add_apply,hu,hv]; simp [f,map_add,Finset.sum_add_distrib]
    | single i k =>
      have hs : Finsupp.single i k = k • (simpleRoot i : B →₀ ℝ) := by simp [simpleRoot]
      rw [hs,map_smul,LinearMap.smul_apply,chamber_simple_pair_c17]
      have ha : a i = if χ.colour i then 2 * f (simpleRoot i) else -(2 * f (simpleRoot i)) := rfl
      rw [ha]
      cases χ.colour i <;> simp [f,←Finset.mul_sum] <;> ring
  refine ⟨a,fun z => ⟨fun hz => ?_,fun h => ?_⟩⟩
  · by_contra h
    have hg : w⁻¹ * z ≠ 1 := by simpa only [ne_eq,inv_mul_eq_one] using h
    obtain ⟨i,hi⟩ := cs.exists_rightDescent_of_ne_one hg
    let v := gC17 cs (w⁻¹*z) (simpleRoot i)
    have hv : F8.IsNonpos v := F8.nonpos_of_length_gt cs _ i hi
    have hroot : v ∈ roots cs := ⟨_,i,rfl⟩
    have hne := F16.Glue.root_ne_zero cs hroot
    obtain ⟨j,hj⟩ : ∃ j, v j < 0 := by
      by_contra! hn
      exact hne (Finsupp.ext fun j => le_antisymm (hv j) (hn j))
    have hzero := hz i
    rw [eq] at hzero
    change 0 ≤ ∑ j : B, gC17 cs w⁻¹ (gC17 cs z (simpleRoot i)) j at hzero
    simp only [←F16.Glue.geometricRepresentation_mul_apply] at hzero
    exact (not_lt_of_ge hzero) (Finset.sum_neg' (fun j _ => hv j) ⟨j,Finset.mem_univ _,hj⟩)
  · subst z
    intro i
    rw [eq]
    change 0 ≤ ∑ j : B, gC17 cs w⁻¹ (gC17 cs w (simpleRoot i)) j
    simp [gC17,F16.Glue.geometricRepresentation_inv_apply_apply,simpleRoot]

end GenericCoarsening4

end ChamberCoarsening4

section ParabolicMeets4

theorem weak_bot_no_inv4 {B G : Type} [Group G] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M G) (a : B →₀ ℝ) (ha : a ∈ positiveRoots cs) : ¬ negRoot4 cs 1 a := by
  unfold negRoot4
  rw [inv_one,F16.Glue.geometricRepresentation_one_apply]
  exact fun hh => hh ha.2

theorem top_all_inv4 {B G : Type} [Fintype B] [Group G] [Finite G] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M G) (a : B →₀ ℝ) (ha : a ∈ positiveRoots cs) :
    negRoot4 cs (longest cs Set.univ) a := by
  classical
  by_contra h
  have hh := (reverseInv4 cs (longest cs Set.univ) a ha).2 h
  rw [mul_inv_cancel] at hh
  exact weak_bot_no_inv4 cs a ha hh

theorem top_inv_all_inv4 {B G : Type} [Fintype B] [Group G] [Finite G] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M G) (a : B →₀ ℝ) (ha : a ∈ positiveRoots cs) :
    negRoot4 cs (longest cs Set.univ)⁻¹ a := by
  simpa only [one_mul] using (reverseInv4 cs 1 a ha).2 (weak_bot_no_inv4 cs a ha)

variable (Q : CoxFactor) (L : Finset Q.B) {H : Type} [Group H] [Finite H] {N : CoxeterMatrix L}
  (s : CoxeterSystem N H) (ι : H →* Q.G) (hM : ∀ i j, N i j = Q.M i.val j.val)
  (hι : ∀ i, ι (s.simple i) = Q.cs.simple i.val)
  (hrange : ι.range = parabolic Q.cs (↑L)) (η : Q.G → H)
  (hhead : ∀ (w : Q.G) (i : L), F8.IsNonneg (grp Q (w⁻¹ * ι (η w)) (simpleRoot i.val)))

include hM hι hrange in
theorem weakHeadMeetInv4 (w : Q.G) (p c : H)
    (hp : ∀ a ∈ positiveRoots s, negRoot4 Q.cs w (embedR4 Q L a) ↔ negRoot4 s p a)
    (hc : ∀ a ∈ positiveRoots s, negRoot4 s c a) :
    isGlb4 (weakLe4 Q.cs) w (ι c) (ι p) := by
  have emb := embedInv4 Q L s ι hM hι
  have lift' := inverted_root_lifts4 Q L s ι hM hι hrange
  refine ⟨?_,?_,?_⟩
  · intro a ha hn
    obtain ⟨b,hb,rfl⟩ := lift' p ha hn
    exact (hp b hb).2 ((emb p b).1 hn)
  · intro a ha hn
    obtain ⟨b,hb,rfl⟩ := lift' p ha hn
    exact (emb c b).2 (hc b hb)
  · intro z hzw hzc a ha hn
    obtain ⟨b,hb,rfl⟩ := lift' c ha (hzc a ha hn)
    exact (emb p b).2 ((hp b hb).1 (hzw _ ha hn))

include hM hι hrange hhead in
theorem weakHeadMeet4 (w : Q.G) :
    isGlb4 (weakLe4 Q.cs) w (ι (longest s Set.univ)) (ι (η w)) :=
  weakHeadMeetInv4 Q L s ι hM hι hrange w (η w) (longest s Set.univ)
    (headInv4 Q L s ι hM hι η hhead w) (top_all_inv4 s)

include hM hι hrange hhead in
theorem weakHeadJoin4 (w : Q.G) :
    isLub4 (weakLe4 Q.cs) w (ι ((longest s Set.univ)⁻¹) * longest Q.cs Set.univ)
      (ι (η w * (longest s Set.univ)⁻¹) * longest Q.cs Set.univ) := by
  classical
  let l := longest Q.cs Set.univ
  let e := (longest s Set.univ)⁻¹
  have hh (a : ↥L →₀ ℝ) (ha : a ∈ positiveRoots s) :
      negRoot4 Q.cs (w*l⁻¹) (embedR4 Q L a) ↔ negRoot4 s (η w*e) a := by
    rw [reverseInv4 Q.cs w _ (positive_embed4 Q L s ι hM hι ha),
      headInv4 Q L s ι hM hι η hhead w a ha, reverseInv4 s (η w) a ha]
  have h := weakHeadMeetInv4 Q L s ι hM hι hrange (w*l⁻¹) (η w*e) e hh (top_inv_all_inv4 s)
  change isLub4 (weakLe4 Q.cs) w (ι e*l) (ι (η w*e)*l)
  have rev (a b : Q.G) : weakLe4 Q.cs (a*l⁻¹) (b*l⁻¹) ↔ weakLe4 Q.cs b a :=
    reverseOrder4 Q.cs a b
  refine ⟨(rev _ _).1 ?_,(rev _ _).1 ?_,?_⟩
  · simpa only [mul_inv_cancel_right] using h.1
  · simpa only [mul_inv_cancel_right] using h.2.1
  · intro z hw hc
    apply (rev _ _).1
    rw [mul_inv_cancel_right]
    apply h.2.2
    · exact (rev _ _).2 hw
    · simpa only [mul_inv_cancel_right] using (rev _ _).2 hc

end ParabolicMeets4

section AnchorGeometry4

theorem anchor_pair_sum4 (Q : CoxFactor) (v a : Q.B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm Q.M v (lam Q a) =
      ∑ i : Q.B, v i * (if Q.chi.colour i then a i / 2 else -(a i / 2)) := by
  calc
    _ = F16.CoxeterMatrix.geometricForm Q.M (∑ i : Q.B, v i • simpleRoot i) (lam Q a) := by rw [simple_sum4]
    _ = _ := by
      rw [map_sum,LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
      exact congrArg (v i * ·) (chamber_simple_pair4 Q.cs Q.chi a i)

theorem anchor_coefficient4 (Q : CoxFactor) (k : Q.B) (L : Finset Q.B) (hL : L = Finset.univ.erase k)
    (v : Q.B →₀ ℝ) (hv : v k = 1) (b : L →₀ ℝ) :
    ∃ a : Q.B →₀ ℝ, a.subtypeDomain (·∈L) = b ∧ a k < 0 ∧
      (if Q.chi.colour k then F16.CoxeterMatrix.geometricForm Q.M v (lam Q a) ≤ 0
        else 0 ≤ F16.CoxeterMatrix.geometricForm Q.M v (lam Q a)) := by
  classical
  have hk : k ∉ L := by simp [hL]
  let signed (i : Q.B) (x : ℝ) : ℝ := if Q.chi.colour i then x/2 else -(x/2)
  let a (t : ℝ) : Q.B →₀ ℝ := Finsupp.equivFunOnFinite.symm
    (fun i : Q.B => if hi : i ∈ L then b ⟨i,hi⟩ else t)
  have ak (t : ℝ) : a t k = t := by simp [a,hk]
  have arest (t : ℝ) (i : Q.B) (hi : i ∈ L) : a t i = b ⟨i,hi⟩ := by simp [a,hi]
  let r := ∑ i ∈ L, v i * signed i (a 0 i)
  let t := -2 * (|r| + 1)
  refine ⟨a t,?_,?_,?_⟩
  · ext i
    exact arest t i.val i.property
  · rw [ak]
    dsimp [t]
    linarith [abs_nonneg r]
  · have he : F16.CoxeterMatrix.geometricForm Q.M v (lam Q (a t)) = r + signed k t := by
      rw [anchor_pair_sum4]
      change ∑ i : Q.B, v i * signed i (a t i) = _
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ k),←hL,ak,hv,one_mul]
      apply congrArg (· + signed k t)
      apply Finset.sum_congr rfl
      intro i hi
      rw [arest t i hi,arest 0 i hi]
    rw [he]
    cases hc : Q.chi.colour k <;> simp [signed,hc,t] <;> linarith [neg_abs_le r,le_abs_self r]

theorem anchor_longest_root4 {J H : Type} [Fintype J] [Group H] [Finite H] {M : CoxeterMatrix J}
    (cs : CoxeterSystem M H) (i : J) :
    F16.CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) =
      -simpleRoot (opp cs Set.univ i) := F9.longest_simpleRoot cs i

theorem opp_surjective4 {J H : Type} [Fintype J] [Group H] [Finite H] {m : CoxeterMatrix J}
    (cs : CoxeterSystem m H) : Function.Surjective (opp cs Set.univ) := by
  apply Finite.surjective_of_injective
  intro i j he
  have h1 := anchor_longest_root4 cs i
  have h2 := anchor_longest_root4 cs j
  rw [he] at h1
  have hh := F16.Glue.geometricRepresentation_apply_injective cs (longest cs Set.univ) (h1.trans h2.symm)
  by_contra hn
  have val := congrArg (fun f : J →₀ ℝ => f i) hh
  simpa [simpleRoot,Finsupp.single_apply,hn,Ne.symm hn] using val

theorem anchor_lift4 (Q : CoxFactor) (k : Q.B) (L : Finset Q.B) (hL : L = Finset.univ.erase k)
    {H : Type} [Group H] [Finite H] {M : CoxeterMatrix L} (cs : CoxeterSystem M H) (χ : Bicolouring cs)
    (ι : H →* Q.G) (hM : ∀ i j : L, M i j = Q.M i.val j.val)
    (hχ : ∀ i : L, χ.colour i = Q.chi.colour i.val) (hs : ∀ i : L, ι (cs.simple i) = Q.cs.simple i.val)
    (hr : ι.range = parabolic Q.cs (↑L)) (p : H) (b : L →₀ ℝ) (hb : rootChamber4 cs χ p b) :
    ∃ a : Q.B →₀ ℝ, a.subtypeDomain (·∈L) = b ∧ a k < 0 ∧ rootChamber4 Q.cs Q.chi
      (if Q.chi.colour k then ι (p*(longest cs Set.univ)⁻¹) * longest Q.cs Set.univ else ι p) a := by
  classical
  let r := if Q.chi.colour k then p*(longest cs Set.univ)⁻¹ else p
  let v := grp Q (ι r) (simpleRoot k)
  have hk : k ∉ L := by simp [hL]
  have hg : ι r ∈ parabolic Q.cs (↑L) := hr ▸ ⟨r,rfl⟩
  have hv : v k = 1 := (outside4 Q L k hk hg (simpleRoot k)).trans (by simp [simpleRoot])
  obtain ⟨a,ha,hak,he⟩ := anchor_coefficient4 Q k L hL v hv b
  refine ⟨a,ha,hak,?_⟩
  have pair (q : H) (i : L) :
      F16.CoxeterMatrix.geometricForm Q.M (grp Q (ι q) (simpleRoot i.val)) (lam Q a) =
      F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs q (simpleRoot i))
        (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ b)) := by
    have hh := chamber_coord_pair4 Q.cs Q.chi L cs χ hχ (F16.CoxeterSystem.geometricRepresentation cs q (simpleRoot i)) a
    rw [ha,← F49.BaseApi.transport_apply Q.cs cs Subtype.val hM ι hs,F49.ProdApiAuxBlock.mapDomain_simpleRoot] at hh
    exact hh.symm
  have eq_k (i : Q.B) (hi : i ∉ L) : i = k := by simpa [hL] using hi
  cases hc : Q.chi.colour k
  · simp only [Bool.false_eq_true,if_false] at *
    intro i
    by_cases hi : i ∈ L
    · let j : L := ⟨i,hi⟩
      change 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (grp Q (ι p) (simpleRoot j.val)) (lam Q a)
      rw [pair]
      exact hb j
    · have hk' := eq_k i hi
      rw [hk']
      change 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (grp Q (ι p) (simpleRoot k)) (lam Q a)
      simpa [v,r,hc] using he
  · simp only [if_true] at *
    intro i
    rw [F16.Glue.geometricRepresentation_mul_apply,anchor_longest_root4,map_neg,map_neg,LinearMap.neg_apply,neg_nonneg]
    let j := opp Q.cs Set.univ i
    by_cases hj : j ∈ L
    · let l : L := ⟨j,hj⟩
      change F16.CoxeterMatrix.geometricForm Q.M (grp Q (ι (p*(longest cs Set.univ)⁻¹)) (simpleRoot l.val)) (lam Q a) ≤ 0
      rw [pair]
      obtain ⟨s,hs'⟩ := opp_surjective4 cs l
      have hsr : simpleRoot l = -F16.CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot s) := by
        rw [anchor_longest_root4,hs',neg_neg]
      rw [hsr,map_neg,← F16.Glue.geometricRepresentation_mul_apply,inv_mul_cancel_right,map_neg,LinearMap.neg_apply,neg_nonpos]
      exact hb s
    · change F16.CoxeterMatrix.geometricForm Q.M (grp Q (ι (p*(longest cs Set.univ)⁻¹)) (simpleRoot j)) (lam Q a) ≤ 0
      rw [eq_k j hj]
      simpa [v,r,hc] using he

end AnchorGeometry4

section HeadCongruence4

/-- Two closed Coxeter chambers are contained in one cluster cone, in signed weight coordinates. -/
def shareClusterCone4 (Q : CoxFactor) (x y : Q.G) : Prop :=
  ∃ C ∈ gammaC Q.chi, (∀ a, rootChamber4 Q.cs Q.chi x a → nnRootCone3 C a) ∧
    (∀ a, rootChamber4 Q.cs Q.chi y a → nnRootCone3 C a)

/-- The chamber classes of the cluster fan respect weak-order meet and join with a fixed element. -/
def ClusterChamberCongruence4 : Prop :=
  ∀ (Q : CoxFactor) (x y t p q : Q.G), shareClusterCone4 Q x y →
    (isGlb4 (weakLe4 Q.cs) x t p → isGlb4 (weakLe4 Q.cs) y t q → shareClusterCone4 Q p q) ∧
    (isLub4 (weakLe4 Q.cs) x t p → isLub4 (weakLe4 Q.cs) y t q → shareClusterCone4 Q p q)

theorem negative_slice4 (Q : CoxFactor) (k : Q.B) {C : Finset (Q.B →₀ ℝ)}
    (hC : C ∈ gammaC Q.chi) {a : Q.B →₀ ℝ} (ha : nnRootCone3 C a) (hak : a k < 0) :
    nnRootCone3 C (a.filter (· ≠ k)) := by
  classical
  obtain ⟨w,hw,he⟩ := ha
  obtain ⟨hA,hcomp⟩ := (F44.Bridge.mem_gammaC_iff _ _).1 hC
  have hn : -simpleRoot k ∈ C := by
    by_contra hn
    apply (not_le_of_gt hak)
    rw [← he,Finsupp.finsetSum_apply]
    apply Finset.sum_nonneg
    intro b hb
    apply mul_nonneg (hw b hb)
    rcases (F44.Bridge.mem_aPos Q.cs b).1 (hA hb) with h | ⟨j,hj⟩
    · exact h.2 k
    · have hne : j ≠ k := by rintro rfl; exact hn (hj ▸ hb)
      simp [hj,simpleRoot,Finsupp.single_apply,hne]
  have hins (b : Q.B →₀ ℝ) (hb : b ∈ C) : nnRootCone3 C (eraseMap3 k b) := by
    by_cases h : b = -simpleRoot k
    · have hz : eraseMap3 k b = 0 := by
        ext j
        by_cases hj : j = k <;> simp [eraseMap3,h,Finsupp.filter_apply,simpleRoot,Finsupp.single_apply,hj,Ne.symm]
      rw [hz]
      exact ⟨fun _ => 0,by simp,by simp⟩
    · have hz : b k = 0 := ((F49.compat_c1 Q.cs Q.chi).2 _ (F44.Vert.neg_simpleRoot_mem_aPos _ _) b (hA hb) 0 k rfl).1
          (hcomp _ hn _ hb (Ne.symm h))
      change nnRootCone3 C (b.filter (· ≠ k))
      rw [erase_eq_of_zero3 k b hz]
      exact nnRootCone3_mem hb
  change nnRootCone3 C (eraseMap3 k a)
  rw [←he,map_sum]
  simp only [map_smul]
  exact nnRootCone3_sum C C (eraseMap3 k) w hw hins

theorem anchors_agree4 (Q : CoxFactor) (k : Q.B) {a v : Q.B →₀ ℝ}
    (he : v.subtypeDomain (· ∈ Finset.univ.erase k) = a.subtypeDomain (· ∈ Finset.univ.erase k)) :
    v.filter (· ≠ k) = a.filter (· ≠ k) := by
  classical
  ext i
  by_cases hi : i=k
  · simp [Finsupp.filter_apply,hi]
  · have h := DFunLike.congr_fun he (⟨i,by simp [hi]⟩ : ↥(Finset.univ.erase k))
    simpa only [Finsupp.subtypeDomain_apply,Finsupp.filter_apply,if_pos hi] using h

theorem congruence_pairs4 (h : ClusterChamberCongruence4)
    (hcover : ∀ (Q : CoxFactor) (C : Finset (Q.B →₀ ℝ)), C ∈ gammaC Q.chi →
      (∀ T ∈ gammaC Q.chi, C ⊆ T → T = C) → ∀ a, nnRootCone3 C a →
      ∃ w, rootChamber4 Q.cs Q.chi w a ∧ ∀ b, rootChamber4 Q.cs Q.chi w b → nnRootCone3 C b)
    (hlift : ∀ (Q : CoxFactor) (k : Q.B), ∃ (f : Q.G → Q.G) (t : Q.G),
      (∀ w, if Q.chi.colour k then isLub4 (weakLe4 Q.cs) w t (f w)
        else isGlb4 (weakLe4 Q.cs) w t (f w)) ∧
      ∀ w a, rootChamber4 Q.cs Q.chi w a → ∃ v : Q.B →₀ ℝ,
        v.filter (· ≠ k) = a.filter (· ≠ k) ∧ v k < 0 ∧ rootChamber4 Q.cs Q.chi (f w) v) :
    PositiveNodeDeletion3 := by
  classical
  intro Q k a b hap hbp hn _ hc S hS hs T hT ht x hx y hy hxy
  have ha := (F44.Bridge.mem_aPos Q.cs a).2 (Or.inl hap)
  have hb := (F44.Bridge.mem_aPos Q.cs b).2 (Or.inl hbp)
  have hpair : ({a,b} : Finset _) ∈ gammaC Q.chi := by
    apply (F44.Bridge.mem_gammaC_iff _ _).mpr
    constructor
    · exact Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
    · intro p hp q hq hpq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact (hpq rfl).elim
      · exact hc
      · exact (F44.Bridge.compat_symm Q.cs Q.irr Q.chi ha hb hn).1 hc
      · exact (hpq rfl).elim
  obtain ⟨C,hC,hsub,hmax⟩ := extends_max4 (gammaC Q.chi) hpair
  obtain ⟨w,hwa,hw⟩ := hcover Q C hC hmax a (nnRootCone3_mem (hsub (by simp)))
  obtain ⟨z,hzb,hz⟩ := hcover Q C hC hmax b (nnRootCone3_mem (hsub (by simp)))
  obtain ⟨f,t,ho,hl⟩ := hlift Q k
  have he := h Q w z t (f w) (f z) ⟨C,hC,hw,hz⟩
  have hd : shareClusterCone4 Q (f w) (f z) := by
    rcases hg : Q.chi.colour k with _ | _
    · exact he.1 (by simpa [hg] using ho w) (by simpa [hg] using ho z)
    · exact he.2 (by simpa [hg] using ho w) (by simpa [hg] using ho z)
  obtain ⟨D,hD,hwD,hzD⟩ := hd
  obtain ⟨v,hev,hv,hwv⟩ := hl w a hwa
  obtain ⟨u,heu,hu,hzu⟩ := hl z b hzb
  have hSD := support_subset_of_cone3 Q hD hS hs (hev ▸ negative_slice4 Q k hD (hwD v hwv) hv)
  have hTD := support_subset_of_cone3 Q hD hT ht (heu ▸ negative_slice4 Q k hD (hzD u hzu) hu)
  exact ((F44.Bridge.mem_gammaC_iff _ _).1 hD).2 x (hSD hx) y (hTD hy) hxy

end HeadCongruence4

section ChamberClasses4

theorem chamberCone_inclusion4 (Q : CoxFactor) (w : Q.G) {C D : Finset (Q.B →₀ ℝ)}
    (hC : C ∈ gammaC Q.chi) (hD : D ∈ gammaC Q.chi)
    (hwC : ∀ a, rootChamber4 Q.cs Q.chi w a → nnRootCone3 C a)
    (hwD : ∀ a, rootChamber4 Q.cs Q.chi w a → nnRootCone3 D a) : C ⊆ D := by
  classical
  obtain ⟨a,ha⟩ := interior_chamber4 Q.cs Q.chi w
  let b : Q.B →₀ ℝ := ∑ v ∈ C, v
  let p (j : Q.G × Q.B) := (F16.CoxeterMatrix.geometricForm Q.M (grp Q j.1 (simpleRoot j.2))).comp (wtLinC17 Q.cs Q.chi)
  letI := Fintype.ofFinite Q.G
  obtain ⟨n,hn,H⟩ := shiftC17 (fun j => p j a) (fun j => p j b)
  let y := n • a + b
  obtain ⟨z,hz⟩ := chamber_cover_c17 Q.cs Q.chi y
  have hza : chamberC17 Q.cs Q.chi z a := by
    intro i
    apply H (z,i)
    have hi : 0 ≤ p (z,i) y := hz i
    simpa only [y,map_add,map_smul,smul_eq_mul] using hi
  have hew : w = z := (ha z).mp hza
  subst z
  obtain ⟨u,hu,he⟩ := hwC a ((ha w).mpr rfl)
  have hrel : RootRelint3 C y := by
    refine ⟨fun v => n * u v + 1,fun v hv => by linarith [mul_nonneg hn.le (hu v hv)],?_⟩
    simp only [add_smul,one_smul,mul_smul,Finset.sum_add_distrib,←Finset.smul_sum,he,b,y]
  exact support_subset_of_cone3 Q hD hC hrel (hwD y hz)

theorem unique_chamber_cluster4 (Q : CoxFactor) (w : Q.G) :
    ∃! C, C ∈ gammaC Q.chi ∧ ∀ a, rootChamber4 Q.cs Q.chi w a → nnRootCone3 C a := by
  obtain ⟨C,hC,hw⟩ := gn_coarsens4 Q.cs Q.chi w
  have hh (a) (ha : rootChamber4 Q.cs Q.chi w a) : nnRootCone3 C a := by
    obtain ⟨S,hs,h⟩ := hw a ha
    exact nnRootCone3_extend hs h
  exact ⟨C,⟨hC,hh⟩,fun D hd => Finset.Subset.antisymm
    (chamberCone_inclusion4 Q w hd.1 hC hd.2 hh) (chamberCone_inclusion4 Q w hC hd.1 hh hd.2)⟩

end ChamberClasses4

section ParabolicAnchorAssembly4

theorem positiveNodeDeletion3_of_cluster_congruence4 (h : ClusterChamberCongruence4) :
    PositiveNodeDeletion3 := by
  classical
  apply congruence_pairs4 h
  · intro Q C hC hm a ha
    exact (maximal_cone_chamber_union4 Q.cs Q.chi hC hm a).1 ha
  · intro Q k
    let L := Finset.univ.erase k
    obtain ⟨G,inst,M,cs,χ,ι,hM,hχ,hs,hinj,hr⟩ := parabolic_presentation22 Q L
    letI : Finite G := Finite.of_injective ι hinj
    let η : Q.G → G := fun w => Classical.choose (exists_chartHead4 Q.cs ι w)
    have hη (w : Q.G) : chartHead4 Q.cs ι w (η w) := Classical.choose_spec (exists_chartHead4 Q.cs ι w)
    have hhead (w : Q.G) (i : L) : F8.IsNonneg (grp Q (w⁻¹ * ι (η w)) (simpleRoot i.val)) :=
      head_simple_nonneg4 Q.cs L cs ι hs w (η w) (hη w) i
    let d := longest Q.cs Set.univ
    let e := longest cs Set.univ
    let f (w : Q.G) := if Q.chi.colour k then ι (η w*e⁻¹)*d else ι (η w)
    refine ⟨f,if Q.chi.colour k then ι e⁻¹*d else ι e,?_,?_⟩
    · intro w
      cases hg : Q.chi.colour k with
      | false => simpa only [hg,Bool.false_eq_true,if_false,f] using
          weakHeadMeet4 Q L cs ι hM hs hr η hhead w
      | true => simpa only [hg,if_true,f] using weakHeadJoin4 Q L cs ι hM hs hr η hhead w
    · intro w a ha
      have hb := chamber_projection_chart4 Q.cs Q.chi L cs χ ι hM hχ hs w (η w) (hη w) a ha
      obtain ⟨v,he,hk,hv⟩ := anchor_lift4 Q k L rfl cs χ ι hM hχ hs hr (η w) _ hb
      exact ⟨v,anchors_agree4 Q k he,hk,hv⟩

theorem dimLowerJL_of_cluster_congruence4 (h : ClusterChamberCongruence4) : DimLowerJL :=
  dimLowerJL_of_positive_node_deletion (positiveNodeDeletion3_of_cluster_congruence4 h)

end ParabolicAnchorAssembly4

section RootLinkCountDefs5

variable {B G : Type} [Fintype B] [Group G] {M : CoxeterMatrix B} (cs : CoxeterSystem M G)

noncomputable def sig5 {cs : CoxeterSystem M G} (χ : Bicolouring cs) (r a : B →₀ ℝ) : ℝ :=
  ∑ i, r i * (if χ.colour i then a i/2 else -(a i/2))

def ann5 (χ : Bicolouring cs) (S : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {r | r ∈ positiveRoots cs ∧ ∀ a ∈ S, sig5 χ r a = 0}

open Classical in
noncomputable def rays5 [Finite G] (χ : Bicolouring cs) (S : Finset (B →₀ ℝ)) : Finset (B →₀ ℝ) :=
  (aPos cs).filter (fun z => z ∉ S ∧ insert z S ∈ gammaC χ)

def count5 [Finite G] (χ : Bicolouring cs) (S : Finset (B →₀ ℝ)) : Prop :=
  (ann5 cs χ S).ncard + 2 ≤ (rays5 cs χ S).card

theorem sig5_weight [Finite G] (χ : Bicolouring cs) (r a : B →₀ ℝ) :
    sig5 χ r a = F16.CoxeterMatrix.geometricForm M r (wtC17 cs χ a) := by
  conv_rhs => rw [←expandSimple4 r,map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,chamber_simple_pair_c17]

theorem sig5_negSimple (χ : Bicolouring cs) (r : B →₀ ℝ) (j : B) :
    sig5 χ r (-simpleRoot j) = if χ.colour j then -(r j/2) else r j/2 := by
  classical
  unfold sig5
  rw [Finset.sum_eq_single j]
  · cases h : χ.colour j <;> simp [h,simpleRoot] <;> ring
  · intro i _ hi; simp [simpleRoot, Finsupp.single_apply,hi,hi.symm]
  · simp

theorem sig5_embed (χ : Bicolouring cs) {D H : Type} [Fintype D] [Group H] {N : CoxeterMatrix D}
    (cs' : CoxeterSystem N H) (χ' : Bicolouring cs') (e : D → B) (he : Function.Injective e)
    (hc : ∀ i, χ'.colour i = χ.colour (e i)) (r a : D →₀ ℝ) :
    sig5 χ (Finsupp.mapDomain e r) (Finsupp.mapDomain e a) = sig5 χ' r a := by
  classical
  let f (i : B) := Finsupp.mapDomain e r i *
    (if χ.colour i then Finsupp.mapDomain e a i/2 else -(Finsupp.mapDomain e a i/2))
  change ∑ i, f i = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) (fun i _ hn => ?_),Finset.sum_image he.injOn]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [f,← hc,Finsupp.mapDomain_apply_of_injective he]
  · have hi : i ∉ Set.range e := fun ⟨j,h⟩ => hn (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,h⟩)
    simp [f,Finsupp.mapDomain_of_notMem_range _ _ hi]

end RootLinkCountDefs5

section RayGallery5

noncomputable abbrev belt5 (Q : CoxFactor) := Q.chi.prod true * Q.chi.prod false

theorem levAdvance5 (Q : CoxFactor) {a : Q.B →₀ ℝ} {i : ℕ}
    (hi : i + 2 ≤ Q.chi.order) (ha : a ∈ lev Q.chi i) :
    Rphi Q.chi a = grp Q (belt5 Q) a ∧ Rphi Q.chi a ∈ lev Q.chi (i+2) := by
  have hW : ¬∃ j, Q.chi.colour j=false ∧ a=simpleRoot j := by
    intro he
    have ht : a ∈ lev Q.chi Q.chi.order := (F44.top_levels Q.cs Q.chi (F44.levels_L1 Q)).1 ▸ he
    have h := same_level Q (by omega) (by omega) ha ht
    omega
  have hB : ¬∃ j, Q.chi.colour j=true ∧ a=-simpleRoot j := by
    intro he
    have ht : a ∈ lev Q.chi (Q.chi.order+1) := (F44.top_levels Q.cs Q.chi (F44.levels_L1 Q)).2 ▸ he
    have h := same_level Q (by omega) (by omega) ha ht
    omega
  refine ⟨by rw [Rphi,if_neg hW,if_neg hB];rfl,?_⟩
  have he := Set.mem_image_of_mem (Rphi Q.chi) ha
  rwa [(F44.levels_L1 Q).2.2 i (by omega),Nat.mod_eq_of_lt (by omega : i+2<Q.chi.order+2)] at he

theorem beltLev5 (Q : CoxFactor) {a : Q.B →₀ ℝ} {i : ℕ} (ha : a ∈ lev Q.chi i)
    (n : ℕ) (h : i+2*n ≤ Q.chi.order) :
    (Rphi Q.chi)^[n] a = grp Q ((belt5 Q)^n) a ∧ grp Q ((belt5 Q)^n) a ∈ lev Q.chi (i+2*n) := by
  induction n with
  | zero => simpa [grp] using ha
  | succ n ih =>
    obtain ⟨hn,hm⟩ := ih (by omega)
    obtain ⟨hr,hp⟩ := levAdvance5 Q (by omega) hm
    rw [Function.iterate_succ_apply',pow_succ',show grp Q (belt5 Q*(belt5 Q)^n) a = _ from vec_mul Q _ _ _,hn]
    rw [show i+2*(n+1) = i+2*n+2 by omega]
    rw [hr] at hp
    exact ⟨hr,hp⟩

theorem middlePos5 (Q : CoxFactor) {a : Q.B →₀ ℝ} {i : ℕ} (hi : 0 < i) (hj : i≤Q.chi.order)
    (ha : a ∈ lev Q.chi i) : a ∈ positiveRoots Q.cs := by
  have hp := (F44.levels_L1 Q).1 i (by omega) ha
  rcases (F44.Bridge.mem_aPos Q.cs a).1 hp with hp|⟨j,he⟩
  · exact hp
  · cases hjc : Q.chi.colour j with
    | false =>
      have hh := same_level Q (by omega) (by omega : 0 ≤ Q.chi.order+1) ha
        ((F44.Bridge.mem_lev_zero Q.chi a).2 ⟨j,hjc,he⟩)
      omega
    | true =>
      have ht : a ∈ lev Q.chi (Q.chi.order+1) :=
        (F44.top_levels Q.cs Q.chi (F44.levels_L1 Q)).2 ▸ (show ∃ j, Q.chi.colour j=true ∧ a=-simpleRoot j from ⟨j,hjc,he⟩)
      have hh := same_level Q (by omega) (le_refl _) ha ht
      omega

theorem crossing5 (Q : CoxFactor) {a : Q.B →₀ ℝ} (ha : a ∈ positiveRoots Q.cs)
    (hn : F8.IsNonpos (grp Q (belt5 Q) a)) :
    ∃ i, 0 < i ∧ i ≤ 2 ∧ -(grp Q (belt5 Q) a) ∈ lev Q.chi i := by
  classical
  by_cases hw : ∃ j, Q.chi.colour j=false ∧ a=simpleRoot j
  · obtain ⟨j,hj,rfl⟩ := hw
    have he : Rphi Q.chi (-simpleRoot j) = grp Q (belt5 Q) (-simpleRoot j) := by
      rw [Rphi,if_neg,if_neg]
      · rfl
      · rintro ⟨k,hk,he⟩
        have hne : j ≠ k := fun h => by subst k; simp_all
        have h := congrArg (fun x : Q.B →₀ ℝ => x j) he
        simp [simpleRoot,Finsupp.single_apply,hne,Ne.symm hne] at h
      · rintro ⟨k,_,he⟩
        exact neg_simple_ne_simple Q j k he
    refine ⟨2,by decide,le_refl _,?_⟩
    change _ ∈ (Rphi Q.chi)^[1] '' {b | ∃ j,Q.chi.colour j=false ∧ b=-simpleRoot j}
    exact ⟨_,⟨j,hj,rfl⟩,by simpa only [Function.iterate_one,map_neg] using he⟩
  have hna : ¬∃ j, Q.chi.colour j=true ∧ a=-simpleRoot j := fun ⟨j,_,h⟩ => pos_not_neg Q ha j h
  have he : Rphi Q.chi a = grp Q (belt5 Q) a := by rw [Rphi,if_neg hw,if_neg hna];rfl
  have hap := (F44.Bridge.mem_aPos Q.cs a).2 (Or.inl ha)
  have hcr := (F44.Bridge.rphi_bijOn Q.cs Q.chi).mapsTo hap
  rw [he] at hcr
  rcases (F44.Bridge.mem_aPos Q.cs _).1 hcr with hp|⟨k,hk⟩
  · exact (F16.Glue.root_ne_zero Q.cs hp.1 (Finsupp.ext fun i => le_antisymm (hn i) (hp.2 i))).elim
  have hc : Q.chi.colour k = true := by
    cases hcol : Q.chi.colour k with
    | true => rfl
    | false =>
      have he' : Rphi Q.chi (simpleRoot k) = -simpleRoot k := by rw [Rphi,if_pos ⟨k,hcol,rfl⟩]
      have hea := (F44.Bridge.rphi_bijOn Q.cs Q.chi).injOn hap (F44.Vert.simpleRoot_mem_aPos _ k)
        ((he.trans hk).trans he'.symm)
      exact (hw ⟨k,hcol,hea⟩).elim
  exact ⟨1,by decide,by decide,by
    rw [hk,neg_neg]
    change simpleRoot k ∈ id '' {b | ∃ j,Q.chi.colour j=true ∧ b=simpleRoot j}
    exact ⟨_,⟨k,hc,rfl⟩,rfl⟩⟩

theorem noReturn5 (Q : CoxFactor) (r : Q.B →₀ ℝ) (hr : r ∈ positiveRoots Q.cs)
    (m n : ℕ) (hm : m ≤ n) (hn : 2*n ≤ Q.chi.order)
    (hneg : F8.IsNonpos (grp Q ((belt5 Q)^m) r)) : F8.IsNonpos (grp Q ((belt5 Q)^n) r) := by
  induction m generalizing n with
  | zero =>
    have he : F8.IsNonpos r := by simpa [grp] using hneg
    exact (F16.Glue.root_ne_zero Q.cs hr.1 (Finsupp.ext fun i => le_antisymm (he i) (hr.2 i))).elim
  | succ m ih =>
    have root := F16.Glue.geometricRepresentation_mem_roots Q.cs ((belt5 Q)^m) hr.1
    rcases (F8.root_nonneg_or_nonpos Q.cs _ root).1 with hp | hp
    · have hs : grp Q (belt5 Q) (grp Q ((belt5 Q)^m) r) = grp Q ((belt5 Q)^(m+1)) r := by
        rw [pow_succ']; exact (vec_mul Q _ _ _).symm
      obtain ⟨i,hi,hj,hl⟩ := crossing5 Q ⟨root,hp⟩ (hs.symm ▸ hneg)
      have hx := (beltLev5 Q hl (n-(m+1)) (by omega)).2
      have hy := (middlePos5 Q (i := i+2*(n-(m+1))) (by omega) (by omega) hx).2
      have hpow : (belt5 Q)^(n-(m+1)) * (belt5 Q)^(m+1) = (belt5 Q)^n := by rw [←pow_add];congr 1;omega
      intro j
      have he := hy j
      change 0 ≤ (grp Q ((belt5 Q)^(n-(m+1))) (-(grp Q (belt5 Q) (grp Q ((belt5 Q)^m) r)))) j at he
      have hact : grp Q ((belt5 Q)^(n-(m+1))) (grp Q ((belt5 Q)^(m+1)) r) = grp Q ((belt5 Q)^n) r := by
        calc
          _ = grp Q ((belt5 Q)^(n-(m+1))*(belt5 Q)^(m+1)) r := (vec_mul Q _ _ _).symm
          _ = _ := congrArg (fun g => grp Q g r) hpow
      rw [map_neg,hs,hact] at he
      simpa using he
    · exact ih n (by omega) hn hp

theorem pairStep5 (Q : CoxFactor) (r a : Q.B →₀ ℝ) :
    form4 Q r (lam Q (grp Q (belt5 Q) a)) = form4 Q (grp Q (belt5 Q) r) (lam Q a) := by
  have h₁ := lam_partner_linear4 Q .S (grp Q (Q.chi.prod false) a)
  have h₂ := lam_partner_linear4 Q .SR a
  change lam Q (grp Q (Q.chi.prod true) (grp Q (Q.chi.prod false) a)) =
    -grp Q (Q.chi.prod false) (lam Q (grp Q (Q.chi.prod false) a)) at h₁
  change lam Q (grp Q (Q.chi.prod false) a) = -grp Q (Q.chi.prod true) (lam Q a) at h₂
  change form4 Q r (lam Q (grp Q (Q.chi.prod true * Q.chi.prod false) a)) = _
  rw [show grp Q (Q.chi.prod true * Q.chi.prod false) a = _ from vec_mul Q _ _ _,h₁,h₂]
  simp only [map_neg, neg_neg]
  calc
    _ = form4 Q (grp Q (Q.chi.prod false) r) (grp Q (Q.chi.prod true) (lam Q a)) :=
      (F44.Orth.form_selfAdj Q.cs (F44.Bridge.prod_mul_self Q.cs Q.chi false) _ _).symm
    _ = form4 Q (grp Q (Q.chi.prod true) (grp Q (Q.chi.prod false) r)) (lam Q a) :=
      (F44.Orth.form_selfAdj Q.cs (F44.Bridge.prod_mul_self Q.cs Q.chi true) _ _).symm
    _ = _ := by rw [show grp Q (belt5 Q) r = _ from vec_mul Q _ _ _]

theorem pairIter5 (Q : CoxFactor) (r a : Q.B →₀ ℝ) (n : ℕ) :
    form4 Q r (lam Q (grp Q ((belt5 Q)^n) a)) = form4 Q (grp Q ((belt5 Q)^n) r) (lam Q a) := by
  induction n generalizing r with
  | zero => simp [grp]
  | succ n ih =>
    calc
      _ = form4 Q (grp Q (belt5 Q) r) (lam Q (grp Q ((belt5 Q)^n) a)) := by
        rw [pow_succ',show grp Q ((belt5 Q)*(belt5 Q)^n) a = _ from vec_mul Q _ _ _,pairStep5]
      _ = _ := by rw [ih,pow_succ,show grp Q ((belt5 Q)^n*belt5 Q) r = _ from vec_mul Q _ _ _]

theorem pairBasic5 (Q : CoxFactor) (r : Q.B →₀ ℝ) (k : Q.B) :
    form4 Q r (lam Q (simpleRoot k)) = if Q.chi.colour k then r k/2 else -(r k/2) := by
  change F8.CoxeterMatrix.geometricForm Q.M r (lam Q (simpleRoot k)) = _
  rw [F8.CH.form_eq_sum]
  classical
  rw [Finset.sum_eq_single k]
  · change r k * projection3_form Q (simpleRoot k) (lam Q (simpleRoot k)) = _
    rw [projection3_pairing,F16.Glue.simpleRoot_apply_self]
    cases h : Q.chi.colour k <;> simp <;> ring
  · intro j _ h
    change r j * projection3_form Q (simpleRoot j) (lam Q (simpleRoot k)) = 0
    rw [projection3_pairing]
    simp [simpleRoot,Finsupp.single_apply,h,h.symm]
  · intro hk
    have hr := Finsupp.notMem_support_iff.mp hk
    rw [hr]
    simp

theorem pairNeg5 (Q : CoxFactor) (r a : Q.B →₀ ℝ) :
    form4 Q r (lam Q (-a)) = -form4 Q r (lam Q a) := by
  change form4 Q r ((lamLin4 Q) (-a)) = _
  rw [map_neg,map_neg];rfl

theorem readLevel5 (Q : CoxFactor) (r a : Q.B →₀ ℝ) (i : ℕ) (hi : i≤Q.chi.order)
    (ha : a ∈ lev Q.chi i) :
    ∃ k, form4 Q r (lam Q a) = (grp Q ((belt5 Q)^(i/2)) r) k/2 := by
  by_cases even : i%2=0
  · obtain ⟨_,⟨k,hk,rfl⟩,rfl⟩ := (show a ∈ (Rphi Q.chi)^[i/2] '' {b | ∃ k,Q.chi.colour k=false ∧ b=-simpleRoot k} by
      simpa [lev,even] using ha)
    have hlev := (F44.Bridge.mem_lev_zero Q.chi _).2 ⟨k,hk,rfl⟩
    rw [(beltLev5 Q hlev (i/2) (by omega)).1,pairIter5,pairNeg5,pairBasic5,hk]
    exact ⟨k,by simp⟩
  · obtain ⟨_,⟨k,hk,rfl⟩,rfl⟩ := (show a ∈ (Rphi Q.chi)^[i/2] '' {b | ∃ k,Q.chi.colour k=true ∧ b=simpleRoot k} by
      simpa [lev,even] using ha)
    have hlev : simpleRoot k ∈ lev Q.chi 1 := ⟨_,⟨k,hk,rfl⟩,rfl⟩
    rw [(beltLev5 Q hlev (i/2) (by omega)).1,pairIter5,pairBasic5,hk]
    exact ⟨k,rfl⟩

theorem rayTime5 (Q : CoxFactor) : ∃ time : (Q.B →₀ ℝ) → ℕ,
    ∀ r ∈ positiveRoots Q.cs, ∀ a ∈ aPos Q.cs, ∀ b ∈ aPos Q.cs,
      0 < form4 Q r (lam Q a) → form4 Q r (lam Q b) < 0 → time a < time b := by
  classical
  let levIdx (a : Q.B →₀ ℝ) := if ha : a ∈ aPos Q.cs then
    Classical.choose ((F44.levels_L1 Q).2.1 a ha).exists else 0
  have spec a (ha : a ∈ aPos Q.cs) : levIdx a ≤ Q.chi.order+1 ∧ a ∈ lev Q.chi (levIdx a) := by
    simpa [levIdx,ha] using Classical.choose_spec ((F44.levels_L1 Q).2.1 a ha).exists
  let tm (a : Q.B →₀ ℝ) := if levIdx a ≤ Q.chi.order then levIdx a/2 else Q.chi.order+2
  refine ⟨tm,?_⟩
  intro r hr a ha b hb hp hn
  obtain ⟨hia,hla⟩ := spec a ha
  obtain ⟨hib,hlb⟩ := spec b hb
  have hia' : levIdx a ≤ Q.chi.order := by
    by_contra h
    rw [show levIdx a = Q.chi.order+1 by omega,(F44.top_levels Q.cs Q.chi (F44.levels_L1 Q)).2] at hla
    obtain ⟨k,hk,rfl⟩ := hla
    simp only [pairNeg5,pairBasic5,hk,if_true] at hp
    linarith [hr.2 k]
  dsimp only [tm]
  rw [if_pos hia']
  split
  · rename_i h
    obtain ⟨j,hj⟩ := readLevel5 Q r b _ h hlb
    obtain ⟨k,hk⟩ := readLevel5 Q r a _ hia' hla
    rw [hj] at hn
    rw [hk] at hp
    by_contra! hbad
    have root := F16.Glue.geometricRepresentation_mem_roots Q.cs ((belt5 Q)^(levIdx b/2)) hr.1
    rcases (F8.root_nonneg_or_nonpos Q.cs _ root).1 with hs|hs
    · have hq : 0 ≤ grp Q ((belt5 Q)^(levIdx b/2)) r j := hs j
      linarith
    · have h' := noReturn5 Q r hr _ _ hbad (by omega) hs
      linarith [h' k]
  · omega

end RayGallery5

section ChamberEndpoints5

def RayTimeOrder5 : Prop :=
  ∀ Q : CoxFactor, ∃ time : (Q.B →₀ ℝ) → ℕ, ∀ r ∈ positiveRoots Q.cs,
    ∀ a ∈ aPos Q.cs, ∀ b ∈ aPos Q.cs,
      0 < form4 Q r (lam Q a) → form4 Q r (lam Q b) < 0 → time a < time b

noncomputable abbrev rayPair5 (Q : CoxFactor) (r : Q.B →₀ ℝ) :=
  (form4 Q r).comp (lamLin4 Q)

theorem weakTrans5 {Q : CoxFactor} {x y z : Q.G} (h : weakLe4 Q.cs x y)
    (h' : weakLe4 Q.cs y z) : weakLe4 Q.cs x z :=
  fun r hr hneg => h' r hr (h r hr hneg)

theorem weakDescent5 {Q : CoxFactor} {x y : Q.G} (hxy : weakLe4 Q.cs x y)
    {i : Q.B} (hi : Q.cs.IsRightDescent (y⁻¹*x) i) :
    grp Q x (simpleRoot i) ∈ positiveRoots Q.cs ∧
    negRoot4 Q.cs y (grp Q x (simpleRoot i)) ∧ weakLe4 Q.cs (x * Q.cs.simple i) y := by
  classical
  let a := grp Q x (simpleRoot i)
  have ha : a ∈ roots Q.cs := ⟨x,i,rfl⟩
  have hx : grp Q x⁻¹ a = simpleRoot i := F16.Glue.geometricRepresentation_inv_apply_apply Q.cs x _
  have hy : F8.IsNonpos (grp Q y⁻¹ a) := by
    dsimp only [a,grp]; rw [←F16.Glue.geometricRepresentation_mul_apply]
    exact F8.nonpos_of_length_gt Q.cs _ _ hi
  have hyr := F16.Glue.geometricRepresentation_mem_roots Q.cs y⁻¹ ha
  have hneg : negRoot4 Q.cs y a :=
    fun hh => (F8.root_nonneg_or_nonpos Q.cs _ hyr).2 ⟨hh,hy⟩
  have hpa : F8.IsNonneg a := by
    rcases (F8.root_nonneg_or_nonpos Q.cs _ ha).1 with h | h
    · exact h
    exfalso
    have hA : -a ∈ positiveRoots Q.cs := ⟨(F8.neg_mem_roots_iff Q.cs _).2 ha,fun j => neg_nonneg.mpr (h j)⟩
    have hn : negRoot4 Q.cs x (-a) := by
      intro hp
      have hh : F8.IsNonneg (-(simpleRoot i : Q.B →₀ ℝ)) := by
        change F8.IsNonneg (grp Q x⁻¹ (-a)) at hp; rwa [map_neg,hx] at hp
      have H := hh i
      norm_num [simpleRoot] at H
    apply hxy (-a) hA hn
    change F8.IsNonneg (grp Q y⁻¹ (-a))
    rw [map_neg]
    exact fun j => neg_nonneg.mpr (hy j)
  refine ⟨⟨ha,hpa⟩,hneg,?_⟩
  intro b hb hn
  by_cases h : negRoot4 Q.cs x b
  · exact hxy b hb h
  have hpos : F8.IsNonneg (grp Q x⁻¹ b) := not_not.mp h
  by_cases he : grp Q x⁻¹ b = simpleRoot i
  · have hh := congrArg (grp Q x) he
    rw [show grp Q x (grp Q x⁻¹ b) = b from F16.Glue.geometricRepresentation_apply_inv_apply Q.cs x b] at hh
    exact hh ▸ hneg
  have ht : F8.TitsFacts Q.cs := ⟨F8.nonneg_of_length_lt Q.cs,F8.nonpos_of_length_gt Q.cs,F8.root_nonneg_or_nonpos Q.cs⟩
  have hp := (F8.Inv.simple_apply_mem_positiveRoots Q.cs ht i
    ⟨F16.Glue.geometricRepresentation_mem_roots Q.cs x⁻¹ hb.1,hpos⟩ he).1.2
  change F8.IsNonneg (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i) (F16.CoxeterSystem.geometricRepresentation Q.cs x⁻¹ b)) at hp
  apply False.elim (hn ?_)
  simpa only [mul_inv_rev,Q.cs.inv_simple,F16.Glue.geometricRepresentation_mul_apply] using hp

theorem weakAnti5 {Q : CoxFactor} {x y : Q.G} (h : weakLe4 Q.cs x y)
    (h' : weakLe4 Q.cs y x) : x = y := by
  by_contra hne
  obtain ⟨i,hi⟩ := Q.cs.exists_rightDescent_of_ne_one (show y⁻¹*x ≠ 1 from fun hg => hne (inv_mul_eq_one.mp hg).symm)
  obtain ⟨hp,hn,_⟩ := weakDescent5 h hi
  apply h' _ hp hn
  change F8.IsNonneg (F16.CoxeterSystem.geometricRepresentation Q.cs x⁻¹ (F16.CoxeterSystem.geometricRepresentation Q.cs x (simpleRoot i)))
  rw [F16.Glue.geometricRepresentation_inv_apply_apply]
  exact (F8.Inv.simpleRoot_mem_positiveRoots Q.cs i).2

theorem weakInduction5 {Q : CoxFactor} {p : Q.G → Prop} {x y : Q.G}
    (h : weakLe4 Q.cs x y) (start : p x)
    (Hs : ∀ (w : Q.G) (i : Q.B), grp Q w (simpleRoot i) ∈ positiveRoots Q.cs → p w →
      p (w * Q.cs.simple i)) : p y := by
  suffices H : ∀ n (v : Q.G), Q.cs.length (y⁻¹*v) = n → weakLe4 Q.cs v y → p v → p y from H _ x rfl h start
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hv hvy hp
    by_cases hh : y⁻¹*v = 1
    · have he := inv_mul_eq_one.mp hh
      exact he.symm ▸ hp
    obtain ⟨i,hi⟩ := Q.cs.exists_rightDescent_of_ne_one hh
    obtain ⟨hr,_,hne⟩ := weakDescent5 hvy hi
    apply ih _ _ (v * Q.cs.simple i) rfl hne (Hs v i hr hp)
    rw [←hv,←mul_assoc]
    exact hi

noncomputable def chamberRays5 (Q : CoxFactor) (x : Q.G) : Finset (Q.B →₀ ℝ) :=
  Classical.choose (unique_chamber_cluster4 Q x)

theorem chamberRays5_spec (Q : CoxFactor) (x : Q.G) :
    chamberRays5 Q x ∈ gammaC Q.chi ∧
    ∀ a, rootChamber4 Q.cs Q.chi x a → nnRootCone3 (chamberRays5 Q x) a :=
  (Classical.choose_spec (unique_chamber_cluster4 Q x)).1

theorem chamberRays5_unique (Q : CoxFactor) (x : Q.G) {C}
    (hC : C ∈ gammaC Q.chi) (hc : ∀ a, rootChamber4 Q.cs Q.chi x a → nnRootCone3 C a) :
    C = chamberRays5 Q x :=
  (Classical.choose_spec (unique_chamber_cluster4 Q x)).2 _ ⟨hC,hc⟩

theorem share_iff_rays5 {Q : CoxFactor} {x y : Q.G} :
    shareClusterCone4 Q x y ↔ chamberRays5 Q x = chamberRays5 Q y := by
  obtain ⟨hx,hx'⟩ := chamberRays5_spec Q x
  obtain ⟨hy,hy'⟩ := chamberRays5_spec Q y
  constructor
  · rintro ⟨C,hC,hcx,hcy⟩
    exact (chamberRays5_unique Q x hC hcx).symm.trans (chamberRays5_unique Q y hC hcy)
  · intro h; exact ⟨_,hx,hx',h ▸ hy'⟩

theorem chamberRays5_max (Q : CoxFactor) (x : Q.G) {D} (hD : D ∈ gammaC Q.chi)
    (hs : chamberRays5 Q x ⊆ D) : D = chamberRays5 Q x := by
  apply chamberRays5_unique Q x hD
  intro v hv
  obtain ⟨s,hs',he⟩ := (chamberRays5_spec Q x).2 v hv
  rw [←he]
  exact nnRootCone3_sum _ _ id s hs' (fun a ha => nnRootCone3_mem (hs ha))

theorem pairSign5 (Q : CoxFactor) (x : Q.G) {r a : Q.B →₀ ℝ}
    (hr : r ∈ positiveRoots Q.cs) (ha : rootChamber4 Q.cs Q.chi x a) :
    (negRoot4 Q.cs x r → rayPair5 Q r a ≤ 0) ∧ (¬negRoot4 Q.cs x r → 0 ≤ rayPair5 Q r a) := by
  let v := grp Q x⁻¹ r
  have he : grp Q x v = r := F16.Glue.geometricRepresentation_apply_inv_apply Q.cs x r
  have eval : rayPair5 Q r a = ∑ i : Q.B, v i * form4 Q (grp Q x (simpleRoot i)) (lam Q a) := by
    change form4 Q r (lam Q a) = _
    conv_lhs => rw [←he,←simple_decomp4 v,map_sum,map_sum,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  have hh := (F8.root_nonneg_or_nonpos Q.cs v (F16.Glue.geometricRepresentation_mem_roots Q.cs x⁻¹ hr.1)).1
  constructor
  · intro hn
    have hv := hh.resolve_left hn
    exact eval.trans_le (Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (hv i) (ha i))
  · intro hp
    have hv : F8.IsNonneg v := not_not.mp hp
    exact (Finset.sum_nonneg fun i _ => mul_nonneg (hv i) (ha i)).trans_eq eval.symm

theorem interiorSigns5 (Q : CoxFactor) (w : Q.G) :
    ∃ a, rootChamber4 Q.cs Q.chi w a ∧ ∀ r ∈ positiveRoots Q.cs, rayPair5 Q r a ≠ 0 := by
  classical
  let f (v : Q.B →₀ ℝ) := ∑ i : Q.B, grp Q w⁻¹ v i
  let a : Q.B →₀ ℝ := Finsupp.equivFunOnFinite.symm fun i => if Q.chi.colour i then 2 * f (simpleRoot i) else -(2*f (simpleRoot i))
  have eq (v : Q.B →₀ ℝ) : rayPair5 Q v a = f v := by
    change form4 Q v (lam Q a) = f v
    induction v using Finsupp.induction_linear with
    | zero => simp [f]
    | add u v hu hv => simp only [map_add,LinearMap.add_apply,hu,hv]; simp [f,map_add,Finset.sum_add_distrib]
    | single i k =>
      have hs : Finsupp.single i k = k • (simpleRoot i : Q.B →₀ ℝ) := by simp [simpleRoot]
      rw [hs,map_smul,LinearMap.smul_apply,projection3_pairing]
      have ha : a i = if Q.chi.colour i then 2 * f (simpleRoot i) else -(2 * f (simpleRoot i)) := rfl
      rw [ha]
      cases Q.chi.colour i <;> simp [f,←Finset.mul_sum] <;> ring
  refine ⟨a,?_,?_⟩
  · intro i
    change 0 ≤ rayPair5 Q (grp Q w (simpleRoot i)) a
    rw [eq]; simp [f,grp,F16.Glue.geometricRepresentation_inv_apply_apply,simpleRoot]
  · intro r hr
    rw [eq]
    let v := grp Q w⁻¹ r
    have hr' : v ∈ roots Q.cs := F16.Glue.geometricRepresentation_mem_roots Q.cs w⁻¹ hr.1
    have hne := F16.Glue.root_ne_zero Q.cs hr'
    change ∑ i : Q.B, v i ≠ 0
    rcases (F8.root_nonneg_or_nonpos Q.cs v hr').1 with h | h
    · obtain ⟨i,hi⟩ : ∃ i, 0 < v i := by
        by_contra! hz; exact hne (Finsupp.ext fun i => le_antisymm (hz i) (h i))
      exact (Finset.sum_pos' (fun i _ => h i) ⟨i,Finset.mem_univ _,hi⟩).ne'
    · obtain ⟨i,hi⟩ : ∃ i, v i < 0 := by
        by_contra! hz; exact hne (Finsupp.ext fun i => le_antisymm (h i) (hz i))
      exact (Finset.sum_neg' (fun i _ => h i) ⟨i,Finset.mem_univ _,hi⟩).ne

def EndpointSignsMonotone5 : Prop :=
  ∀ (Q : CoxFactor) (x y : Q.G), weakLe4 Q.cs x y → ∀ r ∈ positiveRoots Q.cs,
    ((∀ a ∈ chamberRays5 Q x, form4 Q r (lam Q a) ≤ 0) →
      ∀ b ∈ chamberRays5 Q y, form4 Q r (lam Q b) ≤ 0) ∧
    ((∃ a ∈ chamberRays5 Q x, form4 Q r (lam Q a) < 0) →
      ∃ b ∈ chamberRays5 Q y, form4 Q r (lam Q b) < 0)

theorem signOccurrence5 (Q : CoxFactor) (x : Q.G) (r : Q.B →₀ ℝ) (hr : r ∈ positiveRoots Q.cs) :
    (negRoot4 Q.cs x r → ∃ a ∈ chamberRays5 Q x, rayPair5 Q r a < 0) ∧
    (¬negRoot4 Q.cs x r → ∃ a ∈ chamberRays5 Q x, 0 < rayPair5 Q r a) := by
  classical
  obtain ⟨v,hv,hn⟩ := interiorSigns5 Q x
  obtain ⟨p,hp,he⟩ := (chamberRays5_spec Q x).2 v hv
  have eval : rayPair5 Q r v = ∑ a ∈ chamberRays5 Q x, p a * rayPair5 Q r a := by
    conv_lhs => rw [←he,map_sum]
    simp only [map_smul,smul_eq_mul]
  have hs := pairSign5 Q x hr hv
  constructor
  · intro h
    have hlt := lt_of_le_of_ne (hs.1 h) (hn r hr)
    by_contra! hall
    exact (not_le_of_gt hlt) (eval ▸ Finset.sum_nonneg (fun a ha => mul_nonneg (hp _ ha) (hall _ ha)))
  · intro h
    have hlt := lt_of_le_of_ne (hs.2 h) (hn r hr).symm
    by_contra! hall
    exact (not_le_of_gt hlt) (eval ▸ Finset.sum_nonpos (fun a ha => mul_nonpos_of_nonneg_of_nonpos (hp _ ha) (hall _ ha)))

theorem lexPositive5 {B I : Type} [Fintype I] (P : I → (B →₀ ℝ) →ₗ[ℝ] ℝ)
    (time : (B →₀ ℝ) → ℤ) (C : Finset (B →₀ ℝ))
    (ht : ∀ i, ∀ a ∈ C, ∀ b ∈ C, 0 < P i a → P i b < 0 → time a < time b) :
    ∃ y, RootRelint3 C y ∧ ∀ i, 0 < P i y ↔ ∃ a ∈ C, 0 < P i a := by
  classical
  induction C using Finset.strongInductionOn
  rename_i C ih
  by_cases hn : C.Nonempty
  · obtain ⟨a,ha,hm⟩ := Finset.exists_min_image C time hn
    obtain ⟨v,hv,H⟩ := ih (C.erase a) (Finset.erase_ssubset ha) (fun i b hb c hc =>
      ht i b (Finset.mem_of_mem_erase hb) c (Finset.mem_of_mem_erase hc))
    obtain ⟨n,hnp,hh⟩ := shiftC17 (fun i => -(P i a)) (fun i => -(P i v))
    refine ⟨n • a + v,?_,?_⟩
    · have hA : RootRelint3 ({a} : Finset _) (n • a) :=
        ⟨fun _ => n,fun _ _ => hnp,by simp⟩
      simpa [ha] using boundary3_add hA hv
    · intro i
      rw [map_add,map_smul,smul_eq_mul]
      by_cases hp : 0 < P i a
      · have hpos : 0 < n * P i a + P i v := by
          by_contra! h
          have hx := hh i (show 0 ≤ n * -(P i a) + -(P i v) by linarith)
          linarith
        exact ⟨fun _ => ⟨a,ha,hp⟩,fun _ => hpos⟩
      by_cases hz : P i a = 0
      · rw [hz,mul_zero,zero_add,H i]
        constructor
        · rintro ⟨b,hb,h⟩; exact ⟨b,Finset.mem_of_mem_erase hb,h⟩
        · rintro ⟨b,hb,h⟩
          exact ⟨b,Finset.mem_erase.mpr ⟨fun he => (he ▸ hp) h,hb⟩,h⟩
      · have hlt : P i a < 0 := lt_of_le_of_ne (le_of_not_gt hp) hz
        have hnone : ¬ ∃ b ∈ C, 0 < P i b := by
          rintro ⟨b,hb,hp⟩; exact (not_lt_of_ge (hm b hb)) (ht i b hb a ha hp hlt)
        have hv' : P i v ≤ 0 := le_of_not_gt (fun h => by
          obtain ⟨b,hb,h⟩ := (H i).1 h
          exact hnone ⟨b,Finset.mem_of_mem_erase hb,h⟩)
        exact iff_of_false (not_lt_of_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hnp.le hlt.le) hv')) hnone
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    exact ⟨0,⟨fun _ => 0,by simp,by simp⟩,by simp⟩

theorem lexChamber5 {Q : CoxFactor} {x : Q.G} {P : (Q.B →₀ ℝ) → (Q.B →₀ ℝ) →ₗ[ℝ] ℝ}
    {time : (Q.B →₀ ℝ) → ℤ}
    (ht : ∀ r ∈ positiveRoots Q.cs, ∀ a ∈ aPos Q.cs, ∀ b ∈ aPos Q.cs,
      0 < P r a → P r b < 0 → time a < time b) :
    ∃ z y, chamberRays5 Q x = chamberRays5 Q z ∧ rootChamber4 Q.cs Q.chi z y ∧ RootRelint3 (chamberRays5 Q x) y ∧
      ∀ r ∈ positiveRoots Q.cs, 0 < P r y ↔ ∃ a ∈ chamberRays5 Q x, 0 < P r a := by
  classical
  letI : Fintype ↥(positiveRoots Q.cs) := (F26.Glue.positiveRoots_finite Q.cs).fintype
  let C := chamberRays5 Q x
  have hC := (chamberRays5_spec Q x).1
  have hpos := ((F44.Bridge.mem_gammaC_iff Q.chi _).1 hC).1
  obtain ⟨y,hy,H⟩ := lexPositive5 (fun r : ↥(positiveRoots Q.cs) => P r.val) time C
    (fun i a ha b hb => ht i i.property a (hpos ha) b (hpos hb))
  obtain ⟨p,hp,he⟩ := hy
  have hy' : nnRootCone3 C y := ⟨p,fun a ha => (hp a ha).le,he⟩
  obtain ⟨z,hz,hzC⟩ := (maximal_cone_chamber_union4 Q.cs Q.chi hC (fun _ => chamberRays5_max Q x) y).1 hy'
  exact ⟨z,y,chamberRays5_unique Q z hC hzC,hz,⟨p,hp,he⟩,fun r hr => H ⟨r,hr⟩⟩

theorem chamberEndpoints5 (times : RayTimeOrder5) (Q : CoxFactor) (x : Q.G) :
    (∃ d, chamberRays5 Q x = chamberRays5 Q d ∧ ∀ r ∈ positiveRoots Q.cs,
      negRoot4 Q.cs d r ↔ ∀ a ∈ chamberRays5 Q x, rayPair5 Q r a ≤ 0) ∧
    (∃ u, chamberRays5 Q x = chamberRays5 Q u ∧ ∀ r ∈ positiveRoots Q.cs,
      negRoot4 Q.cs u r ↔ ∃ a ∈ chamberRays5 Q x, rayPair5 Q r a < 0) := by
  classical
  obtain ⟨time,ht⟩ := times Q
  constructor
  · obtain ⟨d,y,hd,hy,hyC,H⟩ := lexChamber5 (x:=x) (P:=rayPair5 Q) (time:=fun a => (time a : ℤ))
      (fun r hr a ha b hb hpos hneg => by exact_mod_cast ht r hr a ha b hb hpos hneg)
    refine ⟨d,hd,fun r hr => ?_⟩
    have hs := pairSign5 Q d hr hy
    constructor
    · intro h a ha; apply le_of_not_gt
      exact fun hpos => (not_lt_of_ge (hs.1 h)) ((H r hr).2 ⟨a,ha,hpos⟩)
    · intro hn
      by_contra h
      obtain ⟨a,ha,hp⟩ := (signOccurrence5 Q d r hr).2 h
      exact (not_lt_of_ge (hn a (hd ▸ ha))) hp
  · let P (r : Q.B →₀ ℝ) := -(rayPair5 Q r)
    obtain ⟨u,y,hu,hy,hyC,H⟩ := lexChamber5 (x:=x) (P:=P) (time:=fun a => -(time a : ℤ))
      (fun r hr a ha b hb hpos hneg => by
        change 0 < -(rayPair5 Q r a) at hpos
        change -(rayPair5 Q r b) < 0 at hneg
        have hh := ht r hr b hb a ha (neg_lt_zero.mp hneg) (neg_pos.mp hpos)
        exact neg_lt_neg (by exact_mod_cast hh))
    refine ⟨u,hu,fun r hr => ?_⟩
    have hs := pairSign5 Q u hr hy
    constructor
    · intro h
      rw [hu]
      exact (signOccurrence5 Q u r hr).1 h
    · rintro ⟨a,ha,hn⟩
      have hpos := (H r hr).2 ⟨a,ha,neg_pos.mpr hn⟩
      by_contra h
      exact (not_lt_of_ge (hs.2 h)) (neg_pos.mp hpos)

theorem clusterChamberCongruence_of_endpoints5 (times : RayTimeOrder5) (mono : EndpointSignsMonotone5) :
    ClusterChamberCongruence4 := by
  classical
  intro Q x y t p q hxy
  have he := share_iff_rays5.mp hxy
  choose d hd hneg using fun x => (chamberEndpoints5 times Q x).1
  choose u hu upneg using fun x => (chamberEndpoints5 times Q x).2
  have dl (a : Q.G) : weakLe4 Q.cs (d a) a := by
    intro r hr hn
    by_contra h
    obtain ⟨b,hb,hp⟩ := (signOccurrence5 Q a r hr).2 h
    exact (not_lt_of_ge ((hneg a r hr).1 hn b hb)) hp
  have ul (a : Q.G) : weakLe4 Q.cs a (u a) :=
    fun r hr hn => (upneg a r hr).2 ((signOccurrence5 Q a r hr).1 hn)
  have meetSide {x y p q : Q.G} (heq : chamberRays5 Q x = chamberRays5 Q y)
      (hp : isGlb4 (weakLe4 Q.cs) x t p) (hq : isGlb4 (weakLe4 Q.cs) y t q) :
      weakLe4 Q.cs (d p) (d q) := by
    have hdx : weakLe4 Q.cs (d p) y := by
      intro r hr hn
      have hh := (mono Q p x hp.1 r hr).1 ((hneg p r hr).1 hn)
      rw [heq] at hh
      exact dl y r hr ((hneg y r hr).2 hh)
    have hdq := hq.2.2 _ hdx (weakTrans5 (dl p) hp.2.1)
    intro r hr hn
    have HH := (hneg p r hr).1 hn
    rw [hd p] at HH
    exact (hneg q r hr).2 ((mono Q _ _ hdq r hr).1 HH)
  have joinSide {x y p q : Q.G} (heq : chamberRays5 Q x = chamberRays5 Q y)
      (hp : isLub4 (weakLe4 Q.cs) x t p) (hq : isLub4 (weakLe4 Q.cs) y t q) :
      weakLe4 Q.cs (u p) (u q) := by
    have hxy' : weakLe4 Q.cs x (u q) := by
      intro r hr hn
      have hh := (signOccurrence5 Q x r hr).1 hn
      rw [heq] at hh
      exact (upneg q r hr).2 ((mono Q y q hq.1 r hr).2 hh)
    have hpq := hp.2.2 _ hxy' (weakTrans5 hq.2.1 (ul q))
    intro r hr hn
    have hh := (mono Q _ _ hpq r hr).2 ((upneg p r hr).1 hn)
    rw [←hu q] at hh
    exact (upneg q r hr).2 hh
  constructor
  · intro hp hq
    apply share_iff_rays5.mpr
    rw [hd p,hd q,weakAnti5 (meetSide he hp hq) (meetSide he.symm hq hp)]
  · intro hp hq
    apply share_iff_rays5.mpr
    rw [hu p,hu q,weakAnti5 (joinSide he hp hq) (joinSide he.symm hq hp)]

end ChamberEndpoints5

section AdjacentClusterGeometry5

noncomputable def chamberPair5 (Q : CoxFactor) (w : Q.G) (i : Q.B) :
    (Q.B →₀ ℝ) →ₗ[ℝ] ℝ :=
  (form4 Q (grp Q w (simpleRoot i))).comp (lamLin4 Q)

noncomputable def chamberRay5 (Q : CoxFactor) (w : Q.G) (j : Q.B) : Q.B →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm (fun i =>
    if Q.chi.colour i then 2 * grp Q w⁻¹ (simpleRoot i) j else -(2 * grp Q w⁻¹ (simpleRoot i) j))

theorem chamberRayPair5 (Q : CoxFactor) (w : Q.G) (i j : Q.B) :
    chamberPair5 Q w i (chamberRay5 Q w j) = if i = j then 1 else 0 := by
  classical
  let a := chamberRay5 Q w j
  have h (r : Q.B →₀ ℝ) : form4 Q r (lam Q a) = grp Q w⁻¹ r j := by
    induction r using Finsupp.induction_linear with
    | zero => simp
    | add b c hb hc => simp only [map_add,LinearMap.add_apply,Finsupp.add_apply,hb,hc]
    | single k c =>
      have hk : Finsupp.single k c = c • (simpleRoot k : Q.B →₀ ℝ) := by simp [simpleRoot]
      rw [hk,map_smul,LinearMap.smul_apply,projection3_pairing,map_smul,Finsupp.smul_apply]
      change c * (if Q.chi.colour k then a k / 2 else -(a k / 2)) = _
      have ha : a k = if Q.chi.colour k then 2 * grp Q w⁻¹ (simpleRoot k) j else -(2 * grp Q w⁻¹ (simpleRoot k) j) := rfl
      rw [ha]
      cases Q.chi.colour k <;> simp <;> ring
  change form4 Q (grp Q w (simpleRoot i)) (lam Q a) = _
  rw [h]
  simp [grp,F16.Glue.geometricRepresentation_inv_apply_apply,simpleRoot,Finsupp.single_apply]

theorem chamberRayMem5 (Q : CoxFactor) (w : Q.G) (j : Q.B) :
    rootChamber4 Q.cs Q.chi w (chamberRay5 Q w j) := by
  intro i
  change 0 ≤ chamberPair5 Q w i _
  rw [chamberRayPair5]
  split <;> norm_num

theorem chamberPairSimple5 (Q : CoxFactor) (w : Q.G) (i j : Q.B) (a : Q.B →₀ ℝ) :
    chamberPair5 Q (w * Q.cs.simple i) j a = chamberPair5 Q w j a -
      2 * form4 Q (simpleRoot i) (simpleRoot j) * chamberPair5 Q w i a := by
  change form4 Q (grp Q (w * Q.cs.simple i) (simpleRoot j)) (lam Q a) = _
  rw [show grp Q (w * Q.cs.simple i) (simpleRoot j) =
    grp Q w (grp Q (Q.cs.simple i) (simpleRoot j)) from vec_mul Q _ _ _]
  change form4 Q (grp Q w (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i) (simpleRoot j))) _ = _
  rw [F16.Glue.geometricRepresentation_simple_apply,map_sub,map_smul,map_sub,map_smul,
    LinearMap.sub_apply,LinearMap.smul_apply]
  rfl

theorem wallRayMem5 (Q : CoxFactor) (w : Q.G) (i j : Q.B) (hi : i ≠ j) :
    rootChamber4 Q.cs Q.chi (w * Q.cs.simple i) (chamberRay5 Q w j) := by
  intro k
  change 0 ≤ chamberPair5 Q (w * Q.cs.simple i) k _
  rw [chamberPairSimple5,chamberRayPair5,chamberRayPair5,if_neg hi,mul_zero,sub_zero]
  split <;> norm_num

theorem rayFamilyIndependent5 (Q : CoxFactor) (w : Q.G) :
    LinearIndependent ℝ (chamberRay5 Q w) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (chamberPair5 Q w j) hc
  simpa [map_sum,map_smul,chamberRayPair5,eq_comm] using h

theorem coneSpan5 {Q : CoxFactor} {C : Finset (Q.B →₀ ℝ)} {v : Q.B →₀ ℝ}
    (h : nnRootCone3 C v) : v ∈ Submodule.span ℝ (Set.range (fun a : ↥C => a.val)) := by
  obtain ⟨c,_,he⟩ := h
  rw [←he]
  exact Submodule.sum_mem _ (fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩))

theorem chamberClusterCard5 (Q : CoxFactor) {C : Finset (Q.B →₀ ℝ)}
    (hC : C ∈ gammaC Q.chi) (w : Q.G)
    (hw : ∀ a, rootChamber4 Q.cs Q.chi w a → nnRootCone3 C a) :
    C.card = Fintype.card Q.B := by
  classical
  apply Nat.le_antisymm
  · have H := span_card_le3 _ (basis3Roots Q.cs Q.chi C hC) (fun j : Q.B => (simpleRoot j : Q.B →₀ ℝ)) (by
      intro a
      rw [←simple_decomp4 a.val]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩))
    simpa only [Fintype.card_coe] using H
  · simpa only [Fintype.card_coe] using
      span_card_le3 _ (rayFamilyIndependent5 Q w) (fun a : ↥C => a.val)
        (fun j => coneSpan5 (hw _ (chamberRayMem5 Q w j)))

theorem sharedRaySpan5 (Q : CoxFactor) (w : Q.G) (i : Q.B)
    {C D : Finset (Q.B →₀ ℝ)} (hC : C ∈ gammaC Q.chi) (hD : D ∈ gammaC Q.chi)
    (hCx : ∀ a, rootChamber4 Q.cs Q.chi w a → nnRootCone3 C a)
    (hDx : ∀ a, rootChamber4 Q.cs Q.chi (w * Q.cs.simple i) a → nnRootCone3 D a)
    (j : Q.B) (hj : i ≠ j) :
    chamberRay5 Q w j ∈ Submodule.span ℝ (Set.range (fun a : ↥(C ∩ D) => a.val)) := by
  classical
  let v := chamberRay5 Q w j
  obtain ⟨T,⟨hT,ht⟩,_⟩ := rootFanCarriers3 Q v
  have hTC := support_subset_of_cone3 Q hC hT ht (hCx _ (chamberRayMem5 Q w j))
  have hTD := support_subset_of_cone3 Q hD hT ht (hDx _ (wallRayMem5 Q w i j hj))
  exact coneSpan5 (nnRootCone3_extend (Finset.subset_inter hTC hTD) ht)

theorem chamberConePositiveRay5 {Q : CoxFactor} {C : Finset (Q.B →₀ ℝ)}
    (f : (Q.B →₀ ℝ) →ₗ[ℝ] ℝ) (v : Q.B →₀ ℝ) (hv : nnRootCone3 C v) (hp : 0 < f v) :
    ∃ a ∈ C, 0 < f a := by
  classical
  obtain ⟨c,hc,he⟩ := hv
  by_contra! h
  rw [←he,map_sum] at hp
  exact hp.not_ge (Finset.sum_nonpos (fun a ha => by simpa only [map_smul,smul_eq_mul] using
    (mul_nonpos_of_nonneg_of_nonpos (hc a ha) (h a ha))))

theorem adjacent_cluster_exchange5 (Q : CoxFactor) (w : Q.G) (i : Q.B)
    {C D : Finset (Q.B →₀ ℝ)} (hC : C ∈ gammaC Q.chi) (hD : D ∈ gammaC Q.chi)
    (hCx : ∀ a, rootChamber4 Q.cs Q.chi w a → nnRootCone3 C a)
    (hDx : ∀ a, rootChamber4 Q.cs Q.chi (w * Q.cs.simple i) a → nnRootCone3 D a)
    (hne : C ≠ D) :
    ∃ a ∈ C, ∃ b ∈ D, C.erase a = D.erase b ∧
      0 < form4 Q (grp Q w (simpleRoot i)) (lam Q a) ∧
      form4 Q (grp Q w (simpleRoot i)) (lam Q b) < 0 := by
  classical
  let I := C ∩ D
  let f := chamberPair5 Q w i
  have hCc := chamberClusterCard5 Q hC w hCx
  have hDc := chamberClusterCard5 Q hD _ hDx
  have hiC : I ⊆ C := Finset.inter_subset_left
  have hiD : I ⊆ D := Finset.inter_subset_right
  have hlt : I.card < Fintype.card Q.B := by
    by_contra! hn
    have eC : I = C := Finset.eq_of_subset_of_card_le hiC (hCc ▸ hn)
    have eD : I = D := Finset.eq_of_subset_of_card_le hiD (hDc ▸ hn)
    exact hne (eC.symm.trans eD)
  have wall (j) (hj : i ≠ j) : chamberRay5 Q w j ∈ Submodule.span ℝ (Set.range (fun a : ↥I => a.val)) :=
    sharedRaySpan5 Q w i hC hD hCx hDx j hj
  have hbound : (Finset.univ.erase i).card ≤ I.card := by
    have hind := (rayFamilyIndependent5 Q w).comp (fun j : ↥(Finset.univ.erase i) => j.val) Subtype.val_injective
    simpa only [Fintype.card_coe] using span_card_le3 _ hind (fun a : ↥I => a.val)
      (fun j => wall j.val (Ne.symm (Finset.mem_erase.mp j.property).1))
  have hIcard : I.card + 1 = Fintype.card Q.B := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at hbound
    omega
  have hz (a) (ha : a ∈ I) : f a = 0 := by
    by_contra h
    let d (j : Q.B) := if j = i then a else chamberRay5 Q w j
    have dspan (j) : d j ∈ Submodule.span ℝ (Set.range (fun a : ↥I => a.val)) := by
      by_cases hj : j = i
      · simp only [d,if_pos hj]; exact Submodule.subset_span ⟨⟨a,ha⟩,rfl⟩
      · simpa only [d,if_neg hj] using wall j (Ne.symm hj)
    have hind : LinearIndependent ℝ d := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have eval (k : Q.B) : (∑ l, c l * chamberPair5 Q w k (d l)) = 0 := by
        simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using congrArg (chamberPair5 Q w k) hc
      have ei := eval i
      rw [Finset.sum_eq_single i] at ei
      · have hi : c i = 0 := (mul_eq_zero.mp (by simpa only [d,if_pos rfl] using ei : c i * f a = 0)).resolve_right h
        by_cases hj : j = i
        · simpa only [hj] using hi
        · have ej := eval j
          rw [Finset.sum_eq_single j] at ej
          · simpa [d,hj,chamberRayPair5] using ej
          · intro l _ hlj
            by_cases hl : l = i
            · simp [hl,hi]
            · simp [d,hl,chamberRayPair5,Ne.symm hlj]
          · simp
      · intro l _ hli
        simp [d,hli,chamberRayPair5,Ne.symm hli]
      · simp
    exact (Nat.not_le_of_gt hlt) (by simpa only [Fintype.card_coe] using span_card_le3 _ hind _ dspan)
  have right (a : Q.B →₀ ℝ) : chamberPair5 Q (w * Q.cs.simple i) i a = -f a := by
    rw [chamberPairSimple5,F16.Glue.geometricForm_simpleRoot_self]
    dsimp [f]
    ring
  obtain ⟨a,ha,ha'⟩ := chamberConePositiveRay5 f _ (hCx _ (chamberRayMem5 Q w i))
    (by change 0 < chamberPair5 Q w i _; rw [chamberRayPair5,if_pos rfl]; norm_num)
  obtain ⟨b,hb,hb'⟩ := chamberConePositiveRay5 (chamberPair5 Q (w*Q.cs.simple i) i) _
    (hDx _ (chamberRayMem5 Q _ i)) (by rw [chamberRayPair5,if_pos rfl]; norm_num)
  rw [right] at hb'
  have haI : a ∉ I := fun h => ha'.ne' (hz a h)
  have hbI : b ∉ I := fun h => (by linarith [hz b h] : False)
  have erase {E : Finset (Q.B →₀ ℝ)} (hIE : I ⊆ E) (hEc : E.card = Fintype.card Q.B)
      {r} (hr : r ∈ E) (hrI : r ∉ I) : E.erase r = I := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      exact Finset.mem_erase.mpr ⟨fun he => hrI (he ▸ hz),hIE hz⟩
    · rw [Finset.card_erase_of_mem hr,hEc]
      omega
  exact ⟨a,ha,b,hb,(erase hiC hCc ha haI).trans (erase hiD hDc hb hbI).symm,ha',by
    change f b < 0
    linarith⟩

end AdjacentClusterGeometry5

section EndpointMonotonicityProof5

def ChamberExchangePositive5 : Prop :=
  ∀ (Q : CoxFactor) (C D : Finset (Q.B →₀ ℝ)), C ∈ gammaC Q.chi → D ∈ gammaC Q.chi →
    (∀ E ∈ gammaC Q.chi, C ⊆ E → E = C) → (∀ E ∈ gammaC Q.chi, D ⊆ E → E = D) →
    ∀ a ∈ C, ∀ b ∈ D, a ≠ b → C.erase a = D.erase b →
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∃ v : (Q.B →₀ ℝ) → ℝ,
      (∀ c ∈ C.erase a, 0 ≤ v c) ∧ A • a + B • b = ∑ c ∈ C.erase a, v c • c

theorem exchange_sign_change5 (ex : ChamberExchangePositive5) (Q : CoxFactor)
    (C D : Finset (Q.B →₀ ℝ)) (hC : C ∈ gammaC Q.chi) (hD : D ∈ gammaC Q.chi)
    (hmC : ∀ E ∈ gammaC Q.chi, C ⊆ E → E = C) (hmD : ∀ E ∈ gammaC Q.chi, D ⊆ E → E = D)
    {a b} (ha : a ∈ C) (hb : b ∈ D) (hab : a ≠ b) (hW : C.erase a = D.erase b)
    (f : (Q.B →₀ ℝ) →ₗ[ℝ] ℝ) (hneg : ∀ c ∈ C, f c ≤ 0) (hpos : ∃ d ∈ D, 0 < f d) :
    f a < 0 ∧ 0 < f b := by
  classical
  obtain ⟨d,hd,hpd⟩ := hpos
  have hdb : d = b := by
    by_contra hn
    have hx : d ∈ C.erase a := hW ▸ Finset.mem_erase.mpr ⟨hn,hd⟩
    exact hpd.not_ge (hneg d (Finset.mem_erase.mp hx).2)
  subst d
  obtain ⟨A,B,hA,hB,v,hv,h⟩ := ex Q C D hC hD hmC hmD a ha b hb hab hW
  have H := congrArg f h
  simp only [map_add,map_smul,map_sum,smul_eq_mul] at H
  have rhs : ∑ c ∈ C.erase a, v c * f c ≤ 0 :=
    Finset.sum_nonpos (fun c hc => mul_nonpos_of_nonneg_of_nonpos (hv c hc) (hneg c (Finset.mem_erase.mp hc).2))
  have hAf : A * f a < 0 := by linarith [mul_pos hB hpd]
  exact ⟨lt_of_not_ge (fun hn => hAf.not_ge (mul_nonneg hA.le hn)),hpd⟩

theorem endpointSignsMonotone5_of_time_exchange
    (clock : RayTimeOrder5) (ex : ChamberExchangePositive5) : EndpointSignsMonotone5 := by
  classical
  intro Q x y hxy r hr
  obtain ⟨time,ht⟩ := clock Q
  let f := rayPair5 Q r
  let N (w : Q.G) := ∀ a ∈ chamberRays5 Q w, f a ≤ 0
  let P (w : Q.G) := ∃ a ∈ chamberRays5 Q w, f a < 0
  have step (w : Q.G) (i : Q.B) (hw : grp Q w (simpleRoot i) ∈ positiveRoots Q.cs) :
      (N w → N (w*Q.cs.simple i)) ∧ (P w → P (w*Q.cs.simple i)) := by
    let C := chamberRays5 Q w
    let D := chamberRays5 Q (w*Q.cs.simple i)
    change ((∀ c ∈ C, f c ≤ 0) → ∀ c ∈ D, f c ≤ 0) ∧
      ((∃ c ∈ C, f c < 0) → ∃ c ∈ D, f c < 0)
    by_cases hCD : C = D
    · rw [hCD]
      exact ⟨id,id⟩
    obtain ⟨hC,hCx⟩ := chamberRays5_spec Q w
    obtain ⟨hD,hDx⟩ := chamberRays5_spec Q (w*Q.cs.simple i)
    have hmC (E) (hE : E ∈ gammaC Q.chi) (hCE : C ⊆ E) : E = C := chamberRays5_max Q w hE hCE
    have hmD (E) (hE : E ∈ gammaC Q.chi) (hDE : D ⊆ E) : E = D := chamberRays5_max Q _ hE hDE
    obtain ⟨a,ha,b,hb,hW,hA,hB⟩ := adjacent_cluster_exchange5 Q w i hC hD hCx hDx hCD
    have hab : a ≠ b := by rintro rfl; linarith
    have hAP := ((F44.Bridge.mem_gammaC_iff _ _).1 hC).1 ha
    have hBP := ((F44.Bridge.mem_gammaC_iff _ _).1 hD).1 hb
    have ht' := ht _ hw a hAP b hBP hA hB
    have no (ha' : f a < 0) (hb' : 0 < f b) : False :=
      (Nat.lt_asymm ht') (ht _ hr b hBP a hAP hb' ha')
    constructor
    · intro hn d hd
      by_contra! hpos
      exact (no · ·) (exchange_sign_change5 ex Q C D hC hD hmC hmD ha hb hab hW f hn ⟨d,hd,hpos⟩).1
        (exchange_sign_change5 ex Q C D hC hD hmC hmD ha hb hab hW f hn ⟨d,hd,hpos⟩).2
    · intro hp
      by_contra! hn
      have hneg (d) (hd : d ∈ D) : (-f) d ≤ 0 := neg_nonpos.mpr (hn d hd)
      obtain ⟨c,hc,hpc⟩ := hp
      have H := exchange_sign_change5 ex Q D C hD hC hmD hmC hb ha (Ne.symm hab) hW.symm
        (-f) hneg ⟨c,hc,neg_pos.mpr hpc⟩
      exact no (neg_pos.mp H.2) (neg_lt_zero.mp H.1)
  exact ⟨fun h => weakInduction5 (p := N) hxy h (fun w i hw => (step w i hw).1),
    fun h => weakInduction5 (p := P) hxy h (fun w i hw => (step w i hw).2)⟩

end EndpointMonotonicityProof5

section SignedExchangeLinear5

theorem chamberInMaximal5 (Q : CoxFactor) (C : Finset (Q.B →₀ ℝ)) (hC : C ∈ gammaC Q.chi)
    (hm : ∀ D ∈ gammaC Q.chi, C ⊆ D → D = C) :
    ∃ w, ∀ a, rootChamber4 Q.cs Q.chi w a → nnRootCone3 C a := by
  obtain ⟨w,_,hw⟩ := (maximal_cone_chamber_union4 Q.cs Q.chi hC hm 0).1
    (show nnRootCone3 C 0 from ⟨fun _ => 0,by simp,by simp⟩)
  exact ⟨w,hw⟩

theorem maximalClusterCard5 (Q : CoxFactor) (C : Finset (Q.B →₀ ℝ)) (hC : C ∈ gammaC Q.chi)
    (hm : ∀ D ∈ gammaC Q.chi, C ⊆ D → D = C) :
    C.card = Fintype.card Q.B := by
  obtain ⟨w,hw⟩ := chamberInMaximal5 Q C hC hm
  exact chamberClusterCard5 Q hC w hw

theorem maximalClusterSpan5 (Q : CoxFactor) (C : Finset (Q.B →₀ ℝ)) (hC : C ∈ gammaC Q.chi)
    (hm : ∀ D ∈ gammaC Q.chi, C ⊆ D → D = C) :
    Submodule.span ℝ (↑C : Set (Q.B →₀ ℝ)) = ⊤ := by
  classical
  obtain ⟨w,hw⟩ := chamberInMaximal5 Q C hC hm
  let f := chamberPair5 Q w
  let v := ∑ j : Q.B, chamberRay5 Q w j
  have hv (i : Q.B) : f i v = 1 := by
    simp [f,v,map_sum,chamberRayPair5]
  let V := Submodule.span ℝ (↑C : Set (Q.B →₀ ℝ))
  have inside (a) (ha : rootChamber4 Q.cs Q.chi w a) : a ∈ V := by
    obtain ⟨c,_,he⟩ := hw a ha
    rw [←he]
    exact V.sum_mem (fun j hj => V.smul_mem _ (Submodule.subset_span hj))
  have hv' : v ∈ V := inside _ (fun i => by change 0 ≤ f i v; rw [hv]; norm_num)
  apply top_unique
  intro a _
  obtain ⟨n,_,hh⟩ := shiftC17 (fun _ : Q.B => (-1:ℝ)) (fun j => -(f j a))
  have hpos : n • v + a ∈ V := by
    apply inside
    intro j
    change 0 ≤ f j (n • v + a)
    rw [map_add,map_smul,smul_eq_mul,hv,mul_one]
    have hN : ¬ 0 ≤ n*(-1) + -(f j a) := fun h => (by linarith [hh j h] : False)
    linarith
  simpa only [add_sub_cancel_left] using V.sub_mem hpos (V.smul_mem n hv')

theorem finiteSpanSum5 {V : Type} [AddCommGroup V] [Module ℝ V] (S : Finset V)
    {x : V} (hx : x ∈ Submodule.span ℝ (↑S : Set V)) :
    ∃ c : V → ℝ, ∑ j ∈ S, c j • j = x := by
  classical
  induction hx using Submodule.span_induction with
  | mem a ha =>
    refine ⟨fun j => if j=a then 1 else 0,?_⟩
    simp [ite_smul,show a ∈ S from ha]
  | zero => exact ⟨fun _ => 0,by simp⟩
  | add a b _ _ ia ib =>
    obtain ⟨c,hc⟩ := ia
    obtain ⟨d,hd⟩ := ib
    exact ⟨fun j => c j + d j,by simp only [add_smul,Finset.sum_add_distrib,hc,hd]⟩
  | smul k a _ ia =>
    obtain ⟨c,hc⟩ := ia
    exact ⟨fun j => k*c j,by simp only [mul_smul,← Finset.smul_sum,hc]⟩

theorem exchangeSigned5 (Q : CoxFactor) (C D : Finset (Q.B →₀ ℝ))
    (hC : C ∈ gammaC Q.chi) (hD : D ∈ gammaC Q.chi)
    (hmC : ∀ E ∈ gammaC Q.chi, C ⊆ E → E = C) (_hmD : ∀ E ∈ gammaC Q.chi, D ⊆ E → E = D)
    (a : Q.B →₀ ℝ) (ha : a ∈ C) (b : Q.B →₀ ℝ) (hb : b ∈ D) (hab : a ≠ b) (hW : C.erase a = D.erase b) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∃ v : (Q.B →₀ ℝ) → ℝ,
      A • a + B • b = ∑ c ∈ C.erase a, v c • c := by
  classical
  have hs := maximalClusterSpan5 Q C hC hmC
  obtain ⟨v,hv⟩ := finiteSpanSum5 C (x:=b) (hs ▸ Submodule.mem_top)
  have hv' : v a • a + ∑ c ∈ C.erase a, v c • c = b := (Finset.add_sum_erase C _ ha).trans hv
  suffices h : v a < 0 by
    refine ⟨-(v a),1,neg_pos.mpr h,zero_lt_one,v,?_⟩
    rw [one_smul,neg_smul,←hv',neg_add_cancel_left]
  by_contra! ht
  let g (c) := 1 + |v c|
  let y := b + ∑ c ∈ C.erase a, g c • c
  have H (c) : 0 < g c := by dsimp [g]; linarith [abs_nonneg (v c)]
  have yD : RootRelint3 D y := by
    refine ⟨fun c => if c=b then 1 else g c,fun c _ => ?_,?_⟩
    · change 0 < (if c=b then (1:ℝ) else g c)
      split <;> first | exact zero_lt_one | exact H _
    rw [← Finset.add_sum_erase D _ hb]
    change (if b=b then (1:ℝ) else g b) • b + _ = _
    rw [if_pos rfl,one_smul]
    unfold y
    rw [hW]
    congr 1
    exact Finset.sum_congr rfl fun c hc => by simp only [if_neg (Finset.mem_erase.mp hc).1]
  have yC : nnRootCone3 C y := by
    refine ⟨fun c => if c=a then v a else v c + g c,fun c _ => ?_,?_⟩
    · change 0 ≤ (if c=a then v a else v c + g c)
      split
      · exact ht
      · dsimp [g]; linarith [neg_abs_le (v c)]
    rw [←Finset.add_sum_erase C _ ha]
    change (if a=a then v a else v a+g a) • a + _ = _
    rw [if_pos rfl]
    unfold y
    rw [←hv',add_assoc,← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun c hc => by simp only [if_neg (Finset.mem_erase.mp hc).1,add_smul]
  have hh := support_subset_of_cone3 Q hC hD yD yC hb
  have hbW : b ∈ C.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab,hh⟩
  rw [hW] at hbW
  exact (Finset.mem_erase.mp hbW).1 rfl

end SignedExchangeLinear5

section ClusterWallNormals5

theorem root_or_neg_pos5 (Q : CoxFactor) {r : Q.B →₀ ℝ} (h : r ∈ roots Q.cs) :
    r ∈ positiveRoots Q.cs ∨ -r ∈ positiveRoots Q.cs := by
  rcases (F8.root_nonneg_or_nonpos Q.cs r h).1 with hp | hn
  · exact Or.inl ⟨h,hp⟩
  · exact Or.inr ⟨(F8.neg_mem_roots_iff Q.cs r).2 h,fun i => neg_nonneg.mpr (hn i)⟩

theorem smallCarrierOnMirror5 (Q : CoxFactor) {S : Finset (Q.B →₀ ℝ)} (hS : S ∈ gammaC Q.chi)
    (hcard : S.card < Fintype.card Q.B) {y} (hy : RootRelint3 S y) :
    ∃ r ∈ positiveRoots Q.cs, form4 Q r (lam Q y) = 0 := by
  classical
  by_contra! hreg
  obtain ⟨w,hw⟩ := chamber_cover_c17 Q.cs Q.chi y
  obtain ⟨C,⟨hC,hW⟩,_⟩ := unique_chamber_cluster4 Q w
  let f := chamberPair5 Q w
  have hpos (i : Q.B) : 0 < f i y := by
    apply lt_of_le_of_ne (hw i)
    intro he
    let r := grp Q w (simpleRoot i)
    have hr : r ∈ roots Q.cs := ⟨w,i,rfl⟩
    rcases root_or_neg_pos5 Q hr with hp|hn
    · exact hreg r hp he.symm
    · exact hreg (-r) hn (by
        change form4 Q (-r) (lam Q y) = 0
        rw [map_neg,LinearMap.neg_apply]
        exact neg_eq_zero.mpr he.symm)
  let b := ∑ a ∈ C, a
  obtain ⟨n,hn,hshift⟩ := shiftC17 (fun i => -(f i y)) (fun i => f i b)
  have inside : rootChamber4 Q.cs Q.chi w (n • y - b) := by
    intro i
    change 0 ≤ f i (n • y - b)
    rw [map_sub,map_smul,smul_eq_mul]
    have hs : ¬ 0 ≤ n*(-f i y) + f i b :=
      fun h => (not_le_of_gt (hpos i)) (neg_nonneg.mp (hshift i h))
    linarith
  obtain ⟨v,hv,he⟩ := hW _ inside
  have hposC : RootRelint3 C (n • y) := by
    refine ⟨fun a => v a+1,fun a ha => by linarith [hv a ha],?_⟩
    simp only [add_smul,one_smul,Finset.sum_add_distrib,he]
    exact sub_add_cancel _ _
  have hnS : nnRootCone3 S (n • y) := by
    obtain ⟨p,hp,he⟩ := hy
    refine ⟨fun a => n*p a,fun a ha => (mul_pos hn (hp a ha)).le,?_⟩
    rw [←he,Finset.smul_sum]
    simp only [smul_smul]
  have hsub := support_subset_of_cone3 Q hS hC hposC hnS
  have hle := Finset.card_le_card hsub
  rw [chamberClusterCard5 Q hC w hW] at hle
  omega

theorem wallNormal5 (Q : CoxFactor) (S : Finset (Q.B →₀ ℝ)) (hS : S ∈ gammaC Q.chi)
    (hcard : S.card + 1 = Fintype.card Q.B) :
    ∃ r ∈ positiveRoots Q.cs, ∀ a ∈ S, form4 Q r (lam Q a) = 0 := by
  classical
  have finpos : (positiveRoots Q.cs).Finite := (F26.Glue.positiveRoots_finite Q.cs).subset (fun _ h => h)
  let P := finpos.toFinset
  let C : Set (Q.B →₀ ℝ) := {x | RootRelint3 S x}
  let f (r : Q.B →₀ ℝ) := (form4 Q r).comp (lamLin4 Q)
  let y := ∑ a ∈ S, a
  have hbase : y ∈ C := ⟨fun _ => 1,fun _ _ => zero_lt_one,by simp [y]⟩
  have hstep (x) (hx : x ∈ C) (z) (hz : z ∈ C) (n : ℕ) (hn : 0 < n) :
      x + (n : ℝ) • z ∈ C := by
    obtain ⟨a,ha,ea⟩ := hx
    obtain ⟨b,hb,eb⟩ := hz
    refine ⟨fun t => a t + n*b t,fun t ht => add_pos (ha t ht) (mul_pos (by exact_mod_cast hn) (hb t ht)),?_⟩
    simp only [add_smul,mul_smul,Finset.sum_add_distrib,← Finset.smul_sum,ea,eb]
  have cover (x) (hx : x ∈ C) : ∃ r ∈ P, x ∈ LinearMap.ker (f r) := by
    obtain ⟨r,hr,he⟩ := smallCarrierOnMirror5 Q hS (by omega) hx
    exact ⟨r,by simpa [P] using hr,he⟩
  obtain ⟨r,hr,h⟩ := cone_subspace_cover C ⟨y,hbase⟩ hstep P (fun r => LinearMap.ker (f r)) cover
  refine ⟨r,by simpa [P] using hr,?_⟩
  intro a ha
  have hinc : y+a ∈ C := by
    refine ⟨fun t => 1 + (if t = a then 1 else 0),fun t _ => ?_,?_⟩
    · change 0 < 1 + (if t=a then (1:ℝ) else 0)
      split <;> norm_num
    simp [add_smul,Finset.sum_add_distrib,ite_smul,ha,y]
  have H : f r (y+a) = 0 := h hinc
  have hy : f r y = 0 := h hbase
  rwa [map_add,hy,zero_add] at H

end ClusterWallNormals5

section QuotientFaces5

theorem ray_in_face_mod5 (Q : CoxFactor) {S X : Finset (Q.B →₀ ℝ)} {z : Q.B →₀ ℝ}
    (hX : X ∈ gammaC Q.chi) (hs : S ⊆ X) (hz : insert z S ∈ gammaC Q.chi) (hzS : z ∉ S)
    {y : Q.B →₀ ℝ} (hy : nnRootCone3 X y)
    (hmod : z-y ∈ Submodule.span ℝ (↑S : Set (Q.B →₀ ℝ))) : z ∈ X := by
  classical
  have expr (v : Q.B →₀ ℝ) (hv : v ∈ Submodule.span ℝ (↑S : Set (Q.B →₀ ℝ))) :
      ∃ c : (Q.B →₀ ℝ) → ℝ, ∑ a ∈ S, c a • a = v := by
    induction hv using Submodule.span_induction with
    | mem w hw =>
      refine ⟨fun a => if a = w then 1 else 0,?_⟩
      change w ∈ S at hw
      simp [ite_smul,hw]
    | zero => exact ⟨fun _ => 0,by simp⟩
    | add a b _ _ ia ib =>
      obtain ⟨c,hc⟩ := ia
      obtain ⟨d,hd⟩ := ib
      exact ⟨fun i => c i + d i,by simp [add_smul,Finset.sum_add_distrib,hc,hd]⟩
    | smul k a _ ia =>
      obtain ⟨c,hc⟩ := ia
      refine ⟨fun i => k*c i,?_⟩
      rw [←hc,Finset.smul_sum]
      simp [smul_smul]
  obtain ⟨c,hc⟩ := expr _ hmod
  let p (a : Q.B →₀ ℝ) := 1 + |c a|
  have pos (a) : 0 < p a := by dsimp [p]; linarith [abs_nonneg (c a)]
  let v := z + ∑ a ∈ S, p a • a
  have hrel : RootRelint3 (insert z S) v := by
    refine ⟨fun a => if a=z then 1 else p a,?_,?_⟩
    · intro a _; by_cases h : a=z <;> simp [h,pos]
    · rw [Finset.sum_insert hzS]
      change (if z=z then (1:ℝ) else p z) • z + _ = _
      rw [if_pos rfl,one_smul]
      apply congrArg (z+·)
      apply Finset.sum_congr rfl
      intro a ha
      simp only [if_neg (show a ≠ z from fun he => hzS (he ▸ ha))]
  have hz' : v = y + ∑ a ∈ S, (p a + c a) • a := by
    dsimp only [v]
    simp only [add_smul,Finset.sum_add_distrib,hc]
    abel
  have htail : nnRootCone3 X (∑ a ∈ S, (p a + c a) • a) := by
    apply nnRootCone3_sum X S id
    · intro a _; dsimp [p]; linarith [neg_abs_le (c a)]
    · exact fun i hi => nnRootCone3_mem (hs hi)
  have hcone : nnRootCone3 X v := by
    obtain ⟨a,ha,ea⟩ := hy
    obtain ⟨b,hb,eb⟩ := htail
    exact ⟨fun i => a i + b i,fun i hi => add_nonneg (ha i hi) (hb i hi),
      by simp only [add_smul,Finset.sum_add_distrib,ea,eb,hz']⟩
  exact support_subset_of_cone3 Q hX hz hrel hcone (Finset.mem_insert_self _ _)

end QuotientFaces5

theorem conePair5 (Q : CoxFactor) {X : Finset (Q.B →₀ ℝ)} {x y : Q.B →₀ ℝ}
    (hx : x ∈ X) (hy : y ∈ X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    nnRootCone3 X (a • x + b • y) := by
  classical
  obtain ⟨u,hu,he⟩ := @nnRootCone3_mem Q.B X x hx
  obtain ⟨v,hv,hf⟩ := @nnRootCone3_mem Q.B X y hy
  refine ⟨fun z => a*u z + b*v z, fun z hz => add_nonneg (mul_nonneg ha (hu z hz)) (mul_nonneg hb (hv z hz)),?_⟩
  simp only [add_smul,mul_smul,Finset.sum_add_distrib,←Finset.smul_sum,he,hf]

theorem signRayCount5 (Q : CoxFactor) (S : Finset (Q.B →₀ ℝ)) (a b c : Q.B →₀ ℝ)
    (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S)
    (hC : insert a (insert c S) ∈ gammaC Q.chi) (hD : insert b (insert c S) ∈ gammaC Q.chi)
    (hZ : ∀ z : Q.B →₀ ℝ, ∃ x y : ℝ, z-(x • a+y • c) ∈ Submodule.span ℝ (↑S : Set (Q.B →₀ ℝ)))
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (s t : ℝ) (hs : 0<s) (ht : 0<t)
    (hbz : b - ((-s) • a + (-t) • c) ∈ Submodule.span ℝ (↑S : Set (Q.B →₀ ℝ)))
    (wall : ∀ z, z∉S → insert z S ∈ gammaC Q.chi → ∃ r ∈ positiveRoots Q.cs,
      (∀ w∈S, form4 Q r (lam Q w)=0) ∧ form4 Q r (lam Q z)=0) :
    ((aPos Q.cs).filter (fun z => z ∉ S ∧ insert z S ∈ gammaC Q.chi)).card ≤
      {r | r ∈ positiveRoots Q.cs ∧ ∀ w ∈ S, form4 Q r (lam Q w)=0}.ncard + 1 := by
  classical
  let P := Submodule.span ℝ (↑S : Set (Q.B →₀ ℝ))
  let q := P.mkQ
  have qeq (z y : Q.B →₀ ℝ) : q z=q y ↔ z-y∈P := by
    rw [←sub_eq_zero,←map_sub]
    exact Submodule.Quotient.mk_eq_zero _
  have B : q b = (-s) • q a + (-t) • q c := by
    simpa only [map_add,map_smul] using (qeq b _).2 hbz
  have all (z : Q.B →₀ ℝ) : ∃ x y : ℝ, q z=x • q a+y • q c ∧
      (z=a → x=1 ∧ y=0) ∧ (z=b → x= -s ∧ y= -t) := by
    by_cases za : z=a
    · subst z; exact ⟨1,0,by simp,fun _ => ⟨rfl,rfl⟩,fun h => (ab h).elim⟩
    by_cases zb : z=b
    · subst z; exact ⟨-s,-t,B,fun h => (ab h.symm).elim,fun _ => ⟨rfl,rfl⟩⟩
    obtain ⟨x,y,hxy⟩ := hZ z
    exact ⟨x,y,by simpa only [map_add,map_smul] using (qeq z _).2 hxy,fun h => (za h).elim,fun h => (zb h).elim⟩
  choose x y H using all
  let f (z : Q.B →₀ ℝ) := t*x z-2*s*y z
  have fa : 0<f a := by simp [f,((H a).2.1 rfl).1,((H a).2.1 rfl).2,ht]
  have fb : 0<f b := by
    simp only [f,((H b).2.2 rfl).1,((H b).2.2 rfl).2]
    nlinarith [mul_pos hs ht]
  let V := (aPos Q.cs).filter (fun z => z∉S ∧ insert z S ∈ gammaC Q.chi)
  let V' := V.erase c
  have specs (z : ↥V') : z.val ≠ c ∧ z.val∉S ∧ insert z.val S ∈ gammaC Q.chi :=
    ⟨(Finset.mem_erase.mp z.property).1,(Finset.mem_filter.mp (Finset.mem_erase.mp z.property).2).2⟩
  have fpos (z : ↥V') : 0<f z.val := by
    obtain ⟨zc,zS,zi⟩ := specs z
    by_contra! bad
    change t*x z.val - 2*s*y z.val ≤ 0 at bad
    by_cases h : 0 ≤ x z.val
    · have hy : 0 ≤ y z.val := by
        by_contra! n
        nlinarith [mul_nonneg ht.le h,mul_neg_of_pos_of_neg hs n]
      have zz := ray_in_face_mod5 Q hC (fun _ hw => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
        zi zS (conePair5 Q (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) h hy)
        ((qeq _ _).1 (by simpa only [map_add,map_smul] using (H z.val).1))
      rcases Finset.mem_insert.mp zz with he|hh
      · exact bad.not_gt (he ▸ fa)
      · rcases Finset.mem_insert.mp hh with he|hh
        · exact zc he
        · exact zS hh
    · let m := -(x z.val)/s
      have mpos : 0 ≤ m := div_nonneg (by linarith) hs.le
      have mx : m*s= -(x z.val) := by dsimp [m]; field_simp
      have npos : 0 ≤ y z.val + m*t := by
        by_contra! k
        nlinarith [mul_neg_of_pos_of_neg hs k, mul_pos_of_neg_of_neg (lt_of_not_ge h) (neg_lt_zero.mpr ht),
          congrArg (fun v : ℝ => v*t) mx]
      have zz := ray_in_face_mod5 Q hD (fun _ hw => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
        zi zS (conePair5 Q (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) mpos npos)
        ((qeq _ _).1 (by
          have m1 : m*(-s)=x z.val := by rw [mul_neg,mx,neg_neg]
          have m2 : m*(-t)+(y z.val+m*t) = y z.val := by ring
          calc
            q z.val = x z.val • q a + y z.val • q c := (H z.val).1
            _ = q (m • b + (y z.val + m*t) • c) := by
              simp only [map_add,map_smul,B,smul_add,smul_smul,add_assoc,←add_smul,m1,m2]))
      rcases Finset.mem_insert.mp zz with he|hh
      · exact bad.not_gt (he ▸ fb)
      · rcases Finset.mem_insert.mp hh with he|hh
        · exact zc he
        · exact zS hh
  let R : Set (Q.B →₀ ℝ) := {r | r ∈ positiveRoots Q.cs ∧ ∀ w∈S, form4 Q r (lam Q w)=0}
  have finR : R.Finite := (F26.Glue.positiveRoots_finite Q.cs).subset (fun _ h => h.1)
  letI := finR.fintype
  have roots (z : ↥V') : ∃ r : R, form4 Q r.val (lam Q z.val)=0 := by
    obtain ⟨r,hr,hS,hz⟩ := wall z.val (specs z).2.1 (specs z).2.2
    exact ⟨⟨r,hr,hS⟩,hz⟩
  choose r hr using roots
  have inj : Function.Injective r := by
    intro z w he
    let F := (form4 Q (r z).val).comp (lamLin4 Q)
    have hFS : P ≤ LinearMap.ker F := Submodule.span_le.mpr (fun w hw => (r z).property.2 w hw)
    have val (i : Q.B →₀ ℝ) : F i = x i * F a + y i * F c := by
      have hi := (qeq i _).1 (show q i=q (x i • a+y i • c) by simpa only [map_add,map_smul] using (H i).1)
      have hi' : F (i-(x i • a+y i • c))=0 := hFS hi
      simpa only [map_sub,sub_eq_zero,map_add,map_smul,smul_eq_mul] using hi'
    have hn : F a ≠ 0 ∨ F c ≠ 0 := by
      by_contra! hh
      have hz (i : Q.B →₀ ℝ) : F i=0 := by rw [val,hh.1,hh.2]; ring
      apply F16.Glue.root_ne_zero Q.cs (r z).property.1.1
      ext j
      have hj := hz (simpleRoot j)
      change form4 Q (r z).val (lam Q (simpleRoot j))=0 at hj
      rw [anchor_pair_sum4] at hj
      simp only [simpleRoot,Finsupp.single_apply] at hj
      rw [Finset.sum_eq_single j] at hj
      · cases hj' : Q.chi.colour j <;> simp [hj'] at hj <;> simpa using hj
      · intro i _ hij
        simp [Ne.symm hij]
      · simp
    have z0 : x z.val*F a+y z.val*F c=0 := (val _).symm.trans (hr z)
    have w0 : x w.val*F a+y w.val*F c=0 := (val _).symm.trans (by change form4 Q (r z).val (lam Q w.val)=0; rw [he]; exact hr w)
    have det : x z.val*y w.val-x w.val*y z.val=0 := by
      rcases hn with ha' | hc'
      · apply (mul_eq_zero.mp (show (x z.val*y w.val-x w.val*y z.val)*F a=0 by
          linear_combination (y w.val)*z0 - (y z.val)*w0)).resolve_right ha'
      · apply (mul_eq_zero.mp (show (x z.val*y w.val-x w.val*y z.val)*F c=0 by
          linear_combination (x z.val)*w0 - (x w.val)*z0)).resolve_right hc'
    let k := f z.val / f w.val
    have kp : 0 ≤ k := div_nonneg (fpos z).le (fpos w).le
    have kx : k*x w.val=x z.val := by
      dsimp [k]
      field_simp [(fpos w).ne']
      dsimp [f]
      linear_combination 2*s*det
    have ky : k*y w.val=y z.val := by
      dsimp [k]
      field_simp [(fpos w).ne']
      dsimp [f]
      linear_combination t*det
    have hm := (qeq z.val (k • w.val)).1 (by
      rw [map_smul,(H z.val).1,(H w.val).1,smul_add,smul_smul,smul_smul,kx,ky])
    have hz := ray_in_face_mod5 Q (specs w).2.2 (Finset.subset_insert _ _)
      (specs z).2.2 (specs z).2.1 (by
        have h := conePair5 Q (X:=insert w.val S) (Finset.mem_insert_self w.val S) (Finset.mem_insert_self w.val S) kp (le_refl (0:ℝ))
        simpa only [zero_smul,add_zero] using h) hm
    exact Subtype.ext ((Finset.mem_insert.mp hz).resolve_right (specs z).2.1)
  let g (z : ↥V') : ↥finR.toFinset := ⟨(r z).val, finR.mem_toFinset.mpr (r z).property⟩
  have ginj : Function.Injective g := fun _ _ he => inj (Subtype.ext (congrArg (fun v : ↥finR.toFinset => v.val) he))
  have card := Fintype.card_le_of_injective g ginj
  rw [Fintype.card_coe,Fintype.card_coe,← Set.ncard_eq_toFinset_card R finR] at card
  change V.card ≤ R.ncard+1
  have bound : V.card ≤ V'.card + 1 := by
    dsimp only [V']
    by_cases h : c∈V
    · rw [Finset.card_erase_of_mem h]; omega
    · rw [Finset.erase_eq_of_notMem h]; omega
  omega

theorem exchangePositiveOfCount5
    (count : ∀ (Q : CoxFactor) (S : Finset (Q.B →₀ ℝ)), S ∈ gammaC Q.chi → S.card+2=Fintype.card Q.B →
      {r | r ∈ positiveRoots Q.cs ∧ ∀ w∈S, form4 Q r (lam Q w)=0}.ncard+2 ≤
      ((aPos Q.cs).filter (fun z => z ∉ S ∧ insert z S ∈ gammaC Q.chi)).card) :
    ChamberExchangePositive5 := by
  classical
  intro Q C D hC hD hmC hmD a ha b hb ab he
  obtain ⟨A,B,hA,hB,v,rel⟩ := exchangeSigned5 Q C D hC hD hmC hmD a ha b hb ab he
  refine ⟨A,B,hA,hB,v,?_,rel⟩
  let W := C.erase a
  intro c hc
  change c∈W at hc
  by_contra! neg
  let S := W.erase c
  let P := Submodule.span ℝ (↑S : Set (Q.B →₀ ℝ))
  have as' : a∉S := fun h => Finset.notMem_erase _ _ (Finset.mem_erase.mp h).2
  have bw : b ∉ W := by dsimp [W]; rw [he]; exact Finset.notMem_erase _ _
  have bs : b∉S := fun h => bw (Finset.mem_erase.mp h).2
  have cs : c∉S := Finset.notMem_erase _ _
  have ac : a ≠ c := (Finset.mem_erase.mp hc).1.symm
  have bc : b ≠ c := fun e => bw (e ▸ hc)
  have eqW : insert c S = W := Finset.insert_erase hc
  have eqC : insert a (insert c S) = C := by rw [eqW]; exact Finset.insert_erase ha
  have eqD : insert b (insert c S) = D := by rw [eqW,show W=D.erase b from he]; exact Finset.insert_erase hb
  have hs : S∈gammaC Q.chi := gamma_sub4 ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hC
  have hcard : S.card + 2=Fintype.card Q.B := by
    rw [←maximalClusterCard5 Q C hC hmC]
    have h₁ := Finset.card_erase_of_mem hc
    have h₂ := Finset.card_erase_of_mem ha
    have hn := Finset.card_pos.mpr (show W.Nonempty from ⟨c,hc⟩)
    have hN := Finset.card_pos.mpr (show C.Nonempty from ⟨a,ha⟩)
    change S.card=W.card-1 at h₁
    change W.card=C.card-1 at h₂
    omega
  have inS (d : (Q.B →₀ ℝ) → ℝ) : ∑ w ∈ S,d w • w ∈ P :=
    P.sum_mem (fun w hw => P.smul_mem _ (Submodule.subset_span hw))
  have span (z : Q.B →₀ ℝ) : ∃ u w : ℝ, z-(u•a+w•c)∈P := by
    obtain ⟨d,hd⟩ := finiteSpanSum5 C (x:=z) ((maximalClusterSpan5 Q C hC hmC) ▸ Submodule.mem_top)
    have e₁ := Finset.add_sum_erase C (fun x => d x • x) ha
    have e₂ := Finset.add_sum_erase W (fun x => d x • x) hc
    change d a • a + ∑ x ∈ W,d x • x = _ at e₁
    change d c • c + ∑ x ∈ S,d x • x = _ at e₂
    rw [←e₁,←e₂] at hd
    refine ⟨d a,d c,?_⟩
    rw [show z-(d a • a+d c • c)=∑ x∈S,d x • x by rw [←hd]; abel]
    exact inS d
  let s := A/B
  let t := -(v c)/B
  have spos : 0<s := div_pos hA hB
  have tpos : 0<t := div_pos (neg_pos.mpr neg) hB
  have hbmod : b-((-s)•a+(-t)•c)∈P := by
    have se : B*(-s) = -A := by dsimp [s]; field_simp
    have te : B*(-t) = v c := by dsimp [t]; field_simp
    have e₂ := Finset.add_sum_erase W (fun x => v x • x) hc
    change v c • c + ∑ x ∈ S,v x • x = _ at e₂
    change A • a + B • b = ∑ x ∈ W,v x • x at rel
    rw [←e₂] at rel
    have heq : B • (b-((-s)•a+(-t)•c)) = ∑ x∈S,v x • x := by
      rw [smul_sub,smul_add,smul_smul,smul_smul,se,te]
      linear_combination (norm := module) rel
    have H := P.smul_mem B⁻¹ (heq ▸ inS v)
    simpa only [smul_smul,inv_mul_cancel₀ hB.ne',one_smul] using H
  have bound := signRayCount5 Q S a b c as' bs cs (eqC ▸ hC) (eqD ▸ hD) span ab ac bc s t spos tpos hbmod
    (fun z hz hi => by
      obtain ⟨r,hr,hhh⟩ := wallNormal5 Q (insert z S) hi (by rw [Finset.card_insert_of_notMem hz]; omega)
      exact ⟨r,hr,fun w hw => hhh _ (Finset.mem_insert_of_mem hw),hhh _ (Finset.mem_insert_self _ _)⟩)
  have opp := count Q S hs hcard
  omega

section GenericHalves5

variable {B G : Type} [Fintype B] [Group G] [Finite G] {M : CoxeterMatrix B}

variable (cs : CoxeterSystem M G) (χ : Bicolouring cs)

theorem SrMem5 {a : B →₀ ℝ} (ha : a ∈ aPos cs) : Sphi χ a ∈ aPos cs := by
  obtain ⟨b,hb,e⟩ := (F44.Bridge.rphi_bijOn cs χ).surjOn ha
  exact e ▸ F44.Bridge.srphi_mem_aPos cs χ hb

theorem rotateBack5 {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    Rphi χ (Sphi χ (Rphi χ a)) = Sphi χ a := by
  have h := congrArg (Sphi χ) (F44.Bridge.srphi_srphi cs χ ha)
  simpa only [F44.Bridge.sphi_sphi cs χ ((F44.Bridge.rphi_bijOn cs χ).mapsTo
    (F44.Bridge.srphi_mem_aPos cs χ ha))] using h

theorem undoHalf5 {a : B →₀ ℝ} (ha : a ∈ aPos cs) (k : ℕ) :
    (Rphi χ)^[k] (Sphi χ ((Rphi χ)^[k] a)) = Sphi χ a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc
      _ = (Rphi χ)^[k] (Rphi χ (Sphi χ ((Rphi χ)^[k+1] a))) := Function.iterate_succ_apply _ _ _
      _ = (Rphi χ)^[k] (Sphi χ ((Rphi χ)^[k] a)) := by
        rw [Function.iterate_succ_apply',rotateBack5 cs χ ((F44.Bridge.rphi_bijOn cs χ).mapsTo.iterate k ha)]
      _ = _ := ih

theorem rotateCompat5 {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (k : ℕ) :
    Compat χ ((Rphi χ)^[k] a) ((Rphi χ)^[k] b) ↔ Compat χ a b := by
  have hm := (F44.Bridge.rphi_bijOn cs χ).mapsTo.iterate k
  obtain ⟨n,i,hi⟩ := (F49.rot_neg cs χ).1 _ (hm ha)
  have hj : (Rphi χ)^[n+k] a = -simpleRoot i := by rwa [Function.iterate_add_apply]
  rw [((F49.compat_c1 cs χ).2 _ (hm ha) _ (hm hb) n i hi),
      ((F49.compat_c1 cs χ).2 a ha b hb (n+k) i hj),Function.iterate_add_apply]

theorem whiteCoordS5 (j : B) (hj : χ.colour j = false) (b : B →₀ ℝ) :
    Sphi χ b j = b j := by
  classical
  rw [Sphi]; split
  · rfl
  split
  · rename_i h
    obtain ⟨k,hk,h|h⟩ := h <;> subst b <;>
      have hne : k ≠ j := fun he => by simp [he,hj] at hk
    all_goals simp [simpleRoot,Finsupp.single_apply,hne]
  exact basis3BlackCoord cs χ _ hj

theorem srNeg5 {k : B} (hk : χ.colour k = true) :
    Sphi χ (Rphi χ (-simpleRoot k)) = -simpleRoot k := by
  classical
  have h1 : ¬ ∃ i, χ.colour i = false ∧ (-simpleRoot k : B →₀ ℝ) = simpleRoot i := by
    rintro ⟨i,hi,h⟩
    have hne : i ≠ k := fun he => by simp [he,hk] at hi
    have he := congrArg (fun z : B →₀ ℝ => z k) h
    simp [simpleRoot,Finsupp.single_apply,hne] at he
  rw [Rphi,if_neg h1,if_pos ⟨k,hk,rfl⟩,neg_neg,F44.Vert.sphi_black_pos χ hk]

theorem blackCoordSR5 (j : B) (hj : χ.colour j = true) (b : B →₀ ℝ) (hb : b ∈ aPos cs) :
    Sphi χ (Rphi χ b) j = b j := by
  classical
  by_cases h : ∃ k, χ.colour k = true ∧ b = -simpleRoot k
  · obtain ⟨k,hk,rfl⟩ := h; rw [srNeg5 cs χ hk]
  rw [F44.Vert.srphi_other cs χ hb h,F44.Bridge.prod_apply,Finsupp.sub_apply,Finsupp.finsetSum_apply]
  have hz : ∀ k ∈ Finset.univ.filter (fun k => χ.colour k = false), k ≠ j := by
    rintro k hk rfl; simp [hj] at hk
  rw [Finset.sum_eq_zero]
  · simp
  · intro k hk; simp [simpleRoot,Finsupp.single_apply,hz k hk]

theorem negHalfCompat5 (i : B) (b : B →₀ ℝ) (hb : b ∈ aPos cs) :
    Compat χ (Sphi χ (-simpleRoot i)) (Sphi χ b) ↔ Compat χ (-simpleRoot i) b := by
  have hi := F44.Vert.neg_simpleRoot_mem_aPos cs i
  have base := (F49.compat_c1 cs χ).2 _ hi _ hb 0 i rfl
  cases he : χ.colour i with
  | false =>
    rw [F44.Vert.sphi_white χ he,base,((F49.compat_c1 cs χ).2 _ hi _ (SrMem5 cs χ hb) 0 i rfl)]
    exact Iff.of_eq (congrArg (· = 0) (whiteCoordS5 cs χ i he b))
  | true =>
    have hc := rotateCompat5 cs χ (F44.Bridge.srphi_mem_aPos cs χ hi) (F44.Bridge.srphi_mem_aPos cs χ hb) 1
    simp only [Function.iterate_one,rotateBack5 cs χ hi,rotateBack5 cs χ hb] at hc
    rw [hc,srNeg5 cs χ he,((F49.compat_c1 cs χ).2 _ hi _ (F44.Bridge.srphi_mem_aPos cs χ hb) 0 i rfl),base]
    exact Iff.of_eq (congrArg (· = 0) (blackCoordSR5 cs χ i he b hb))

theorem sCompat5 {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    Compat χ (Sphi χ a) (Sphi χ b) ↔ Compat χ a b := by
  obtain ⟨k,i,hi⟩ := (F49.rot_neg cs χ).1 a ha
  have hr := (F44.Bridge.rphi_bijOn cs χ).mapsTo.iterate k
  have hh := rotateCompat5 cs χ (SrMem5 cs χ (hr ha)) (SrMem5 cs χ (hr hb)) k
  rw [undoHalf5 cs χ ha,undoHalf5 cs χ hb] at hh
  have H := rotateCompat5 cs χ ha hb k
  rw [hh,←H,hi]
  exact negHalfCompat5 cs χ i _ (hr hb)

theorem halfAut5 (F : Refl) :
    Set.BijOn (fun a => (Fx χ F ⟨a,0⟩).root) (↑(aPos cs) : Set (B →₀ ℝ)) ↑(aPos cs) ∧
    ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, Compat χ ((Fx χ F ⟨a,0⟩).root) ((Fx χ F ⟨b,0⟩).root) ↔ Compat χ a b := by
  have invol {f : (B →₀ ℝ) → B →₀ ℝ} (hm : ∀ a ∈ aPos cs, f a ∈ aPos cs)
      (hi : ∀ a ∈ aPos cs, f (f a) = a) : Set.BijOn f (↑(aPos cs) : Set _) ↑(aPos cs) :=
    ⟨fun _ ha => hm _ ha,fun a ha b hb e => (hi a ha).symm.trans ((congrArg f e).trans (hi b hb)),
      fun b hb => ⟨f b,hm _ hb,hi _ hb⟩⟩
  cases F with
  | S =>
    exact ⟨invol (fun _ => SrMem5 cs χ) (fun _ => F44.Bridge.sphi_sphi cs χ),fun _ ha _ hb => sCompat5 cs χ ha hb⟩
  | SR =>
    refine ⟨invol (fun _ => F44.Bridge.srphi_mem_aPos cs χ) (fun _ => F44.Bridge.srphi_srphi cs χ),?_⟩
    intro a ha b hb
    have h := rotateCompat5 cs χ ha hb 1
    exact (sCompat5 cs χ ((F44.Bridge.rphi_bijOn cs χ).mapsTo ha) ((F44.Bridge.rphi_bijOn cs χ).mapsTo hb)).trans (by simpa using h)

end GenericHalves5

section RootLinkCountDynamics5

open Classical

variable {B G : Type} [Fintype B] [Group G] [Finite G] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M G) (χ : Bicolouring cs)

noncomputable abbrev act5 := F16.CoxeterSystem.geometricRepresentation cs

noncomputable abbrev half5 (F : Refl) (a : B →₀ ℝ) := (Fx χ F ⟨a,0⟩).root

theorem simpleActCoord5 (d : Bool) (v : B →₀ ℝ) (i : B) :
    act5 cs (χ.prod d) v i = v i - (if χ.colour i = d then
      2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v else 0) := by
  classical
  rw [act5,F44.Bridge.prod_apply,Finsupp.sub_apply,Finsupp.finsetSum_apply]
  by_cases h : χ.colour i = d
  · rw [if_pos h,Finset.sum_eq_single_of_mem i (by simp [h])]
    · simp [Finsupp.smul_apply,F16.Glue.simpleRoot_apply_self]
    · intro j _ hj; simp [simpleRoot,Finsupp.single_apply,hj]
  · rw [if_neg h,Finset.sum_eq_zero]
    intro j hj
    have hh : j ≠ i := fun he => h (he ▸ (Finset.mem_filter.mp hj).2)
    simp [simpleRoot,Finsupp.single_apply,hh]

theorem sig5_simple_left (i : B) (a : B →₀ ℝ) :
    sig5 χ (simpleRoot i) a = if χ.colour i then a i/2 else -(a i/2) := by
  classical
  unfold sig5
  rw [Finset.sum_eq_single i]
  · simp [F16.Glue.simpleRoot_apply_self]
  · intro j _ hj; simp [simpleRoot,Finsupp.single_apply,hj.symm]
  · simp

theorem sig5_simple_right (r : B →₀ ℝ) (j : B) :
    sig5 χ r (simpleRoot j) = if χ.colour j then r j/2 else -(r j/2) := by
  classical
  unfold sig5
  rw [Finset.sum_eq_single j]
  · cases h : χ.colour j <;> simp [h,F16.Glue.simpleRoot_apply_self] <;> ring
  · intro i _ hi; simp [simpleRoot,Finsupp.single_apply,hi,hi.symm]
  · simp

theorem halfTranspose5 (d : Bool) (r a : B →₀ ℝ) :
    sig5 χ r (act5 cs (χ.prod d) a) = -sig5 χ (act5 cs (χ.prod (!d)) r) a := by
  classical
  have basis (i j : B) : sig5 χ (simpleRoot i) (act5 cs (χ.prod d) (simpleRoot j)) =
      -sig5 χ (act5 cs (χ.prod (!d)) (simpleRoot i)) (simpleRoot j) := by
    rw [sig5_simple_left,sig5_simple_right,simpleActCoord5,simpleActCoord5]
    by_cases h : i=j
    · subst j
      simp only [F16.Glue.simpleRoot_apply_self,F16.Glue.geometricForm_simpleRoot_self]
      cases d <;> cases hh : χ.colour i <;> norm_num
    · have hi : (simpleRoot i : B →₀ ℝ) j = 0 := by simp [simpleRoot,Finsupp.single_apply,h]
      have hj : (simpleRoot j : B →₀ ℝ) i = 0 := by simp [simpleRoot,Finsupp.single_apply,Ne.symm h]
      rw [hi,hj,F16.Glue.geometricForm_comm (simpleRoot j) (simpleRoot i)]
      by_cases hc : χ.colour i = χ.colour j
      · rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ h hc]
        cases d <;> cases h1 : χ.colour i <;> cases h2 : χ.colour j <;> norm_num
      · cases d <;> cases h1 : χ.colour i <;> cases h2 : χ.colour j <;> simp_all <;> ring
  have hb (i j : B) := basis i j
  simp only [sig5_weight] at hb ⊢
  change F16.CoxeterMatrix.geometricForm M r (wtLinC17 cs χ (act5 cs (χ.prod d) a)) =
    -F16.CoxeterMatrix.geometricForm M (act5 cs (χ.prod (!d)) r) (wtLinC17 cs χ a)
  conv_lhs => rw [←expandSimple4 r,←expandSimple4 a]
  conv_rhs => rw [←expandSimple4 r,←expandSimple4 a]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change _ = -(_ * (_ * _))
  simp only [wtLinC17,LinearMap.coe_mk,AddHom.coe_mk] at *
  linear_combination (r j * a i) * hb j i

theorem halfActs5 (F : Refl) {a : B →₀ ℝ} (h : a ∈ positiveRoots cs) :
    half5 cs χ F a = act5 cs (χ.prod (!(jColour F))) a := by
  have hp := (F44.Bridge.mem_aPos cs a).2 (Or.inl h)
  have hne (j : B) : a ≠ -simpleRoot j := by
    intro he; have hh := h.2 j; rw [he] at hh; norm_num [simpleRoot] at hh
  cases F with
  | S =>
    change Sphi χ a = _
    rw [F44.Bridge.sphi_eq_tau,F32.tauC,if_neg]
    · rfl
    · rintro ⟨k,_,he⟩; exact hne k he
  | SR =>
    exact F44.Vert.srphi_other cs χ hp (fun ⟨j,_,he⟩ => hne j he)

theorem rootNeg5 {r : B →₀ ℝ} (h : r ∈ roots cs) : -r ∈ roots cs := by
  obtain ⟨w,i,rfl⟩ := h
  refine ⟨w*cs.simple i,i,?_⟩
  rw [F16.Glue.geometricRepresentation_mul_apply,F16.Glue.geometricRepresentation_simple_apply,
    F16.Glue.geometricForm_simpleRoot_self,mul_one]
  simp [two_smul]

theorem halfAnn5 (F : Refl) {S : Finset (B →₀ ℝ)} (h : ∀ a ∈ S, a ∈ positiveRoots cs) :
    (ann5 cs χ S).ncard ≤ (ann5 cs χ (S.image (half5 cs χ F))).ncard := by
  classical
  let g := χ.prod (!(!(jColour F)))
  let t (r : B →₀ ℝ) := act5 cs g r
  let f (r : B →₀ ℝ) := if F8.IsNonneg (t r) then t r else -(t r)
  have tor (r : B →₀ ℝ) : t (t r) = r := by
    dsimp [t,g,act5]
    rw [←F16.Glue.geometricRepresentation_mul_apply,F44.Bridge.prod_mul_self]
    simp
  have hf : Set.MapsTo f (ann5 cs χ S) (ann5 cs χ (S.image (half5 cs χ F))) := by
    intro r hr
    have ht := F16.Glue.geometricRepresentation_mem_roots cs g hr.1.1
    have z (a) (ha : a ∈ S) : sig5 χ (t r) (half5 cs χ F a)=0 := by
      rw [halfActs5 cs χ _ (h _ ha),halfTranspose5]
      change -(sig5 χ (t (t r)) a) = 0
      rw [tor,hr.2 a ha,neg_zero]
    by_cases hh : F8.IsNonneg (t r)
    · exact ⟨by simpa only [f,if_pos hh] using (show t r ∈ positiveRoots cs from ⟨ht,hh⟩),by
        rintro _ hx; obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx; simpa [f,hh] using z a ha⟩
    · have hn := ((F8.root_nonneg_or_nonpos cs _ ht).1.resolve_left hh)
      refine ⟨⟨by simpa [f,hh] using rootNeg5 cs ht,?_⟩,?_⟩
      · intro i; simpa [f,hh] using hn i
      · intro b hb; obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
        simp only [f,if_neg hh,sig5_weight,map_neg,LinearMap.neg_apply,neg_eq_zero]
        simpa only [sig5_weight] using z a ha
  apply Set.ncard_le_ncard_of_injOn f hf _ ((F26.Glue.positiveRoots_finite cs).subset (fun _ h => h.1))
  intro r hr s hs he
  have no (u v : B →₀ ℝ) (hu : u ∈ positiveRoots cs) (hv : v ∈ positiveRoots cs) (e : t u = -(t v)) : False := by
    have hh := congrArg t e
    change t (t u) = act5 cs g (-(t v)) at hh
    rw [map_neg,show act5 cs g (t v) = v from tor v,tor] at hh
    apply F16.Glue.root_ne_zero cs hu.1
    ext i
    have hi := congrArg (fun x : B →₀ ℝ => x i) hh
    simp only [Finsupp.neg_apply] at hi
    exact le_antisymm (hi.trans_le (neg_nonpos.mpr (hv.2 i))) (hu.2 i)
  have inj : Function.Injective t := F16.Glue.geometricRepresentation_apply_injective cs g
  by_cases h1 : F8.IsNonneg (t r) <;> by_cases h2 : F8.IsNonneg (t s) <;> simp only [f,h1,h2,if_true,if_false,neg_inj] at he
  · exact inj he
  · exact (no _ _ hr.1 hs.1 he).elim
  · exact (no _ _ hs.1 hr.1 he.symm).elim
  · exact inj he

theorem halfFace5 (F : Refl) {S : Finset (B →₀ ℝ)}
    (hs : S ⊆ aPos cs) : S.image (half5 cs χ F) ∈ gammaC χ ↔ S ∈ gammaC χ := by
  have ⟨ht,hc⟩ := halfAut5 cs χ F
  rw [F44.Bridge.mem_gammaC_iff,F44.Bridge.mem_gammaC_iff]
  constructor
  · rintro ⟨_,h⟩
    refine ⟨hs,fun a ha b hb hab => (hc _ (hs ha) _ (hs hb)).1 ?_⟩
    exact h _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)
      (fun e => hab (ht.injOn (hs ha) (hs hb) e))
  · rintro ⟨_,h⟩
    constructor
    · intro z hz; obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz; exact ht.mapsTo (hs ha)
    · rintro z hz y hy hzy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      exact (hc _ (hs ha) _ (hs hb)).2 (h _ ha _ hb (fun e => hzy (congrArg _ e)))

theorem halfRays5 (F : Refl) {S : Finset (B →₀ ℝ)} (hs : S ⊆ aPos cs) :
    (rays5 cs χ (S.image (half5 cs χ F))).card = (rays5 cs χ S).card := by
  classical
  let f := half5 cs χ F
  have h := (halfAut5 cs χ F).1
  have hh {z : B →₀ ℝ} (hz : z∈aPos cs) : f z ∈ S.image f ↔ z∈S := by
    constructor
    · intro H; obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp H; exact h.injOn (hs ha) hz eq ▸ ha
    · exact Finset.mem_image_of_mem f
  have he : (rays5 cs χ S).image f = rays5 cs χ (S.image f) := by
    ext z
    constructor
    · intro hz; obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hr,ho,hc⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨h.mapsTo hr,fun he => ho ((hh hr).1 he),
        by simpa only [Finset.image_insert] using (halfFace5 cs χ F (Finset.insert_subset hr hs)).2 hc⟩
    · intro hz; obtain ⟨hr,ho,hc⟩ := Finset.mem_filter.mp hz
      obtain ⟨a,ha,rfl⟩ := h.surjOn hr
      refine Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,fun he => ho ((hh ha).2 he),?_⟩,rfl⟩
      apply (halfFace5 cs χ F (Finset.insert_subset ha hs)).1
      simpa only [Finset.image_insert] using hc
  rw [←he,Finset.card_image_of_injOn]
  exact fun _ ha _ hb eq => h.injOn (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 eq

theorem emptyCount5 (h : Fintype.card B=2) : count5 cs χ ∅ := by
  classical
  let N := (Finset.univ : Finset B).image (fun j => -(simpleRoot j : B →₀ ℝ))
  have eq : rays5 cs χ ∅ = aPos cs := by
    ext z; simp only [rays5,Finset.mem_filter,Finset.notMem_empty,true_and,Finset.insert_empty]
    constructor
    · exact And.left
    · intro hz; exact ⟨hz,not_false,(F44.Bridge.mem_gammaC_iff χ {z}).2 ⟨Finset.singleton_subset_iff.mpr hz,by simp⟩⟩
  have seteq : (↑(aPos cs) : Set (B →₀ ℝ)) = positiveRoots cs ∪ (N : Set _) := by
    ext a; rw [Finset.mem_coe,F44.Bridge.mem_aPos]; simp [N,eq_comm]
  have dis : Disjoint (positiveRoots cs) (N : Set _) := by
    apply Set.disjoint_left.mpr
    intro r hr hn; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hn
    have H := hr.2 j; norm_num [simpleRoot] at H
  have inj : Function.Injective (fun i : B => -(simpleRoot i : B →₀ ℝ)) := by
    intro i j hh; by_contra hn
    have H := congrArg (fun a : B →₀ ℝ => a i) hh
    simp [simpleRoot,Finsupp.single_apply,hn,Ne.symm hn] at H
  have H := congrArg Set.ncard seteq
  rw [Set.ncard_union_eq dis (F26.Glue.positiveRoots_finite cs) N.finite_toSet,Set.ncard_coe_finset,Set.ncard_coe_finset] at H
  have hN : N.card = 2 := by simpa [N,Finset.card_image_of_injective _ inj] using h
  have ea : ann5 cs χ ∅ = positiveRoots cs := by ext a; simp [ann5]
  simp only [count5,ea,eq,H,hN,le_refl]

end RootLinkCountDynamics5

section ParabolicLinkCount5

theorem boundaryCount5 {B G : Type} [Fintype B] [Group G] [Finite G] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M G) (χ : Bicolouring cs) (S : Finset (B →₀ ℝ)) (hS : S ∈ gammaC χ)
    (hcS : S.card + 2 = Fintype.card B) (j : B) (hj : -simpleRoot j ∈ S)
    (IH : ∀ (B' G' : Type) [Fintype B'] [Group G'] [Finite G'] {M' : CoxeterMatrix B'}
      (cs' : CoxeterSystem M' G') (χ' : Bicolouring cs') (S' : Finset (B' →₀ ℝ)),
      Fintype.card B' < Fintype.card B → S' ∈ gammaC χ' → S'.card + 2 = Fintype.card B' → count5 cs' χ' S') :
    count5 cs χ S := by
  classical
  let L := Finset.univ.erase j
  letI : DecidableEq ↥L := fun a b => Classical.propDecidable (a=b)
  obtain ⟨H,inst,N,s,ι,hm,hs,hi⟩ := F53.EmbApi.restrict_embed cs L
  letI : Finite H := Finite.of_injective ι hi
  let χ' : Bicolouring s :=
    { colour := fun i => χ.colour i.val
      comm := fun i k h => by
        change s.simple i * s.simple k = s.simple k * s.simple i
        apply hi
        rw [map_mul,map_mul,hs,hs]
        exact (χ.comm i.val k.val h).eq }
  let e := fun k : ↥L => k.val
  let f : (↥L →₀ ℝ) → (B →₀ ℝ) := Finsupp.mapDomain e
  have he : Function.Injective e := Subtype.val_injective
  have hf : Function.Injective f := Finsupp.mapDomain_injective he
  have hc (k : ↥L) : χ'.colour k = χ.colour (e k) := rfl
  have er (k : B) : k ≠ j ↔ ∃ l : ↥L, e l = k := by
    constructor
    · intro h; exact ⟨⟨k,Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩⟩,rfl⟩
    · rintro ⟨l,rfl⟩; exact (Finset.mem_erase.mp l.property).1
  obtain ⟨hproj,hpos,hcompat⟩ := F49.link_neg_restrict cs χ j s χ' e he er hm hc
  have off (b : ↥L →₀ ℝ) : f b j = 0 := Finsupp.mapDomain_of_notMem_range _ _ (fun h => (er j).2 h rfl)
  have neNeg (b : ↥L →₀ ℝ) : f b ≠ -simpleRoot j := by
    intro h
    have h0 := off b
    rw [h] at h0
    norm_num [simpleRoot] at h0
  have hNeg : (-simpleRoot j : B →₀ ℝ) ∈ aPos cs := F44.Vert.neg_simpleRoot_mem_aPos _ _
  have compatNeg (a : B →₀ ℝ) (ha : a ∈ aPos cs) : Compat χ (-simpleRoot j) a ↔ a j = 0 :=
    (F49.compat_c1 cs χ).2 _ hNeg a ha 0 j rfl
  obtain ⟨hSA,hSC⟩ := (F44.Bridge.mem_gammaC_iff _ _).mp hS
  let T := (aPos s).filter (fun b => f b ∈ S)
  have Tmem {b : ↥L →₀ ℝ} : b ∈ T ↔ b ∈ aPos s ∧ f b ∈ S := Finset.mem_filter
  have heT : T.image f = S.erase (-simpleRoot j) := by
    ext a
    constructor
    · rintro h
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_erase.mpr ⟨neNeg b,(Tmem.mp hb).2⟩
    · intro h
      have ha := Finset.mem_erase.mp h
      have hz := (compatNeg a (hSA ha.2)).mp (hSC _ hj a ha.2 (Ne.symm ha.1))
      obtain ⟨b,hb,he'⟩ := (hproj a (hSA ha.2)).1 hz
      have hx : f b = a := he'
      exact Finset.mem_image.mpr ⟨b,Tmem.mpr ⟨hb,hx.symm ▸ ha.2⟩,he'⟩
  have heS : insert (-simpleRoot j) (T.image f) = S := by rw [heT,Finset.insert_erase hj]
  have hT : T ∈ gammaC χ' := by
    refine (F44.Bridge.mem_gammaC_iff _ _).mpr ⟨fun _ h => (Tmem.mp h).1,?_⟩
    intro a ha b hb hne
    exact (hcompat a (Tmem.mp ha).1 b (Tmem.mp hb).1).mp
      (hSC _ (Tmem.mp ha).2 _ (Tmem.mp hb).2 (hf.ne hne))
  have rankL : Fintype.card ↥L = Fintype.card B - 1 := by simp [L]
  have rt : T.card + 1 = S.card := by
    have H := congrArg Finset.card heT
    rw [Finset.card_image_of_injective _ hf,Finset.card_erase_of_mem hj] at H
    have hn : 0 < S.card := Finset.card_pos.mpr ⟨_,hj⟩
    omega
  have hcount := IH ↥L H s χ' T (by omega) hT (by omega)
  have up (V : Finset (↥L →₀ ℝ)) (hV : V ∈ gammaC χ') : insert (-simpleRoot j) (V.image f) ∈ gammaC χ := by
    obtain ⟨hVA,hVC⟩ := (F44.Bridge.mem_gammaC_iff _ _).mp hV
    have hpos' (b) (hb : b ∈ V.image f) : b ∈ aPos cs := by
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
      exact hpos a (hVA ha)
    have hcross (b) (hb : b ∈ V.image f) : Compat χ (-simpleRoot j) b := by
      apply (compatNeg b (hpos' b hb)).mpr
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hb
      exact off a
    apply (F44.Bridge.mem_gammaC_iff _ _).mpr
    constructor
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hNeg
      · exact hpos' _ ha
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl|ha <;> rcases Finset.mem_insert.mp hb with rfl|hb
    · exact (hab rfl).elim
    · exact hcross _ hb
    · exact ((F49.compat_c1 cs χ).1 a (hpos' _ ha) _ hNeg).mpr (hcross _ ha)
    · obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b',hb',rfl⟩ := Finset.mem_image.mp hb
      exact (hcompat _ (hVA ha') _ (hVA hb')).mpr (hVC _ ha' _ hb' (fun h => hab (congrArg f h)))
  have countRays : (rays5 s χ' T).card ≤ (rays5 cs χ S).card := by
    apply Finset.card_le_card_of_injOn f _ hf.injOn
    intro z hz
    have info : z ∈ aPos s ∧ z ∉ T ∧ insert z T ∈ gammaC χ' := Finset.mem_filter.mp hz
    obtain ⟨hzA,hzN,hzF⟩ := info
    apply Finset.mem_filter.mpr
    refine ⟨hpos z hzA,fun h => hzN (Tmem.mpr ⟨hzA,h⟩),?_⟩
    have H := up _ hzF
    rwa [Finset.image_insert,Finset.insert_comm,heS] at H
  have liftR (a : B →₀ ℝ) (ha : a ∈ ann5 cs χ S) : ∃ b ∈ ann5 s χ' T, f b = a := by
    have haP : a ∈ positiveRoots cs := ha.1
    have h0 := ha.2 _ hj
    rw [sig5_negSimple cs χ] at h0
    have haj : a j = 0 := by cases hcol : χ.colour j <;> simp only [hcol,if_true,if_false,Bool.false_eq_true] at h0 <;> linarith
    have haA := (F44.Bridge.mem_aPos cs a).2 (Or.inl haP)
    obtain ⟨b,hb,he'⟩ := (hproj a haA).1 haj
    have hbP : b ∈ positiveRoots s := by
      rcases (F44.Bridge.mem_aPos s b).mp hb with hp | ⟨i,rfl⟩
      · exact hp
      · have hval := haP.2 (e i)
        rw [←he'] at hval
        change 0 ≤ Finsupp.mapDomain e (-simpleRoot i : ↥L →₀ ℝ) (e i) at hval
        rw [Finsupp.mapDomain_apply_of_injective he] at hval
        norm_num [simpleRoot] at hval
    refine ⟨b,⟨hbP,?_⟩,he'⟩
    intro c hc'
    have hw := ha.2 _ (Tmem.mp hc').2
    rw [←he'] at hw
    exact (sig5_embed cs χ s χ' e he hc b c).symm.trans hw
  let pick (a : B →₀ ℝ) := if h : a ∈ ann5 cs χ S then (liftR a h).choose else 0
  have hback (a) (h : a ∈ ann5 cs χ S) : pick a ∈ ann5 s χ' T ∧ f (pick a) = a := by
    simpa only [pick,dif_pos h] using (liftR a h).choose_spec
  have countNormal : (ann5 cs χ S).ncard ≤ (ann5 s χ' T).ncard :=
    Set.ncard_le_ncard_of_injOn pick (fun a h => (hback a h).1)
      (fun a ha b hb eq => (hback a ha).2.symm.trans ((congrArg f eq).trans (hback b hb).2))
      ((F26.Glue.positiveRoots_finite s).subset (fun b h => h.1))
  unfold count5 at hcount ⊢
  omega

end ParabolicLinkCount5

section RootLinkInduction5

open Classical

set_option maxHeartbeats 900000 in
theorem allCount5 (n : ℕ) : ∀ (B G : Type) [Fintype B] [Group G] [Finite G]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M G) (χ : Bicolouring cs) (S : Finset (B →₀ ℝ)),
    Fintype.card B = n → S ∈ gammaC χ → S.card+2=Fintype.card B → count5 cs χ S := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B G _ _ _ M cs χ S hr hS hdim
    have boundary (T : Finset (B →₀ ℝ)) (hT : T ∈ gammaC χ) (ht : T.card+2 = Fintype.card B)
        (hneg : ∃ i : B, -simpleRoot i ∈ T) : count5 cs χ T := by
      obtain ⟨i,hi⟩ := hneg
      apply boundaryCount5 cs χ T hT ht i hi
      intro B' G' _ _ _ M' cs' χ' U hlt hU hdim'
      exact ih (Fintype.card B') (hr ▸ hlt) B' G' cs' χ' U rfl hU hdim'
    have pos {T : Finset (B →₀ ℝ)} (hT : T ∈ gammaC χ) (hn : ¬∃ i : B, -simpleRoot i ∈ T) :
        ∀ a ∈ T, a ∈ positiveRoots cs := by
      intro a ha
      rcases (F44.Bridge.mem_aPos cs a).1 (((F44.Bridge.mem_gammaC_iff χ T).1 hT).1 ha) with hh|⟨i,rfl⟩
      · exact hh
      · exact (hn ⟨i,ha⟩).elim
    have pass (T : Finset (B →₀ ℝ)) (F : Refl) (hT : T ∈ gammaC χ) (hn : ¬∃ i : B, -simpleRoot i ∈ T) :
        let U := T.image (half5 cs χ F)
        U ∈ gammaC χ ∧ U.card=T.card ∧ (count5 cs χ U → count5 cs χ T) := by
      have hs := ((F44.Bridge.mem_gammaC_iff χ T).1 hT).1
      refine ⟨(halfFace5 cs χ F hs).2 hT,Finset.card_image_of_injOn (fun a ha b hb he => (halfAut5 cs χ F).1.injOn (hs ha) (hs hb) he),?_⟩
      intro hu
      unfold count5 at *
      exact (Nat.add_le_add_right (halfAnn5 cs χ F (pos hT hn)) 2).trans ((hu.trans_eq (halfRays5 cs χ F hs)))
    have aux (t : ℕ) (T : Finset (B →₀ ℝ)) (hT : T ∈ gammaC χ) (ht : T.card+2 = Fintype.card B)
        (hh : ∃ a ∈ T, ∃ i, (Rphi χ)^[t] a = -simpleRoot i) : count5 cs χ T := by
      induction t generalizing T with
      | zero =>
        obtain ⟨a,ha,i,hi⟩ := hh
        exact boundary T hT ht ⟨i,(show a=-simpleRoot i from hi) ▸ ha⟩
      | succ t it =>
        by_cases hN : ∃ i : B, -simpleRoot i ∈ T
        · exact boundary T hT ht hN
        let U := T.image (half5 cs χ .SR)
        obtain ⟨hU,eqU,backU⟩ := pass T .SR hT hN
        change U.card = T.card at eqU
        apply backU
        by_cases hN' : ∃ i : B, -simpleRoot i ∈ U
        · exact boundary U hU (eqU ▸ ht) hN'
        obtain ⟨hV,eqV,backV⟩ := pass U .S hU hN'
        apply backV
        apply it _ hV (by rw [eqV,eqU,ht])
        obtain ⟨a,ha,i,he⟩ := hh
        have hRa := (F44.Bridge.rphi_bijOn cs χ).mapsTo (((F44.Bridge.mem_gammaC_iff χ T).1 hT).1 ha)
        have eid : half5 cs χ .S (half5 cs χ .SR a) = Rphi χ a := F44.Bridge.sphi_sphi cs χ hRa
        exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha),i,by
          rw [eid]; simpa only [Function.iterate_succ_apply] using he⟩
    rcases S.eq_empty_or_nonempty with rfl|h
    · exact emptyCount5 cs χ (by simpa using hdim.symm)
    · obtain ⟨a,ha⟩ := h
      obtain ⟨t,i,hi⟩ := (F49.rot_neg cs χ).1 a (((F44.Bridge.mem_gammaC_iff χ S).1 hS).1 ha)
      exact aux t S hS hdim ⟨a,ha,i,hi⟩

theorem linkRootCount5 (Q : CoxFactor) (S : Finset (Q.B →₀ ℝ)) (hS : S ∈ gammaC Q.chi)
    (hn : S.card+2=Fintype.card Q.B) :
    {r | r ∈ positiveRoots Q.cs ∧ ∀ w ∈ S, form4 Q r (lam Q w)=0}.ncard+2 ≤
      ((aPos Q.cs).filter (fun z => z ∉ S ∧ insert z S ∈ gammaC Q.chi)).card := by
  have h := allCount5 _ Q.B Q.G Q.cs Q.chi S rfl hS hn
  simp only [count5,ann5,sig5_weight] at h
  apply h.trans_eq
  apply congrArg Finset.card
  ext z
  simp only [rays5, Finset.mem_filter]
  congr! 8

theorem clusterChamberCongruence5 : ClusterChamberCongruence4 :=
  clusterChamberCongruence_of_endpoints5 rayTime5
    (endpointSignsMonotone5_of_time_exchange rayTime5 (exchangePositiveOfCount5 linkRootCount5))

end RootLinkInduction5

end U22tAux

theorem unitProof_DimLowerJL : DimLowerJL := by
  exact U22tAux.dimLowerJL_of_cluster_congruence4 U22tAux.clusterChamberCongruence5

end HXRF

namespace HXRF

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U09pAux

variable (Q : CoxFactor)

abbrev Label := Q.B →₀ ℝ

noncomputable def liftV (w : Q.G) (a : Label Q) : CPFVtx Q.B :=
  ⟨a, grp Q w (xv Q.chi a)⟩

noncomputable def liftAtom (w : Q.G) (s : Finset (Label Q)) : AtomOf (CPFVtx Q.B) :=
  ⟨s.image (liftV Q w)⟩

noncomputable def labels (A : AtomOf (CPFVtx Q.B)) : Finset (Label Q) :=
  A.val.image CPFVtx.root

@[simp] theorem labels_lift (w : Q.G) (s : Finset (Label Q)) :
    labels Q (liftAtom Q w s) = s := by
  classical
  simp [labels, liftAtom, Finset.image_image, liftV, Function.comp_def]

theorem mem_orbit_iff {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) (T : V → V)
    (S : Finset (AtomOf V)) :
    S ∈ orbitC Y T ↔ (∀ A ∈ S, A.val ∈ atoms Y T) ∧ S.biUnion AtomOf.val ∈ Y := by
  classical
  rw [orbitC, Finset.mem_filter, Finset.mem_powerset]
  have hm (A : AtomOf V) : A ∈ (atoms Y T).map (AtomOf.emb V) ↔ A.val ∈ atoms Y T := by
    obtain ⟨a⟩ := A
    exact Finset.mem_map' (AtomOf.emb V)
  exact and_congr_left fun _ => ⟨fun h A ha => (hm A).mp (h ha),
    fun h A ha => (hm A).mpr (h A ha)⟩

noncomputable def rayCost (R : Finset (Label Q)) (a : Label Q) : ℝ :=
  ∑ r ∈ R, |F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) r|

/-- A gallery crossing oriented towards the destination ray. The outgoing ray has a
nonnegative coefficient in the expression for the destination modulo the common wall. -/
def Crossing (v : Label Q) (C D : Finset (Label Q)) : Prop :=
  ∃ W a b, C = insert a W ∧ D = insert b W ∧ a ∉ W ∧ b ∉ W ∧ a ≠ b ∧
    IsCluster Q C ∧ IsCluster Q D ∧
    ∃ (m n k : ℝ) (c d : Label Q → ℝ), 0 < m ∧ 0 < n ∧ 0 ≤ k ∧
      m • HXRF.lam Q a + n • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w ∧
      HXRF.lam Q v = k • HXRF.lam Q b + ∑ w ∈ W, d w • HXRF.lam Q w

def DirectedGalleries : Prop :=
  ∀ C, IsCluster Q C → ∀ v ∈ aPos Q.cs,
    ∃ D, IsCluster Q D ∧ v ∈ D ∧ Relation.ReflTransGen (Crossing Q v) C D

def ClusterInterpolation : Prop :=
  ∀ C, IsCluster Q C → ∀ f : Label Q → ℝ,
    ∃ l : Label Q →ₗ[ℝ] ℝ, ∀ a ∈ C, l (HXRF.lam Q a) = f a

theorem cost_wall (hc : CONV Q) {R : Finset (Label Q)} (hR : ∀ r ∈ R, r ∈ roots Q.cs)
    {W : Finset (Label Q)} {a b : Label Q} (ha : a ∉ W) (hb : b ∉ W) (hab : a ≠ b)
    (hC : IsCluster Q (insert a W)) (hD : IsCluster Q (insert b W))
    {m n : ℝ} {c : Label Q → ℝ} (hm : 0 < m) (hn : 0 < n)
    (eqn : m • HXRF.lam Q a + n • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w) :
    ∑ w ∈ W, c w * rayCost Q R w ≤ m * rayCost Q R a + n * rayCost Q R b := by
  unfold rayCost
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, Finset.sum_comm]
  exact Finset.sum_le_sum fun r hr => hc r (hR r hr) W a b ha hb hab hC hD m n c hm hn eqn

theorem crossing_mono (hc : CONV Q) {R : Finset (Label Q)} (hR : ∀ r ∈ R, r ∈ roots Q.cs)
    (l : Finset (Label Q) → Label Q →ₗ[ℝ] ℝ)
    (hl : ∀ C, IsCluster Q C → ∀ a ∈ C, l C (HXRF.lam Q a) = rayCost Q R a)
    {v C D} (crosses : Crossing Q v C D) :
    l C (HXRF.lam Q v) ≤ l D (HXRF.lam Q v) := by
  obtain ⟨W, a, b, rfl, rfl, ha, hb, hab, hC, hD, m, n, k, c, d, hm, hn, hk, rel, hv⟩ := crosses
  have evalWall (j : Label Q) (hj : IsCluster Q (insert j W)) (p : Label Q → ℝ) :
      l (insert j W) (∑ w ∈ W, p w • HXRF.lam Q w) = ∑ w ∈ W, p w * rayCost Q R w := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro w hw
    rw [map_smul, hl _ hj w (Finset.mem_insert_of_mem hw)]
    rfl
  have hrel := congrArg (l (insert a W)) rel
  rw [map_add, map_smul, map_smul, hl _ hC a (Finset.mem_insert_self ..), evalWall a hC] at hrel
  have hwall := cost_wall Q hc hR ha hb hab hC hD hm hn rel
  have hbound : l (insert a W) (HXRF.lam Q b) ≤ rayCost Q R b := by
    exact (mul_le_mul_iff_right₀ hn).mp (le_of_add_le_add_left (hrel.trans_le hwall))
  rw [hv, map_add, map_add, map_smul, map_smul, evalWall a hC, evalWall b hD,
    hl _ hD b (Finset.mem_insert_self ..)]
  exact add_le_add (mul_le_mul_of_nonneg_left hbound hk) le_rfl

/-- Straight galleries extend a cluster's linear interpolant to a supporting linear form. -/
theorem supporting_forms (hc : CONV Q) {R : Finset (Label Q)} (hR : ∀ r ∈ R, r ∈ roots Q.cs)
    (charts : ClusterInterpolation Q) (galleries : DirectedGalleries Q) :
    ∀ C, IsCluster Q C → ∃ l : Label Q →ₗ[ℝ] ℝ,
      (∀ a ∈ C, l (HXRF.lam Q a) = rayCost Q R a) ∧
      (∀ a ∈ aPos Q.cs, l (HXRF.lam Q a) ≤ rayCost Q R a) := by
  classical
  let ls (C : Finset (Label Q)) : Label Q →ₗ[ℝ] ℝ :=
    if h : IsCluster Q C then Classical.choose (charts C h (rayCost Q R)) else 0
  have hv C (h : IsCluster Q C) : ∀ a ∈ C, ls C (HXRF.lam Q a) = rayCost Q R a := by
    simpa only [ls, dite_eq_left h] using Classical.choose_spec (charts C h (rayCost Q R))
  intro C hC
  refine ⟨ls C, hv C hC, ?_⟩
  intro a ha
  obtain ⟨D, hD, had, hp⟩ := galleries C hC a ha
  rw [← hv D hD a had]
  clear hD had
  induction hp with
  | refl => rfl
  | tail _ hx ih => exact le_trans ih (crossing_mono Q hc hR ls hv hx)

theorem extend_to_cluster {s : Finset (Label Q)} (hs : s ∈ gammaC Q.chi) :
    ∃ C, IsCluster Q C ∧ s ⊆ C := by
  classical
  let candidates := (gammaC Q.chi).filter (s ⊆ ·)
  obtain ⟨C, hC, hm⟩ := candidates.exists_max_image Finset.card
    ⟨s, Finset.mem_filter.mpr ⟨hs, Finset.Subset.refl _⟩⟩
  obtain ⟨hc, hsc⟩ := Finset.mem_filter.mp hC
  refine ⟨C, ⟨hc, ?_⟩, hsc⟩
  intro D hD hCD
  exact Finset.eq_of_subset_of_card_le hCD (hm D (Finset.mem_filter.mpr ⟨hD,hsc.trans hCD⟩))

/-- A linear inverse to the lambda label map, from the defining equation for xv. -/
noncomputable def fromLambda : Label Q →ₗ[ℝ] Label Q :=
  (LinearMap.id - grp Q (Q.chi.prod true * Q.chi.prod false)).comp (grp Q (cw Q)⁻¹)

theorem fromLambda_lam (a : Label Q) : fromLambda Q (HXRF.lam Q a) = a := by
  change grp Q (cw Q)⁻¹ (grp Q (cw Q) (xv Q.chi a)) -
    grp Q (Q.chi.prod true * Q.chi.prod false) (grp Q (cw Q)⁻¹ (grp Q (cw Q) (xv Q.chi a))) = a
  simp only [grp, Representation.inv_self_apply]
  exact (F16.one_sub_cox_bijective Q.cs Q.chi).2 a

def ClusterBases : Prop :=
  ∀ C, IsCluster Q C → ∃ b : Module.Basis (↑C) ℝ (Label Q), ∀ i : ↑C, b i = i.val

theorem grp_one (v : Label Q) : grp Q 1 v = v := by
  simp [grp]

theorem grp_mul (x y : Q.G) (v : Label Q) : grp Q (x*y) v = grp Q x (grp Q y v) := by
  simp [grp, Module.End.mul_apply]

theorem grp_inj (w : Q.G) : Function.Injective (grp Q w) := by
  intro a b h
  have := congrArg (grp Q w⁻¹) h
  simpa [grp, Representation.inv_self_apply] using this

theorem simple_action (i : Q.B) (x : Label Q) :
    grp Q (Q.cs.simple i) x = x - (2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) x) • simpleRoot i := by
  simp [grp, F16.CoxeterSystem.geometricRepresentation, F16.CoxeterMatrix.geometricReflection,
    simpleRoot, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]

theorem simple_act_self (i : Q.B) : grp Q (Q.cs.simple i) (simpleRoot i) = -simpleRoot i := by
  rw [simple_action]
  have hh : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot i) = 1 := by
    simp [simpleRoot, F16.CoxeterMatrix.geometricForm]
  rw [hh, mul_one, two_smul]
  abel

theorem commuting_simple_fixes (i j : Q.B) (hij : i ≠ j)
    (hcomm : Commute (Q.cs.simple i) (Q.cs.simple j)) :
    grp Q (Q.cs.simple j) (simpleRoot i) = simpleRoot i := by
  let v := grp Q (Q.cs.simple j) (simpleRoot i)
  have hv : grp Q (Q.cs.simple i) v = -v := by
    change grp Q (Q.cs.simple i) (grp Q (Q.cs.simple j) _) = -_
    rw [← grp_mul, hcomm.eq, grp_mul, simple_act_self, map_neg]
  have hcoord : v i = 1 := by
    dsimp [v]
    rw [simple_action]
    simp [simpleRoot, hij]
  rw [simple_action] at hv
  ext k
  change v k = simpleRoot i k
  by_cases hk : k = i
  · subst k
    simpa [simpleRoot] using hcoord
  · have hk' := congrArg (fun x : Label Q => x k) hv
    simp [simpleRoot, hk] at hk' ⊢
    linarith

/-- The ambient root set is finite, so the separating roots can be chosen simultaneously. -/
noncomputable def allRoots : Finset (Label Q) :=
  let _ := Fintype.ofFinite Q.G
  (Finset.univ : Finset (Q.G × Q.B)).image fun p => grp Q p.1 (simpleRoot p.2)

theorem mem_allRoots {r : Label Q} : r ∈ allRoots Q ↔ r ∈ roots Q.cs := by
  classical
  let _ := Fintype.ofFinite Q.G
  constructor
  · intro h
    obtain ⟨⟨w,i⟩, _, he⟩ := Finset.mem_image.mp h
    exact ⟨w, i, he⟩
  · rintro ⟨w, i, rfl⟩
    unfold allRoots
    exact Finset.mem_image.mpr ⟨(w,i), Finset.mem_univ _, rfl⟩

theorem generic_point {V I : Type*} [AddCommGroup V] [Module ℝ V]
    (U : Submodule ℝ V) (T : Finset I) (f : I → V →ₗ[ℝ] ℝ) :
    ∃ x ∈ U, ∀ i ∈ T, (∃ y ∈ U, f i y ≠ 0) → f i x ≠ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, U.zero_mem, by simp⟩
  | insert i T hi ih =>
    obtain ⟨x, hx, hgood⟩ := ih
    by_cases need : ∃ y ∈ U, f i y ≠ 0
    · obtain ⟨y, hy, hfy⟩ := need
      let bad := (insert i T).image fun j => -f j x / f j y
      obtain ⟨t, ht⟩ := Finset.exists_notMem bad
      refine ⟨x + t • y, U.add_mem hx (U.smul_mem t hy), ?_⟩
      intro j hj hyj
      rw [map_add, map_smul, smul_eq_mul]
      by_cases h0 : f j y = 0
      · have hj' : j ∈ T := (Finset.mem_insert.mp hj).resolve_left (fun e => hfy (e ▸ h0))
        simpa [h0] using hgood j hj' hyj
      · intro hz
        apply ht
        apply Finset.mem_image.mpr
        refine ⟨j, hj, (div_eq_iff h0).mpr ?_⟩
        linarith
    · refine ⟨x, hx, ?_⟩
      intro j hj h
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (need h).elim
      · exact hgood j hj h

noncomputable abbrev form (a x : Label Q) := F16.CoxeterMatrix.geometricForm Q.M a x

theorem form_symm (x y : Label Q) : form Q x y = form Q y x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [form]
  | add x x' ih ih' => simp [form, map_add, ih, ih']
  | single i s =>
    induction y using Finsupp.induction_linear with
    | zero => simp [form]
    | add y y' ih ih' => simp [form, map_add, ih, ih']
    | single j t =>
      simp [form, F16.CoxeterMatrix.geometricForm, Q.M.symmetric i j, mul_left_comm]

theorem form_preserved_simple (i : Q.B) (x y : Label Q) :
    form Q (grp Q (Q.cs.simple i) x) (grp Q (Q.cs.simple i) y) = form Q x y := by
  have hu : form Q (simpleRoot i) (simpleRoot i) = 1 := by
    simp [form, simpleRoot, F16.CoxeterMatrix.geometricForm]
  rw [simple_action, simple_action]
  simp only [form, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  change form Q x y - _ * form Q (simpleRoot i) y -
    _ * (form Q x (simpleRoot i) - _ * form Q (simpleRoot i) (simpleRoot i)) = _
  rw [form_symm Q x (simpleRoot i), hu]
  ring

theorem form_preserved (g : Q.G) (x y : Label Q) :
    form Q (grp Q g x) (grp Q g y) = form Q x y := by
  induction g using Q.cs.simple_induction generalizing x y with
  | simple i => exact form_preserved_simple Q i x y
  | one => simp only [grp_one]
  | mul u v hu hv => rw [grp_mul, grp_mul, hu, hv]

theorem root_sign_cases (g : Q.G) (i : Q.B) :
    IsNonneg (grp Q g (simpleRoot i)) ∨ IsNonneg (-grp Q g (simpleRoot i)) := by
  have hroot : grp Q g (simpleRoot i) ∈ F8.roots Q.cs := ⟨g,i,rfl⟩
  rcases (F8.root_nonneg_or_nonpos Q.cs _ hroot).1 with h | h
  · exact Or.inl h
  · exact Or.inr fun j => by simpa only [Finsupp.neg_apply, Left.nonneg_neg_iff] using h j

theorem simple_norm (i : Q.B) : form Q (simpleRoot i) (simpleRoot i) = 1 := by
  simp [form, simpleRoot, F16.CoxeterMatrix.geometricForm]

theorem colour_coeff_away (b : Bool) (i : Q.B) (hi : Q.chi.colour i ≠ b) (x : Label Q) :
    (grp Q (Q.chi.prod b) x) i = x i := by
  unfold F16.Bicolouring.prod
  refine (Finset.noncommProd_induction _ _ _ (fun g => ∀ v, (grp Q g v) i = v i) ?_ ?_ ?_) x
  · intro g h hg hh v
    rw [grp_mul, hg, hh]
  · intro v
    rw [grp_one]
  · intro j hj v
    have hij : j ≠ i := fun e => hi (e ▸ (Finset.mem_filter.mp hj).2)
    rw [simple_action]
    simp [simpleRoot, Ne.symm hij]

theorem colour_coeff_at (b : Bool) (i : Q.B) (hc : Q.chi.colour i = b) (x : Label Q) :
    (grp Q (Q.chi.prod b) x) i = (grp Q (Q.cs.simple i) x) i := by
  classical
  let s := Finset.univ.filter (fun j : Q.B => Q.chi.colour j = b)
  have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
  have step (p : (↑(s.erase i) : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) :
      ∀ v, (grp Q ((s.erase i).noncommProd Q.cs.simple p) v) i = v i := by
    apply Finset.noncommProd_induction _ _ _ (fun g => ∀ v, (grp Q g v) i = v i)
    · intro u v hu hv y
      rw [grp_mul, hu, hv]
    · intro y
      rw [grp_one]
    · intro j hj y
      have hji := (Finset.mem_erase.mp hj).1
      rw [simple_action]
      simp [simpleRoot, Ne.symm hji]
  have comm (p : (↑(s.erase i) : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) :
      Commute (Q.cs.simple i) ((s.erase i).noncommProd Q.cs.simple p) := by
    apply Finset.noncommProd_commute
    intro j hj
    exact Q.chi.comm i j (hc.trans (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2.symm)
  unfold F16.Bicolouring.prod
  generalize_proofs hp
  have finish (t : Finset Q.B) (ht : t = insert i (s.erase i))
      (p : (↑t : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) :
      (grp Q (t.noncommProd Q.cs.simple p) x) i = (grp Q (Q.cs.simple i) x) i := by
    subst t
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase _ _), (comm _).eq, grp_mul, step]
  exact finish s (Finset.insert_erase hi).symm hp

theorem rootRefl_action {a : Label Q} (ha : a ∈ roots Q.cs) (x : Label Q) :
    grp Q (rootRefl Q.cs a) x = x - (2 * form Q a x) • a := by
  have hex : ∃ t, IsRootReflection Q.cs a t := by
    obtain ⟨w, i, he⟩ := ha
    exact ⟨_, w, i, he, rfl⟩
  have htr : IsRootReflection Q.cs a (rootRefl Q.cs a) := Classical.epsilon_spec hex
  obtain ⟨v, i, he, ht⟩ := htr
  change grp Q v (simpleRoot i) = a at he
  have hx : grp Q v (grp Q v⁻¹ x) = x := Representation.self_inv_apply _ _ _
  have hB := form_preserved Q v (simpleRoot i) (grp Q v⁻¹ x)
  rw [he,hx] at hB
  rw [ht, grp_mul, grp_mul, simple_action, map_sub, map_smul, hx, he]
  change x - (2 * form Q (simpleRoot i) (grp Q v⁻¹ x)) • a = _
  rw [hB]

theorem apos_root {a : Label Q} (ha : a ∈ aPos Q.cs) : a ∈ roots Q.cs := by
  rcases (mem_aPos Q.cs a).mp ha with pos | ⟨i, rfl⟩
  · exact pos.1
  · exact ⟨Q.cs.simple i, i, simple_act_self Q i⟩

theorem simple_positive_away (i : Q.B) {a : Label Q} (ha : a ∈ positiveRoots Q.cs)
    (hne : a ≠ simpleRoot i) : grp Q (Q.cs.simple i) a ∈ positiveRoots Q.cs := by
  obtain ⟨⟨w,j,hw⟩, hp⟩ := ha
  change grp Q w (simpleRoot j) = a at hw
  have hm : grp Q (Q.cs.simple i * w) (simpleRoot j) = grp Q (Q.cs.simple i) a := by
    rw [grp_mul, hw]
  refine ⟨⟨_, _, hm⟩, ?_⟩
  rcases root_sign_cases Q (Q.cs.simple i * w) j with h | h
  · exact hm ▸ h
  · exfalso
    apply hne
    have hz (k : Q.B) (hk : i ≠ k) : a k = 0 := by
      specialize h k
      rw [hm, simple_action] at h
      simp [simpleRoot, hk] at h
      exact le_antisymm h (hp k)
    have heq : a = a i • simpleRoot i := by
      ext k
      by_cases hk : i = k
      · subst k; simp [simpleRoot]
      · simp [simpleRoot, hk, hz k hk]
    have hunit : form Q a a = 1 := by
      rw [← hw]
      exact (form_preserved Q w _ _).trans (simple_norm Q j)
    have he : form Q (a i • simpleRoot i) (a i • simpleRoot i) = 1 := heq ▸ hunit
    simp only [form, map_smul, LinearMap.smul_apply, smul_eq_mul,
      show F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot i) = 1 from simple_norm Q i,
      mul_one] at he
    have hai := hp i
    have hai' : a i = 1 := by nlinarith
    simpa [hai'] using heq

noncomputable def eulerEntry (d : Bool) (i j : Q.B) : ℝ :=
  if i = j then 1 else if Q.chi.colour i = d ∧ Q.chi.colour j ≠ d then
    2 * form Q (simpleRoot i) (simpleRoot j) else 0

noncomputable def euler (d : Bool) (x y : Label Q) : ℝ :=
  ∑ i, x i * ∑ j, eulerEntry Q d i j * y j

theorem euler_swap (d : Bool) (x y : Label Q) : euler Q (!d) y x = euler Q d x y := by
  have h (i j : Q.B) : eulerEntry Q (!d) j i = eulerEntry Q d i j := by
    unfold eulerEntry
    by_cases hij : i = j
    · subst j; simp
    · simp only [hij, Ne.symm hij, ite_false, form_symm Q (simpleRoot j) (simpleRoot i)]
      cases d <;> cases hi : Q.chi.colour i <;> cases hj : Q.chi.colour j <;> simp
  unfold euler
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [h]
  ring

theorem form_as_sum (i : Q.B) (y : Label Q) :
    form Q (simpleRoot i) y = ∑ j, form Q (simpleRoot i) (simpleRoot j) * y j := by
  have hex : y = ∑ j, y j • simpleRoot j := by ext j; simp [simpleRoot]
  calc
    _ = form Q (simpleRoot i) (∑ j, y j • simpleRoot j) := congrArg _ hex
    _ = _ := by
      simp only [form, map_sum, map_smul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem euler_row (d : Bool) (i : Q.B) (y : Label Q) :
    ∑ j, eulerEntry Q d i j * y j =
      if Q.chi.colour i = d then 2 * form Q (simpleRoot i) y - y i else y i := by
  classical
  by_cases hi : Q.chi.colour i = d
  · rw [ite_eq_left hi, form_as_sum, Finset.mul_sum]
    have hsum : ∑ j, eulerEntry Q d i j * y j =
        ∑ j, (2 * (form Q (simpleRoot i) (simpleRoot j) * y j) - (if i = j then y j else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i = j
      · subst j; simp [eulerEntry, simple_norm, form]; ring
      · by_cases hj : Q.chi.colour j = d
        · have hz : form Q (simpleRoot i) (simpleRoot j) = 0 :=
            F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hij (hi.trans hj.symm)
          simp [eulerEntry, hij, hj, hz]
        · simp [eulerEntry, hij, hi, hj, mul_assoc]
    simpa [Finset.sum_sub_distrib] using hsum
  · simp [eulerEntry, hi]

theorem euler_coord (d : Bool) (x y : Label Q) : euler Q d x y =
    ∑ i, x i * (if Q.chi.colour i = d then -(grp Q (Q.chi.prod d) y) i else y i) := by
  unfold euler
  apply Finset.sum_congr rfl
  intro i _
  rw [euler_row]
  by_cases hi : Q.chi.colour i = d
  · rw [ite_eq_left hi, ite_eq_left hi, colour_coeff_at Q d i hi, simple_action]
    simp [simpleRoot, form]
  · simp [hi]

theorem euler_simple (d : Bool) (i : Q.B) (y : Label Q) : euler Q d (simpleRoot i) y =
    if Q.chi.colour i = d then -(grp Q (Q.chi.prod d) y) i else y i := by
  rw [euler_coord, Finset.sum_eq_single i]
  · simp [simpleRoot]
  · intro j _ h; simp [simpleRoot, h]
  · simp

def Supported (K : Finset Q.B) (x : Label Q) : Prop := ∀ i, i ∉ K → x i = 0

def Allowed (K : Finset Q.B) (x : Label Q) : Prop := x ∈ aPos Q.cs ∧ Supported Q K x

theorem monoComm (T : Finset Q.B) (d : Bool) (h : ∀ i ∈ T, Q.chi.colour i = d) :
    (↑T : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
  fun i hi j hj _ => Q.chi.comm i j ((h i hi).trans (h j hj).symm)

theorem filtComm (K : Finset Q.B) (d : Bool) :
    (↑(K.filter (fun j => Q.chi.colour j = d)) : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
  monoComm Q _ d (fun _ hi => (Finset.mem_filter.mp hi).2)

noncomputable def partialProd (K : Finset Q.B) (d : Bool) : Q.G :=
  (K.filter (fun i => Q.chi.colour i = d)).noncommProd Q.cs.simple
    (filtComm Q K d)

theorem partial_splits (d : Bool) :
    ∀ (T : Finset Q.B) (_h : ∀ i ∈ T, Q.chi.colour i = d)
      (p : (↑T : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)),
    (∀ i ∉ T, ∀ x : Label Q, (grp Q (T.noncommProd Q.cs.simple p) x) i = x i) ∧
    (∀ i ∈ T, ∀ x : Label Q, (grp Q (T.noncommProd Q.cs.simple p) x) i = (grp Q (Q.cs.simple i) x) i) ∧
    (∀ i, Q.chi.colour i = d → i ∉ T → grp Q (T.noncommProd Q.cs.simple p) (simpleRoot i) = simpleRoot i) ∧
    (∀ i ∈ T, grp Q (T.noncommProd Q.cs.simple p) (simpleRoot i) = -simpleRoot i) ∧
    (∀ x ∈ positiveRoots Q.cs, (∀ i ∈ T, x ≠ simpleRoot i) →
      grp Q (T.noncommProd Q.cs.simple p) x ∈ positiveRoots Q.cs) := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty => simp [grp_one]
  | insert t T ht ih =>
    intro h p
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ht]
    have hc := h t (Finset.mem_insert_self ..)
    have hT i (hi : i ∈ T) := h i (Finset.mem_insert_of_mem hi)
    obtain ⟨away, atNode, fix, neg, pos⟩ := ih hT (monoComm Q T d hT)
    have comm : Commute (Q.cs.simple t) (T.noncommProd Q.cs.simple (monoComm Q T d hT)) := by
      apply Finset.noncommProd_commute
      intro i hi
      exact Q.chi.comm t i (hc.trans (hT i hi).symm)
    have simpleAway (i) (hi : i ≠ t) (x : Label Q) : (grp Q (Q.cs.simple t) x) i = x i := by
      rw [simple_action]; simp [simpleRoot, hi]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi x
      rw [Finset.mem_insert] at hi
      rw [grp_mul, simpleAway i (fun e => hi (Or.inl e)), away i (fun hh => hi (Or.inr hh))]
    · intro i hi x
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [comm.eq, grp_mul, away _ ht]
      · rw [grp_mul, simpleAway i (fun e => ht (e ▸ hi)), atNode i hi]
    · intro i hd hnot
      have hn : i ≠ t ∧ i ∉ T := by simpa only [Finset.mem_insert, not_or] using hnot
      rw [grp_mul, fix i hd hn.2]
      exact commuting_simple_fixes Q i t hn.1 (Q.chi.comm i t (hd.trans hc.symm))
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [grp_mul, fix _ hc ht, simple_act_self]
      · rw [grp_mul, neg _ hi, map_neg, commuting_simple_fixes Q i t (fun e => ht (e ▸ hi))
          (Q.chi.comm i t ((hT i hi).trans hc.symm))]
    · intro x hx hne
      rw [grp_mul]
      apply simple_positive_away Q t (pos _ hx (fun i hi => hne i (Finset.mem_insert_of_mem hi)))
      intro he
      apply hne t (Finset.mem_insert_self ..)
      exact grp_inj Q _ (he.trans (fix t hc ht).symm)

theorem partial_coordinate (K : Finset Q.B) (d : Bool) (i : Q.B) (x : Label Q) :
    (grp Q (partialProd Q K d) x) i =
      if i ∈ K then (grp Q (Q.chi.prod d) x) i else x i := by
  classical
  obtain ⟨h0,h1,_⟩ := partial_splits Q d (K.filter (fun j => Q.chi.colour j = d))
    (fun j hj => (Finset.mem_filter.mp hj).2) (filtComm Q K d)
  unfold partialProd
  by_cases hi : i ∈ K
  · rw [ite_eq_left hi]
    by_cases hd : Q.chi.colour i = d
    · rw [h1 _ (Finset.mem_filter.mpr ⟨hi,hd⟩), colour_coeff_at Q d i hd]
    · rw [h0 i (by simp [hd]), colour_coeff_away Q d i hd]
  · rw [ite_eq_right hi, h0 i (by simp [hi])]

theorem partial_invol (K : Finset Q.B) (d : Bool) (x : Label Q) :
    grp Q (partialProd Q K d) (grp Q (partialProd Q K d) x) = x := by
  have aux (T : Finset Q.B) (p : (↑T : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) :
      (T.noncommProd Q.cs.simple p)^2 = 1 := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert i T hi ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
      rw [Commute.mul_pow, Q.cs.simple_sq, ih, one_mul]
      apply Finset.noncommProd_commute
      intro j hj
      exact p (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj) (fun e => hi (e ▸ hj))
  rw [← grp_mul, ← sq, partialProd, aux _ (filtComm Q K d), grp_one]

theorem partial_support (K : Finset Q.B) (d : Bool) {x : Label Q} (hx : Supported Q K x) :
    Supported Q K (grp Q (partialProd Q K d) x) := by
  intro i hi
  rw [partial_coordinate, ite_eq_right hi, hx i hi]

theorem supported_pair_turn (K : Finset Q.B) (d : Bool) {x y : Label Q}
    (hx : Supported Q K x) (hy : Supported Q K y) :
    euler Q d (grp Q (partialProd Q K d) x) (grp Q (partialProd Q K d) y) = euler Q d y x := by
  rw [euler_coord, euler_coord]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ K
  · have step (z : Label Q) := partial_coordinate Q K d i z
    simp only [hi, ite_true] at step
    by_cases hd : Q.chi.colour i = d
    · rw [ite_eq_left hd, ite_eq_left hd, ← step (grp Q (partialProd Q K d) y), partial_invol, step]
      ring
    · rw [ite_eq_right hd, ite_eq_right hd, step, step, colour_coeff_away Q d i hd, colour_coeff_away Q d i hd]
      ring
  · rw [partial_coordinate, ite_eq_right hi, hx i hi, hy i hi, zero_mul, zero_mul]

def Linked (x y : Label Q) : Prop :=
  (IsNonneg x ∧ IsNonneg y ∧ ∀ d, 0 ≤ euler Q d x y) ∨
    (∃ i, x = -simpleRoot i ∧ y i = 0) ∨ (∃ i, y = -simpleRoot i ∧ x i = 0)

theorem linked_comm (x y : Label Q) : Linked Q x y ↔ Linked Q y x := by
  suffices h : ∀ x y, Linked Q x y → Linked Q y x from ⟨h _ _, h _ _⟩
  intro u v h
  rcases h with ⟨hu,hv,h⟩ | h | h
  · refine Or.inl ⟨hv,hu,fun d => ?_⟩
    have he := euler_swap Q (!d) u v
    simp only [Bool.not_not] at he
    rw [he]
    exact h _
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem nonneg_ne_neg {y : Label Q} (hy : IsNonneg y) (i : Q.B) : y ≠ -simpleRoot i := by
  intro h
  have hh := hy i
  norm_num [h, simpleRoot] at hh

theorem linked_negative (i : Q.B) (y : Label Q) : Linked Q (-simpleRoot i) y ↔ y i = 0 := by
  constructor
  · rintro (⟨h,_,_⟩ | ⟨j,he,hj⟩ | ⟨j,rfl,hj⟩)
    · exact (nonneg_ne_neg Q h i rfl).elim
    · have hj' : i = j := by
        by_contra hh
        have ev := congrArg (fun z : Label Q => z i) he
        simp [simpleRoot, hh] at ev
      simpa [hj'] using hj
    · by_cases h : i = j
      · subst j; exact hj
      · simp [simpleRoot, h]
  · intro h
    exact Or.inr (Or.inl ⟨i,rfl,h⟩)

theorem linked_positive {x y : Label Q} (hx : IsNonneg x) (hy : IsNonneg y) :
    Linked Q x y ↔ ∀ d, 0 ≤ euler Q d x y := by
  constructor
  · rintro (⟨_,_,h⟩ | ⟨i,h,_⟩ | ⟨i,h,_⟩)
    · exact h
    · exact (nonneg_ne_neg Q hx i h).elim
    · exact (nonneg_ne_neg Q hy i h).elim
  · exact fun h => Or.inl ⟨hx,hy,h⟩

open Classical in
noncomputable def halfTurn (K : Finset Q.B) (d : Bool) (x : Label Q) : Label Q :=
  if ∃ i, Q.chi.colour i ≠ d ∧ x = -simpleRoot i then x else grp Q (partialProd Q K d) x

theorem half_pos (K : Finset Q.B) (d : Bool) {x : Label Q} (hx : IsNonneg x) :
    halfTurn Q K d x = grp Q (partialProd Q K d) x := by
  apply ite_eq_right
  exact fun ⟨i,_,he⟩ => nonneg_ne_neg Q hx i he

theorem half_negative (K : Finset Q.B) (d : Bool) {i : Q.B} (hi : i ∈ K) :
    halfTurn Q K d (-simpleRoot i) = if Q.chi.colour i = d then simpleRoot i else -simpleRoot i := by
  classical
  by_cases hd : Q.chi.colour i = d
  · have hex : ¬ ∃ j, Q.chi.colour j ≠ d ∧ (-simpleRoot i : Label Q) = -simpleRoot j := by
      rintro ⟨j,hj,he⟩
      have hij : i ≠ j := fun h => hj (h ▸ hd)
      have ev := congrArg (fun y : Label Q => y i) he
      simp [simpleRoot, hij] at ev
    rw [halfTurn, ite_eq_right hex, ite_eq_left hd, map_neg]
    obtain ⟨_,_,_,neg,_⟩ := partial_splits Q d (K.filter (fun j => Q.chi.colour j = d))
      (fun j hj => (Finset.mem_filter.mp hj).2) (filtComm Q K d)
    rw [partialProd, neg i (Finset.mem_filter.mpr ⟨hi,hd⟩), neg_neg]
  · rw [halfTurn, ite_eq_left ⟨i,hd,rfl⟩, ite_eq_right hd]

theorem half_simple (K : Finset Q.B) (d : Bool) {i : Q.B} (hi : i ∈ K) (hd : Q.chi.colour i = d) :
    halfTurn Q K d (simpleRoot i) = -simpleRoot i := by
  have hnn : IsNonneg (simpleRoot i : Label Q) := by intro j; simp [simpleRoot, Finsupp.single_apply]; split <;> norm_num
  rw [half_pos Q K d hnn]
  exact (partial_splits Q d (K.filter (fun j => Q.chi.colour j = d))
    (fun j hj => (Finset.mem_filter.mp hj).2) (filtComm Q K d)).2.2.2.1 i (Finset.mem_filter.mpr ⟨hi,hd⟩)

theorem allowed_neg_index {K : Finset Q.B} {i : Q.B} (h : Allowed Q K (-simpleRoot i)) : i ∈ K := by
  by_contra hi
  have := h.2 i hi
  norm_num [simpleRoot] at this

theorem simple_positive (i : Q.B) : (simpleRoot i : Label Q) ∈ positiveRoots Q.cs := by
  refine ⟨⟨1,i,grp_one Q _⟩,fun j => ?_⟩
  simp [simpleRoot, Finsupp.single_apply]
  split <;> norm_num

theorem half_pos_or_simple (K : Finset Q.B) (d : Bool) {x : Label Q} (hx : x ∈ positiveRoots Q.cs) :
    halfTurn Q K d x ∈ positiveRoots Q.cs ∨
      ∃ i ∈ K, Q.chi.colour i = d ∧ x = simpleRoot i ∧ halfTurn Q K d x = -simpleRoot i := by
  classical
  by_cases hex : ∃ i ∈ K, Q.chi.colour i = d ∧ x = simpleRoot i
  · obtain ⟨i,hi,hd,rfl⟩ := hex
    exact Or.inr ⟨i,hi,hd,rfl,half_simple Q K d hi hd⟩
  · left
    rw [half_pos Q K d hx.2]
    apply (partial_splits Q d (K.filter (fun j => Q.chi.colour j = d))
      (fun j hj => (Finset.mem_filter.mp hj).2) (filtComm Q K d)).2.2.2.2 x hx
    intro i hi he
    exact hex ⟨i,(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2,he⟩

theorem half_allowed {K : Finset Q.B} (d : Bool) {x : Label Q} (hx : Allowed Q K x) :
    Allowed Q K (halfTurn Q K d x) := by
  refine ⟨?_,?_⟩
  · apply (mem_aPos ..).mpr
    rcases (mem_aPos ..).mp hx.1 with hp | ⟨i,rfl⟩
    · rcases half_pos_or_simple Q K d hp with hp | ⟨i,_,_,_,h⟩
      · exact Or.inl hp
      · exact Or.inr ⟨i,h⟩
    · rw [half_negative Q K d (allowed_neg_index Q hx)]
      split
      · exact Or.inl (simple_positive Q i)
      · exact Or.inr ⟨i,rfl⟩
  · unfold halfTurn
    split
    · exact hx.2
    · exact partial_support Q K d hx.2

theorem half_invol {K : Finset Q.B} (d : Bool) {x : Label Q} (hx : Allowed Q K x) :
    halfTurn Q K d (halfTurn Q K d x) = x := by
  rcases (mem_aPos ..).mp hx.1 with hp | ⟨i,rfl⟩
  · rcases half_pos_or_simple Q K d hp with hp' | ⟨i,hi,hd,rfl,he⟩
    · rw [half_pos Q K d hp'.2, half_pos Q K d hp.2, partial_invol]
    · rw [he, half_negative Q K d hi, ite_eq_left hd]
  · have hi := allowed_neg_index Q hx
    by_cases hd : Q.chi.colour i = d
    · rw [half_negative Q K d hi, ite_eq_left hd, half_simple Q K d hi hd]
    · rw [half_negative Q K d hi, ite_eq_right hd, half_negative Q K d hi, ite_eq_right hd]

theorem half_away (K : Finset Q.B) {d : Bool} {i : Q.B} (hd : Q.chi.colour i ≠ d)
    (x : Label Q) : halfTurn Q K d x i = x i := by
  unfold halfTurn
  split
  · rfl
  · rw [partial_coordinate, colour_coeff_away Q d i hd, ite_self]

theorem coeff_nonneg_away {K : Finset Q.B} {y : Label Q} (hy : Allowed Q K y)
    {i : Q.B} (hne : y ≠ -simpleRoot i) : 0 ≤ y i := by
  rcases (mem_aPos ..).mp hy.1 with hp | ⟨j,rfl⟩
  · exact hp.2 i
  · have hij : i ≠ j := fun e => hne (e ▸ rfl)
    simp [simpleRoot, hij]

theorem half_link_simple {K : Finset Q.B} {d : Bool} {i : Q.B} (hi : i ∈ K) (hd : Q.chi.colour i = d)
    {y : Label Q} (hy : Allowed Q K y) (hp : IsNonneg y) (hne : simpleRoot i ≠ y)
    (h : 0 ≤ euler Q d (simpleRoot i) y) : Linked Q (-simpleRoot i) (halfTurn Q K d y) := by
  rw [linked_negative]
  have hy' := half_allowed Q d hy
  have hne' : halfTurn Q K d y ≠ -simpleRoot i := by
    intro e
    have he := congrArg (halfTurn Q K d) e
    rw [half_invol Q d hy, half_negative Q K d hi, ite_eq_left hd] at he
    exact hne he.symm
  apply le_antisymm _ (coeff_nonneg_away Q hy' hne')
  rw [euler_simple, ite_eq_left hd] at h
  rwa [half_pos Q K d hp, partial_coordinate, ite_eq_left hi, ← neg_nonneg]

theorem half_link_negative {K : Finset Q.B} {d : Bool} {i : Q.B} (hi : i ∈ K)
    {y : Label Q} (hy : Allowed Q K y) (hy0 : y i = 0) :
    Linked Q (halfTurn Q K d (-simpleRoot i)) (halfTurn Q K d y) := by
  rw [half_negative Q K d hi]
  by_cases hd : Q.chi.colour i = d
  · rw [ite_eq_left hd]
    have hy' := half_allowed Q d hy
    rcases (mem_aPos ..).mp hy'.1 with hp | ⟨j,hj⟩
    · apply (linked_positive Q (simple_positive Q i).2 hp.2).mpr
      intro b
      rw [euler_simple]
      by_cases he : b = d
      · subst b
        rw [ite_eq_left hd, ← partial_coordinate Q K d i (halfTurn Q K d y) |>.trans (ite_eq_left hi)]
        rw [← half_pos Q K d hp.2, half_invol Q d hy, hy0, neg_zero]
      · rw [ite_eq_right (fun h => he (h.symm.trans hd))]
        exact hp.2 i
    · rw [hj, linked_comm, linked_negative]
      have hji : j ≠ i := by
        rintro rfl
        have hb := congrArg (halfTurn Q K d) hj
        rw [half_invol Q d hy, half_negative Q K d hi, ite_eq_left hd] at hb
        simp [hb,simpleRoot] at hy0
      simp [simpleRoot, hji]
  · rw [ite_eq_right hd, linked_negative, half_away Q K hd, hy0]

theorem half_link_forward {K : Finset Q.B} (d : Bool) {x y : Label Q}
    (hx : Allowed Q K x) (hy : Allowed Q K y) (hne : x ≠ y) (h : Linked Q x y) :
    Linked Q (halfTurn Q K d x) (halfTurn Q K d y) := by
  rcases h with ⟨px,py,ineq⟩ | ⟨i,rfl,hy0⟩ | ⟨j,rfl,hx0⟩
  · rcases half_pos_or_simple Q K d ⟨apos_root Q hx.1,px⟩ with hx' | ⟨i,hi,hd,rfl,he⟩
    · rcases half_pos_or_simple Q K d ⟨apos_root Q hy.1,py⟩ with hy' | ⟨j,hj,hd,rfl,he⟩
      · apply (linked_positive Q hx'.2 hy'.2).mpr
        rw [half_pos Q K d px, half_pos Q K d py]
        intro b
        by_cases hb : b = d
        · subst b
          rw [supported_pair_turn Q K d hx.2 hy.2, ← euler_swap Q d y x]
          exact ineq _
        · have hd : b = !d := by cases b <;> cases d <;> simp_all
          rw [hd, euler_swap, supported_pair_turn Q K d hy.2 hx.2]
          exact ineq _
      · rw [he, linked_comm]
        apply half_link_simple Q hj hd hx px (Ne.symm hne)
        rw [← euler_swap Q d]
        exact ineq _
    · rw [he]
      exact half_link_simple Q hi hd hy py hne (ineq d)
  · exact half_link_negative Q (allowed_neg_index Q hx) hy hy0
  · exact (linked_comm Q _ _).mpr (half_link_negative Q (allowed_neg_index Q hy) hx hx0)

theorem half_inj {K : Finset Q.B} (d : Bool) {x y : Label Q}
    (hx : Allowed Q K x) (hy : Allowed Q K y) (h : halfTurn Q K d x = halfTurn Q K d y) : x = y := by
  have e := congrArg (halfTurn Q K d) h
  rwa [half_invol Q d hx, half_invol Q d hy] at e

theorem half_link {K : Finset Q.B} (d : Bool) {x y : Label Q}
    (hx : Allowed Q K x) (hy : Allowed Q K y) (hne : x ≠ y) :
    Linked Q (halfTurn Q K d x) (halfTurn Q K d y) ↔ Linked Q x y := by
  constructor
  · intro h
    have h' := half_link_forward Q d (half_allowed Q d hx) (half_allowed Q d hy)
      (fun e => hne (half_inj Q d hx hy e)) h
    rwa [half_invol Q d hx, half_invol Q d hy] at h'
  · exact half_link_forward Q d hx hy hne

noncomputable def doubleTurn (K : Finset Q.B) (x : Label Q) :=
  halfTurn Q K true (halfTurn Q K false x)

theorem double_allowed {K : Finset Q.B} {x : Label Q} (hx : Allowed Q K x) :
    Allowed Q K (doubleTurn Q K x) := half_allowed Q true (half_allowed Q false hx)

theorem turns_allowed {K : Finset Q.B} {x : Label Q} (hx : Allowed Q K x) (n : ℕ) :
    Allowed Q K ((doubleTurn Q K)^[n] x) := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact double_allowed Q ih

theorem double_linear {K : Finset Q.B} {x : Label Q} (hx : x ∈ positiveRoots Q.cs)
    (hd : IsNonneg (doubleTurn Q K x)) :
    doubleTurn Q K x = grp Q (partialProd Q K true * partialProd Q K false) x := by
  unfold doubleTurn at *
  rcases half_pos_or_simple Q K false hx with hp | ⟨i,hi,hc,_,he⟩
  · rw [half_pos Q K true hp.2, half_pos Q K false hx.2, grp_mul]
  · rw [he, half_negative Q K true hi, ite_eq_right (by simp [hc])] at hd
    exact (nonneg_ne_neg Q hd i rfl).elim

theorem partial_fixed_zero (K : Finset Q.B) {x : Label Q} (hs : Supported Q K x)
    (hf : grp Q (partialProd Q K true * partialProd Q K false) x = x) : x = 0 := by
  have eq := congrArg (grp Q (partialProd Q K true)) hf
  rw [grp_mul, partial_invol] at eq
  have orth (i : Q.B) (hi : i ∈ K) : form Q (simpleRoot i) x = 0 := by
    have ev := congrArg (fun z : Label Q => z i) eq
    change (grp Q (partialProd Q K false) x) i = (grp Q (partialProd Q K true) x) i at ev
    rw [partial_coordinate, partial_coordinate, ite_eq_left hi, ite_eq_left hi] at ev
    have hsimp : (grp Q (Q.cs.simple i) x) i = x i := by
      cases hd : Q.chi.colour i
      · rwa [colour_coeff_at Q false i hd, colour_coeff_away Q true i (by simp [hd])] at ev
      · rw [colour_coeff_at Q true i hd, colour_coeff_away Q false i (by simp [hd])] at ev
        exact ev.symm
    rw [simple_action] at hsimp
    simp [simpleRoot] at hsimp
    exact hsimp
  by_contra hn
  have heq : x = ∑ j, x j • simpleRoot j := by ext j; simp [simpleRoot]
  have hh : form Q x x = 0 := calc
    _ = form Q (∑ j, x j • simpleRoot j) x := congrArg (fun z => form Q z x) heq
    _ = 0 := by
      simp only [form, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ K
      · exact mul_eq_zero_of_right _ (orth i hi)
      · rw [hs i hi, zero_mul]
  exact (F16.Glue.geometricForm_pos Q.cs x hn).ne' hh

theorem rotate_to_negative {K : Finset Q.B} {x : Label Q} (hx : Allowed Q K x) :
    ∃ n i, (doubleTurn Q K)^[n] x = -simpleRoot i := by
  classical
  by_contra! hn
  let c := partialProd Q K true * partialProd Q K false
  have pos (n : ℕ) : (doubleTurn Q K)^[n] x ∈ positiveRoots Q.cs := by
    rcases (mem_aPos ..).mp (turns_allowed Q hx n).1 with hp | ⟨i,he⟩
    · exact hp
    · exact (hn n i he).elim
  have lin (n : ℕ) : (doubleTurn Q K)^[n] x = grp Q (c^n) x := by
    induction n with
    | zero => simp [grp_one]
    | succ n ih =>
      have h := (pos (n+1)).2
      rw [Function.iterate_succ_apply'] at h ⊢
      rw [double_linear Q (pos n) h, ih, pow_succ']
      exact (grp_mul Q c (c^n) x).symm
  let t : ℕ → Label Q := fun n => grp Q (c^n) x
  let v := ∑ k ∈ Finset.range (orderOf c), t k
  have atSum (S : Finset ℕ) (i : Q.B) : (∑ j ∈ S, t j) i = ∑ j ∈ S, t j i := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih => simp [hj]
  have hv : Supported Q K v := by
    intro i hi
    rw [show v i = _ from atSum _ i]
    exact Finset.sum_eq_zero fun k _ => (lin k ▸ (turns_allowed Q hx k).2) i hi
  have step (n : ℕ) : grp Q c (t n) = t (n+1) := by simp only [t,pow_succ',grp_mul]
  have hfix : grp Q c v = v := by
    dsimp only [v]
    rw [map_sum]
    simp_rw [step]
    have h1 := Finset.sum_range_succ' t (orderOf c)
    have h2 := Finset.sum_range_succ t (orderOf c)
    have hz : t (orderOf c) = t 0 := by simp [t,pow_orderOf_eq_one]
    rw [hz] at h2
    exact add_right_cancel (h1.symm.trans h2)
  have vz := partial_fixed_zero Q K hv hfix
  have hpos : 0 < orderOf c := orderOf_pos c
  have hnz : x ≠ 0 := by
    obtain ⟨w,i,he⟩ := apos_root Q hx.1
    change grp Q w (simpleRoot i) = x at he
    intro h
    have hzero : (simpleRoot i : Label Q) = 0 := grp_inj Q w (he.trans (h.trans (map_zero _).symm))
    have := congrArg (fun z : Label Q => z i) hzero
    simp [simpleRoot] at this
  apply hnz
  ext i
  have hval := congrArg (fun z : Label Q => z i) vz
  change v i = 0 at hval
  rw [show v i = _ from atSum _ i] at hval
  have hle : t 0 i ≤ ∑ j ∈ Finset.range (orderOf c), t j i :=
    Finset.single_le_sum (fun j _ => lin j ▸ (pos j).2 i) (Finset.mem_range.mpr hpos)
  rw [hval] at hle
  exact le_antisymm (by simpa [t,grp_one] using hle) ((pos 0).2 i)

theorem univ_turn {x : Label Q} (hx : x ∈ aPos Q.cs) : doubleTurn Q Finset.univ x = Rphi Q.chi x := by
  classical
  have prod (d : Bool) : partialProd Q Finset.univ d = Q.chi.prod d := rfl
  have allowed : Allowed Q Finset.univ x := ⟨hx,by simp [Supported]⟩
  unfold doubleTurn Rphi
  by_cases hw : ∃ i, Q.chi.colour i = false ∧ x = simpleRoot i
  · rw [ite_eq_left hw]
    obtain ⟨i,hi,rfl⟩ := hw
    rw [half_simple Q _ false (Finset.mem_univ _) hi, half_negative Q _ true (Finset.mem_univ _),
      ite_eq_right (by simp [hi])]
  · rw [ite_eq_right hw]
    by_cases hb : ∃ i, Q.chi.colour i = true ∧ x = -simpleRoot i
    · rw [ite_eq_left hb]
      obtain ⟨i,hi,rfl⟩ := hb
      rw [half_negative Q _ false (Finset.mem_univ _), ite_eq_right (by simp [hi]),
        half_negative Q _ true (Finset.mem_univ _), ite_eq_left hi, neg_neg]
    · rw [ite_eq_right hb]
      have hwhite : halfTurn Q Finset.univ false x = grp Q (Q.chi.prod false) x := by
        unfold halfTurn
        rw [ite_eq_right, prod]
        rintro ⟨i,hi,he⟩
        exact hb ⟨i,by simpa using hi,he⟩
      have hpos : halfTurn Q Finset.univ false x ∈ positiveRoots Q.cs := by
        rcases (mem_aPos ..).mp hx with hp | ⟨i,rfl⟩
        · rcases half_pos_or_simple Q Finset.univ false hp with h | ⟨i,_,hi,he,_⟩
          · exact h
          · exact (hw ⟨i,hi,he⟩).elim
        · have hi : Q.chi.colour i = false := by
            cases hd : Q.chi.colour i
            · rfl
            · exact (hb ⟨i,hd,rfl⟩).elim
          rw [half_negative Q _ false (Finset.mem_univ _), ite_eq_left hi]
          exact simple_positive Q i
      rw [half_pos Q _ true hpos.2, hwhite, prod]
      exact (grp_mul Q _ _ _).symm

theorem compat_iff_linked {x y : Label Q} (hx : x ∈ aPos Q.cs) (hy : y ∈ aPos Q.cs) (hne : x ≠ y) :
    Compat Q.chi x y ↔ Linked Q x y := by
  let f := doubleTurn Q Finset.univ
  have allow {a : Label Q} (h : a ∈ aPos Q.cs) : Allowed Q Finset.univ a := ⟨h,by simp [Supported]⟩
  have rotate {a : Label Q} (ha : a ∈ aPos Q.cs) (n : ℕ) : f^[n] a = (Rphi Q.chi)^[n] a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      exact univ_turn Q (turns_allowed Q (allow ha) n).1
  have pair (n : ℕ) : f^[n] x ≠ f^[n] y ∧ (Linked Q (f^[n] x) (f^[n] y) ↔ Linked Q x y) := by
    induction n with
    | zero => exact ⟨hne,Iff.rfl⟩
    | succ n ih =>
      have ax := turns_allowed Q (allow hx) n
      have ay := turns_allowed Q (allow hy) n
      have ne := fun e => ih.1 (half_inj Q false ax ay e)
      have ax' := half_allowed Q false ax
      have ay' := half_allowed Q false ay
      simp only [Function.iterate_succ_apply']
      exact ⟨fun e => ne (half_inj Q true ax' ay' e), (half_link Q true ax' ay' ne).trans
        ((half_link Q false ax ay ih.1).trans ih.2)⟩
  constructor
  · rintro ⟨n,i,he,hj⟩
    rw [← rotate hx] at he
    rw [← rotate hy] at hj
    exact (pair n).2.mp (he ▸ (linked_negative Q i _).mpr hj)
  · intro h
    obtain ⟨n,i,he⟩ := rotate_to_negative Q (allow hx)
    have hv := (pair n).2.mpr h
    change f^[n] x = -simpleRoot i at he
    rw [he, linked_negative] at hv
    exact ⟨n,i,(rotate hx n).symm.trans he,by rwa [← rotate hy]⟩

def MaxFace (K : Finset Q.B) (C : Finset (Label Q)) : Prop :=
  (∀ x ∈ C, Allowed Q K x) ∧
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → Linked Q x y) ∧
    ∀ x, Allowed Q K x → (∀ y ∈ C, x ≠ y → Linked Q x y) → x ∈ C

theorem gamma_spec (C : Finset (Label Q)) : C ∈ gammaC Q.chi ↔
    C ⊆ aPos Q.cs ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Compat Q.chi x y := by
  simp only [gammaC, Finset.mem_filter, Finset.mem_powerset]

theorem maxFace_of_cluster {C : Finset (Label Q)} (hc : IsCluster Q C) : MaxFace Q Finset.univ C := by
  classical
  obtain ⟨hC,hm⟩ := hc
  obtain ⟨hv,hpair⟩ := (gamma_spec Q C).mp hC
  refine ⟨fun x hh => ⟨hv hh, by simp [Supported]⟩, ?_, ?_⟩
  · intro x hx y hy hn
    exact (compat_iff_linked Q (hv hx) (hv hy) hn).mp (hpair x hx y hy hn)
  · intro x hx h
    have hi : insert x C ∈ gammaC Q.chi := by
      apply (gamma_spec Q _).mpr
      refine ⟨Finset.insert_subset hx.1 hv, ?_⟩
      intro a ha b hb hn
      rcases Finset.mem_insert.mp ha with rfl | hac
      · have hb' := (Finset.mem_insert.mp hb).resolve_left (Ne.symm hn)
        exact (compat_iff_linked Q hx.1 (hv hb') hn).mpr (h b hb' hn)
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · exact (compat_iff_linked Q (hv hac) hx.1 hn).mpr ((linked_comm Q _ _).mp (h a hac hn.symm))
        · exact hpair a hac b hb hn
    rw [hm _ hi (Finset.subset_insert ..)]
    exact Finset.mem_insert_self ..

theorem maxFace_half {K : Finset Q.B} {C : Finset (Label Q)} (h : MaxFace Q K C) (d : Bool) :
    MaxFace Q K (C.image (halfTurn Q K d)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact half_allowed Q d (h.1 x hx)
  · intro z hz t ht hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
    have hne : x ≠ y := fun e => hn (congrArg _ e)
    exact half_link_forward Q d (h.1 _ hx) (h.1 _ hy) hne (h.2.1 _ hx _ hy hne)
  · intro z hz hpair
    have hrev := half_allowed Q d hz
    refine Finset.mem_image.mpr ⟨halfTurn Q K d z, h.2.2 _ hrev ?_, half_invol Q d hz⟩
    intro y hy hn
    have hne : z ≠ halfTurn Q K d y := by
      intro he
      apply hn
      rw [he, half_invol Q d (h.1 _ hy)]
    have hh := half_link_forward Q d hz (half_allowed Q d (h.1 _ hy)) hne
      (hpair _ (Finset.mem_image_of_mem _ hy) hne)
    rwa [half_invol Q d (h.1 _ hy)] at hh

def FullRank (K : Finset Q.B) (C : Finset (Label Q)) : Prop :=
  C.card = K.card ∧ ∀ x, Supported Q K x → x ∈ Submodule.span ℝ (↑C : Set (Label Q))

theorem rank_before_half {K : Finset Q.B} {C : Finset (Label Q)} (h : MaxFace Q K C) (d : Bool)
    (pos : ∀ x ∈ C, IsNonneg x) (h' : FullRank Q K (C.image (halfTurn Q K d))) : FullRank Q K C := by
  classical
  have hc : (C.image (halfTurn Q K d)).card = C.card :=
    Finset.card_image_of_injOn (fun _ hx _ hy => half_inj Q d (h.1 _ hx) (h.1 _ hy))
  refine ⟨hc.symm.trans h'.1, ?_⟩
  intro x hx
  have sub : Submodule.span ℝ (↑(C.image (halfTurn Q K d)) : Set (Label Q)) ≤
      (Submodule.span ℝ (↑C : Set (Label Q))).comap (grp Q (partialProd Q K d)) := by
    apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    change grp Q (partialProd Q K d) (halfTurn Q K d a) ∈ Submodule.span ℝ (↑C : Set (Label Q))
    rw [half_pos Q K d (pos _ ha), partial_invol]
    exact Submodule.subset_span ha
  have hh := sub (h'.2 _ (partial_support Q K d hx))
  change grp Q (partialProd Q K d) (grp Q (partialProd Q K d) x) ∈ Submodule.span ℝ (↑C : Set (Label Q)) at hh
  rwa [partial_invol] at hh

theorem rank_at_negative {K : Finset Q.B} {C : Finset (Label Q)} (h : MaxFace Q K C)
    {i : Q.B} (hm : -simpleRoot i ∈ C)
    (smaller : ∀ D, MaxFace Q (K.erase i) D → FullRank Q (K.erase i) D) : FullRank Q K C := by
  classical
  let D := C.erase (-simpleRoot i)
  have hi := allowed_neg_index Q (h.1 _ hm)
  have allowedD (y : Label Q) (hy : y ∈ D) : Allowed Q (K.erase i) y := by
    obtain ⟨hn,hy'⟩ := Finset.mem_erase.mp hy
    refine ⟨(h.1 _ hy').1, ?_⟩
    intro j hj
    by_cases he : j = i
    · subst j
      exact (linked_negative Q i y).mp (h.2.1 _ hm _ hy' hn.symm)
    · exact (h.1 _ hy').2 j (fun hk => hj (Finset.mem_erase.mpr ⟨he,hk⟩))
  have md : MaxFace Q (K.erase i) D := by
    refine ⟨allowedD, fun x hx y hy hn =>
      h.2.1 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hn, ?_⟩
    intro x hx hpair
    have zeroI := hx.2 i (Finset.notMem_erase i K)
    have hne : x ≠ -simpleRoot i := by
      intro he
      simp [he,simpleRoot] at zeroI
    have hxK : Allowed Q K x := ⟨hx.1,fun j hj => hx.2 j (fun he => hj (Finset.mem_of_mem_erase he))⟩
    apply Finset.mem_erase.mpr
    refine ⟨hne, h.2.2 x hxK ?_⟩
    intro y hy hxy
    by_cases he : y = -simpleRoot i
    · rw [he, linked_comm, linked_negative]
      exact zeroI
    · exact hpair y (Finset.mem_erase.mpr ⟨he,hy⟩) hxy
  obtain ⟨hcard,spanD⟩ := smaller D md
  refine ⟨?_,?_⟩
  · have h1 := Finset.card_erase_add_one hm
    have h2 := Finset.card_erase_add_one hi
    change (C.erase (-simpleRoot i)).card = (K.erase i).card at hcard
    omega
  · intro x hx
    let y := x - x i • simpleRoot i
    have hy : Supported Q (K.erase i) y := by
      intro j hj
      by_cases he : i = j
      · subst j; simp [y,simpleRoot]
      · have hjk : j ∉ K := fun hk => hj (Finset.mem_erase.mpr ⟨Ne.symm he,hk⟩)
        simp [y,simpleRoot,he,hx j hjk]
    have he : y ∈ Submodule.span ℝ (↑C : Set (Label Q)) :=
      (Submodule.span_mono (show (↑D : Set (Label Q)) ⊆ ↑C from fun _ hz => Finset.mem_of_mem_erase hz)) (spanD y hy)
    have hv : simpleRoot i ∈ Submodule.span ℝ (↑C : Set (Label Q)) := by
      simpa only [neg_neg] using (Submodule.span ℝ (↑C : Set (Label Q))).neg_mem (Submodule.subset_span hm)
    have had := (Submodule.span ℝ (↑C : Set (Label Q))).add_mem he
      ((Submodule.span ℝ (↑C : Set (Label Q))).smul_mem (x i) hv)
    simpa only [y,sub_add_cancel] using had

theorem maxFace_fullRank (K : Finset Q.B) (C : Finset (Label Q)) (hc : MaxFace Q K C) :
    FullRank Q K C := by
  classical
  induction n : K.card using Nat.strong_induction_on generalizing K C with
  | h n ih =>
    have rankNeg {D : Finset (Label Q)} (hd : MaxFace Q K D) {i} (hi : -simpleRoot i ∈ D) :
        FullRank Q K D := by
      apply rank_at_negative Q hd hi
      intro T hT
      exact ih (K.erase i).card (n ▸ Finset.card_erase_lt_of_mem (allowed_neg_index Q (hd.1 _ hi))) _ _ hT rfl
    by_contra nr
    have allpos {D : Finset (Label Q)} (hd : MaxFace Q K D) (hr : ¬FullRank Q K D) :
        ∀ x ∈ D, IsNonneg x := by
      intro x hx
      rcases (mem_aPos ..).mp (hd.1 x hx).1 with hp | ⟨i,rfl⟩
      · exact hp.2
      · exact (hr (rankNeg hd hx)).elim
    have badTurn {D : Finset (Label Q)} (d : Bool) (hd : MaxFace Q K D) (hr : ¬FullRank Q K D) :
        MaxFace Q K (D.image (halfTurn Q K d)) ∧ ¬FullRank Q K (D.image (halfTurn Q K d)) :=
      ⟨maxFace_half Q hd d, fun h => hr (rank_before_half Q hd d (allpos hd hr) h)⟩
    have ex : C.Nonempty := by
      by_contra hempty
      have emp : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
      subst C
      have ke : K = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have ha : Allowed Q K (-simpleRoot i) :=
          ⟨(mem_aPos ..).mpr (Or.inr ⟨i,rfl⟩),fun j hj => by
            have he : j ≠ i := fun e => hj (e ▸ hi)
            simp [simpleRoot,he]⟩
        exact Finset.notMem_empty _ (hc.2.2 _ ha (by simp))
      subst K
      apply nr
      refine ⟨rfl,fun x hx => ?_⟩
      have hz : x = 0 := by ext i; exact hx i (Finset.notMem_empty i)
      rw [hz]
      exact Submodule.zero_mem _
    obtain ⟨a,ha⟩ := ex
    obtain ⟨k,i,he⟩ := rotate_to_negative Q (hc.1 a ha)
    have badOrbit (b : ℕ) : ∃ D, MaxFace Q K D ∧ ¬FullRank Q K D ∧ (doubleTurn Q K)^[b] a ∈ D := by
      induction b with
      | zero => exact ⟨C,hc,nr,ha⟩
      | succ b h =>
        obtain ⟨D,hd,hr,hm⟩ := h
        obtain ⟨hw,rw'⟩ := badTurn false hd hr
        obtain ⟨hb,rb⟩ := badTurn true hw rw'
        exact ⟨_,hb,rb,by rw [Function.iterate_succ_apply']; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hm)⟩
    obtain ⟨D,hd,hr,hm⟩ := badOrbit k
    exact hr (rankNeg hd (he ▸ hm))

theorem clusterBases (Q : CoxFactor) : ClusterBases Q := by
  classical
  intro C hc
  obtain ⟨hcard,hspan⟩ := maxFace_fullRank Q Finset.univ C (maxFace_of_cluster Q hc)
  let v : (↑C) → Label Q := Subtype.val
  have hv : Submodule.span ℝ (Set.range v) = ⊤ := by
    apply top_unique
    intro x _
    have hr : Set.range v = (↑C : Set (Label Q)) := Subtype.range_coe
    rw [hr]
    exact hspan x (by simp [Supported])
  have hsize : Fintype.card (↑C) = Module.finrank ℝ (Label Q) := by
    simpa [Label, Module.finrank_finsupp_self] using hcard
  exact ⟨basisOfTopLeSpanOfCardEqFinrank v hv.ge hsize, fun i => by simp [v]⟩

def FaceOn (K : Finset Q.B) (S : Finset (Label Q)) : Prop :=
  (∀ a ∈ S, Allowed Q K a) ∧ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Linked Q a b)

theorem face_half {K : Finset Q.B} {S : Finset (Label Q)} (h : FaceOn Q K S) (d : Bool) :
    FaceOn Q K (S.image (halfTurn Q K d)) := by
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact half_allowed Q d (h.1 x hx)
  · intro z hz t ht hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
    have hne : x ≠ y := fun e => hn (congrArg _ e)
    exact half_link_forward Q d (h.1 _ hx) (h.1 _ hy) hne (h.2 _ hx _ hy hne)

noncomputable def negCoords (d : Bool) (x : Label Q) : Label Q :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm fun i => if Q.chi.colour i = d then 0 else min (x i) 0

theorem negCoords_apply (d : Bool) (x : Label Q) (i : Q.B) :
    negCoords Q d x i = if Q.chi.colour i = d then 0 else min (x i) 0 := by
  exact congrFun ((Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).apply_symm_apply
    (fun j => if Q.chi.colour j = d then 0 else min (x j) 0)) i

noncomputable def tropical (K : Finset Q.B) (d : Bool) (x : Label Q) : Label Q :=
  grp Q (partialProd Q K d) (x - negCoords Q d x) + negCoords Q d x

theorem negCoords_nonnegative (d : Bool) {x : Label Q} (h : IsNonneg x) : negCoords Q d x = 0 := by
  ext i
  simp [negCoords_apply, min_eq_right (h i)]

theorem tropical_label {K : Finset Q.B} (d : Bool) {x : Label Q} (h : Allowed Q K x) :
    tropical Q K d x = halfTurn Q K d x := by
  rcases (mem_aPos ..).mp h.1 with hp | ⟨i,rfl⟩
  · rw [half_pos Q K d hp.2, tropical, negCoords_nonnegative Q d hp.2, sub_zero, add_zero]
  · rw [half_negative Q K d (allowed_neg_index Q h)]
    by_cases hd : Q.chi.colour i = d
    · have hz : negCoords Q d (-simpleRoot i) = 0 := by
        ext j
        by_cases hij : i = j
        · subst j; simp [negCoords_apply, hd]
        · simp [negCoords_apply, simpleRoot, hij]
      rw [tropical, hz, sub_zero, add_zero, map_neg, ite_eq_left hd]
      have hh := half_simple Q K d (allowed_neg_index Q h) hd
      rw [half_pos Q K d (simple_positive Q i).2] at hh
      rw [hh, neg_neg]
    · have hz : negCoords Q d (-simpleRoot i) = -simpleRoot i := by
        ext j
        by_cases hij : i = j
        · subst j; simp [negCoords_apply, hd, simpleRoot]
        · simp [negCoords_apply, simpleRoot, hij]
      rw [tropical, hz, sub_self, map_zero, zero_add, ite_eq_right hd]

theorem coeff_sum {ι : Type*} (S : Finset ι) (z : ι → Label Q) (i : Q.B) :
    (∑ a ∈ S, z a) i = ∑ a ∈ S, z a i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [ha,ih]

theorem negCoords_sum {K : Finset Q.B} {S : Finset (Label Q)} (hs : FaceOn Q K S) (d : Bool)
    (t : Label Q → ℝ) (ht : ∀ a ∈ S, 0 ≤ t a) :
    negCoords Q d (∑ a ∈ S, t a • a) = ∑ a ∈ S, t a • negCoords Q d a := by
  classical
  ext i
  simp only [negCoords_apply, coeff_sum, Finsupp.smul_apply, smul_eq_mul]
  by_cases hd : Q.chi.colour i = d
  · simp [hd]
  · simp only [hd, ite_false]
    by_cases hn : -simpleRoot i ∈ S
    · have hle (a) (ha : a ∈ S) : a i ≤ 0 := by
        by_cases eq : -simpleRoot i = a
        · rw [← eq]; simp [simpleRoot]
        · exact le_of_eq ((linked_negative Q i _).mp (hs.2 _ hn _ ha eq))
      rw [min_eq_left (Finset.sum_nonpos fun a ha => mul_nonpos_of_nonneg_of_nonpos (ht a ha) (hle a ha))]
      exact Finset.sum_congr rfl fun a ha => by rw [min_eq_left (hle a ha)]
    · have hnn (a) (ha : a ∈ S) : 0 ≤ a i :=
        coeff_nonneg_away Q (hs.1 a ha) (fun eq => hn (eq ▸ ha))
      rw [min_eq_right (Finset.sum_nonneg fun a ha => mul_nonneg (ht a ha) (hnn a ha))]
      symm
      exact Finset.sum_eq_zero fun a ha => by rw [min_eq_right (hnn a ha),mul_zero]

theorem tropical_sum {K : Finset Q.B} {S : Finset (Label Q)} (hs : FaceOn Q K S) (d : Bool)
    (t : Label Q → ℝ) (ht : ∀ a ∈ S, 0 ≤ t a) :
    tropical Q K d (∑ a ∈ S, t a • a) = ∑ a ∈ S, t a • halfTurn Q K d a := by
  unfold tropical
  rw [negCoords_sum Q hs d t ht, ← Finset.sum_sub_distrib, map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← smul_sub, map_smul, ← smul_add]
  exact congrArg _ (tropical_label Q d (hs.1 a ha))

def ConePoint (S : Finset (Label Q)) (x : Label Q) : Prop :=
  ∃ t : Label Q → ℝ, (∀ a ∈ S, 0 ≤ t a) ∧ x = ∑ a ∈ S, t a • a

theorem conePoint_half {K : Finset Q.B} {S : Finset (Label Q)} (hs : FaceOn Q K S) (d : Bool)
    {x : Label Q} (hx : Allowed Q K x) (hc : ConePoint Q S x) :
    ConePoint Q (S.image (halfTurn Q K d)) (halfTurn Q K d x) := by
  classical
  obtain ⟨t,ht,he⟩ := hc
  refine ⟨fun a => t (halfTurn Q K d a), ?_, ?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    simpa only [half_invol Q d (hs.1 _ hb)] using ht b hb
  · rw [← tropical_label Q d hx, he, tropical_sum Q hs d t ht, Finset.sum_image]
    · exact Finset.sum_congr rfl fun a ha => by simp only [half_invol Q d (hs.1 _ ha)]
    · intro a ha b hb he
      exact half_inj Q d (hs.1 _ ha) (hs.1 _ hb) he

theorem root_in_cone {K : Finset Q.B} {S : Finset (Label Q)} (hs : FaceOn Q K S)
    {x : Label Q} (hx : Allowed Q K x) (hc : ConePoint Q S x) : x ∈ S := by
  classical
  by_contra hm
  obtain ⟨n,i,he⟩ := rotate_to_negative Q hx
  have advance (d : Bool) {T : Finset (Label Q)} (hT : FaceOn Q K T) {y : Label Q}
      (hy : Allowed Q K y) (hcT : ConePoint Q T y) (hn : y ∉ T) :
      FaceOn Q K (T.image (halfTurn Q K d)) ∧ ConePoint Q (T.image (halfTurn Q K d)) (halfTurn Q K d y) ∧
        halfTurn Q K d y ∉ T.image (halfTurn Q K d) := by
    refine ⟨face_half Q hT d,conePoint_half Q hT d hy hcT, ?_⟩
    intro he
    obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp he
    exact hn (half_inj Q d (hT.1 _ hb) hy eq ▸ hb)
  have orb (k : ℕ) : ∃ T, FaceOn Q K T ∧ ConePoint Q T ((doubleTurn Q K)^[k] x) ∧ (doubleTurn Q K)^[k] x ∉ T := by
    induction k with
    | zero => exact ⟨S,hs,hc,hm⟩
    | succ k ih =>
      obtain ⟨T,hT,hp,hn⟩ := ih
      have ha := turns_allowed Q hx k
      obtain ⟨hD,hd,hdn⟩ := advance false hT ha hp hn
      rw [Function.iterate_succ_apply']
      exact ⟨_,advance true hD (half_allowed Q false ha) hd hdn⟩
  obtain ⟨T,hT,hp,hn⟩ := orb n
  rw [he] at hp hn
  obtain ⟨t,ht,htot⟩ := hp
  have hz := congrArg (fun z : Label Q => z i) htot
  change (-simpleRoot i : Label Q) i = (∑ a ∈ T, t a • a) i at hz
  rw [coeff_sum] at hz
  have hnn : 0 ≤ ∑ a ∈ T, (t a • a) i :=
    Finset.sum_nonneg fun a ha => mul_nonneg (ht a ha) (coeff_nonneg_away Q (hT.1 _ ha) (fun e => hn (e ▸ ha)))
  rw [← hz] at hnn
  norm_num [simpleRoot] at hnn

/-- A compatible sum in which the distinguished label occurs with positive weight. -/
def UsesLabel (S : Finset (Label Q)) (a x : Label Q) : Prop :=
  a ∈ S ∧ ∃ t : Label Q → ℝ, (∀ b ∈ S, 0 ≤ t b) ∧ 0 < t a ∧ x = ∑ b ∈ S, t b • b

theorem cone_tropical {K : Finset Q.B} {S : Finset (Label Q)} (hs : FaceOn Q K S) (d : Bool)
    {x : Label Q} (hc : ConePoint Q S x) :
    ConePoint Q (S.image (halfTurn Q K d)) (tropical Q K d x) := by
  classical
  obtain ⟨t,ht,he⟩ := hc
  refine ⟨fun a => t (halfTurn Q K d a), ?_, ?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    simpa only [half_invol Q d (hs.1 _ hb)] using ht b hb
  · rw [he, tropical_sum Q hs d t ht, Finset.sum_image (fun a ha b hb e => half_inj Q d (hs.1 a ha) (hs.1 b hb) e)]
    exact Finset.sum_congr rfl fun a ha => by simp only [half_invol Q d (hs.1 _ ha)]

theorem uses_tropical {K : Finset Q.B} {S : Finset (Label Q)} (hs : FaceOn Q K S) (d : Bool)
    {a x : Label Q} (h : UsesLabel Q S a x) :
    UsesLabel Q (S.image (halfTurn Q K d)) (halfTurn Q K d a) (tropical Q K d x) := by
  classical
  obtain ⟨ha,t,ht,htpos,he⟩ := h
  refine ⟨Finset.mem_image_of_mem _ ha, fun b => t (halfTurn Q K d b), ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
    simpa only [half_invol Q d (hs.1 _ hb)] using ht b hb
  · simpa only [half_invol Q d (hs.1 _ ha)] using htpos
  · rw [he,tropical_sum Q hs d t ht, Finset.sum_image (fun a ha b hb e => half_inj Q d (hs.1 a ha) (hs.1 b hb) e)]
    exact Finset.sum_congr rfl fun b hb => by simp only [half_invol Q d (hs.1 _ hb)]

theorem support_in_other_cone {K : Finset Q.B} {S T : Finset (Label Q)}
    (hs : FaceOn Q K S) (ht : FaceOn Q K T) {a x : Label Q}
    (h : UsesLabel Q S a x) (hc : ConePoint Q T x) : a ∈ T := by
  classical
  by_contra hm
  let bad (z : Label Q) := ∃ (S T : Finset (Label Q)) (v : Label Q),
    FaceOn Q K S ∧ FaceOn Q K T ∧ UsesLabel Q S z v ∧ ConePoint Q T v ∧ z ∉ T
  have step (d : Bool) (z : Label Q) (hb : bad z) : bad (halfTurn Q K d z) := by
    obtain ⟨S,T,v,hS,hT,hu,hp,hn⟩ := hb
    refine ⟨_,_,_,face_half Q hS d,face_half Q hT d,uses_tropical Q hS d hu,cone_tropical Q hT d hp,?_⟩
    intro mem
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp mem
    exact hn (half_inj Q d (hT.1 _ hb) (hS.1 _ hu.1) he ▸ hb)
  have orb (n : ℕ) : bad ((doubleTurn Q K)^[n] a) := by
    induction n with
    | zero => exact ⟨S,T,x,hs,ht,h,hc,hm⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact step true _ (step false _ ih)
  obtain ⟨n,i,he⟩ := rotate_to_negative Q (hs.1 _ h.1)
  obtain ⟨U,V,v,hU,hV,hu,hv,hn⟩ := (he ▸ orb n : bad (-simpleRoot i))
  obtain ⟨hi,c,hc0,hcp,ec⟩ := hu
  obtain ⟨p,hp0,ep⟩ := hv
  have h1 : v i = -c (-simpleRoot i) := by
    rw [ec,coeff_sum,Finset.sum_eq_single (-simpleRoot i)]
    · simp [simpleRoot]
    · intro b hb hbi
      simp [((linked_negative Q i b).mp (hU.2 _ hi b hb hbi.symm))]
    · exact fun hni => (hni hi).elim
  have h2 : 0 ≤ v i := by
    rw [ep,coeff_sum]
    exact Finset.sum_nonneg fun b hb => mul_nonneg (hp0 b hb) (coeff_nonneg_away Q (hV.1 _ hb) (fun e => hn (e ▸ hb)))
  linarith

theorem tropical_invol (K : Finset Q.B) (d : Bool) (x : Label Q) :
    tropical Q K d (tropical Q K d x) = x := by
  have hn : negCoords Q d (tropical Q K d x) = negCoords Q d x := by
    ext i
    rw [negCoords_apply,negCoords_apply]
    by_cases hi : Q.chi.colour i = d
    · simp [hi]
    · rw [ite_eq_right hi, ite_eq_right hi]
      have h : tropical Q K d x i = x i := by
        simp only [tropical,Finsupp.add_apply,partial_coordinate,colour_coeff_away Q d i hi,ite_self,Finsupp.sub_apply]
        ring
      rw [h]
  change grp Q (partialProd Q K d) (tropical Q K d x - negCoords Q d (tropical Q K d x)) + negCoords Q d (tropical Q K d x) = x
  rw [hn]
  simp only [tropical,add_sub_cancel_right,partial_invol,sub_add_cancel]

theorem tropical_supported {K : Finset Q.B} (d : Bool) {x : Label Q} (hx : Supported Q K x) :
    Supported Q K (tropical Q K d x) := by
  intro i hi
  simp only [tropical,Finsupp.add_apply,partial_coordinate,ite_eq_right hi,Finsupp.sub_apply,sub_add_cancel]
  exact hx i hi

theorem positiveOrbit_zero (K : Finset Q.B) (x : Label Q)
    (hp : ∀ n : ℕ, IsNonneg (grp Q ((partialProd Q K true * partialProd Q K false)^n) x))
    (hs : Supported Q K x) : x = 0 := by
  classical
  let c := partialProd Q K true * partialProd Q K false
  let t (n : ℕ) := grp Q (c^n) x
  let v := ∑ j ∈ Finset.range (orderOf c), t j
  have hs' (n : ℕ) : Supported Q K (t n) := by
    induction n with
    | zero => simpa [t,grp_one] using hs
    | succ n ih =>
      have e : t (n+1) = grp Q (partialProd Q K true) (grp Q (partialProd Q K false) (t n)) := by
        simp only [t,pow_succ',grp_mul,c]
      rw [e]
      exact partial_support Q K true (partial_support Q K false ih)
  have hv : Supported Q K v := by
    intro i hi
    rw [show v i = _ from coeff_sum Q _ _ i]
    exact Finset.sum_eq_zero fun j _ => hs' j i hi
  have step (n : ℕ) : grp Q c (t n) = t (n+1) := by simp only [t,pow_succ',grp_mul]
  have hf : grp Q c v = v := by
    dsimp only [v]
    rw [map_sum]
    simp_rw [step]
    have h1 := Finset.sum_range_succ' t (orderOf c)
    have h2 := Finset.sum_range_succ t (orderOf c)
    rw [show t (orderOf c) = t 0 by simp [t,pow_orderOf_eq_one]] at h2
    exact add_right_cancel (h1.symm.trans h2)
  have vz := partial_fixed_zero Q K hv hf
  ext i
  have hval := congrArg (fun z : Label Q => z i) vz
  change v i = 0 at hval
  rw [show v i = _ from coeff_sum Q _ _ i] at hval
  have hle : t 0 i ≤ ∑ j ∈ Finset.range (orderOf c), t j i :=
    Finset.single_le_sum (fun j _ => hp j i) (Finset.mem_range.mpr (orderOf_pos c))
  rw [hval] at hle
  exact le_antisymm (by simpa [t,grp_one] using hle) (by simpa [grp_one] using hp 0 i)

theorem coneCover (K : Finset Q.B) (x : Label Q) (hx : Supported Q K x) :
    ∃ S, FaceOn Q K S ∧ ConePoint Q S x := by
  classical
  induction n : K.card using Nat.strong_induction_on generalizing K x with
  | h n ih =>
    let covered (z : Label Q) := ∃ S, FaceOn Q K S ∧ ConePoint Q S z
    have zeroCovered : covered 0 := ⟨∅,⟨by simp,by simp⟩,0,by simp,by simp⟩
    have negCovered (z : Label Q) (hz : Supported Q K z) (i : Q.B) (hneg : z i < 0) : covered z := by
      have hi : i ∈ K := by by_contra hn; exact hneg.ne (hz i hn)
      let y := z - z i • simpleRoot i
      have hy : Supported Q (K.erase i) y := by
        intro j hj
        by_cases hij : i = j
        · subst j; simp [y,simpleRoot]
        · have hjk : j ∉ K := fun hk => hj (Finset.mem_erase.mpr ⟨Ne.symm hij,hk⟩)
          simp [y,simpleRoot,hij,hz j hjk]
      obtain ⟨D,hD,t,ht,he⟩ := ih (K.erase i).card (by have hlt := Finset.card_erase_lt_of_mem hi; omega) _ _ hy rfl
      have hn : -simpleRoot i ∉ D := fun hb => Finset.notMem_erase i K (allowed_neg_index Q (hD.1 _ hb))
      have ha : Allowed Q K (-simpleRoot i) := ⟨(mem_aPos ..).mpr (Or.inr ⟨i,rfl⟩),
        fun j hj => by have hji : j ≠ i := fun e => hj (e ▸ hi); simp [simpleRoot,hji]⟩
      have face : FaceOn Q K (insert (-simpleRoot i) D) := by
        refine ⟨?_,?_⟩
        · intro a h
          rcases Finset.mem_insert.mp h with rfl | h'
          · exact ha
          · exact ⟨(hD.1 _ h').1,fun j hj => (hD.1 _ h').2 j (fun he => hj (Finset.mem_of_mem_erase he))⟩
        · intro a h1 b h2 hab
          rcases Finset.mem_insert.mp h1 with rfl | h1'
          · rw [linked_negative]
            exact (hD.1 _ ((Finset.mem_insert.mp h2).resolve_left hab.symm)).2 i (Finset.notMem_erase i K)
          · rcases Finset.mem_insert.mp h2 with rfl | h2'
            · rw [linked_comm,linked_negative]
              exact (hD.1 _ h1').2 i (Finset.notMem_erase i K)
            · exact hD.2 _ h1' _ h2' hab
      refine ⟨_, face, fun a => if a = -simpleRoot i then -z i else t a, ?_, ?_⟩
      · intro a h
        rcases Finset.mem_insert.mp h with rfl | h'
        · simp [le_of_lt hneg]
        · simpa [show a ≠ -simpleRoot i from fun e => hn (e ▸ h')] using ht a h'
      · rw [Finset.sum_insert hn]
        simp only [ite_true,neg_smul,smul_neg,neg_neg]
        have eq : (∑ a ∈ D, (if a = -simpleRoot i then -z i else t a) • a) = y := by
          rw [he]
          apply Finset.sum_congr rfl
          intro a ha
          rw [ite_eq_right (show a ≠ -simpleRoot i from fun e => hn (e ▸ ha))]
        rw [eq]
        dsimp [y]
        abel
    change covered x
    apply Classical.byContradiction
    intro hbad
    have nonneg {z : Label Q} (hs : Supported Q K z) (hn : ¬covered z) : IsNonneg z :=
      fun i => le_of_not_gt (fun h => hn (negCovered z hs i h))
    have badNext (z : Label Q) (d : Bool) (hbad : ¬covered z) : ¬covered (tropical Q K d z) := by
      rintro ⟨S,hS,hc⟩
      have hh := cone_tropical Q hS d hc
      rw [tropical_invol] at hh
      exact hbad ⟨_,face_half Q hS d,hh⟩
    have aux (n : ℕ) : let z := grp Q ((partialProd Q K true * partialProd Q K false)^n) x
        Supported Q K z ∧ ¬covered z := by
      induction n with
      | zero => simpa [grp_one] using And.intro hx hbad
      | succ n ih =>
        let z := grp Q ((partialProd Q K true * partialProd Q K false)^n) x
        have hw := badNext z false ih.2
        have sw := tropical_supported Q false ih.1
        have hb := badNext _ true hw
        have sb := tropical_supported Q true sw
        have hlin {d : Bool} {w : Label Q} (hp : IsNonneg w) :
            tropical Q K d w = grp Q (partialProd Q K d) w := by
          rw [tropical,negCoords_nonnegative Q d hp,sub_zero,add_zero]
        have he : tropical Q K true (tropical Q K false z) =
            grp Q ((partialProd Q K true * partialProd Q K false)^(n+1)) x := by
          rw [hlin (nonneg sw hw), hlin (nonneg ih.1 ih.2), pow_succ',grp_mul,grp_mul]
        exact he ▸ And.intro sb hb
    exact hbad ((positiveOrbit_zero Q K x (fun n => nonneg (aux n).1 (aux n).2) hx) ▸ zeroCovered)

open Classical in
noncomputable def chambers : Finset (Finset (Label Q)) := (gammaC Q.chi).filter (IsCluster Q)

abbrev Chamber : Type := ↥(chambers Q)

theorem chamber_cluster (D : Chamber Q) : IsCluster Q D.val := by
  classical
  exact (Finset.mem_filter.mp D.prop).2

noncomputable def chartBasis (D : Chamber Q) : Module.Basis (↑D.val) ℝ (Label Q) :=
  Classical.choose (clusterBases Q D.val (chamber_cluster Q D))

theorem chart_ray (D : Chamber Q) (i : ↑D.val) : chartBasis Q D i = i.val :=
  Classical.choose_spec (clusterBases Q D.val (chamber_cluster Q D)) i

noncomputable def coord (D : Chamber Q) (a : Label Q) : Label Q →ₗ[ℝ] ℝ := by
  classical
  exact if h : a ∈ D.val then (chartBasis Q D).coord ⟨a,h⟩ else 0

theorem coord_basis (D : Chamber Q) {a : Label Q} (ha : a ∈ D.val) {b : Label Q} (hb : b ∈ D.val) :
    coord Q D a b = if a = b then 1 else 0 := by
  classical
  rw [coord, dite_eq_left ha]
  change (chartBasis Q D).coord ⟨a,ha⟩ (⟨b,hb⟩ : ↑D.val).val = _
  conv_lhs => arg 2; rw [← chart_ray]
  by_cases he : a = b
  · subst b; simp
  · have hh : (⟨b,hb⟩ : ↑D.val) ≠ ⟨a,ha⟩ := fun h => he (congrArg Subtype.val h).symm
    simp [he,Ne.symm hh,Module.Basis.coord_apply]

theorem expand_chart (D : Chamber Q) (x : Label Q) : ∑ a ∈ D.val, coord Q D a x • a = x := by
  classical
  have e := (chartBasis Q D).sum_repr x
  rw [← Finset.sum_attach]
  convert e using 1
  apply Finset.sum_congr rfl
  intro a _
  rw [coord,dite_eq_left a.prop,chart_ray]
  rfl

theorem chamber_face (D : Chamber Q) : FaceOn Q Finset.univ D.val := by
  have h := maxFace_of_cluster Q (chamber_cluster Q D)
  exact ⟨h.1,h.2.1⟩

theorem chamber_cover (x : Label Q) : ∃ D : Chamber Q, ∀ a ∈ D.val, 0 ≤ coord Q D a x := by
  classical
  obtain ⟨S,hS,t,ht,he⟩ := coneCover Q Finset.univ x (by simp [Supported])
  have hg : S ∈ gammaC Q.chi := by
    apply (gamma_spec Q S).mpr
    refine ⟨fun _ ha => (hS.1 _ ha).1, ?_⟩
    intro a ha b hb hn
    exact (compat_iff_linked Q (hS.1 _ ha).1 (hS.1 _ hb).1 hn).mpr (hS.2 _ ha _ hb hn)
  obtain ⟨C,hC,hsC⟩ := extend_to_cluster Q hg
  let D : Chamber Q := ⟨C,Finset.mem_filter.mpr ⟨hC.1,hC⟩⟩
  refine ⟨D,?_⟩
  intro a ha
  rw [he,map_sum]
  apply Finset.sum_nonneg
  intro b hb
  rw [map_smul, coord_basis Q D ha (hsC hb), smul_eq_mul]
  exact mul_nonneg (ht _ hb) (by split <;> norm_num)

theorem chamber_detect (D : Chamber Q) {v : Label Q} (hv : v ∈ aPos Q.cs)
    (hc : ∀ a ∈ D.val, 0 ≤ coord Q D a v) : v ∈ D.val :=
  root_in_cone Q (chamber_face Q D) ⟨hv,by simp [Supported]⟩
    ⟨fun a => coord Q D a v,hc,(expand_chart Q D v).symm⟩

theorem chamber_common (C D : Chamber Q) (x : Label Q)
    (hc : ∀ a ∈ C.val, 0 ≤ coord Q C a x) (hd : ∀ a ∈ D.val, 0 ≤ coord Q D a x)
    {w : Label Q} (hw : w ∈ C.val) (hp : 0 < coord Q C w x) : w ∈ D.val :=
  support_in_other_cone Q (chamber_face Q C) (chamber_face Q D)
    ⟨hw,fun a => coord Q C a x,hc,hp,(expand_chart Q C x).symm⟩
    ⟨fun a => coord Q D a x,hd,(expand_chart Q D x).symm⟩

theorem exists_pos_avoiding {I : Type*} (T : Finset I) (C : Chamber Q)
    (f : I → Label Q →ₗ[ℝ] ℝ) :
    ∃ x : Label Q, (∀ a ∈ C.val, 0 < coord Q C a x) ∧
      ∀ i ∈ T, (∃ y, f i y ≠ 0) → f i x ≠ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨∑ a ∈ C.val, a, ?_,by simp⟩
    intro a ha
    rw [map_sum,Finset.sum_eq_single a]
    · simp [coord_basis Q C ha ha]
    · intro b hb hba
      simp [coord_basis Q C ha hb,Ne.symm hba]
    · exact fun h => (h ha).elim
  | insert i T hi ih =>
    obtain ⟨x,hx,hold⟩ := ih
    by_cases hnon : ∃ y, f i y ≠ 0
    · obtain ⟨y,hy⟩ := hnon
      have hex : ∃ a ∈ C.val, f i a ≠ 0 := by
        by_contra! allz
        apply hy
        rw [← expand_chart Q C y, map_sum]
        exact Finset.sum_eq_zero fun a ha => by rw [map_smul,allz a ha,smul_zero]
      obtain ⟨a,ha,hn⟩ := hex
      let bad := (insert i T).image fun j => -f j x / f j a
      let t := |bad.max' ((Finset.insert_nonempty i T).image _)| + 1
      have ht : 0 < t := by dsimp [t]; positivity
      have havoid (j : I) (hj : j ∈ insert i T) :
          -f j x / f j a < t := by
        let m := bad.max' ((Finset.insert_nonempty i T).image _)
        have hm : -f j x / f j a ≤ m :=
          Finset.le_max' bad _ (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
        have ht' := le_abs_self m
        change _ < |m| + 1
        linarith
      refine ⟨x + t • a, ?_, ?_⟩
      · intro b hb
        rw [map_add,map_smul,coord_basis Q C hb ha,smul_eq_mul]
        exact add_pos_of_pos_of_nonneg (hx b hb) (mul_nonneg ht.le (by split <;> norm_num))
      · intro j hj hnon
        rw [map_add,map_smul,smul_eq_mul]
        by_cases h0 : f j a = 0
        · rw [h0,mul_zero,add_zero]
          exact hold j ((Finset.mem_insert.mp hj).resolve_left (fun h => hn (h ▸ h0))) hnon
        · intro eqn
          have he : -f j x / f j a = t := (div_eq_iff h0).mpr (by linarith)
          exact (havoid j hj).ne he
    · refine ⟨x,hx,?_⟩
      intro j hj hnon'
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hnon hnon').elim
      · exact hold _ hj hnon'

def InGeneralPosition (x v : Label Q) : Prop :=
  (∀ D : Chamber Q, ∀ a ∈ D.val, coord Q D a x ≠ 0) ∧
  ∀ D : Chamber Q, ∀ a ∈ D.val, ∀ b ∈ D.val, a ≠ b → coord Q D a v ≠ 0 →
    coord Q D a v * coord Q D b x ≠ coord Q D b v * coord Q D a x

theorem generic_start (C : Chamber Q) (v : Label Q) :
    ∃ x, (∀ a ∈ C.val, 0 < coord Q C a x) ∧ InGeneralPosition Q x v := by
  classical
  let P := (D : Chamber Q) × (↑D.val × ↑D.val)
  let f : P → Label Q →ₗ[ℝ] ℝ := fun p =>
    if p.2.1 = p.2.2 then coord Q p.1 p.2.1 else
      (coord Q p.1 p.2.1 v) • coord Q p.1 p.2.2 - (coord Q p.1 p.2.2 v) • coord Q p.1 p.2.1
  obtain ⟨x,hpos,hgen⟩ := exists_pos_avoiding Q (Finset.univ : Finset P) C f
  refine ⟨x,hpos,?_,?_⟩
  · intro D a ha
    let A : ↑D.val := ⟨a,ha⟩
    have h := hgen ⟨D,A,A⟩ (Finset.mem_univ _) ⟨a,by simp [f,A,coord_basis Q D ha ha]⟩
    simpa [f,A] using h
  · intro D a ha b hb hn hv
    let A : ↑D.val := ⟨a,ha⟩
    let B : ↑D.val := ⟨b,hb⟩
    have ne : A ≠ B := fun e => hn (congrArg Subtype.val e)
    have h := hgen ⟨D,A,B⟩ (Finset.mem_univ _) ⟨b,by
      simpa [f,ne,A,B,LinearMap.smul_apply,smul_eq_mul,coord_basis Q D ha hb,coord_basis Q D hb hb,hn] using hv⟩
    simpa only [f,ite_eq_right ne,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,sub_ne_zero] using h

noncomputable def hitTime (x v : Label Q) (D : Chamber Q) (a : Label Q) : ℝ :=
  -coord Q D a x / coord Q D a v

noncomputable def times (x v : Label Q) : Finset ℝ :=
  Finset.univ.biUnion fun D : Chamber Q => D.val.image (hitTime Q x v D)

theorem mem_times (x v : Label Q) (D : Chamber Q) {a : Label Q} (ha : a ∈ D.val) :
    hitTime Q x v D a ∈ times Q x v :=
  Finset.mem_biUnion.mpr ⟨D,Finset.mem_univ _,Finset.mem_image_of_mem _ ha⟩

theorem at_hit (x v : Label Q) (D : Chamber Q) {a : Label Q} (hne : coord Q D a v ≠ 0) :
    coord Q D a (x + hitTime Q x v D a • v) = 0 := by
  simp only [hitTime, map_add,map_smul,smul_eq_mul]
  field_simp
  ring

theorem time_gap (E : Finset ℝ) (r : ℝ) : ∃ s : ℝ, r < s ∧ ∀ z ∈ E, r < z → s < z := by
  classical
  let H := E.filter (r < ·)
  by_cases hh : H.Nonempty
  · let z := H.min' hh
    have hz : z ∈ H := Finset.min'_mem H hh
    have hr := (Finset.mem_filter.mp hz).2
    obtain ⟨s,hs,hs'⟩ := exists_between hr
    exact ⟨s,hs,fun y hy hr' => hs'.trans_le (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hy,hr'⟩))⟩
  · exact ⟨r+1,by linarith,fun z hz hr => (hh ⟨z,Finset.mem_filter.mpr ⟨hz,hr⟩⟩).elim⟩

theorem chamber_exit {x v : Label Q} (reg : InGeneralPosition Q x v) (C : Chamber Q) (t : ℝ)
    (inside : ∀ a ∈ C.val, 0 < coord Q C a (x+t • v))
    (neg : ∃ a ∈ C.val, coord Q C a v < 0) :
    ∃ a ∈ C.val, ∃ r ∈ times Q x v, t < r ∧ coord Q C a v < 0 ∧ coord Q C a (x+r • v) = 0 ∧
      ∀ j ∈ C.val, j ≠ a → 0 < coord Q C j (x+r • v) := by
  classical
  let N := C.val.filter fun a => coord Q C a v < 0
  obtain ⟨a0,ha0,hn0⟩ := neg
  obtain ⟨a,ha,hm⟩ := N.exists_min_image (hitTime Q x v C) ⟨a0,Finset.mem_filter.mpr ⟨ha0,hn0⟩⟩
  obtain ⟨hC,hn⟩ := Finset.mem_filter.mp ha
  let r := hitTime Q x v C a
  have hz := at_hit Q x v C hn.ne
  change coord Q C a (x + r • v) = 0 at hz
  have ht : t < r := by
    have hp := inside a hC
    simp only [map_add,map_smul,smul_eq_mul] at hz hp
    by_contra! hh
    linarith [mul_le_mul_of_nonpos_right hh hn.le]
  refine ⟨a,hC,r,mem_times Q x v C hC,ht,hn,hz,?_⟩
  intro j hj hja
  have hnn : 0 ≤ coord Q C j (x+r • v) := by
    by_cases hnj : coord Q C j v < 0
    · have hm' := hm j (Finset.mem_filter.mpr ⟨hj,hnj⟩)
      change r ≤ hitTime Q x v C j at hm'
      have h0 := at_hit Q x v C hnj.ne
      simp only [map_add,map_smul,smul_eq_mul] at h0 ⊢
      linarith [mul_le_mul_of_nonpos_right hm' hnj.le]
    · have hp := inside j hj
      simp only [map_add,map_smul,smul_eq_mul] at hp ⊢
      linarith [mul_le_mul_of_nonneg_right ht.le (le_of_not_gt hnj)]
  refine lt_of_le_of_ne hnn ?_
  intro he
  have hreg := reg.2 C a hC j hj (Ne.symm hja) hn.ne
  simp only [map_add,map_smul,smul_eq_mul] at hz he
  apply hreg
  linear_combination (coord Q C a v) * (-he) - (coord Q C j v) * hz

theorem after_exit {x v : Label Q} (reg : InGeneralPosition Q x v) {r s : ℝ} (hrs : r < s)
    (gap : ∀ z ∈ times Q x v, r < z → s < z) :
    ∃ D : Chamber Q, (∀ a ∈ D.val, 0 < coord Q D a (x+s • v)) ∧
      ∀ a ∈ D.val, 0 ≤ coord Q D a (x+r • v) := by
  obtain ⟨D,hD⟩ := chamber_cover Q (x + s • v)
  refine ⟨D,?_,?_⟩
  · intro a ha
    refine lt_of_le_of_ne (hD _ ha) ?_
    intro he
    simp only [map_add,map_smul,smul_eq_mul] at he
    by_cases hz : coord Q D a v = 0
    · exact reg.1 D a ha (by simpa [hz] using he.symm)
    · have ht : hitTime Q x v D a = s := (div_eq_iff hz).mpr (by linarith)
      have := gap _ (mem_times Q x v D ha) (ht ▸ hrs)
      linarith
  · intro a ha
    by_contra! hh
    have hs := hD a ha
    simp only [map_add,map_smul,smul_eq_mul] at hh hs
    have hpos : 0 < coord Q D a v := by
      by_contra! h
      linarith [mul_le_mul_of_nonpos_right hrs.le h]
    have ht : r < hitTime Q x v D a := (lt_div_iff₀ hpos).mpr (by linarith)
    have hz : hitTime Q x v D a ≤ s := (div_le_iff₀ hpos).mpr (by linarith)
    exact (gap _ (mem_times Q x v D ha) ht).not_ge hz

theorem chart_split (C : Chamber Q) {W : Finset (Label Q)} {a : Label Q}
    (he : C.val = insert a W) (ha : a ∉ W) (x : Label Q) :
    coord Q C a x • a + ∑ w ∈ W, coord Q C w x • w = x := by
  have hh := expand_chart Q C x
  calc
    _ = ∑ j ∈ insert a W, coord Q C j x • j := (Finset.sum_insert ha).symm
    _ = ∑ j ∈ C.val, coord Q C j x • j := congrArg (fun T => ∑ j ∈ T, coord Q C j x • j) he.symm
    _ = x := hh

theorem fromLambda_injective : Function.Injective (fromLambda Q) := by
  intro x y h
  apply grp_inj Q (cw Q)⁻¹
  exact (F16.one_sub_cox_bijective Q.cs Q.chi).1.1 h

set_option maxHeartbeats 1500000 in
theorem directed_step {x v : Label Q} (reg : InGeneralPosition Q x v) (C : Chamber Q) (t : ℝ)
    (hc : ∀ a ∈ C.val, 0 < coord Q C a (x + t • v)) (neg : ∃ a ∈ C.val, coord Q C a v < 0) :
    ∃ (D : Chamber Q) (s : ℝ), Crossing Q v C.val D.val ∧
      (∀ b ∈ D.val, 0 < coord Q D b (x + s • v)) ∧
      ((times Q x v).filter (s < ·)).card < ((times Q x v).filter (t < ·)).card := by
  classical
  obtain ⟨a,ha,r,hr,htr,hn,ha0,hrest⟩ := chamber_exit Q reg C t hc neg
  obtain ⟨s,hrs,hgap⟩ := time_gap (times Q x v) r
  obtain ⟨D,hDs,hDr⟩ := after_exit Q reg hrs hgap
  let W := C.val.erase a
  have han : a ∉ W := Finset.notMem_erase a _
  have hC : C.val = insert a W := (Finset.insert_erase ha).symm
  have hnn (j) (hj : j ∈ C.val) : 0 ≤ coord Q C j (x + r • v) := by
    by_cases e : j = a
    · simp [e,ha0]
    · exact (hrest j hj e).le
  have hWD : W ⊆ D.val := by
    intro w hw
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hw
    exact chamber_common Q C D _ hnn hDr hm (hrest w hm hne)
  have card (E : Chamber Q) : E.val.card = (Finset.univ : Finset Q.B).card :=
    (maxFace_fullRank Q _ _ (maxFace_of_cluster Q (chamber_cluster Q E))).1
  have cardW : W.card < D.val.card := by rw [← (card C).trans (card D).symm]; exact Finset.card_erase_lt_of_mem ha
  have ex : ∃ b ∈ D.val, b ∉ W := by
    by_contra! h
    exact cardW.not_ge (Finset.card_le_card h)
  obtain ⟨b,hb,hbn⟩ := ex
  have hD : D.val = insert b W := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hb hWD)
    have hn' := Finset.card_erase_add_one ha
    change W.card + 1 = C.val.card at hn'
    rw [Finset.card_insert_of_notMem hbn,hn',card,card]
  have eq (z : Label Q) : coord Q C a z = coord Q D b z * coord Q C a b := by
    have hh := congrArg (coord Q C a) (chart_split Q D hD hbn z)
    rw [map_add,map_smul,map_sum] at hh
    have hzero : (∑ w ∈ W, coord Q C a (coord Q D w z • w)) = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hw
      rw [map_smul,coord_basis Q C ha hmem,ite_eq_right (Ne.symm hne),smul_zero]
    rw [hzero,add_zero,smul_eq_mul] at hh
    exact hh.symm
  have hsneg : coord Q C a (x+s • v) < 0 := by
    simp only [map_add,map_smul,smul_eq_mul] at ha0 ⊢
    linarith [mul_lt_mul_of_neg_right hrs hn]
  have hbneg : coord Q C a b < 0 := by
    rw [eq _] at hsneg
    by_contra! hh
    exact hsneg.not_ge (mul_nonneg (hDs b hb).le hh)
  have hab : a ≠ b := by
    rintro rfl
    norm_num [coord_basis Q C ha ha] at hbneg
  have hvb : 0 < coord Q D b v := by
    rw [eq v] at hn
    by_contra! h
    exact hn.not_ge (mul_nonneg_of_nonpos_of_nonpos h hbneg.le)
  refine ⟨D,s,?_,hDs,?_⟩
  · refine ⟨W,a,b,hC,hD,han,hbn,hab,chamber_cluster Q C,chamber_cluster Q D,
      -coord Q C a b,1,coord Q D b v,fun w => coord Q C w b,fun w => coord Q D w v,neg_pos.mpr hbneg,one_pos,hvb.le,?_,?_⟩
    · apply fromLambda_injective Q
      simp only [map_add,map_smul,map_sum,fromLambda_lam,one_smul,neg_smul,map_neg]
      have hh := chart_split Q C hC han b
      calc
        _ = -(coord Q C a b • a) + (coord Q C a b • a + ∑ w ∈ W, coord Q C w b • w) := congrArg (fun z : Label Q => -(coord Q C a b • a) + z) hh.symm
        _ = _ := neg_add_cancel_left _ _
    · apply fromLambda_injective Q
      simp only [map_add,map_smul,map_sum,fromLambda_lam]
      exact (chart_split Q D hD hbn v).symm
  · apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun j hj => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,
      htr.trans (hrs.trans (Finset.mem_filter.mp hj).2)⟩, ?_⟩
    intro h
    have hh : r ∈ (times Q x v).filter (t < ·) := Finset.mem_filter.mpr ⟨hr,htr⟩
    rw [← h] at hh
    exact (Finset.mem_filter.mp hh).2.not_ge hrs.le

theorem directedGalleries : DirectedGalleries Q := by
  classical
  intro C hC v hv
  let A : Chamber Q := ⟨C,Finset.mem_filter.mpr ⟨hC.1,hC⟩⟩
  obtain ⟨x,hx,reg⟩ := generic_start Q A v
  have walk (D : Chamber Q) (t : ℝ) (hpos : ∀ a ∈ D.val, 0 < coord Q D a (x+t • v)) :
      ∃ E, IsCluster Q E ∧ v ∈ E ∧ Relation.ReflTransGen (Crossing Q v) D.val E := by
    induction n : ((times Q x v).filter (t < ·)).card using Nat.strong_induction_on generalizing D t with
    | h n ih =>
      by_cases hh : v ∈ D.val
      · exact ⟨D.val,chamber_cluster Q D,hh,.refl⟩
      · have hn : ∃ a ∈ D.val, coord Q D a v < 0 := by
          by_contra! h
          exact hh (chamber_detect Q D hv h)
        obtain ⟨E,s,he,hs,hlt⟩ := directed_step Q reg D t hpos hn
        obtain ⟨P,hP,hm,hpath⟩ := ih _ (by omega) E s hs rfl
        exact ⟨P,hP,hm,(Relation.ReflTransGen.single he).trans hpath⟩
  exact walk A 0 (by simpa using hx)

theorem sign_root {x : Label Q} (hr : x ∈ roots Q.cs) :
    x ∈ positiveRoots Q.cs ∨ -x ∈ positiveRoots Q.cs := by
  obtain ⟨g,i,h⟩ := hr
  change grp Q g (simpleRoot i) = x at h
  rcases root_sign_cases Q g i with hp | hn
  · exact Or.inl ⟨⟨g,i,h⟩,h ▸ hp⟩
  · refine Or.inr ⟨⟨g*Q.cs.simple i,i,?_⟩, h ▸ hn⟩
    change grp Q (g * Q.cs.simple i) (simpleRoot i) = -x
    rw [grp_mul,simple_act_self,map_neg,h]

theorem colour_positive_except {x : Label Q} (d : Bool) (hx : x ∈ positiveRoots Q.cs)
    (hne : ∀ i, Q.chi.colour i = d → x ≠ simpleRoot i) :
    grp Q (Q.chi.prod d) x ∈ positiveRoots Q.cs := by
  have he : halfTurn Q Finset.univ d x = grp Q (Q.chi.prod d) x := half_pos Q _ d hx.2
  rcases half_pos_or_simple Q Finset.univ d hx with hp | ⟨i,_,hi,h,_⟩
  · exact he ▸ hp
  · exact (hne i hi h).elim

end U09pAux

end HXRF

namespace HXRF

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U09b2Aux

open F16.Glue

variable (Q : CoxFactor)

theorem pair_comm (x y : Q.B →₀ ℝ) : bf Q x y = bf Q y x :=
  geometricForm_comm _ _

theorem group_mul (v w : Q.G) (x : Q.B →₀ ℝ) : grp Q (v * w) x = grp Q v (grp Q w x) :=
  geometricRepresentation_mul_apply Q.cs v w x

theorem colour_sum (d : Bool) (s : Finset Q.B) (hs : ∀ i ∈ s, Q.chi.colour i = d)
    (comm : (↑s : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) (x : Q.B →₀ ℝ) :
    grp Q (s.noncommProd Q.cs.simple comm) x =
    x - ∑ i ∈ s, (2 * bf Q x (simpleRoot i)) • simpleRoot i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [grp]
  | @insert j s hj ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj, group_mul, ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))]
    rw [grp, geometricRepresentation_simple_apply, Finset.sum_insert hj]
    have horth (i : Q.B) (hi : i ∈ s) :
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot i) = 0 :=
      geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi (fun e => hj (e ▸ hi))
        ((hs j (Finset.mem_insert_self ..)).trans (hs i (Finset.mem_insert_of_mem hi)).symm)
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, Finset.sum_congr rfl
      (fun i hi => show (2 * bf Q x (simpleRoot i)) *
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot i) = 0 by rw [horth i hi, mul_zero]),
      Finset.sum_const_zero, sub_zero]
    rw [geometricForm_comm (simpleRoot j) x]
    unfold bf
    abel

theorem colour_act (d : Bool) (x : Q.B →₀ ℝ) (i : Q.B) :
    grp Q (Q.chi.prod d) x i =
      x i - (if Q.chi.colour i = d then 2 * bf Q x (simpleRoot i) else 0) := by
  classical
  let s := Finset.univ.filter (fun j : Q.B => Q.chi.colour j = d)
  have e : grp Q (Q.chi.prod d) x = x - ∑ j ∈ s, (2 * bf Q x (simpleRoot j)) • simpleRoot j :=
    colour_sum Q d s (fun j hj => (Finset.mem_filter.mp hj).2) _ x
  rw [e]
  dsimp [s]
  simp [simpleRoot, Finsupp.single_apply, Finsupp.smul_apply,
    Finset.sum_ite_eq', mul_ite]

theorem colour_invol (d : Bool) : Q.chi.prod d * Q.chi.prod d = 1 := by
  let s := Finset.univ.filter (fun i : Q.B => Q.chi.colour i = d)
  have gen (t : Finset Q.B) (hc : (↑t : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) :
      t.noncommProd Q.cs.simple hc * t.noncommProd Q.cs.simple hc = 1 := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
      have ht : (↑t : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
        fun a ha b hb => hc (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
      have hc' : Commute (Q.cs.simple i) (t.noncommProd Q.cs.simple ht) := by
        apply Finset.noncommProd_induction
        · exact fun _ _ => Commute.mul_right
        · exact Commute.one_right _
        · exact fun j hj => hc (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj) (fun e => hi (e ▸ hj))
      calc
        _ = (Q.cs.simple i * Q.cs.simple i) * (t.noncommProd Q.cs.simple ht * t.noncommProd Q.cs.simple ht) := by
          rw [mul_assoc, ← mul_assoc (t.noncommProd _ ht), ← hc'.eq]; group
        _ = 1 := by rw [ih, Q.cs.simple_mul_simple_self, one_mul]
  exact gen s _

theorem lam_pair (a : Q.B →₀ ℝ) (i : Q.B) :
    bf Q (lam Q a) (simpleRoot i) = (if Q.chi.colour i = true then 1 else -1) * a i / 2 := by
  let y := lam Q a
  have hw : grp Q (Q.chi.prod false) y = xv Q.chi a := by
    change grp Q _ (grp Q _ _) = _
    rw [← group_mul, cw, colour_invol]; simp [grp]
  have h := congrArg (fun x : Q.B →₀ ℝ => x i) ((F16.one_sub_cox_bijective Q.cs Q.chi).2 a)
  change (xv Q.chi a) i - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) i = a i at h
  rw [group_mul] at h
  change (xv Q.chi a) i - grp Q (Q.chi.prod true) y i = a i at h
  rw [← hw, colour_act, colour_act] at h
  change bf Q y _ = _
  cases hi : Q.chi.colour i <;> simp [hi] at h ⊢ <;> linarith

theorem pair_ext {x y : Q.B →₀ ℝ} (h : ∀ i, bf Q x (simpleRoot i) = bf Q y (simpleRoot i)) : x = y := by
  have e : F16.CoxeterMatrix.geometricForm Q.M x = F16.CoxeterMatrix.geometricForm Q.M y :=
    (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).ext h
  by_contra hn
  have hp := geometricForm_pos Q.cs (x - y) (sub_ne_zero.mpr hn)
  rw [show F16.CoxeterMatrix.geometricForm Q.M (x - y) = 0 by rw [map_sub, e, sub_self]] at hp
  exact lt_irrefl 0 hp

theorem omega_exists (m : Q.B) : ∃ x, IsOmega Q m x := by
  refine ⟨((if Q.chi.colour m = true then 2 else -2 : ℝ)) • lam Q (simpleRoot m), ?_⟩
  intro i
  unfold bf
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  change _ * bf Q _ _ = _
  rw [lam_pair]
  by_cases hi : i = m
  · subst i; cases hc : Q.chi.colour m <;> simp [hc, simpleRoot] <;> norm_num
  · simp [simpleRoot, Finsupp.single_apply, hi, Ne.symm hi]

theorem omega_pair (i : Q.B) (x : Q.B →₀ ℝ) : bf Q x (omegaV Q i) = x i := by
  rw [pair_comm]
  have e : F16.CoxeterMatrix.geometricForm Q.M (omegaV Q i) = Finsupp.lapply (R := ℝ) i := by
    apply (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).ext
    intro j
    change bf Q (omegaV Q i) (simpleRoot j) = (simpleRoot j : Q.B →₀ ℝ) i
    rw [omegaV_spec Q i (omega_exists Q i) j]
    simp [simpleRoot, Finsupp.single_apply]
  exact LinearMap.congr_fun e x

theorem simple_fix (i : Q.B) (x : Q.B →₀ ℝ) :
    grp Q (Q.cs.simple i) x = x ↔ bf Q x (simpleRoot i) = 0 := by
  rw [grp, geometricRepresentation_simple_apply, ← geometricForm_comm x (simpleRoot i)]
  simp [bf, simpleRoot_ne_zero, sub_eq_self]

theorem expand_pair (x y : Q.B →₀ ℝ) :
    bf Q x y = ∑ i, y i * bf Q x (simpleRoot i) := by
  have e : ∑ i, (y i) • (simpleRoot i : Q.B →₀ ℝ) = y := by
    exact (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).sum_repr y
  conv_lhs => rw [← e]
  simp [bf, map_sum, smul_eq_mul]

open Classical in
theorem k_act (F : F16.Refl) (r : Q.B →₀ ℝ) (i : Q.B) :
    cKb Q F r i = r i - (if InJ Q F i then 0 else 2 * bf Q r (simpleRoot i)) := by
  unfold cKb cK
  rw [colour_act]
  cases F <;> cases hi : Q.chi.colour i <;> simp [InJ,hi]

theorem k_twice (F : F16.Refl) (r : Q.B →₀ ℝ) : cKb Q F (cKb Q F r) = r := by
  unfold cKb cK
  rw [← group_mul, colour_invol]
  simp [grp]

theorem exists_negative_pair (L : Finset Q.B) {b z : Q.G} (hm : IsBlockMin Q L b z) (hz : z ≠ 1) :
    ∃ γ, IsPosRoot Q γ ∧ bf Q γ (qv Q L z) < 0 := by
  obtain ⟨i, hi⟩ := Q.cs.exists_rightDescent_of_ne_one (inv_ne_one.mpr hz)
  change Q.cs.length (z⁻¹ * Q.cs.simple i) < Q.cs.length z⁻¹ at hi
  have hl : Q.cs.length (Q.cs.simple i * z) < Q.cs.length z := by
    rw [← Q.cs.length_inv (Q.cs.simple i * z), mul_inv_rev, Q.cs.inv_simple, ← Q.cs.length_inv z]; exact hi
  have hout : i ∉ L := by
    intro hiL
    obtain ⟨g,hg,hzg⟩ := hm.1
    have le : kap Q L b ≤ Q.cs.length (Q.cs.simple i * z) := Nat.sInf_le
      ⟨Q.cs.simple i * g, Subgroup.mul_mem _ (simple_mem_parabolic Q.cs hiL) hg, by rw [hzg]; group⟩
    rw [← hm.2] at le
    omega
  let w := z⁻¹ * Q.cs.simple i
  let γ := grp Q w (simpleRoot i)
  refine ⟨γ, ⟨⟨w,i,rfl⟩, nonneg_of_length_lt Q.cs w i ?_⟩, ?_⟩
  · simpa [w, mul_assoc,Q.cs.simple_mul_simple_self] using hi
  · have hγ : γ = grp Q z⁻¹ (-(simpleRoot i)) := by
      dsimp [γ,w]; rw [group_mul]; exact congrArg _ (geometricRepresentation_simple_simpleRoot Q.cs i)
    rw [hγ]
    unfold qv bf grp
    rw [geometricForm_geometricRepresentation, geometricForm_comm, map_neg]
    change -(bf Q (eL Q L) (simpleRoot i)) < 0
    rw [eL_pair Q L (omega_exists Q)]
    simp [hout]

theorem sign_root {γ : Q.B →₀ ℝ} (hr : γ ∈ roots Q.cs) :
    (∀ i, 0 ≤ γ i) ∨ (∀ i, γ i ≤ 0) := by
  obtain ⟨w,i,rfl⟩ := hr
  rcases Q.cs.length_mul_simple w i with h | h
  · left; apply nonneg_of_length_lt Q.cs w i; omega
  · right
    have hp := nonneg_of_length_lt Q.cs (w * Q.cs.simple i) i (by
      rw [mul_assoc,Q.cs.simple_mul_simple_self,mul_one]; omega)
    rw [geometricRepresentation_mul_simple_simpleRoot] at hp
    intro j; simpa using hp j

theorem crossing (i : Q.B) {γ : Q.B →₀ ℝ} (hr : γ ∈ roots Q.cs) (hp : ∀ j, 0 ≤ γ j)
    (hn : ∀ j, grp Q (Q.cs.simple i) γ j ≤ 0) : γ = simpleRoot i := by
  have he : γ = γ i • simpleRoot i := by
    ext j; by_cases hij : i = j
    · subst j; simp [simpleRoot,Finsupp.smul_apply]
    · have h := hn j
      simp [grp,geometricRepresentation_simple_apply,simpleRoot,Finsupp.single_apply,hij,Finsupp.smul_apply] at h ⊢
      exact le_antisymm h (hp j)
  have norm : bf Q γ γ = 1 := by
    obtain ⟨w,k,hk⟩ := hr
    rw [← hk]; exact geometricForm_root_self Q.cs w k
  conv at norm => lhs; rw [he]
  have hn' : γ i * (γ i) = 1 := by
    simpa [bf,smul_eq_mul,geometricForm_simpleRoot_self] using norm
  have h := hp i
  have h1 : γ i = 1 := by nlinarith
  conv_lhs => rw [he,h1,one_smul]

theorem own_colour_neg (i : Q.B) : grp Q (Q.chi.prod (Q.chi.colour i)) (simpleRoot i) = -simpleRoot i := by
  ext j
  rw [colour_act]
  by_cases hj : i = j
  · subst j; simp [bf, geometricForm_simpleRoot_self,simpleRoot_apply_self] <;> norm_num
  · by_cases hc : Q.chi.colour j = Q.chi.colour i
    · rw [if_pos hc, show bf Q (simpleRoot i) (simpleRoot j) = 0 from geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hj hc.symm]
      simp [simpleRoot,hj]
    · simp [hc, simpleRoot,Finsupp.single_apply,hj]

theorem refl_apply (r : Q.B →₀ ℝ) (hr : r ∈ roots Q.cs) (x : Q.B →₀ ℝ) :
    grp Q (rootRefl Q.cs r) x = x - (2 * bf Q r x) • r := by
  obtain ⟨w,i,hw⟩ := hr
  have hex : ∃ t, IsRootReflection Q.cs r t := ⟨_,w,i,hw,rfl⟩
  obtain ⟨v,j,hv,he⟩ := (Classical.epsilon_spec hex : IsRootReflection Q.cs r (rootRefl Q.cs r))
  change rootRefl Q.cs r = _ at he
  rw [he,← hv]; exact geometricRepresentation_conj_apply Q.cs v j x

def stepColour (n : ℕ) : Bool := decide (n % 2 = 1)

theorem colour_step (n : ℕ) : stepColour (n+1) = !(stepColour n) := by
  unfold stepColour
  by_cases h : n % 2 = 1
  · simp [h,show (n+1)%2 ≠ 1 by omega]
  · simp [h,show (n+1)%2 = 1 by omega]

noncomputable def prefixW (Q : CoxFactor) : ℕ → Q.G
  | 0 => 1
  | n+1 => prefixW Q n * Q.chi.prod (stepColour n)

theorem prefix_two (n : ℕ) :
    prefixW Q (n+2) = (Q.chi.prod false * Q.chi.prod true) * prefixW Q n := by
  induction n with
  | zero => simp [prefixW,stepColour]
  | succ n ih =>
    change prefixW Q (n+2) * Q.chi.prod (stepColour (n+2)) = _ * (prefixW Q n * _)
    rw [ih]; simp [colour_step,mul_assoc]

structure Sweep (Q : CoxFactor) where
  v : ℕ → Q.B →₀ ℝ
  initial : ∀ i, 0 < bf Q (v 0) (simpleRoot i)
  advance : ∀ n, n < Q.chi.order → v (n+1) = grp Q (Q.chi.prod (stepColour n)) (v n)
  active : ∀ n, n < Q.chi.order → ∀ i, Q.chi.colour i = stepColour n → 0 < bf Q (v n) (simpleRoot i)
  last : v Q.chi.order = -v 0

theorem colour_off (d : Bool) (i : Q.B) (h : ∀ j, Q.chi.colour j ≠ d) :
    grp Q (Q.chi.prod d) (simpleRoot i) = simpleRoot i := by
  ext j; simp [colour_act,h]

theorem rank_one_sweep (i : Q.B) (hi : ∀ j : Q.B, j = i) (hh : Q.chi.order = 2) :
    Nonempty (Sweep Q) := by
  let x : Q.B →₀ ℝ := simpleRoot i
  let v (n : ℕ) := if n = 0 then x else if n = 1 then grp Q (Q.chi.prod false) x else -x
  have same : ∀ d j, Q.chi.colour i ≠ d → Q.chi.colour j ≠ d := fun d j e => hi j ▸ e
  have flip : grp Q (Q.chi.prod (Q.chi.colour i)) x = -x := own_colour_neg Q i
  refine ⟨⟨v,?_,?_,?_,?_⟩⟩
  · intro j; rw [hi j]; simp [v,x,bf,geometricForm_simpleRoot_self]
  · intro n hn
    rw [hh] at hn
    interval_cases n
    · simp [v,stepColour]
    · change -x = grp Q (Q.chi.prod true) (grp Q (Q.chi.prod false) x)
      cases hc : Q.chi.colour i with
      | false =>
        have he : grp Q (Q.chi.prod true) x = x := colour_off Q true i (fun j => same true j (by simp [hc]))
        rw [hc] at flip; rw [flip,map_neg,he]
      | true =>
        have he : grp Q (Q.chi.prod false) x = x := colour_off Q false i (fun j => same false j (by simp [hc]))
        rw [he,← hc,flip]
  · intro n hn j hj
    rw [hh] at hn
    rw [hi j] at hj ⊢
    interval_cases n
    · simp [v,x,bf,geometricForm_simpleRoot_self]
    · have hc : Q.chi.colour i = true := hj
      have he : grp Q (Q.chi.prod false) x = x := colour_off Q false i (fun j => same false j (by simp [hc]))
      simp [v,he,x,bf,geometricForm_simpleRoot_self]
  · simp [v,hh]

theorem plane_sweep (a b : Q.B →₀ ℝ) {p : ℕ} (hp : 2 ≤ p) (hh : Q.chi.order = p)
    (hP : F9.IsPlane Q.cs (F16.Glue.toF9 Q.chi) a b (Real.cos (Real.pi / p))) :
    Nonempty (Sweep Q) := by
  let θ := Real.pi / (p : ℝ)
  let μ := Real.cos θ
  have hpp : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hθ : 0 < θ := div_pos Real.pi_pos (by linarith)
  have hscale : (p:ℝ)*θ = Real.pi := by dsimp [θ]; field_simp
  have hθπ : θ < Real.pi := by nlinarith [mul_lt_mul_of_pos_right hpp hθ]
  let A (n : ℕ) := ((n:ℝ)+1/2)*θ
  let D (n : ℕ) := Real.cos (A n)
  let U (n : ℕ) := Real.cos (A n - θ)
  let v (n : ℕ) := if stepColour n then U n • a + D n • b else D n • a + U n • b
  have hc0 : 0 < Real.cos (θ/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith⟩
  have hzero : v 0 = Real.cos (θ/2) • (a+b) := by
    have hA0 : A 0 = θ / 2 := by simp [A]; ring
    change D 0 • a + U 0 • b = _
    rw [show D 0 = Real.cos (θ/2) from congrArg Real.cos hA0,show U 0 = Real.cos (θ/2) by
      dsimp [U]; rw [hA0,show θ/2-θ = -(θ/2) by ring,Real.cos_neg],smul_add]
  have chamber : ∀ i, 0 < bf Q (a+b) (simpleRoot i) := fun i =>
    (pair_comm Q (simpleRoot i) (a+b)) ▸ (F9.Word.add_mem_openChamber Q.cs (toF9 Q.chi) hP i)
  have hA (n : ℕ) : A (n+1) = A n + θ := by simp [A]; ring
  have hU (n : ℕ) : U (n+1) = D n := by simp [U,D,hA]
  have hD (n : ℕ) : D (n+1) = 2*μ*D n - U n := by
    simp [D,U,hA,μ,Real.cos_add,Real.cos_sub]; ring
  have activeCoeff (n : ℕ) (hn : n < p) : 0 < U n - μ * D n := by
    have hn' : (n:ℝ)+1 ≤ p := by exact_mod_cast hn
    have hAng : A n < Real.pi := by dsimp [A]; nlinarith [mul_le_mul_of_nonneg_right hn' hθ.le]
    have pos : 0 < A n := by dsimp [A]; positivity
    simp [U,D,μ,Real.cos_sub]
    linarith [mul_pos (Real.sin_pos_of_pos_of_lt_pi pos hAng) (Real.sin_pos_of_pos_of_lt_pi hθ hθπ)]
  have hwa : grp Q (Q.chi.prod false) a = a+(2*μ) • b := hP.white_a
  have hwb : grp Q (Q.chi.prod false) b = -b := hP.white_b
  have hba : grp Q (Q.chi.prod true) a = -a := hP.black_a
  have hbb : grp Q (Q.chi.prod true) b = b+(2*μ) • a := hP.black_b
  refine ⟨⟨v,?_,?_,?_,?_⟩⟩
  · intro i; rw [hzero]; simpa [bf,smul_eq_mul,mul_add] using mul_pos hc0 (chamber i)
  · intro n _
    cases h : stepColour n <;> simp only [v,colour_step,h,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_true,ite_false,hD,hU,map_add,map_smul,hwa,hwb,hba,hbb] <;> module
  · intro n hn i hi
    have hneg : grp Q (Q.chi.prod (stepColour n)) (simpleRoot i) = -simpleRoot i := by
      rw [← hi]; exact own_colour_neg Q i
    have ch := chamber i
    change 0 < F16.CoxeterMatrix.geometricForm Q.M (a+b) (simpleRoot i) at ch
    simp only [map_add, LinearMap.add_apply] at ch
    have delta := activeCoeff n (hh ▸ hn)
    have hm : μ < 1 := hP.mu_lt_one
    cases h : stepColour n with
    | false =>
      have inv := geometricForm_geometricRepresentation Q.cs (Q.chi.prod false) a (simpleRoot i)
      change bf Q (grp Q _ a) (grp Q _ _) = bf Q a _ at inv
      rw [h] at hneg
      rw [hwa,hneg] at inv
      simp only [bf,map_neg,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at inv
      have e : bf Q a (simpleRoot i) = - μ * bf Q b (simpleRoot i) := by unfold bf; linarith
      have hpos : 0 < bf Q b (simpleRoot i) := by
        change 0 < bf Q a _ + bf Q b _ at ch; rw [e] at ch
        by_contra! hbad; nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hm.le) hbad]
      simp only [v,h,Bool.false_eq_true,ite_false,bf,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
      change 0 < D n * bf Q a _ + U n * bf Q b _
      rw [e]; nlinarith [mul_pos delta hpos]
    | true =>
      have inv := geometricForm_geometricRepresentation Q.cs (Q.chi.prod true) b (simpleRoot i)
      change bf Q (grp Q _ b) (grp Q _ _) = bf Q b _ at inv
      rw [h] at hneg
      rw [hbb,hneg] at inv
      simp only [bf,map_neg,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at inv
      have e : bf Q b (simpleRoot i) = - μ * bf Q a (simpleRoot i) := by unfold bf; linarith
      have hpos : 0 < bf Q a (simpleRoot i) := by
        change 0 < bf Q a _ + bf Q b _ at ch; rw [e] at ch
        by_contra! hbad; nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hm.le) hbad]
      simp only [v,h,ite_true,bf,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
      change 0 < U n * bf Q a _ + D n * bf Q b _
      rw [e]; nlinarith [mul_pos delta hpos]
  · have eD : D p = - Real.cos (θ/2) := by
      unfold D A
      rw [show ((p:ℝ)+1/2)*θ = Real.pi + θ/2 by linarith [show ((p:ℝ)+1/2)*θ = (p:ℝ)*θ + θ/2 by ring]]
      simp [Real.cos_add]
    have eU : U p = - Real.cos (θ/2) := by
      unfold U A
      rw [show ((p:ℝ)+1/2)*θ-θ = Real.pi - θ/2 by linarith [show ((p:ℝ)+1/2)*θ-θ = (p:ℝ)*θ - θ/2 by ring]]
      simp [Real.cos_sub]
    rw [hh,hzero]; cases h : stepColour p <;> simp [v,h,eD,eU,smul_add,add_comm]

theorem sweep_exists : Nonempty (Sweep Q) := by
  rcases F9.Plane.exists_plane' Q.cs Q.irr (toF9 Q.chi) with ⟨i,hi⟩ | ⟨a,b,μ,hP,_⟩
  · exact rank_one_sweep Q i hi (F9.Word.awWord_rank_one' Q.cs (toF9 Q.chi) ⟨i,hi⟩).2
  · obtain ⟨p,hp,he⟩ := F9.Angle.angle' Q.cs (toF9 Q.chi) hP
    subst μ
    exact plane_sweep Q a b hp (F9.Word.awWord_of_plane' Q.cs (toF9 Q.chi) hP).2 hP

theorem travel (s : Sweep Q) (n : ℕ) (hn : n ≤ Q.chi.order) :
    grp Q (prefixW Q n) (s.v n) = s.v 0 := by
  induction n with
  | zero => simp [prefixW,grp]
  | succ n ih =>
    rw [prefixW,group_mul,s.advance n (by omega),← group_mul Q (Q.chi.prod _), colour_invol,
      show ∀ x, grp Q 1 x = x from geometricRepresentation_one_apply Q.cs]
    exact ih (by omega)

theorem positive_pair (x : Q.B →₀ ℝ) (hx : ∀ i, 0 < bf Q x (simpleRoot i))
    (r : Q.B →₀ ℝ) (hr : IsPosRoot Q r) : 0 < bf Q x r := by
  obtain ⟨i,hi⟩ : ∃ i, r i ≠ 0 := by
    by_contra! hz; exact root_ne_zero' Q hr.1 (Finsupp.ext hz)
  rw [expand_pair]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hr.2 j) (hx j).le)
    ⟨i,Finset.mem_univ _,mul_pos (lt_of_le_of_ne (hr.2 i) (Ne.symm hi)) (hx i)⟩

theorem prefix_positive (s : Sweep Q) (n : ℕ) (hn : n < Q.chi.order) (i : Q.B)
    (hi : Q.chi.colour i = stepColour n) : IsPosRoot Q (grp Q (prefixW Q n) (simpleRoot i)) := by
  let r := grp Q (prefixW Q n) (simpleRoot i)
  have hroot : r ∈ roots Q.cs := ⟨_,i,rfl⟩
  refine ⟨hroot,(sign_root Q hroot).resolve_right ?_⟩
  intro hneg
  have hpos : 0 < bf Q (s.v 0) r := by
    rw [← travel Q s n hn.le]
    change 0 < F16.CoxeterMatrix.geometricForm Q.M _ (F16.CoxeterSystem.geometricRepresentation Q.cs (prefixW Q n) (simpleRoot i))
    unfold grp; rw [geometricForm_geometricRepresentation]; exact s.active n hn i hi
  rw [expand_pair] at hpos
  exact (not_lt_of_ge (Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hneg j) (s.initial j).le)) hpos

theorem product_cross (d : Bool) (s : Finset Q.B) (hs : ∀ i ∈ s, Q.chi.colour i = d)
    (hc : (↑s : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple))
    (r : Q.B →₀ ℝ) (hr : IsPosRoot Q r)
    (hn : ¬ ∀ i, 0 ≤ grp Q (s.noncommProd Q.cs.simple hc) r i) :
    ∃ i ∈ s, r = simpleRoot i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (hn (by simpa [grp] using hr.2))
  | @insert i s hi ih =>
    have hc' : (↑s : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
      fun a ha b hb => hc (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
    let w := s.noncommProd Q.cs.simple hc'
    have hs' := fun j (hj : j ∈ s) => hs j (Finset.mem_insert_of_mem hj)
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi,group_mul] at hn
    have hroot : grp Q w r ∈ roots Q.cs := geometricRepresentation_mem_roots Q.cs w hr.1
    by_cases hpos : ∀ j, 0 ≤ grp Q w r j
    · have hneg := (sign_root Q (geometricRepresentation_mem_roots Q.cs (Q.cs.simple i) hroot)).resolve_left hn
      have eq := crossing Q i hroot hpos hneg
      have hfix : grp Q w (simpleRoot i) = simpleRoot i := by
        rw [show grp Q w (simpleRoot i) = _ from colour_sum Q d s hs' hc' _]
        have hz (j) (hj : j ∈ s) : bf Q (simpleRoot i) (simpleRoot j) = 0 :=
          geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi (fun h => hi (h ▸ hj))
            ((hs i (Finset.mem_insert_self ..)).trans (hs' j hj).symm)
        simp [Finset.sum_eq_zero (fun j hj => show (2*bf Q (simpleRoot i) (simpleRoot j)) • simpleRoot j = 0 by rw [hz j hj]; simp)]
      exact ⟨i,Finset.mem_insert_self ..,geometricRepresentation_apply_injective Q.cs w (eq.trans hfix.symm)⟩
    · obtain ⟨j,hj,e⟩ := ih hs' hc' hpos
      exact ⟨j,Finset.mem_insert_of_mem hj,e⟩

theorem colour_cross (d : Bool) (r : Q.B →₀ ℝ) (hr : IsPosRoot Q r)
    (hn : ¬ ∀ i, 0 ≤ grp Q (Q.chi.prod d) r i) : ∃ i, Q.chi.colour i = d ∧ r = simpleRoot i := by
  classical
  let s := Finset.univ.filter (fun j : Q.B => Q.chi.colour j = d)
  obtain ⟨i,hi,e⟩ := product_cross Q d s (fun j hj => (Finset.mem_filter.mp hj).2) _ r hr hn
  exact ⟨i,(Finset.mem_filter.mp hi).2,e⟩

theorem undo_white (x : Q.B →₀ ℝ) : grp Q (cw Q) (grp Q (cw Q) x) = x := by
  rw [← group_mul,show cw Q * cw Q = 1 from colour_invol Q false]; simp [grp]

noncomputable def transported (Q : CoxFactor) (n : ℕ) (r : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  grp Q (prefixW Q n)⁻¹ r

theorem prod_inv (d : Bool) : (Q.chi.prod d)⁻¹ = Q.chi.prod d :=
  inv_eq_of_mul_eq_one_right (colour_invol Q d)

theorem transport_succ (n : ℕ) (r : Q.B →₀ ℝ) :
    transported Q (n+1) r = grp Q (Q.chi.prod (stepColour n)) (transported Q n r) := by
  simp [transported,prefixW,mul_inv_rev,prod_inv,group_mul]

theorem untransport (n : ℕ) {r y : Q.B →₀ ℝ} :
    transported Q n r = y ↔ r = grp Q (prefixW Q n) y := by
  constructor
  · intro h; rw [← h]; exact (grp_inv_apply Q _ _).symm
  · rintro rfl; exact geometricRepresentation_inv_apply_apply Q.cs _ _

theorem no_return (s : Sweep Q) (r : Q.B →₀ ℝ) (hr : IsPosRoot Q r)
    (n : ℕ) (hn : n < Q.chi.order) (h₀ : ¬ F16.IsNonneg (transported Q n r)) :
    ¬ F16.IsNonneg (transported Q (n+1) r) := by
  intro h₁
  have hroot : transported Q n r ∈ roots Q.cs := geometricRepresentation_mem_roots Q.cs _ hr.1
  have hneg := (sign_root Q hroot).resolve_left h₀
  have hp : IsPosRoot Q (-transported Q n r) := ⟨(neg_mem_roots_iff Q.cs _).mpr hroot,fun i => by simpa using hneg i⟩
  obtain ⟨i,hi,he⟩ := colour_cross Q (stepColour n) _ hp (by
    intro hall
    have hz : transported Q (n+1) r = 0 := by
      ext j
      have hj := hall j
      rw [map_neg,← transport_succ] at hj
      exact le_antisymm (by simpa using hj) (h₁ j)
    exact root_ne_zero' Q (geometricRepresentation_mem_roots Q.cs (prefixW Q (n+1))⁻¹ hr.1) hz)
  have he' : transported Q n r = -(simpleRoot i) := neg_eq_iff_eq_neg.mp he
  have h := (untransport Q n).mp he'
  rw [map_neg] at h
  have hpre := (prefix_positive Q s n hn i hi).2
  exact root_ne_zero' Q hr.1 (Finsupp.ext fun j => le_antisymm
    (by simpa [h] using hpre j) (hr.2 j))

theorem last_negative (s : Sweep Q) (r : Q.B →₀ ℝ) (hr : IsPosRoot Q r) :
    ¬ F16.IsNonneg (transported Q Q.chi.order r) := by
  intro h
  let g := prefixW Q Q.chi.order
  let y := transported Q Q.chi.order r
  have hy : IsPosRoot Q y := ⟨geometricRepresentation_mem_roots Q.cs _ hr.1,h⟩
  have hypos := positive_pair Q _ s.initial _ hy
  have hrpos := positive_pair Q _ s.initial _ hr
  have e := geometricForm_geometricRepresentation Q.cs g (s.v Q.chi.order) y
  change bf Q (grp Q g (s.v Q.chi.order)) (grp Q g (grp Q g⁻¹ r)) = bf Q (s.v Q.chi.order) y at e
  rw [grp_inv_apply,travel Q s _ le_rfl,s.last] at e
  have en : bf Q (-s.v 0) y = -bf Q (s.v 0) y := by simp [bf]
  rw [en] at e; linarith

end U09b2Aux

end HXRF

