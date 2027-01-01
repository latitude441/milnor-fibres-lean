/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.TriZeroRight
public import Library.MilnorTools.IsIsoOfNe
public import Library.MilnorTools.PosAgreeOf
public import Library.MilnorTools.IsCoord

@[expose] public section

/-!
# The bijection from the orbits of stability conditions to the glued space

HAND PROOF. For each reachable collection `Y` there are coordinates `q_Y` on the tropical space `X`, and `q_Y` is the chart at a vertex. The point of a stability condition `σ` is the pair `p ∈ X × X` with the coordinates `Re Z_σ(Y_i)`, `Im Z_σ(Y_i)` for a reachable `Y` whose extensions of non-negative shifts are the objects with phases `≥ 0`.
(1) The charges of the `Y_i` are in the half-plane `{Im > 0} ∪ {Im = 0, Re > 0}` (`hc_half`, by induction on the filtration of an object). The charts are bijective, so `p` exists and is unique for `Y`; two collections for one `σ` differ by a permutation of isomorphic objects, so `p` does not depend on `Y` (`Inp.indep`, `Inp.pt`).
(2) A twist carries `σ` to `σ'` and `Y` to a collection for `σ'` with the same coordinates, so `p` depends only on the orbit of `σ`.
(3) `same_chart`: if the coordinates of `p` at two vertices are in the half-plane, the two charts are equal up to a permutation of the names. This follows from two properties of the fan of the tropical space: the cell of a point is unique, and a cone determines its chart.
(4) `Inp.collect`: two reachable collections with the same coordinates up to names differ by a twist. After a twist, both are in the interval of the first collection. There the coordinates are linear in the classes on the cone `q_S ≥ 0`, so the classes are equal, and the collections are isomorphic.
(5) `omega_core`: injective: if two orbits have the same point, (3) and (4) give a twist between the collections, and the stability condition is determined by the collection and the charges. Onto: a point of `𝒮` has all its coordinates at some vertex in the half-plane; this vertex is the chart of a reachable collection, and there is a stability condition with these charges. The coordinates fix the map, so it is unique.
(6) `omega_nodes` proves the inputs from the statements on tilts: the linear formula by induction along a chain of forward tilts (`chn_lin`, `lin_of`), and the vertices by induction along a path of the exchange graph (`vert_of`), where the tilts exist because the spaces of maps are finite-dimensional (`tilt_of`).

FIDELITY. This is a support file. It states no printed result of the paper.  The inputs on stability conditions, tilts and twists are hypotheses of the general theorems here; other files prove them for the category that is used.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace OMEGA

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open CLCHART (TropAtlas mutM mutT Hhalf mem_Hhalf)

section Atlas

variable (A : TropAtlas)

theorem X_ext {A : TropAtlas} (a : A.V) {x y : A.X} (h : ∀ i, x.1 a i = y.1 a i) : x = y :=
  Subtype.ext (funext fun t => by rw [x.2 a t, y.2 a t, show x.1 a = y.1 a from funext h])

theorem X_sur (a : A.V) (w : A.I a → ℝ) : ∃ x : A.X, ∀ i, x.1 a i = w i :=
  ⟨⟨fun t => A.φ a t w, fun s t => (A.φ_comp a s t w).symm⟩, fun i => congrFun (A.φ_self a w) i⟩

/-- all coordinates of `p` at the vertex `a` lie in the half-plane -/
def InHalf {A : TropAtlas} (p : A.X × A.X) (a : A.V) : Prop := ∀ i : A.I a, ((p.1.1 a i : ℂ) + (p.2.1 a i : ℂ) * Complex.I) ∈ Hhalf

/-- the face of `σ^a` on which the coordinates with `Im = 0` vanish is in the fan -/
theorem face_mem {B : Type} [Fintype B] {A : TropAtlas} (p : A.X × A.X) (a : A.V) (o : B ≃ A.I a) :
    {x | x ∈ BRCHART.sig A a ∧ ∀ i, p.2.1 a i = 0 → x.1 a i = 0} ∈ BRCHART.Sig A := by
  classical
  refine ⟨a, fun x hx => hx.1, a, ∑ b ∈ Finset.univ.filter (fun b => p.2.1 a (o b) = 0), LinearMap.proj (o b), ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [LinearMap.sum_apply]
    exact Finset.sum_nonneg fun b _ => hx (o b)
  · ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
      rw [LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun b hb => hx.2 _ (Finset.mem_filter.1 hb).2
    · rintro ⟨⟨x, hx, rfl⟩, h⟩
      refine ⟨x, ⟨hx, fun i hi => ?_⟩, rfl⟩
      rw [LinearMap.sum_apply] at h
      have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hx (o b)).1 h (o.symm i) (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hi⟩)
      simpa using this

/-- T4 and T5: two vertices at which `p` lies in the half-plane have the same coordinates, up to a bijection of the names -/
theorem same_chart {B : Type} [Fintype B] {A : TropAtlas} (h4 : TROPICAL.T4 A) (h5 : TROPICAL.T5 A) {p : A.X × A.X} {a a' : A.V} (o : B ≃ A.I a) (o' : B ≃ A.I a')
    (h : InHalf p a) (h' : InHalf p a') : ∃ ρ : B ≃ B, ∀ (x : A.X) (i : B), x.1 a' (o' (ρ i)) = x.1 a (o i) := by
  have key : ∀ (a : A.V), InHalf p a → ∀ i, 0 ≤ p.2.1 a i ∧ (p.2.1 a i = 0 → 0 < p.1.1 a i) := fun a h i => by
    rcases (mem_Hhalf _ _).1 (h i) with h | h
    · exact ⟨h.le, fun h0 => absurd h0 h.ne'⟩
    · exact ⟨h.1.ge, fun _ => h.2⟩
  have m := face_mem p a o
  have m' := face_mem p a' o'
  have f := (h4.2.1 p a _ m fun x hx => hx.1).2 ⟨key a h, rfl⟩
  have f' := (h4.2.1 p a' _ m' fun x hx => hx.1).2 ⟨key a' h', rfl⟩
  obtain ⟨π, hπ⟩ := h5 a a' (h4.2.2 p a a' _ m _ m' (fun x hx => hx.1) (fun x hx => hx.1) f f').1
  exact ⟨(o.trans π).trans o'.symm, fun x i => by simpa using hπ x (o i)⟩

end Atlas

section Half

theorem half_iff (z : ℂ) : z ∈ Hhalf ↔ 0 < z.im ∨ z.im = 0 ∧ 0 < z.re := by
  have := mem_Hhalf z.re z.im
  rwa [Complex.re_add_im] at this

theorem half_add {z w : ℂ} (hz : z ∈ Hhalf) (hw : w ∈ Hhalf) : z + w ∈ Hhalf := by
  rw [half_iff] at *
  rw [Complex.add_im, Complex.add_re]
  rcases hz with h | h <;> rcases hw with h' | h'
  · left; linarith
  · left; linarith [h'.1]
  · left; linarith [h.1]
  · right; exact ⟨by linarith [h.1, h'.1], by linarith [h.2, h'.2]⟩

theorem half_exp {m φ : ℝ} (hm : 0 < m) (h0 : 0 ≤ φ) (h1 : φ < 1) : (m : ℂ) * Complex.exp (Real.pi * φ * Complex.I) ∈ Hhalf := by
  have e : (m : ℂ) * Complex.exp (Real.pi * φ * Complex.I) = ((m * Real.cos (Real.pi * φ) : ℝ) : ℂ) + ((m * Real.sin (Real.pi * φ) : ℝ) : ℂ) * Complex.I := by
    rw [show (Real.pi : ℂ) * φ = ((Real.pi * φ : ℝ) : ℂ) by push_cast; rfl, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [e, mem_Hhalf]
  rcases h0.eq_or_lt with rfl | h0
  · right; simpa using hm
  · left; exact mul_pos hm (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos]))

end Half

section Cat

universe v u w

open SMCD VIII10C.CatStab KTWIST

open scoped ZeroObject

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- an object with all phases in `[0,1)` is zero or has its charge in the half-plane -/
theorem hc_half (σ : Cond C) {E : C} (h : Hc σ E) : IsZero E ∨ σ.Z E ∈ Hhalf := by
  obtain ⟨l, hl, h⟩ := h
  induction hl with
  | nil h0 => exact .inl h0
  | @snoc E' E A l φ f g δ hl hT hA h0 hlt ih =>
    have hp := h (φ, A) (by simp)
    obtain ⟨m, hm, hZ⟩ := σ.charge hA h0
    have h1 : σ.Z A ∈ Hhalf := hZ ▸ half_exp hm hp.1 hp.2
    have h2 : σ.Z E = σ.Z E' + σ.Z A := σ.add _ hT
    right
    rcases ih fun p hp => h p (by simp [hp]) with h3 | h3
    · have : σ.Z E' = 0 := by
        rw [KTWIST.add_iso σ.add (h3.iso (isZero_zero C))]
        have : σ.Z (0 : C) = σ.Z 0 + σ.Z 0 := σ.add _ (contractible_distinguished (0 : C))
        simpa using this.symm
      rwa [h2, this, zero_add]
    · exact h2 ▸ half_add h3 h1

variable {B : Type w}

theorem ext_congr {X Y : B → C} (e : ∀ i, Nonempty (X i ≅ Y i)) (m : ℤ) {E : C} (h : Up X m E) : Up Y m E :=
  ExtCl.bind (fun E ⟨i, n, hn, ⟨j⟩⟩ => .base ⟨i, n, hn, (e i).map fun e => j ≪≫ (shiftFunctor C n).mapIso e⟩) h

theorem up_perm {X Y : B → C} (ρ : B ≃ B) (e : ∀ i, Nonempty (X i ≅ Y (ρ i))) (m : ℤ) (E : C) : Up X m E ↔ Up Y m E := by
  constructor
  · exact fun h => ExtCl.bind (fun E ⟨i, n, hn, ⟨j⟩⟩ => .base ⟨ρ i, n, hn, (e i).map fun e => j ≪≫ (shiftFunctor C n).mapIso e⟩) h
  · refine fun h => ExtCl.bind (fun E ⟨i, n, hn, ⟨j⟩⟩ => .base ⟨ρ.symm i, n, hn, ?_⟩) h
    have := e (ρ.symm i)
    rw [ρ.apply_symm_apply] at this
    exact this.map fun e => j ≪≫ (shiftFunctor C n).mapIso e.symm

variable {Φ Ψ : C ⥤ C}

theorem up_map [Φ.Additive] [Φ.CommShift ℤ] [Φ.IsTriangulated] {X : B → C} {m : ℤ} {E : C} (h : Up X m E) : Up (fun i => Φ.obj (X i)) m (Φ.obj E) := by
  refine ExtCl.ind (R := fun E => Up (fun i => Φ.obj (X i)) m (Φ.obj E)) (fun E h => .zero (Φ.map_isZero h)) ?_ ?_ h
  · rintro E ⟨i, n, hn, ⟨j⟩⟩
    exact .base ⟨i, n, hn, ⟨Φ.mapIso j ≪≫ (Φ.commShiftIso n).app (X i)⟩⟩
  · rintro A E D ⟨f, g, δ, hT⟩ h1 h2
    exact ExtCl.tri (Tri.of (Φ.map_distinguished _ hT)) h1 h2

variable [Linear ℂ C]

/-- an autoequivalence that carries `σ` to `τ` moves the class of `σ` to the class of `τ` -/
theorem uc_carry (hΦ : Aut3 Φ) {σ τ : Cond C} (hc : Carries Φ σ τ) {Y : B → C} (h : ∀ E, Uc σ E ↔ Up Y 0 E) (E : C) :
    Uc τ E ↔ Up (fun i => Φ.obj (Y i)) 0 E := by
  have h1 := hΦ.1
  let q := Φ.asEquivalence
  have e' : Φ ⋙ q.inverse ≅ 𝟭 C := q.unitIso.symm
  have e : q.inverse ⋙ Φ ≅ 𝟭 C := q.counitIso
  have hi : Aut3 q.inverse := hΦ.inv e' e
  have c'' := carries_inv e hc
  obtain ⟨-, ⟨a1, a2⟩, a3, a4⟩ := hΦ
  obtain ⟨b0, ⟨b1, b2⟩, b3, b4⟩ := hi
  have isoU : ∀ {F G : C}, (F ≅ G) → Uc τ F → Uc τ G := fun {F G} j ⟨l, hl, h⟩ => by
    cases hl with
    | nil h0 => exact ⟨[], .nil (h0.of_iso j.symm), by simp⟩
    | @snoc E' _ A l φ f g δ h1 hT h2 h3 h4 =>
      exact ⟨_, .snoc (f ≫ j.hom) (j.inv ≫ g) δ h1 (isomorphic_distinguished _ hT _
        (Triangle.isoMk _ _ (Iso.refl _) j.symm (Iso.refl _) (by simp) (by simp) (by simp))) h2 h3 h4, h⟩
  constructor
  · rintro ⟨l, hl, h2⟩
    have h3 : Uc σ (q.inverse.obj E) := ⟨_, HN.map (P' := σ.P) (fun φ E hE => (c''.2 φ E).2 hE) hl, fun p hp => by
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp; exact h2 p' hp'⟩
    exact ExtCl.iso (up_map (Φ := Φ) ((h _).1 h3)) (e.app E).symm
  · intro h2
    have h3 : Up Y 0 (q.inverse.obj E) := ext_congr (fun i => ⟨e'.app (Y i)⟩) 0 (up_map (Φ := q.inverse) h2)
    obtain ⟨l, hl, h4⟩ := (h _).2 h3
    exact isoU (e.app E) ⟨_, HN.map (P' := τ.P) (fun φ E hE => (hc.2 φ E).2 hE) hl, fun p hp => by
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp; exact h4 p' hp'⟩

end Cat

end OMEGA

namespace OMEGA

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open CLCHART (TropAtlas mutM mutT Hhalf mem_Hhalf)

open SMCD VIII10C.CatStab KTWIST

universe v u

section Core

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type} [Fintype B]

/-- what the nodes below G8 give, for a family `q` of coordinates on the reachable collections -/
structure Inp (s : C → Prop) (S : B → C) (A : TropAtlas) (q : (B → C) → A.X → B → ℝ) : Prop where
  smc : ∀ Y, Rch S Y → SMC Y
  heart : ∀ σ : Cond C, ∃ Y, Rch S Y ∧ ∀ E, Uc σ E ↔ Up Y 0 E
  cond : ∀ Y, Rch S Y → ∀ z : B → ℂ, (∀ i, z i ∈ Hhalf) → ∃! σ : Cond C, (∀ i, σ.Z (Y i) = z i) ∧ ∀ E, Uc σ E ↔ Up Y 0 E
  red : ∀ Y, Rch S Y → ∃ (Θ : C ⥤ C) (Y₀ : B → C), TwGen s Θ ∧ Itv S Y₀ ∧ ∀ i, Nonempty (Y i ≅ Θ.obj (Y₀ i))
  inv : ∀ Θ, TwGen s Θ → ∀ Y, Rch S Y → Rch S (fun i => Θ.obj (Y i)) ∧ q (fun i => Θ.obj (Y i)) = q Y
  chart : ∀ Y, Rch S Y → ∃ (a : A.V) (o : B ≃ A.I a), ∀ x i, q Y x i = x.1 a (o i)
  vert : ∀ a : A.V, ∃ Y, Rch S Y ∧ ∃ o : B ≃ A.I a, ∀ x i, q Y x i = x.1 a (o i)
  perm : ∀ Y Y', Rch S Y → Rch S Y' → ∀ π : B ≃ B, (∀ i, Nonempty (Y i ≅ Y' (π i))) → ∀ x i, q Y x i = q Y' x (π i)
  lin : ∃ b : Module.Basis B ℤ (K0 C), ∀ Y, Rch S Y → Itv S Y → ∀ x, (∀ j, 0 ≤ q S x j) → ∀ i, q Y x i = ∑ j, (b.repr (cls (Y i)) j : ℝ) * q S x j

variable [IsTriangulated C] {s : C → Prop} {S : B → C} {A : TropAtlas} {q : (B → C) → A.X → B → ℝ}

theorem cls_iso {E F : C} (e : E ≅ F) : cls E = cls F :=
  KTWIST.add_iso (f := cls) (fun T hT => by
    have : FreeAbelianGroup.of T.obj₂ - FreeAbelianGroup.of T.obj₁ - FreeAbelianGroup.of T.obj₃ ∈ SMCD.Rel C := AddSubgroup.subset_closure ⟨T, hT, rfl⟩
    have h := (QuotientAddGroup.eq_zero_iff _).2 this
    rw [sub_sub, QuotientAddGroup.mk_sub, sub_eq_zero] at h
    exact h) e

theorem Inp.at_sur (H : Inp s S A q) {Y : B → C} (hY : Rch S Y) (w : B → ℝ) : ∃ x : A.X, ∀ i, q Y x i = w i := by
  obtain ⟨a, o, h⟩ := H.chart Y hY
  obtain ⟨x, hx⟩ := X_sur A a fun i => w (o.symm i)
  exact ⟨x, fun i => by rw [h, hx, o.symm_apply_apply]⟩

theorem Inp.at_inj (H : Inp s S A q) {Y : B → C} (hY : Rch S Y) {x y : A.X} (h : ∀ i, q Y x i = q Y y i) : x = y := by
  obtain ⟨a, o, h'⟩ := H.chart Y hY
  exact X_ext a fun i => by simpa [h'] using h (o.symm i)

/-- the coordinates of the point of `σ` are its charges -/
def IsPt (q : (B → C) → A.X → B → ℝ) (σ : Cond C) (Y : B → C) (p : A.X × A.X) : Prop := ∀ i, q Y p.1 i = (σ.Z (Y i)).re ∧ q Y p.2 i = (σ.Z (Y i)).im

theorem Inp.half (H : Inp s S A q) {σ : Cond C} {Y : B → C} (hY : Rch S Y) (hU : ∀ E, Uc σ E ↔ Up Y 0 E) (i : B) : σ.Z (Y i) ∈ Hhalf :=
  (hc_half σ (((SMCD.s2 (C := C) (B := B) σ).2.2.2 Y (H.smc Y hY) hU _).1 (hrt_gen Y i))).resolve_left ((H.smc Y hY).nz i)

theorem IsPt.half {σ : Cond C} {Y : B → C} {p : A.X × A.X} (h : IsPt q σ Y p) {a : A.V} {o : B ≃ A.I a} (ho : ∀ x i, q Y x i = x.1 a (o i)) (hz : ∀ i, σ.Z (Y i) ∈ Hhalf) : InHalf p a := fun i => by
  have h1 := h (o.symm i)
  rw [ho, ho, o.apply_symm_apply] at h1
  rw [h1.1, h1.2, Complex.re_add_im]
  exact hz _

/-- two collections with the class of `σ` give the same point -/
theorem Inp.indep (H : Inp s S A q) {σ : Cond C} {Y Y' : B → C} (hY : Rch S Y) (hY' : Rch S Y') (hU : ∀ E, Uc σ E ↔ Up Y 0 E) (hU' : ∀ E, Uc σ E ↔ Up Y' 0 E) {p : A.X × A.X} (h : IsPt q σ Y p) :
    IsPt q σ Y' p := by
  obtain ⟨π, hπ⟩ := SMCD.m1e Y Y' (H.smc Y hY) (H.smc Y' hY') fun E => (hU E).symm.trans (hU' E)
  intro i
  obtain ⟨j, rfl⟩ := π.surjective i
  have h1 := h j
  obtain ⟨e⟩ := hπ j
  rw [← H.perm Y Y' hY hY' π hπ, ← H.perm Y Y' hY hY' π hπ, ← KTWIST.add_iso σ.add e]
  exact h1

theorem Inp.pt (H : Inp s S A q) (σ : Cond C) : ∃ p : A.S, ∀ Y, Rch S Y → (∀ E, Uc σ E ↔ Up Y 0 E) → IsPt q σ Y p.1 := by
  obtain ⟨Y, hY, hU⟩ := H.heart σ
  obtain ⟨x, hx⟩ := H.at_sur hY fun i => (σ.Z (Y i)).re
  obtain ⟨y, hy⟩ := H.at_sur hY fun i => (σ.Z (Y i)).im
  have h : IsPt q σ Y (x, y) := fun i => ⟨hx i, hy i⟩
  obtain ⟨a, o, ho⟩ := H.chart Y hY
  exact ⟨⟨(x, y), a, h.half ho (H.half hY hU)⟩, fun Y' hY' hU' => H.indep hY hY' hU hU' h⟩

theorem Inp.pt_inj (H : Inp s S A q) {σ : Cond C} {Y : B → C} (hY : Rch S Y) {p p' : A.X × A.X} (h : IsPt q σ Y p) (h' : IsPt q σ Y p') : p = p' :=
  Prod.ext (H.at_inj hY fun i => (h i).1.trans (h' i).1.symm) (H.at_inj hY fun i => (h i).2.trans (h' i).2.symm)

/-- two reachable collections with the same coordinates up to labels differ by an element of the class of the twists -/
theorem Inp.collect (H : Inp s S A q) {Y Y' : B → C} (hY : Rch S Y) (hY' : Rch S Y') (ρ : B ≃ B) (h : ∀ x i, q Y' x (ρ i) = q Y x i) :
    ∃ Ψ, TwGen s Ψ ∧ ∀ i, Nonempty (Ψ.obj (Y i) ≅ Y' (ρ i)) := by
  have red : ∀ Y, Rch S Y → ∃ (Θ Ξ : C ⥤ C) (Y₁ : B → C), TwGen s Θ ∧ TwGen s Ξ ∧ Rch S Y₁ ∧ Itv S Y₁ ∧ (∀ i, Nonempty (Ξ.obj (Y i) ≅ Y₁ i)) ∧ (∀ i, Nonempty (Θ.obj (Y₁ i) ≅ Y i)) ∧ q Y₁ = q Y := fun Y hY => by
    obtain ⟨Θ, Y₀, hΘ, hI, e⟩ := H.red Y hY
    have := hΘ.aut.1
    let w := Θ.asEquivalence
    have hΞ : TwGen s w.inverse := .inv hΘ ⟨w.unitIso.symm⟩ ⟨w.counitIso⟩
    obtain ⟨h1, h2⟩ := H.inv _ hΞ Y hY
    have e0 : ∀ i, Nonempty (w.inverse.obj (Y i) ≅ Y₀ i) := fun i => (e i).map fun j => w.inverse.mapIso j ≪≫ w.unitIso.symm.app (Y₀ i)
    exact ⟨Θ, w.inverse, _, hΘ, hΞ, h1, ⟨fun E hE => ext_congr (fun i => (e0 i).map Iso.symm) 0 (hI.1 E hE), fun E hE => hI.2 E (ext_congr e0 0 hE)⟩,
      fun i => ⟨Iso.refl _⟩, fun i => ⟨w.counitIso.app (Y i)⟩, h2⟩
  obtain ⟨-, Ξ, Z, -, hΞ, hZ, hI, e, -, hq⟩ := red Y hY
  obtain ⟨Θ', -, Z', hΘ', -, hZ', hI', -, e', hq'⟩ := red Y' hY'
  obtain ⟨b, hb⟩ := H.lin
  have hc : ∀ i, cls (Z i) = cls (Z' (ρ i)) := fun i => by
    refine b.repr.injective (Finsupp.ext fun j => ?_)
    classical
    obtain ⟨x, hx⟩ := H.at_sur (Rch.base (S := S) fun i => ⟨Iso.refl _⟩) (Pi.single j 1)
    have hx0 : ∀ k, 0 ≤ q S x k := fun k => by
      rw [hx, Pi.single_apply]; split_ifs <;> norm_num
    have h1 := hb Z hZ hI x hx0 i
    have h2 := hb Z' hZ' hI' x hx0 (ρ i)
    rw [hq', h, ← hq, h1] at h2
    simpa [hx, Pi.single_apply] using h2
  obtain ⟨b1, hb1⟩ := SMCD.m1d b Z (H.smc Z hZ)
  obtain ⟨b2, hb2⟩ := SMCD.m1d b Z' (H.smc Z' hZ')
  have hU := SMCD.m6cls S Z Z' (H.smc S (Rch.base fun i => ⟨Iso.refl _⟩)) (H.smc Z hZ) (H.smc Z' hZ') hI hI' ⟨b1, hb1⟩ ⟨ρ.symm, fun i => by rw [hc, ρ.apply_symm_apply]⟩
  obtain ⟨π, hπ⟩ := SMCD.m1e Z Z' (H.smc Z hZ) (H.smc Z' hZ') hU
  have hρ : ∀ i, π i = ρ i := fun i => by
    refine b2.injective ?_
    rw [hb2, hb2, ← hc]
    exact (hπ i).elim fun e => (cls_iso e).symm
  exact ⟨_, hΞ.comp hΘ', fun i => by
    obtain ⟨e1⟩ := e i
    obtain ⟨e2⟩ := hπ i
    rw [hρ] at e2
    obtain ⟨e3⟩ := e' (ρ i)
    exact ⟨Θ'.mapIso (e1 ≪≫ e2) ≪≫ e3⟩⟩

/-- **G8, core form.** There is exactly one bijection `Ω : Stab/Br → 𝒮` such that the coordinates of `Ω[σ]` at each reachable collection `Y` with `U_σ = Up Y 0` are the real and the imaginary parts of the charges `Z_σ(Y i)`. -/
theorem omega_core (H : Inp s S A q) (h4 : TROPICAL.T4 A) (h5 : TROPICAL.T5 A) :
    ∃! Ω : Quo s ≃ A.S, ∀ (σ : Cond C) (Y : B → C), Rch S Y → (∀ E, Uc σ E ↔ Up Y 0 E) → IsPt q σ Y (Ω (Quotient.mk'' σ)).1 := by
  choose f hf using H.pt
  have hinv : ∀ π ∈ Br s, ∀ σ, f (π σ) = f σ := fun π hπ σ => by
    obtain ⟨Θ, hΘ, hc⟩ := of_mem_br hπ
    obtain ⟨Y, hY, hU⟩ := H.heart σ
    obtain ⟨h1, h2⟩ := H.inv Θ hΘ Y hY
    have h3 := hf (π σ) _ h1 (uc_carry hΘ.aut (hc σ) hU)
    refine Subtype.ext (H.pt_inj hY (fun i => ?_) (hf σ Y hY hU))
    have h4 := h3 i
    rw [h2, (hc σ).1] at h4
    exact h4
  let F : Quo s → A.S := Quotient.lift f fun a b h => by
    obtain ⟨⟨π, hπ⟩, rfl⟩ := MulAction.orbitRel_apply.1 h
    exact hinv π hπ b
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨σ⟩ ⟨σ'⟩ h
      have h : f σ = f σ' := h
      obtain ⟨Y, hY, hU⟩ := H.heart σ
      obtain ⟨Y', hY', hU'⟩ := H.heart σ'
      have p := hf σ Y hY hU
      have p' := hf σ' Y' hY' hU'
      rw [← h] at p'
      obtain ⟨a, o, ho⟩ := H.chart Y hY
      obtain ⟨a', o', ho'⟩ := H.chart Y' hY'
      obtain ⟨ρ, hρ⟩ := same_chart h4 h5 o o' (p.half ho (H.half hY hU)) (p'.half ho' (H.half hY' hU'))
      obtain ⟨Ψ, hΨ, e⟩ := H.collect hY hY' ρ fun x i => by rw [ho', ho, hρ]
      obtain ⟨π, hπ, -⟩ := hΨ.aut.perm
      have h1 := uc_carry hΨ.aut (hπ σ) hU
      have key : π σ = σ' := by
        refine (H.cond Y' hY' (fun i => σ'.Z (Y' i)) (H.half hY' hU')).unique ⟨fun i => ?_, fun E => (h1 E).trans (up_perm ρ e 0 E)⟩ ⟨fun i => rfl, hU'⟩
        obtain ⟨j, rfl⟩ := ρ.surjective i
        obtain ⟨e⟩ := e j
        rw [← KTWIST.add_iso (π σ).add e, (hπ σ).1]
        have h2 := p j
        have h3 := p' (ρ j)
        rw [ho', ho', hρ, hρ] at h3
        rw [ho, ho] at h2
        exact Complex.ext (h2.1.symm.trans h3.1) (h2.2.symm.trans h3.2)
      exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨⟨π⁻¹, inv_mem (mem_br hΨ π hπ)⟩, by rw [← key]; exact π.symm_apply_apply σ⟩)
    · rintro ⟨p, a, hp⟩
      obtain ⟨Y, hY, o, ho⟩ := H.vert a
      obtain ⟨σ, ⟨hσ, hU⟩, -⟩ := H.cond Y hY _ fun i => hp (o i)
      refine ⟨Quotient.mk'' σ, Subtype.ext (H.pt_inj hY (hf σ Y hY hU) fun i => ?_)⟩
      rw [ho, ho, hσ]
      simp
  refine ⟨Equiv.ofBijective F hF, hf, fun Ω hΩ => Equiv.ext ?_⟩
  rintro ⟨σ⟩
  obtain ⟨Y, hY, hU⟩ := H.heart σ
  exact Subtype.ext (H.pt_inj hY (hΩ σ Y hY hU) (hf σ Y hY hU))

end Core

end OMEGA

namespace OMEGA

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open CLCHART (TropAtlas mutM mutT Hhalf mem_Hhalf mutM_congr mutT_congr)

open SMCD VIII10C.CatStab KTWIST

universe v u

section Nodes

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type} [Fintype B] [DecidableEq B] [IsTriangulated C] {s : C → Prop} {S : B → C} {A : TropAtlas}

/-- a chain of forward tilts from `S` inside the interval of `S` -/
inductive Chn (S : B → C) : (B → C) → Prop
  | base : Chn S S
  | step {Z Z' : B → C} (k : B) : Chn S Z → Fwd Z k Z' → Itv S Z' → Chn S Z'

/-- the clauses (a), (b), (c) of G6 and the chart clause, for a total family `q` -/
structure QFam (S : B → C) (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀) (q : (B → C) → A.X → B → ℝ) : Prop where
  start : ∀ x i, q S x i = x.1 s₀ (e₀ i)
  fwd : ∀ Y Y' k, Rch S Y → Fwd Y k Y' → ∀ x, q Y' x = mutT (fun i j => (vM Y i j : ℝ)) k (q Y x)
  perm : ∀ Y Y', Rch S Y → Rch S Y' → ∀ π : B ≃ B, (∀ i, Nonempty (Y i ≅ Y' (π i))) → ∀ x i, q Y x i = q Y' x (π i)
  chart : ∀ Y, Rch S Y → ∃ (a : A.V) (o : B ≃ A.I a), ∀ x i, q Y x i = x.1 a (o i)

theorem rch_self (S : B → C) : Rch S S := .base fun _ => ⟨Iso.refl _⟩

theorem Chn.rch {Z : B → C} (h : Chn S Z) : Rch S Z := by
  induction h with
  | base => exact rch_self S
  | step k _ h _ ih => exact ih.fwd h

theorem Chn.itv {Z : B → C} (h : Chn S Z) : Itv S Z := by
  cases h with
  | base => exact ⟨fun E h => Up.mono (by norm_num) h, fun E h => h⟩
  | step k _ _ h => exact h

theorem cls_addv : Addv (cls : C → K0 C) := fun T hT => by
  have : FreeAbelianGroup.of T.obj₂ - FreeAbelianGroup.of T.obj₁ - FreeAbelianGroup.of T.obj₃ ∈ SMCD.Rel C := AddSubgroup.subset_closure ⟨T, hT, rfl⟩
  have h := (QuotientAddGroup.eq_zero_iff _).2 this
  rw [sub_sub, QuotientAddGroup.mk_sub, sub_eq_zero] at h
  exact h

/-- the class of an object of the heart has coefficients `≥ 0` -/
theorem hrt_nonneg (b : Module.Basis B ℤ (K0 C)) (hb : ∀ i, b i = cls (S i)) {E : C} (hE : Hrt S E) (j : B) : 0 ≤ b.repr (cls E) j := by
  refine ExtCl.ind (R := fun E => 0 ≤ b.repr (cls E) j) (fun E h => by rw [cls_addv.zero h]; simp) ?_ ?_ hE
  · rintro E ⟨i, ⟨e⟩⟩
    rw [cls_addv.iso e, ← hb, b.repr_self, Finsupp.single_apply]; split_ifs <;> norm_num
  · intro A E D t h1 h2
    rw [cls_addv.tri t, map_add, Finsupp.add_apply]; exact add_nonneg h1 h2

/-- **G3 (c) for `S`**: along a chain of forward tilts in the interval of `S` the coordinates are linear on the cone `q_S ≥ 0`, with the matrix of the classes -/
theorem chn_lin {s₀ : A.V} {e₀ : B ≃ A.I s₀} {q : (B → C) → A.X → B → ℝ} (hq : QFam S A s₀ e₀ q) (smc : ∀ Y, Rch S Y → SMC Y)
    (h3 : ∀ Y Y' k, Rch S Y → Fwd Y k Y' → cls (Y' k) = -cls (Y k) ∧ (∀ j, j ≠ k → cls (Y' j) = cls (Y j) + max 0 (vM Y k j) • cls (Y k)) ∧
      (fun i j => (vM Y' i j : ℝ)) = mutM (fun i j => (vM Y i j : ℝ)) k)
    (b : Module.Basis B ℤ (K0 C)) (hb : ∀ i, b i = cls (S i)) {Z : B → C} (h : Chn S Z) :
    ∃ φ, TROPCONF.PosCh (fun i j => (vM S i j : ℝ)) (fun i j => (vM Z i j : ℝ)) φ (fun i j => (b.repr (cls (Z i)) j : ℝ)) ∧ ∀ x, q Z x = φ (q S x) := by
  induction h with
  | base =>
    refine ⟨id, ?_, fun x => rfl⟩
    have : (fun i j => (b.repr (cls (S i)) j : ℝ)) = (1 : Matrix B B ℝ) := by
      ext i j
      rw [← hb, b.repr_self, Finsupp.single_apply, Matrix.one_apply]; split_ifs <;> simp
    rw [this]; exact .base
  | @step Z Z' k hZ hF hI ih =>
    obtain ⟨φ, h1, h2⟩ := ih
    obtain ⟨c1, c2, c3⟩ := h3 Z Z' k hZ.rch hF
    have hk : Hrt S (Z k) := SMCD.m5c S Z Z' (smc S (rch_self S)) (smc Z hZ.rch) hZ.itv k hF hI
    refine ⟨mutT (fun i j => (vM Z i j : ℝ)) k ∘ φ, ?_, fun x => by rw [hq.fwd Z Z' k hZ.rch hF, h2]; rfl⟩
    have h4 := TROPCONF.PosCh.step k h1 fun j => Int.cast_nonneg (hrt_nonneg b hb hk j)
    have h5 : (fun i j => (b.repr (cls (Z' i)) j : ℝ)) = TROPCONF.tiltC (fun i j => (vM Z i j : ℝ)) k (fun i j => (b.repr (cls (Z i)) j : ℝ)) := by
      funext i j
      unfold TROPCONF.tiltC
      split_ifs with h
      · subst h; rw [c1]; simp
      · rw [c2 i h, map_add, map_zsmul]; simp
    rw [c3, h5]
    exact h4

theorem lin_of {s₀ : A.V} {e₀ : B ≃ A.I s₀} {q : (B → C) → A.X → B → ℝ} (hq : QFam S A s₀ e₀ q) (smc : ∀ Y, Rch S Y → SMC Y)
    (h3 : ∀ Y Y' k, Rch S Y → Fwd Y k Y' → cls (Y' k) = -cls (Y k) ∧ (∀ j, j ≠ k → cls (Y' j) = cls (Y j) + max 0 (vM Y k j) • cls (Y k)) ∧
      (fun i j => (vM Y' i j : ℝ)) = mutM (fun i j => (vM Y i j : ℝ)) k)
    (h4 : ∀ U : C → Prop, IsExtCl U → (∀ E, Up S 1 E → U E) → (∀ E, U E → Up S 0 E) → ∃ Z, Chn S Z ∧ ∀ E, U E ↔ Up Z 0 E)
    (b : Module.Basis B ℤ (K0 C)) (hb : ∀ i, b i = cls (S i)) {Y : B → C} (hY : Rch S Y) (hI : Itv S Y) {x : A.X} (hx : ∀ j, 0 ≤ q S x j) (i : B) :
    q Y x i = ∑ j, (b.repr (cls (Y i)) j : ℝ) * q S x j := by
  obtain ⟨Z, hZ, hU⟩ := h4 (Up Y 0) (isExtCl_up Y 0) hI.1 hI.2
  obtain ⟨π, hπ⟩ := SMCD.m1e Y Z (smc Y hY) (smc Z hZ.rch) hU
  obtain ⟨φ, h1, h2⟩ := chn_lin hq smc h3 b hb hZ
  obtain ⟨e⟩ := hπ i
  rw [hq.perm Y Z hY hZ.rch π hπ, h2, (TROPCONF.posLin _ _ _ _ h1).2 _ hx, cls_iso e]

/-- each vertex of the atlas is the chart of a reachable collection (the word of forward tilts along a path of `conn`) -/
theorem vert_of {s₀ : A.V} {e₀ : B ≃ A.I s₀} {q : (B → C) → A.X → B → ℝ} (hq : QFam S A s₀ e₀ q) (hv : ∀ i j, A.v s₀ (e₀ i) (e₀ j) = vM S i j)
    (tilt : ∀ Y k, Rch S Y → ∃ Y', Fwd Y k Y')
    (h3 : ∀ Y Y' k, Rch S Y → Fwd Y k Y' → (fun i j => (vM Y' i j : ℝ)) = mutM (fun i j => (vM Y i j : ℝ)) k) (a : A.V) :
    ∃ Y, Rch S Y ∧ ∃ o : B ≃ A.I a, (∀ x i, q Y x i = x.1 a (o i)) ∧ ∀ i j, A.v a (o i) (o j) = vM Y i j := by
  induction A.conn s₀ a with
  | refl => exact ⟨S, rch_self S, e₀, hq.start, hv⟩
  | @tail c d _ hcd ih =>
    obtain ⟨k, rfl⟩ := hcd
    obtain ⟨Y, hY, o, h1, h2⟩ := ih
    obtain ⟨k, rfl⟩ := o.surjective k
    obtain ⟨Y', hF⟩ := tilt Y k hY
    let _ := A.dec
    refine ⟨Y', hY.fwd hF, o.trans (A.ρ c (o k)), fun x i => ?_, fun i j => ?_⟩
    · rw [hq.fwd Y Y' k hY hF, Equiv.trans_apply, x.2 c (A.tgt c (o k)), A.mut_φ]
      exact (mutT_congr o h2 k (fun i => (h1 x i).symm) i).symm
    · rw [Equiv.trans_apply, Equiv.trans_apply, A.mut_v]
      exact (mutM_congr o h2 k i j).trans (congrFun (congrFun (h3 Y Y' k hY hF) i) j).symm

/-- existence of the forward tilts of a good collection, if the `Hom` spaces are finite-dimensional -/
theorem tilt_of [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] (hfin : ∀ E F : C, Module.Finite ℂ (E ⟶ F)) {Y : B → C} (hY : Good Y) (k : B) : ∃ Y', Fwd Y k Y' := by
  have z : ∀ E F : C, Module.finrank ℂ (E ⟶ F) = 0 → ∀ f : E ⟶ F, f = 0 := fun E F h f => by
    have := hfin E F
    have := Module.finrank_zero_iff.1 h
    exact Subsingleton.elim _ _
  refine (SMCD.m2f Y k hY.1 (z _ _ (by rw [hY.2.1]; norm_num))).1 fun j hj => ?_
  have h := hY.2.2 j k hj
  rcases Nat.eq_zero_or_pos (Module.finrank ℂ (Y j ⟶ (Y k)⟦(1:ℤ)⟧)) with h0 | h0
  · exact .inl (z _ _ h0)
  · exact .inr (by omega)

/-- **G8 from the nodes, for a general category.** -/
theorem omega_nodes [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] (hfin : ∀ E F : C, Module.Finite ℂ (E ⟶ F)) (hK : ∃ b : Module.Basis B ℤ (K0 C), ∀ i, b i = cls (S i))
    {s₀ : A.V} {e₀ : B ≃ A.I s₀} (hv : ∀ i j, A.v s₀ (e₀ i) (e₀ j) = vM S i j)
    (hS1 : ∀ X : B → C, SMC X → ∀ z : B → ℂ, (∀ i, z i ∈ Hhalf) → ∃! σ : Cond C, (∀ i, σ.Z (X i) = z i) ∧ ∀ E, Uc σ E ↔ Up X 0 E)
    (hG2 : ∀ Y, Rch S Y → Good Y ∧ ∃ (Θ : C ⥤ C) (Y₀ : B → C), TwGen s Θ ∧ Itv S Y₀ ∧ ∀ i, Nonempty (Y i ≅ Θ.obj (Y₀ i)))
    (hG3 : ∀ Y Y' k, Rch S Y → Fwd Y k Y' → cls (Y' k) = -cls (Y k) ∧ (∀ j, j ≠ k → cls (Y' j) = cls (Y j) + max 0 (vM Y k j) • cls (Y k)) ∧
      (fun i j => (vM Y' i j : ℝ)) = mutM (fun i j => (vM Y i j : ℝ)) k)
    (hG4 : ∀ U : C → Prop, IsExtCl U → (∀ E, Up S 1 E → U E) → (∀ E, U E → Up S 0 E) → ∃ Z, Chn S Z ∧ ∀ E, U E ↔ Up Z 0 E)
    (hG5 : ∀ σ : Cond C, ∃ Y, Rch S Y ∧ ∀ E, Uc σ E ↔ Up Y 0 E) {q : (B → C) → A.X → B → ℝ} (hq : QFam S A s₀ e₀ q)
    (hG7 : ∀ Θ, TwGen s Θ → ∀ Y, Rch S Y → Rch S (fun i => Θ.obj (Y i)) ∧ q (fun i => Θ.obj (Y i)) = q Y) (h4 : TROPICAL.T4 A) (h5 : TROPICAL.T5 A) :
    ∃! Ω : Quo s ≃ A.S, ∀ (σ : Cond C) (Y : B → C), Rch S Y → (∀ E, Uc σ E ↔ Up Y 0 E) → IsPt q σ Y (Ω (Quotient.mk'' σ)).1 := by
  have smc := fun Y hY => (hG2 Y hY).1.1
  obtain ⟨b, hb⟩ := hK
  exact omega_core
    { smc := smc
      heart := hG5
      cond := fun Y hY => hS1 Y (smc Y hY)
      red := fun Y hY => (hG2 Y hY).2
      inv := hG7
      chart := hq.chart
      vert := fun a => by
        obtain ⟨Y, hY, o, h, -⟩ := vert_of hq hv (fun Y k hY => tilt_of hfin (hG2 Y hY).1 k) (fun Y Y' k hY hF => (hG3 Y Y' k hY hF).2.2) a
        exact ⟨Y, hY, o, h⟩
      perm := hq.perm
      lin := ⟨b, fun Y hY hI x hx i => lin_of hq smc hG3 hG4 b hb hY hI hx i⟩ } h4 h5

end Nodes

end OMEGA

namespace OMEGA

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open CLCHART (TropAtlas mutM mutT Hhalf)

open VIII10C.DG (DQ IsSimpleAt Stab StabBr)

open SMCD KTWIST

section Final

variable {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

theorem chn_of {S : B → DQ B} {P : (B → DQ B) → Prop} (hP : ∀ Z, P Z → Itv S Z) {Z : B → DQ B} {φ} (h : SKEL.Chn P S Z φ) : Chn S Z := by
  induction h with
  | refl _ => exact .base
  | step _ hF hZ ih => exact ih.step _ hF (hP _ hZ)

/-- the matrix of the simple objects is the matrix of the quiver (K3 (b)) -/
theorem vM_simples (h : SKEL.K3b B) {S : B → DQ B} (hS : ∀ i, IsSimpleAt i (S i)) (i j : B) : vM S i j = VIII10C.quivM B i j := by
  unfold vM VIII10C.quivM
  rw [h.2.2 S hS j i 1, h.2.2 S hS i j 1]
  norm_num

end Final

end OMEGA
