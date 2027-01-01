/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.FlatVectors

@[expose] public section

/-!
# Section 3.1: the flat functions form a local system of dimension `n`

PRINTED TEXT (Section 3.1): "We call $f$ a flat function of level $m$. The flat functions form a local system $\cS=\cS^{(m)}(W)$ on $\Vreg$ of dimension $n$."

HAND PROOF. A flat function on an open set `U` without mirror points is `F(x) = ⟨w(x), x⟩/κ` for a solution `w` of the system (3.1), and `dF = w`; this is `mem_iff`: `f` is flat if and only if it is holomorphic, its gradient solves (3.1) and `f` is the pairing of `x` with the gradient. Both conditions are local, so the flat functions form a sheaf. The mirrors are finitely many closed sets, so each regular point has small balls without mirror points. Let `U` be convex, open, not empty and without mirror points, and let `z ∈ U`. The system is integrable, so for each covector there is a solution on `U` with this value at `z` (`SOLM.exist_sol`), and it is the only one (`SOLM.sol_uniq`). So `f ↦ df_z` is an isomorphism from the space of flat functions on `U` to the dual space of `V_ℂ`, which has the dimension `n`. Let `V ⊆ U` be open, connected and not empty, and let `g` be flat on `V`. Take `y ∈ V` and the flat `F` on `U` with `dF_y = dg_y`. Then `F = g` on a ball at `y`, so on `V` by the identity theorem. By uniqueness on `U` it is the only one. So the restriction `S(U) → S(V)` is bijective, and the sheaf is locally constant with fibres of dimension `n`.

NO CITED THEOREM. No hypothesis is a published result.

FIDELITY. `cs` is a Coxeter system of the finite irreducible type `M`, `n = Fintype.card B`, `V_ℂ = B → ℂ` in the coordinates of the simple roots; `NoMirror cs U` says that no root vanishes at a point of `U`, that is `U ⊆ V_reg`; `m` is any natural number. `FlatFn cs χ m U` is the space of the flat functions of level `m` on `U` in the sense of the module FlatVectors, as a subspace of all functions `U → ℂ`; `res h` is the restriction to `V ⊆ U`. `local_system` says: (1) sheaf: on a union of open sets a function is flat if and only if it is flat on each of them; (2) the convex open sets without mirror points form a basis of the topology at each regular point; (3) on each of them, if not empty, the space has the dimension `n`, and the restriction to each nonempty connected open subset is bijective. (1) to (3) together say "locally constant sheaf with fibres of dimension `n`", the meaning of "local system of dimension `n`". The convention for reducible `W` (the product of the systems) is a definition and is not stated.

AI reader verdicts:
- `MilnorFibres.LocalSystem.local_system`: STRONGER than the sentence of Section 3.1 on the local system: it is for every m >= 0, and the section has m >= 2. The other sentences of the section are not in it. They are in other modules; see `CORRESPONDENCE.md`.
The reader is a separate AI reader. It read the Lean statement and its definitions without the printed text and without the proof, and its reading was then compared with the printed text.
-/
set_option autoImplicit false
noncomputable section
namespace MilnorFibres.LocalSystem
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open LOC6Z (bil)
open SOLM (IsSolm)
open BOUNDM (IsFlatm Omm)
open CLSOL (NoMirror)
open CLHREAL (PR)
attribute [local instance high] Finset.decidableDforallFinset
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

theorem flat_add {cs : CoxeterSystem M W} {m : ℕ} {U : Set (B → ℂ)} {w w' : (B → ℂ) → B → ℂ} (h : IsFlatm cs m w U) (h' : IsFlatm cs m w' U) : IsFlatm cs m (w + w') U := fun z hz => by
  refine ⟨(h z hz).1.add (h' z hz).1, fun ξ => ?_⟩
  rw [fderiv_add (h z hz).1 (h' z hz).1, ContinuousLinearMap.add_apply, (h z hz).2, (h' z hz).2, MilnorFibres.Integrable.Omm_sum, MilnorFibres.Integrable.Omm_sum, MilnorFibres.Integrable.Omm_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Pi.add_apply, map_add, ← add_smul]; congr 1; ring

theorem flat_smul {cs : CoxeterSystem M W} {m : ℕ} {U : Set (B → ℂ)} {w : (B → ℂ) → B → ℂ} (c : ℂ) (h : IsFlatm cs m w U) : IsFlatm cs m (c • w) U := fun z hz => by
  refine ⟨(h z hz).1.const_smul c, fun ξ => ?_⟩
  rw [fderiv_const_smul (h z hz).1, ContinuousLinearMap.smul_apply, (h z hz).2, MilnorFibres.Integrable.Omm_sum, MilnorFibres.Integrable.Omm_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Pi.smul_apply, map_smul, smul_eq_mul, smul_smul]; congr 1; ring

/-- the flat functions of level `m` on `U`: the functions `f(x) = ⟨x, w(x)⟩/κ` for the solutions `w` of `dw = Ω w` on `U` -/
def FlatFn (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (U : Set (B → ℂ)) : Submodule ℂ (U → ℂ) where
  carrier := {f | ∃ w : (B → ℂ) → B → ℂ, IsFlatm cs m w U ∧ ∀ x : U, f x = 2 / ((m : ℂ) * (χ.order : ℂ) + 2) * bil M x.1 (w x.1)}
  zero_mem' := ⟨0, fun z _ => ⟨differentiableAt_const _, fun ξ => by
    rw [show (0 : (B → ℂ) → B → ℂ) = fun _ => 0 from rfl, MilnorFibres.Integrable.Omm_sum]; simp⟩, fun x => by simp⟩
  add_mem' := by
    rintro f g ⟨w, h, e⟩ ⟨w', h', e'⟩
    exact ⟨w + w', flat_add h h', fun x => by rw [Pi.add_apply, e, e', Pi.add_apply, map_add]; ring⟩
  smul_mem' := by
    rintro c f ⟨w, h, e⟩
    exact ⟨c • w, flat_smul c h, fun x => by rw [Pi.smul_apply, e, Pi.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]; ring⟩

/-- the restriction of functions -/
def res {U V : Set (B → ℂ)} (h : V ⊆ U) : (U → ℂ) →ₗ[ℂ] (V → ℂ) := LinearMap.funLeft ℂ ℂ (Set.inclusion h)

theorem mem_iff {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) {U : Set (B → ℂ)} (hU : IsOpen U) (hN : NoMirror cs U) (F : (B → ℂ) → ℂ) :
    (fun x : U => F x) ∈ FlatFn cs χ m U ↔ ∀ z ∈ U, IsSolm cs χ m F z := by
  rw [MilnorFibres.FlatVectors.flat_iff hM χ m hU hN]
  exact ⟨fun ⟨w, h, e⟩ => ⟨w, h, fun z hz => e ⟨z, hz⟩⟩, fun ⟨w, h, e⟩ => ⟨w, h, fun x => e x x.2⟩⟩

open Classical in
/-- the extension by `0` -/
def ext0 {U : Set (B → ℂ)} : (U → ℂ) →ₗ[ℂ] ((B → ℂ) → ℂ) where
  toFun f z := if h : z ∈ U then f ⟨z, h⟩ else 0
  map_add' f g := funext fun z => by by_cases h : z ∈ U <;> simp [h]
  map_smul' c f := funext fun z => by by_cases h : z ∈ U <;> simp [h]

open Classical in
theorem ext0_eq {U : Set (B → ℂ)} (f : U → ℂ) : (fun x : U => ext0 f x) = f := funext fun x => by
  show (if h : x.1 ∈ U then f ⟨x.1, h⟩ else 0) = f x
  rw [dif_pos x.2]

theorem sol0 {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) {U : Set (B → ℂ)} (hU : IsOpen U) (hN : NoMirror cs U) (f : FlatFn cs χ m U) :
    ∀ z ∈ U, IsSolm cs χ m (ext0 f.1) z := (mem_iff hM χ m hU hN _).1 (by rw [ext0_eq]; exact f.2)

/-- the differential at a point -/
def grad {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) {U : Set (B → ℂ)} (hU : IsOpen U) (hN : NoMirror cs U) {z : B → ℂ} (hz : z ∈ U) :
    FlatFn cs χ m U →ₗ[ℂ] ((B → ℂ) →L[ℂ] ℂ) where
  toFun f := fderiv ℂ (ext0 f.1) z
  map_add' f g := by
    rw [Submodule.coe_add, map_add]
    exact fderiv_add (sol0 hM χ m hU hN f z hz).1.differentiableAt (sol0 hM χ m hU hN g z hz).1.differentiableAt
  map_smul' c f := by
    rw [Submodule.coe_smul, map_smul]
    exact fderiv_const_smul (sol0 hM χ m hU hN f z hz).1.differentiableAt c

theorem grad_bij {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) {U : Set (B → ℂ)} (hU : IsOpen U) (hc : Convex ℝ U) (hN : NoMirror cs U) {z : B → ℂ} (hz : z ∈ U) :
    Function.Bijective (grad hM χ m hU hN hz) := by
  constructor
  · intro f g h
    have h1 := SOLM.sol_uniq cs χ m hc hN hz (sol0 hM χ m hU hN f) (sol0 hM χ m hU hN g) h
    refine Subtype.ext ?_
    rw [← ext0_eq f.1, ← ext0_eq g.1]
    exact funext fun x => h1 x.2
  · intro φ
    obtain ⟨F, h1, h2⟩ := SOLM.exist_sol cs χ m hM hU hc hN hz φ
    refine ⟨⟨fun x => F x, (mem_iff hM χ m hU hN F).2 h1⟩, ?_⟩
    rw [← h2]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hU.mem_nhds hz] with y hy
    exact congrFun (ext0_eq fun x : U => F x) ⟨y, hy⟩

/-- **Section 3.1: the flat functions form a local system of dimension `n` on the complement of the mirrors.** -/
theorem local_system (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) :
    -- a sheaf: a function is flat on a union of open sets if and only if it is flat on each of them
    (∀ (ι : Type) (V : ι → Set (B → ℂ)), (∀ i, IsOpen (V i)) → NoMirror cs (⋃ i, V i) → ∀ f : (⋃ i, V i : Set (B → ℂ)) → ℂ,
      f ∈ FlatFn cs χ m (⋃ i, V i) ↔ ∀ i, res (subset_iUnion V i) f ∈ FlatFn cs χ m (V i)) ∧
    -- each regular point has arbitrarily small convex open neighbourhoods `U` without mirror points
    (∀ z : B → ℂ, (∀ b ∈ PR cs, pr M b z ≠ 0) → ∀ O ∈ 𝓝 z, ∃ U ⊆ O, z ∈ U ∧ IsOpen U ∧ Convex ℝ U ∧ NoMirror cs U) ∧
    -- on each of them the flat functions have dimension `n`, and the restriction to each connected open subset is bijective
    ∀ U : Set (B → ℂ), IsOpen U → Convex ℝ U → U.Nonempty → NoMirror cs U →
      Module.Finite ℂ (FlatFn cs χ m U) ∧ Module.finrank ℂ (FlatFn cs χ m U) = Fintype.card B ∧
      ∀ (V : Set (B → ℂ)) (h : V ⊆ U), IsOpen V → IsPreconnected V → V.Nonempty →
        (∀ f ∈ FlatFn cs χ m U, res h f ∈ FlatFn cs χ m V) ∧ ∀ g ∈ FlatFn cs χ m V, ∃! f, f ∈ FlatFn cs χ m U ∧ res h f = g := by
  refine ⟨fun ι V hV hN f => ?_, fun z hz O hO => ?_, fun U hU hc hne hN => ?_⟩
  · have hU : IsOpen (⋃ i, V i) := isOpen_iUnion hV
    have e : ∀ i, res (subset_iUnion V i) f = fun x : V i => ext0 f x := fun i => funext fun x => (congrFun (ext0_eq f) ⟨x.1, subset_iUnion V i x.2⟩).symm
    conv_lhs => rw [← ext0_eq f, mem_iff hM χ m hU hN]
    simp only [e]
    constructor
    · exact fun h i => (mem_iff hM χ m (hV i) (fun z hz => hN z (subset_iUnion V i hz)) _).2 fun z hz => h z (subset_iUnion V i hz)
    · intro h z hz
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      exact (mem_iff hM χ m (hV i) (fun z hz => hN z (subset_iUnion V i hz)) _).1 (h i) z hi
  · have h1 : ∀ᶠ y in 𝓝 z, ∀ b ∈ PR cs, pr M b y ≠ 0 := (Finset.eventually_all _).2 fun b hb => (pr M b).continuous.continuousAt.eventually_ne (hz b hb)
    obtain ⟨r, hr, h2⟩ := Metric.mem_nhds_iff.1 (inter_mem hO h1)
    exact ⟨Metric.ball z r, fun y hy => (h2 hy).1, Metric.mem_ball_self hr, Metric.isOpen_ball, convex_ball z r, (CLHREAL.noM_iff cs).2 fun y hy => (h2 hy).2⟩
  · obtain ⟨z, hz⟩ := hne
    let e := LinearEquiv.ofBijective _ (grad_bij hM χ m hU hc hN hz)
    refine ⟨Module.Finite.equiv e.symm, ?_, fun V h hV hVc hVne => ?_⟩
    · rw [e.finrank_eq, ← (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := B → ℂ) (F' := ℂ)).finrank_eq, Module.finrank_linearMap, Module.finrank_self, mul_one, Module.finrank_pi]
    · have hNV : NoMirror cs V := fun z hz => hN z (h hz)
      have R : ∀ F : (B → ℂ) → ℂ, res h (fun x : U => F x) = fun x : V => F x := fun F => rfl
      obtain ⟨y, hy⟩ := hVne
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hV y hy
      refine ⟨fun f hf => ?_, fun g hg => ?_⟩
      · rw [← ext0_eq f, R]
        exact (mem_iff hM χ m hV hNV _).2 fun z hz => sol0 hM χ m hU hN ⟨f, hf⟩ z (h hz)
      · have hG := sol0 hM χ m hV hNV ⟨g, hg⟩
        obtain ⟨F, h1, h2⟩ := SOLM.exist_sol cs χ m hM hU hc hN (h hy) (fderiv ℂ (ext0 g) y)
        have h3 := SOLM.sol_uniq cs χ m (convex_ball y r) (fun z hz => hNV z (hb hz)) (Metric.mem_ball_self hr) (fun z hz => h1 z (h (hb hz))) (fun z hz => hG z (hb hz)) h2
        have h4 : EqOn F (ext0 g) V := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z hz => (h1 z (h hz)).1) (fun z hz => (hG z hz).1) hVc hy
          (Filter.eventually_of_mem (Metric.ball_mem_nhds y hr) fun z hz => h3 hz)
        have h5 : res h (fun x : U => F x) = g := by
          rw [R, ← ext0_eq g]; exact funext fun x => h4 x.2
        refine ⟨fun x => F x, ⟨(mem_iff hM χ m hU hN F).2 h1, h5⟩, ?_⟩
        rintro f ⟨hf, hfg⟩
        have h6 := sol0 hM χ m hU hN ⟨f, hf⟩
        have h7 : ext0 f =ᶠ[𝓝 y] F := by
          filter_upwards [hV.mem_nhds hy] with x hx
          have a1 := congrFun (hfg.trans h5.symm) ⟨x, hx⟩
          have a2 := congrFun (ext0_eq f) ⟨x, h hx⟩
          exact a2.trans a1
        have h8 := SOLM.sol_uniq cs χ m hc hN (h hy) h6 h1 h7.fderiv_eq
        rw [← ext0_eq f]
        exact funext fun x => h8 x.2
end MilnorFibres.LocalSystem
end
