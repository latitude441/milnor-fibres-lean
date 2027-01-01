/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.TurnUniq
public import Library.MilnorTools.OverUniq
public import Library.MilnorTools.PfSum
public import Library.MilnorTools.FlatHomeo
public import Library.MilnorTools.LabNonneg
public import Library.MilnorTools.OvSimpleIff
public import Library.MilnorTools.VecAgree

@[expose] public section

/-!
# Gluing the maps on the tubes, and the covering of the orbit space

HAND PROOF. (1) Each local fan gives a chart, in which a facet has its critical coordinates. `ring_step`, `ring_run` follow a run of flips round a wall.
`nobad`: over a small box no point of an open wall has critical coordinate `0`; if there were one, a turn round the wall would be the identity on it, and this
contradicts the ring axiom `RingAx`. (2) `wallstep`, `allsame`, `allbox`, `sec`: so the choice of the sheet does not change across walls, and there is a section
over each box. (3) `ringMP`: the fan of level `m` satisfies the ring axiom, by a turn of flips round a face of codimension two. (4) `glob_ex`: the maps on the
tubes agree on common walls and are locally equal to one flat map, so they give one continuous map `Γ` off the mirrors. It is unique, because the points inside
the tubes are dense. `glob_inv`: `Γ` is invariant under `W`, for the same reason. (5) `inj_near`, `cov_abs`: the sections over the boxes show that `Γ` is a
covering map onto the orbit space; `cov_quot`, `cov_q` pass to the quotient by `W`. (6) `glueM`, `unitProof_GLUEM` collect these statements for rank at least
`2` and level at least `2`.

FIDELITY. Support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

section

namespace GLUEM

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS

open HREALM (IsRealFormm)

open ORTHM (IsFramem TFramem)

open Filter Topology

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)

/-- the full tube `{ Re w_j > 0 }` -/
def RH (B : Type) : Set (B → ℂ) := {w | ∀ j, 0 < (w j).re}

def IsTubem (R : Reg cs → Set ((B → ℂ) → ℂ)) (Γ : (B → ℂ) → Orb cs) (N : Set (B → ℂ)) : Prop :=
  ContinuousOn Γ N ∧ ∀ w ∈ N, ∀ e, Γ w = oc cs e → ∃ g, TFramem cs χ m Γ w e g ∧ ∀ i, (fun z => g z i) ∈ R e

end Def

section Fin

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ)

attribute [local instance] vtop vtop_grp vtop_smul vtop_t2

/-- `M°`, the points of `V × V` on no mirror -/
abbrev Mo (cs : CoxeterSystem M W) : Type := {z : (B →₀ ℝ) × (B →₀ ℝ) // ¬ OnMir cs z}

/-- two points of `M°` in one orbit of `W`; `W` acts on both parts of `V × V` -/
def moS (cs : CoxeterSystem M W) : Setoid (Mo cs) where
  r z z' := ∃ w : W, FUSSRAY.wL cs w z.1 = z'.1
  iseqv := by
    have h1 : ∀ z : (B →₀ ℝ) × (B →₀ ℝ), FUSSRAY.wL cs 1 z = z := fun z => by unfold FUSSRAY.wL; rw [map_one]; rfl
    have h2 : ∀ (w w' : W) (z : (B →₀ ℝ) × (B →₀ ℝ)), FUSSRAY.wL cs w (FUSSRAY.wL cs w' z) = FUSSRAY.wL cs (w * w') z := fun w w' z => by unfold FUSSRAY.wL; rw [map_mul]; rfl
    refine ⟨fun z => ⟨1, h1 _⟩, fun {z z'} ⟨w, h⟩ => ⟨w⁻¹, by rw [← h, h2, inv_mul_cancel, h1]⟩, fun {z z' z''} ⟨w, h⟩ ⟨w', h'⟩ => ⟨w' * w, by rw [← h2, h, h']⟩⟩

/-- `M°/W` with the quotient topology -/
abbrev MoW (cs : CoxeterSystem M W) : Type := Quotient (moS cs)

/-- **`Γ` is flat at `z₀` with frames in the real form `R`**, in the flat charts of the level-`m` fan (`FLATCHARTS.FLAT4`): for each facet `S` at `z₀` there is a homeomorphism `e` from an open set with `z₀` in it onto an open set of `ℂ^S`,
`e = Q^S` on `St(S)`, `e = T_A Q^A` on `St(A)` with a real matrix `T_A` for each other facet `A` at `z₀`, and in each list of the vertices of `S` the map is `Γ = Ψ ∘ e` near `z₀` with a tube `Ψ` with values in `R` on an open set of `ℂ^B` -/
def FlatR (R : Reg cs → Set ((B → ℂ) → ℂ)) (Γ : (B →₀ ℝ) × (B →₀ ℝ) → Orb cs) (z₀ : (B →₀ ℝ) × (B →₀ ℝ)) : Prop :=
  ∀ S, z₀ ∈ Stc χ st m S → ∃ e : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (S → ℂ), z₀ ∈ e.source ∧ (∀ z ∈ e.source, z ∈ Stc χ st m S → ∀ a : S, e z a = QU χ st m S z a) ∧
    (∀ A, z₀ ∈ Stc χ st m A → ∃ T : Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ, ∀ z ∈ e.source, z ∈ Stc χ st m A → ∀ a' : S, e z a' = ∑ a ∈ A, (T a' a : ℂ) * QU χ st m A z a) ∧
    ∀ v : B ≃ S, ∃ (Ψ : (B → ℂ) → Orb cs) (N : Set (B → ℂ)), IsOpen N ∧ (fun i => e z₀ (v i)) ∈ N ∧ IsTubem cs χ m R Ψ N ∧ ∀ᶠ z in 𝓝 z₀, Γ z = Ψ fun i => e z (v i)

/-- `Γ` has the values of the tubes: `Γ z = G A (Q^A(z))` for `z` in `St(A)` with `ψ_a(z) > 0` for all `a` in `A` -/
def Vals (G : Set (Set ((ℤ × B) × (B →₀ ℝ))) → (Set ((ℤ × B) × (B →₀ ℝ)) → ℂ) → Orb cs) (Γ : (B →₀ ℝ) × (B →₀ ℝ) → Orb cs) : Prop :=
  ∀ A z, z ∈ Stc χ st m A → (∀ a ∈ A, 0 < psiV χ st m z a) → Γ z = G (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (QU χ st m A z)

noncomputable def Qz (A A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (z : (B →₀ ℝ) × (B →₀ ℝ)) (a : Set ((ℤ × B) × (B →₀ ℝ))) : ℂ :=
  ((∑ b ∈ A', gV χ st m (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) a b * (QL χ st m A' z b).re : ℝ) : ℂ) + (((QU χ st m A z a).im : ℝ) : ℂ) * Complex.I

structure IsFlatm (R : Reg cs → Set ((B → ℂ) → ℂ)) (G : Reg cs → Orb cs) : Prop where
  cont : Continuous G
  winv : ∀ (w : W) z, G (w • z) = G z
  flat : ∀ z₀ e : Reg cs, G z₀ = oc cs e → ∀ A A', LK χ st m A A' → (toVC cs).symm z₀.1 ∈ tau χ m (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) A' → ∀ x : B ≃ A,
    ∃ g, IsFramem cs χ m g e ∧ (∀ i, (fun z => g z i) ∈ R e) ∧ ∀ᶠ p : Reg cs × Reg cs in 𝓝 (z₀, e), G p.1 = oc cs p.2 → ∀ i, Qz cs χ st m A A' ((toVC cs).symm p.1.1) (x i) = g (vc cs p.2.1) i

/-- **GLUE-m and COVER-m.** Let each facet of the level-`m` fan have a tube with frames in the real form `R`, let the tubes fit at all walls (`TUBE.FamF`) and let them not see the group element (`TUBE.InvF`). Then: -/
def GLUE : Prop :=
  ∀ (R : Reg cs → Set ((B → ℂ) → ℂ)) (G : Set (Set ((ℤ × B) × (B →₀ ℝ))) → (Set ((ℤ × B) × (B →₀ ℝ)) → ℂ) → Orb cs), IsRealFormm cs χ m R →
    TUBE.FamF χ st m (TUBE.RotM cs χ m) (fun Φ => IsTubem cs χ m R Φ (RH B)) (Fcs χ st m) G → TUBE.InvF cs (Fcs χ st m) G →
    ∃ Γ : (B →₀ ℝ) × (B →₀ ℝ) → Orb cs, Vals cs χ st m G Γ ∧
      ContinuousOn Γ {z | ¬ OnMir cs z} ∧ (∀ z₀, ¬ OnMir cs z₀ → FlatR cs χ st m R Γ z₀) ∧ (∀ (w : W) z, Γ (FUSSRAY.wL cs w z) = Γ z) ∧
      (∀ Γ' : (B →₀ ℝ) × (B →₀ ℝ) → Orb cs, Vals cs χ st m G Γ' → ContinuousOn Γ' {z | ¬ OnMir cs z} → Set.EqOn Γ' Γ {z | ¬ OnMir cs z}) ∧
      (IsCoveringMap (fun z : Mo cs => Γ z.1) ∧ Function.Surjective fun z : Mo cs => Γ z.1) ∧
      (∃ Γq : MoW cs → Orb cs, (∀ z : Mo cs, Γq (Quotient.mk (moS cs) z) = Γ z.1) ∧ IsCoveringMap Γq ∧ Function.Surjective Γq) ∧
      (∀ e : VC cs, e ∈ Reg cs ↔ ¬ OnMir cs ((toVC cs).symm e)) ∧ IsFlatm cs χ st m R fun e : Reg cs => Γ ((toVC cs).symm e.1)

end Fin

def UNIT_GLUEM : Prop :=
  ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W), F16.IsIrreducible M → 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m →
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → GLUE cs χ st m

end GLUEM

end

namespace GLUEM

open FLATCHARTS Filter Topology

section Pt

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}

/-- the restriction to a facet -/
def rs (A : Finset X) (v : X → ℝ) : A → ℝ := fun a => v a

/-- `u` on `A`, `0` off `A` -/
def ex0 (A : Finset X) (u : X → ℝ) : X → ℝ := fun i => if i ∈ A then u i else 0

/-- the point with the coordinates `p`, `q` -/
def pt (P : PM X E) (p q : X → ℝ) : E := ∑ a ∈ P.V, p a • P.r1 a + ∑ b ∈ P.V, q b • P.r2 b

/-- the coordinates in the local fan at `A` -/
noncomputable def kap {A : Finset X} (hA : A ∈ P.F) : (A → ℝ) → X → ℝ := (PM.loc_ex hA).choose

/-- the inverse of the chart at `A` -/
noncomputable def ch {A : Finset X} (hA : A ∈ P.F) (u v : X → ℝ) : E := pt P (ex0 A u) (kap hA (rs A v))

theorem kap_cont {A : Finset X} (hA : A ∈ P.F) : Continuous (kap hA) := continuous_pi (PM.loc_ex hA).choose_spec.1

theorem kap_sp {A : Finset X} (hA : A ∈ P.F) (q : A → ℝ) : (∀ i, 0 ≤ kap hA q i) ∧ ∃ B, P.lk A B ∧ (∀ i, i ∉ B → kap hA q i = 0) ∧ ∀ a : A, q a = ∑ b ∈ B, P.g A a b * kap hA q b :=
  (PM.loc_ex hA).choose_spec.2.1 q

theorem kap_un {A : Finset X} (hA : A ∈ P.F) {q : A → ℝ} {B : Finset X} {p : X → ℝ} (h : P.lk A B) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, i ∉ B → p i = 0) (h2 : ∀ a : A, q a = ∑ b ∈ B, P.g A a b * p b) : kap hA q = p :=
  (PM.loc_ex hA).choose_spec.2.2 q B p h h0 h1 h2

theorem rs_cont (A : Finset X) : Continuous (rs A) := continuous_pi fun a => continuous_apply _

theorem ex0_cont (A : Finset X) : Continuous (ex0 A) := continuous_pi fun i => by
  unfold ex0; by_cases h : i ∈ A
  · simp only [ite_eq_left h]; exact continuous_apply i
  · simp only [ite_eq_right h]; exact continuous_const

theorem pt_cont [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] : Continuous fun x : (X → ℝ) × (X → ℝ) => pt P x.1 x.2 :=
  (continuous_finsetSum _ fun a _ => ((continuous_apply a).comp continuous_fst).smul continuous_const).add (continuous_finsetSum _ fun b _ => ((continuous_apply b).comp continuous_snd).smul continuous_const)

theorem ch_cont [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {A : Finset X} (hA : A ∈ P.F) : Continuous fun x : (X → ℝ) × (X → ℝ) => ch hA x.1 x.2 :=
  (pt_cont (P := P)).comp (((ex0_cont A).comp continuous_fst).prodMk (((kap_cont hA).comp (rs_cont A)).comp continuous_snd))

theorem pt_sp {A B : Finset X} (h : P.lk A B) {p q : X → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hpA : ∀ i, i ∉ A → p i = 0) (hqB : ∀ i, i ∉ B → q i = 0) :
    P.At (pt P p q) A B ∧ P.psi (pt P p q) = p ∧ P.phi (pt P p q) = q := by
  obtain ⟨h1, h2⟩ := P.uni h p q hp hq hpA hqB (pt P p q) (by
    unfold pt; rw [PM.sum_V (P.lkF h).1 fun i hi => by rw [hpA i hi, zero_smul], PM.sum_V (P.lkF h).2 fun i hi => by rw [hqB i hi, zero_smul]])
  exact ⟨⟨h, by rw [h1]; exact hpA, by rw [h2]; exact hqB⟩, h1, h2⟩

theorem pt_self (z : E) : pt P (P.psi z) (P.phi z) = z := by
  obtain ⟨A, B, h⟩ := P.at_ex z
  unfold pt
  rw [PM.sum_V (P.lkF h.1).1 fun i hi => by rw [h.2.1 i hi, zero_smul], PM.sum_V (P.lkF h.1).2 fun i hi => by rw [h.2.2 i hi, zero_smul]]
  exact h.eq.symm

theorem ch_at {A : Finset X} (hA : A ∈ P.F) {u : X → ℝ} (v : X → ℝ) (hu : ∀ a ∈ A, 0 ≤ u a) :
    ∃ B, P.At (ch hA u v) A B ∧ P.psi (ch hA u v) = ex0 A u ∧ P.phi (ch hA u v) = kap hA (rs A v) ∧ ∀ a ∈ A, P.im A (ch hA u v) a = v a := by
  obtain ⟨h0, B, h1, h2, h3⟩ := kap_sp hA (rs A v)
  obtain ⟨k1, k2, k3⟩ := pt_sp h1 (p := ex0 A u) (fun i => by unfold ex0; split_ifs with h; exacts [hu i h, le_rfl]) h0 (fun i hi => ite_eq_right hi) h2
  refine ⟨B, k1, k2, k3, fun a ha => ?_⟩
  have e := PM.im_eq k1 A a
  rw [k3] at e
  exact e.trans (h3 ⟨a, ha⟩).symm

theorem ch_of {A B : Finset X} (hA : A ∈ P.F) {z : E} (h : P.At z A B) {u v : X → ℝ} (hu : ∀ a ∈ A, u a = P.psi z a) (hv : ∀ a ∈ A, v a = P.im A z a) : ch hA u v = z := by
  have e1 : ex0 A u = P.psi z := funext fun i => by
    unfold ex0; split_ifs with hi
    · exact hu i hi
    · exact (h.2.1 i hi).symm
  have e2 : kap hA (rs A v) = P.phi z := kap_un hA h.1 (P.phi0 z) h.2.2 fun a => by rw [← PM.im_eq h]; exact hv a a.2
  unfold ch; rw [e1, e2, pt_self]

/-- the matrix `G^(A,B)` as an equivalence -/
noncomputable def gm {A B : Finset X} (h : P.lk A B) : (B → ℝ) ≃ₗ[ℝ] (A → ℝ) where
  toFun v a := ∑ b : B, P.g A a b * v b
  map_add' v w := funext fun a => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := funext fun a => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  invFun u b := ∑ a : A, P.h B b a * u a
  left_inv v := funext fun b => by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    have : ∀ b' : B, ∑ a : A, P.h B b a * P.g A a b' = if b = b' then 1 else 0 := fun b' => by
      rw [Finset.sum_coe_sort A fun a => P.h B b a * P.g A a b', P.HG h b b.2 b' b'.2]; simp only [Subtype.ext_iff]
    simp only [this]; simp
  right_inv u := funext fun a => by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    have : ∀ a' : A, ∑ b : B, P.g A a b * P.h B b a' = if a = a' then 1 else 0 := fun a' => by
      rw [Finset.sum_coe_sort B fun b => P.g A a b * P.h B b a', P.GH h a a.2 a' a'.2]; simp only [Subtype.ext_iff]
    simp only [this]; simp

theorem gm_ap {A B : Finset X} (h : P.lk A B) (v : B → ℝ) (a : A) : gm h v a = ∑ b : B, P.g A a b * v b := rfl

/-- `z` from a first part whose facet is linked with `D` -/
theorem re_gm {A D : Finset X} (h : P.lk A D) {z : E} (hz : ∀ i, i ∉ A → P.psi z i = 0) : gm h (rs D (P.re D z)) = rs A (P.psi z) := funext fun a => by
  rw [gm_ap]; show ∑ b : D, P.g A a b * P.re D z b = P.psi z a
  rw [PM.psi_re' h hz a.2, Finset.sum_coe_sort D fun b => P.g A a b * P.re D z b]

theorem im_gm {A B : Finset X} {z : E} (h : P.At z A B) : gm h.1 (rs B (P.phi z)) = rs A (P.im A z) := funext fun a => by
  rw [gm_ap]; show ∑ b : B, P.g A a b * P.phi z b = P.im A z a
  rw [PM.im_eq h, Finset.sum_coe_sort B fun b => P.g A a b * P.phi z b]

/-- the two members of a pair at `z` have the critical coordinate of one sign -/
theorem row_sgn {A B : Finset X} {z : E} (h : P.At z A B) {a : X} (ha : a ∈ A) {s : Bool} (hs : 0 < bsg s * P.im A z a) : ∀ b ∈ B, 0 ≤ bsg s * P.g A a b := by
  obtain ⟨s', hs'⟩ := PM.rgs h.1 ha
  have h1 : 0 ≤ bsg s' * P.im A z a := by
    rw [PM.im_eq h, Finset.mul_sum]; exact Finset.sum_nonneg fun b hb => by rw [← mul_assoc]; exact mul_nonneg (hs' b hb) (P.phi0 z b)
  have : s = s' := by
    by_contra hn
    have e : bsg s' = -bsg s := by cases s <;> cases s' <;> simp_all [bsg]
    rw [e, neg_mul] at h1; linarith
  rw [this]; exact hs'

end Pt

section Lin

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]

theorem lin_ext {Y : Type} [AddCommGroup Y] [Module ℝ Y] {f g : K →ₗ[ℝ] Y} {x : K} (h : ∀ᶠ y in 𝓝 x, f y = g y) : f = g := by
  ext v
  have h1 : Continuous fun t : ℝ => x + t • v := by fun_prop
  have h2 := h1.tendsto 0
  simp only [zero_smul, add_zero] at h2
  obtain ⟨t, h3, h4⟩ := (((h2.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually h).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  have ht : (0 : ℝ) < t := h4
  have h0 := h.self_of_nhds
  rw [map_add, map_add, h0, map_smul, map_smul, add_right_inj] at h3
  exact smul_right_injective Y ht.ne' h3

end Lin

end GLUEM

namespace GLUEM

open FLATCHARTS Filter Topology

section Off

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}

/-- the first half of `Off` is enough (for the model of the fan: both halves say "on no mirror") -/
def OffA (P : PM X E) : Prop := ∀ z, (∀ A B, P.At z A B → ∀ a ∈ A, P.psi z a = 0 → P.im A z a ≠ 0) → P.Off z

theorem fac_eq {A A' B B' : Finset X} (h : P.lk A B) (h' : P.lk A' B') (hs : A ⊆ A') : A' = A :=
  (Finset.eq_of_subset_of_card_le hs (by rw [P.cd (P.lkF h).1, P.cd (P.lkF h').1])).symm

theorem off_full (hoff : OffA P) {z : E} {A B : Finset X} (h : P.At z A B) (hp : ∀ a ∈ A, 0 < P.psi z a) : P.Off z := hoff z fun A' B' h' a ha h0 => by
  have hs : A ⊆ A' := fun e he => by by_contra hn; exact (hp e he).ne' (h'.2.1 e hn)
  rw [fac_eq h.1 h'.1 hs] at ha
  exact absurd h0 (hp a ha).ne'

/-- a point over an open wall: the critical coordinate is not `0` in each chart, if this holds in one -/
theorem crit_chain {z : E} {A F0 : Finset X} {a : X} (ha : a ∈ A) (hF : A.erase a = F0) (hpos : ∀ e ∈ F0, 0 < P.psi z e) (hi : P.im A z a ≠ 0) :
    ∀ A', Relation.ReflTransGen (P.St1 z) A A' → ∃ a' ∈ A', A'.erase a' = F0 ∧ P.im A' z a' ≠ 0 := by
  intro A' hc
  induction hc with
  | refl => exact ⟨a, ha, hF, hi⟩
  | @tail A1 A2 _ h1 ih =>
    obtain ⟨a1, h2, h3, h4⟩ := ih
    obtain ⟨B1, b, k1, k2, k3, k4, k5, k6⟩ := h1
    have hb : b = a1 := by
      by_contra hn
      exact (hpos b (h3 ▸ Finset.mem_erase.2 ⟨hn, k3⟩)).ne' k4
    subst hb
    obtain ⟨q, c, hq, e, h7⟩ := PM.chg k1 k2 k3 k5 k6 h4
    obtain ⟨g1, g2, g3, -⟩ := PM.change k1 k3 k4 hq (e ▸ k2.1) (h7 B1 k1).2
    refine ⟨q, e ▸ Finset.mem_insert_self _ _, ?_, ?_⟩
    · rw [e, Finset.erase_insert (fun h => hq (Finset.mem_of_mem_erase h)), h3]
    · rw [e, g3]; exact neg_ne_zero.2 h4

theorem off_wall (hoff : OffA P) {z : E} {A B : Finset X} (h : P.At z A B) {a : X} (ha : a ∈ A) (hp : ∀ e ∈ A.erase a, 0 < P.psi z e) (hi : P.im A z a ≠ 0) : P.Off z := hoff z fun A' B' h' e he h0 => by
  obtain ⟨a', h1, h2, h3⟩ := crit_chain ha rfl hp hi A' (PM.chain h h')
  have : e = a' := by
    by_contra hn
    exact (hp e (h2 ▸ Finset.mem_erase.2 ⟨hn, he⟩)).ne' h0
  rw [this]; exact h3

end Off

section Box

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {O : Type} [TopologicalSpace O]

/-- the restriction to a facet, linear -/
def rsl (A : Finset X) : (X → ℝ) →ₗ[ℝ] (A → ℝ) := LinearMap.funLeft ℝ ℝ Subtype.val

/-- **THE DATA OF ONE BOX.** `K1 × K2` is an open convex box of real coordinates, `Pb` its chart of the target, `G` the map on the model; near each point off the mirrors `Pb⁻¹ ∘ G` is a real linear map `J` of the real and the imaginary part of the flat chart. -/
structure BXm (P : PM X E) (K1 K2 : Set K) (G : E → O) (Pb : K × K → O) : Prop where
  o1 : IsOpen K1
  o2 : IsOpen K2
  c1 : Convex ℝ K1
  c2 : Convex ℝ K2
  gc : ∀ z, P.Off z → ContinuousAt G z
  pc : ContinuousOn Pb (K1 ×ˢ K2)
  pi : Set.InjOn Pb (K1 ×ˢ K2)
  fl : ∀ z, P.Off z → ∀ b ∈ K1 ×ˢ K2, G z = Pb b → ∀ A B, ∀ h : P.At z A B, ∃ J : (A → ℝ) →ₗ[ℝ] K, Function.Bijective J ∧ J (rs A (P.psi z)) = b.1 ∧ J (rs A (P.im A z)) = b.2 ∧
    ∀ᶠ z' in 𝓝 z, G z' = Pb (J (gm h.1 (rs B (P.re B z'))), J (rs A (P.im A z')))

variable {K1 K2 : Set K} {G : E → O} {Pb : K × K → O}

/-- `fl` on the star of the facet -/
theorem fl' (H : BXm P K1 K2 G Pb) {z : E} (hz : P.Off z) {b : K × K} (hb : b ∈ K1 ×ˢ K2) (hG : G z = Pb b) {A B : Finset X} (h : P.At z A B) :
    ∃ J : (A → ℝ) →ₗ[ℝ] K, J (rs A (P.psi z)) = b.1 ∧ J (rs A (P.im A z)) = b.2 ∧ ∀ᶠ z' in 𝓝 z, z' ∈ P.St A → G z' = Pb (J (rs A (P.psi z')), J (rs A (P.im A z'))) := by
  obtain ⟨J, -, h1, h2, h3⟩ := H.fl z hz b hb hG A B h
  refine ⟨J, h1, h2, h3.mono fun z' h4 ⟨B', h5⟩ => ?_⟩
  rw [h4, re_gm h.1 h5.2.1]

variable [T2Space O]

theorem lcont (L : K →ₗ[ℝ] (X → ℝ)) : Continuous L := L.continuous_of_finiteDimensional

theorem chl_cont {A : Finset X} (hA : A ∈ P.F) (L : K →ₗ[ℝ] (X → ℝ)) : Continuous fun b : K × K => ch hA (L b.1) (L b.2) :=
  (ch_cont hA).comp (((lcont L).comp continuous_fst).prodMk ((lcont L).comp continuous_snd))

theorem pos_open {A : Finset X} (L : K →ₗ[ℝ] (X → ℝ)) : IsOpen {r : K | ∀ a ∈ A, 0 < L r a} := by
  have : {r : K | ∀ a ∈ A, 0 < L r a} = ⋂ a ∈ A, {r | 0 < L r a} := by ext r; simp
  rw [this]
  exact isOpen_biInter_finset fun a _ => isOpen_lt continuous_const ((continuous_apply a).comp (lcont L))

theorem pos_convex {A : Finset X} (L : K →ₗ[ℝ] (X → ℝ)) : Convex ℝ {r : K | ∀ a ∈ A, 0 < L r a} := by
  have : {r : K | ∀ a ∈ A, 0 < L r a} = ⋂ a ∈ A, {r | 0 < L r a} := by ext r; simp
  rw [this]
  exact convex_iInter fun a => convex_iInter fun _ => convex_halfSpace_gt (LinearMap.isLinear ((LinearMap.proj a : (X → ℝ) →ₗ[ℝ] ℝ).comp L)) 0

/-- the points of an open tube -/
theorem tube_at (hoff : OffA P) {A : Finset X} (hA : A ∈ P.F) {u : X → ℝ} (v : X → ℝ) (hu : ∀ a ∈ A, 0 < u a) :
    P.Off (ch hA u v) ∧ (∃ B, P.At (ch hA u v) A B) ∧ rs A (P.psi (ch hA u v)) = rs A u ∧ rs A (P.im A (ch hA u v)) = rs A v := by
  obtain ⟨B, h1, h2, -, h4⟩ := ch_at hA v fun a ha => (hu a ha).le
  have h5 : ∀ a ∈ A, P.psi (ch hA u v) a = u a := fun a ha => by rw [h2]; exact ite_eq_left ha
  exact ⟨off_full hoff h1 fun a ha => by rw [h5 a ha]; exact hu a ha, ⟨B, h1⟩, funext fun a => h5 a a.2, funext fun a => h4 a a.2⟩

/-- **continuation in one tube** -/
theorem cont (hoff : OffA P) (H : BXm P K1 K2 G Pb) {A : Finset X} (hA : A ∈ P.F) (L : K →ₗ[ℝ] (X → ℝ)) {b0 : K × K} (hb0 : b0 ∈ K1 ×ˢ K2) (h0 : ∀ a ∈ A, 0 < L b0.1 a)
    (h : ∀ᶠ b in 𝓝 b0, G (ch hA (L b.1) (L b.2)) = Pb b) : ∀ b ∈ K1 ×ˢ K2, (∀ a ∈ A, 0 < L b.1 a) → ∀ᶠ b' in 𝓝 b, G (ch hA (L b'.1) (L b'.2)) = Pb b' := by
  let S : Set (K × K) := (K1 ∩ {r | ∀ a ∈ A, 0 < L r a}) ×ˢ K2
  have hS : IsPreconnected S := ((H.c1.inter (pos_convex L)).prod H.c2).isPreconnected
  suffices hh : S ⊆ {b | ∀ᶠ b' in 𝓝 b, G (ch hA (L b'.1) (L b'.2)) = Pb b'} from fun b hb hp => hh ⟨⟨hb.1, hp⟩, hb.2⟩
  refine hS.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨b0, ⟨⟨hb0.1, h0⟩, hb0.2⟩, h⟩ ?_
  rintro b ⟨hbc, ⟨hb1, hbp⟩, hb2⟩
  have hb : b ∈ K1 ×ˢ K2 := ⟨hb1, hb2⟩
  have hfr : ∃ᶠ b' in 𝓝 b, ∀ᶠ b'' in 𝓝 b', G (ch hA (L b''.1) (L b''.2)) = Pb b'' := mem_closure_iff_frequently.1 hbc
  obtain ⟨z1, ⟨B, z2⟩, z3, z4⟩ := tube_at hoff hA (L b.2) hbp
  have hct := chl_cont hA L
  have e1 : G (ch hA (L b.1) (L b.2)) = Pb b := by
    refine tendsto_nhds_unique_of_frequently_eq (l := 𝓝 b) (f := fun b' => G (ch hA (L b'.1) (L b'.2))) (g := Pb) ?_ ?_ (hfr.mono fun b' h => h.self_of_nhds)
    · exact ((H.gc _ z1).tendsto).comp (hct.tendsto b)
    · exact H.pc.continuousAt ((H.o1.prod H.o2).mem_nhds hb)
  obtain ⟨J, j1, j2, j3⟩ := fl' H z1 hb e1 z2
  let T : K →ₗ[ℝ] K := J ∘ₗ rsl A ∘ₗ L
  have t1 : T b.1 = b.1 := by rw [z3] at j1; exact j1
  have t2 : T b.2 = b.2 := by rw [z4] at j2; exact j2
  have hTc : Continuous T := T.continuous_of_finiteDimensional
  have k1 : ∀ᶠ b' in 𝓝 b, G (ch hA (L b'.1) (L b'.2)) = Pb (T b'.1, T b'.2) := by
    filter_upwards [(hct.tendsto b).eventually j3, (continuous_fst.tendsto b).eventually ((pos_open L).mem_nhds hbp)] with b' h1 h2
    obtain ⟨-, h3, h4, h5⟩ := tube_at hoff hA (L b'.2) h2
    rw [h1 h3, h4, h5]; rfl
  have k2 : ∀ᶠ b' in 𝓝 b, b' ∈ K1 ×ˢ K2 ∧ (T b'.1, T b'.2) ∈ K1 ×ˢ K2 := by
    refine Filter.Eventually.and ((H.o1.prod H.o2).mem_nhds hb) ?_
    have : Tendsto (fun b' : K × K => (T b'.1, T b'.2)) (𝓝 b) (𝓝 b) := by
      have h3 : Continuous fun b' : K × K => (T b'.1, T b'.2) := (hTc.comp continuous_fst).prodMk (hTc.comp continuous_snd)
      have h4 := h3.tendsto b
      rwa [show (T b.1, T b.2) = b from Prod.ext t1 t2] at h4
    exact this ((H.o1.prod H.o2).mem_nhds hb)
  have hT : T = LinearMap.id := by
    obtain ⟨b1, h1, h2⟩ := (hfr.and_eventually (k1.and k2).eventually_nhds).exists
    refine lin_ext (x := b1.1) ?_
    have h3 : Tendsto (fun r : K => (r, b1.2)) (𝓝 b1.1) (𝓝 b1) := (Continuous.prodMk_left b1.2).tendsto b1.1
    filter_upwards [h3.eventually (h1.and h2)] with r ⟨h4, h5, h6, h7⟩
    exact (congrArg Prod.fst (H.pi h6 h7 (h4.symm.trans h5))).symm
  show ∀ᶠ b' in 𝓝 b, _
  rw [hT] at k1; exact k1

end Box

end GLUEM

namespace GLUEM

open FLATCHARTS Filter Topology

section Ring

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}

/-- **the step to the next facet**: `A'` is `A - a + a'`; for each second facet `B` linked with `A` for which the row `a` is `≤ 0`, `A'` is linked with `B`, and the columns change with the coefficients `c` -/
def Stp (P : PM X E) (A : Finset X) (a : X) (A' : Finset X) (a' : X) (c : X → ℝ) : Prop :=
  a ∈ A ∧ a' ∉ A ∧ A' = insert a' (A.erase a) ∧ ∀ B, P.lk A B → (∀ b ∈ B, P.g A a b ≤ 0) → P.lk A' B ∧ ∀ b ∈ B, P.h B b a' = -P.h B b a + ∑ e ∈ A.erase a, c e * P.h B b e

/-- `k` steps in one direction round a wall, with the alternating sum `d` of the coefficients -/
inductive Run (P : PM X E) (A : Finset X) (a : X) : Finset X → X → ℕ → (X → ℝ) → Prop
  | refl : Run P A a A a 0 fun _ => 0
  | step {A' A'' : Finset X} {a' a'' : X} {k : ℕ} {d c : X → ℝ} : Run P A a A' a' k d → Stp P A' a' A'' a'' c → Run P A a A'' a'' (k + 1) fun e => d e + (-1) ^ k * c e

/-- two points of the stars of `A` and `A'` with the same coordinates, `a` corresponds to `a'` -/
def Twin (P : PM X E) (A : Finset X) (a : X) (A' : Finset X) (a' : X) (z z' : E) : Prop :=
  z ∈ P.St A ∧ z' ∈ P.St A' ∧ P.psi z a = P.psi z' a' ∧ P.im A z a = P.im A' z' a' ∧ ∀ e ∈ A.erase a, P.psi z e = P.psi z' e ∧ P.im A z e = P.im A' z' e

/-- **THE RING OF A WALL**: round each wall there is a run of steps after which the coordinates are those of a point with the same value of `G`, and which does not give the identity on the flat functions -/
def RingAx {O : Type} (P : PM X E) (G : E → O) : Prop := ∀ A ∈ P.F, ∀ a ∈ A, ∃ A' a' k d, Run P A a A' a' k d ∧ (Odd k ∨ ∃ e ∈ A.erase a, d e ≠ 0) ∧ ∀ z z', Twin P A a A' a' z z' → G z = G z'

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {O : Type} [TopologicalSpace O] [T2Space O]

variable {K1 K2 : Set K} {G : E → O} {Pb : K × K → O}

/-- the change (2.2) of a linear form of the coordinates -/
def Lnx (L : K →ₗ[ℝ] (X → ℝ)) (a q : X) (c : X → ℝ) : K →ₗ[ℝ] (X → ℝ) where
  toFun v x := if x = q then -L v a else L v x + c x * L v a
  map_add' v w := funext fun x => by
    simp only [map_add, Pi.add_apply]; split_ifs <;> ring
  map_smul' t v := funext fun x => by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem Lnx_q (L : K →ₗ[ℝ] (X → ℝ)) (a q : X) (c : X → ℝ) (v : K) : Lnx L a q c v q = -L v a := ite_eq_left rfl

theorem Lnx_e (L : K →ₗ[ℝ] (X → ℝ)) (a : X) {q e : X} (h : e ≠ q) (c : X → ℝ) (v : K) : Lnx L a q c v e = L v e + c e * L v a := ite_eq_right h

omit [FiniteDimensional ℝ K] in
/-- both signs of a linear form occur near a zero -/
theorem freq_pos {f : K →ₗ[ℝ] ℝ} {v : K} (hv : f v ≠ 0) {x : K} (hx : f x = 0) {ε : ℝ} (hε : ε ≠ 0) : ∃ᶠ y in 𝓝 x, 0 < ε * f y := by
  have h1 : Continuous fun t : ℝ => x + (t * (ε * f v)) • v := by fun_prop
  have h2 := h1.tendsto 0
  simp only [zero_mul, zero_smul, add_zero] at h2
  refine (h2.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).frequently (Filter.Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
  have ht' : (0 : ℝ) < t := ht
  rw [map_add, map_smul, hx, zero_add, smul_eq_mul]
  have h3 : 0 < (ε * f v) * (ε * f v) := mul_self_pos.2 (mul_ne_zero hε hv)
  have := mul_pos ht' h3
  nlinarith

/-- the statement "`G = Pb` on the tube of `A`, with the coordinates `L`" -/
def TG (K1 K2 : Set K) (G : E → O) (Pb : K × K → O) {A : Finset X} (hA : A ∈ P.F) (L : K →ₗ[ℝ] (X → ℝ)) : Prop :=
  ∀ b ∈ K1 ×ˢ K2, (∀ a ∈ A, 0 < L b.1 a) → ∀ᶠ b' in 𝓝 b, G (ch hA (L b'.1) (L b'.2)) = Pb b'

/-- **one step round a wall** -/
theorem ring_step (hoff : OffA P) (H : BXm P K1 K2 G Pb) {A A' : Finset X} {a a' : X} {c : X → ℝ} (hA : A ∈ P.F) (hS : Stp P A a A' a' c) {L : K →ₗ[ℝ] (X → ℝ)} {r1 s1 : K} (hr : r1 ∈ K1) (hs : s1 ∈ K2)
    (hT : TG K1 K2 G Pb hA L) (r0 : L r1 a = 0) (s0 : L s1 a = 0) (rp : ∀ e ∈ A.erase a, 0 < L r1 e) {v : K} (hv : L v a ≠ 0) :
    ∃ hA' : A' ∈ P.F, TG K1 K2 G Pb hA' (Lnx L a a' c) := by
  obtain ⟨ha, hq, rfl, hB⟩ := hS
  let f : K →ₗ[ℝ] ℝ := (LinearMap.proj a : (X → ℝ) →ₗ[ℝ] ℝ) ∘ₗ L
  have hf : ∀ x, f x = L x a := fun x => rfl
  have hfc : Continuous f := f.continuous_of_finiteDimensional
  have hqe : ∀ e ∈ A.erase a, e ≠ a' := fun e he h => hq (h ▸ Finset.mem_of_mem_erase he)
  have rp' : ∀ x ∈ A, 0 ≤ L r1 x := fun x hx => by
    by_cases h : x = a
    · rw [h, r0]
    · exact (rp x (Finset.mem_erase.2 ⟨h, hx⟩)).le
  set L' := Lnx L a a' c with hL'
  have C1 : ∀ s ∈ K2, L s a < 0 → P.Off (ch hA (L r1) (L s)) ∧ G (ch hA (L r1) (L s)) = Pb (r1, s) ∧ ∃ B, P.At (ch hA (L r1) (L s)) (insert a' (A.erase a)) B ∧
      (∀ x ∈ insert a' (A.erase a), L' r1 x = P.psi (ch hA (L r1) (L s)) x) ∧ ∀ x ∈ insert a' (A.erase a), L' s x = P.im (insert a' (A.erase a)) (ch hA (L r1) (L s)) x := by
    intro s hsK hsa
    obtain ⟨B, h1, h2, -, h4⟩ := ch_at hA (L s) rp'
    have p1 : ∀ x ∈ A, P.psi (ch hA (L r1) (L s)) x = L r1 x := fun x hx => by rw [h2]; exact ite_eq_left hx
    have hO : P.Off (ch hA (L r1) (L s)) := off_wall hoff h1 ha (fun e he => by rw [p1 e (Finset.mem_of_mem_erase he)]; exact rp e he) (by rw [h4 a ha]; exact hsa.ne)
    refine ⟨hO, ?_, B, ?_⟩
    · have hct : Continuous fun r : K => ch hA (L r) (L s) := (chl_cont hA L).comp (Continuous.prodMk_left s)
      have h5 : ∃ᶠ r in 𝓝 r1, 0 < 1 * f r := freq_pos (f := f) hv r0 one_ne_zero
      have h6 : ∀ᶠ r in 𝓝 r1, r ∈ K1 ∧ ∀ e ∈ A.erase a, 0 < L r e := Filter.Eventually.and (H.o1.mem_nhds hr) ((pos_open L).mem_nhds rp)
      refine tendsto_nhds_unique_of_frequently_eq (l := 𝓝 r1) (f := fun r => G (ch hA (L r) (L s))) (g := fun r => Pb (r, s)) (((H.gc _ hO).tendsto).comp (hct.tendsto r1)) ?_ ((h5.and_eventually h6).mono fun r h7 => ?_)
      · exact ((H.pc.continuousAt ((H.o1.prod H.o2).mem_nhds ⟨hr, hsK⟩)).tendsto).comp ((Continuous.prodMk_left s).tendsto r1)
      · refine (hT (r, s) ⟨h7.2.1, hsK⟩ fun x hx => ?_).self_of_nhds
        by_cases h : x = a
        · have := h7.1; rw [one_mul] at this; rw [h]; exact this
        · exact h7.2.2 x (Finset.mem_erase.2 ⟨h, hx⟩)
    · have hrow : ∀ b ∈ B, P.g A a b ≤ 0 := fun b hb => by
        have := row_sgn h1 ha (s := false) (by rw [h4 a ha]; simp [bsg]; exact hsa) b hb
        simpa [bsg] using this
      obtain ⟨k1, k2⟩ := hB B h1.1 hrow
      obtain ⟨g1, g2, g3, g4⟩ := PM.change h1 ha (by rw [p1 a ha, r0]) hq k1 k2
      refine ⟨g1, fun x hx => ?_, fun x hx => ?_⟩
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · rw [g2, hL', Lnx_q, r0, neg_zero]
        · rw [hL', Lnx_e L a (hqe x hx), r0, mul_zero, add_zero, p1 x (Finset.mem_of_mem_erase hx)]
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · rw [g3, hL', Lnx_q, h4 a ha]
        · rw [hL', Lnx_e L a (hqe x hx), g4 x hx, h4 a ha, h4 x (Finset.mem_of_mem_erase hx)]
  obtain ⟨s, h1, h2⟩ := ((freq_pos (f := f) hv s0 (neg_ne_zero.2 (one_ne_zero (α := ℝ)))).and_eventually (H.o2.mem_nhds hs)).exists
  have hsa : L s a < 0 := by rw [hf] at h1; linarith
  obtain ⟨z1, z2, B, z3, z4, z5⟩ := C1 s h2 hsa
  have hA' : insert a' (A.erase a) ∈ P.F := (P.lkF z3.1).1
  refine ⟨hA', ?_⟩
  obtain ⟨J, j1, j2, j3⟩ := fl' H z1 ⟨hr, h2⟩ z2 z3
  let T : K →ₗ[ℝ] K := J ∘ₗ rsl (insert a' (A.erase a)) ∘ₗ L'
  have t1 : T r1 = r1 := by
    refine Eq.trans ?_ j1
    show J (rs _ (L' r1)) = _
    congr 1; exact funext fun x => z4 x x.2
  have t2 : T s = s := by
    refine Eq.trans ?_ j2
    show J (rs _ (L' s)) = _
    congr 1; exact funext fun x => z5 x x.2
  have hTc : Continuous T := T.continuous_of_finiteDimensional
  have hT1 : T = LinearMap.id := by
    refine lin_ext (x := s) ?_
    have hct : Continuous fun s' : K => ch hA (L r1) (L s') := (chl_cont hA L).comp (Continuous.prodMk_right r1)
    have k1 : ∀ᶠ s' in 𝓝 s, T s' ∈ K2 := (hTc.tendsto s).eventually (H.o2.mem_nhds (by rw [t2]; exact h2))
    filter_upwards [(hct.tendsto s).eventually j3, k1, H.o2.mem_nhds h2, (hfc.tendsto s).eventually (gt_mem_nhds hsa)] with s' h3 h4 h5 h6
    obtain ⟨-, y2, B', y3, y4, y5⟩ := C1 s' h5 h6
    have h7 := h3 ⟨B', y3⟩
    rw [y2, show rs (insert a' (A.erase a)) (P.psi (ch hA (L r1) (L s'))) = rs _ (L' r1) from funext fun x => (y4 x x.2).symm,
      show rs (insert a' (A.erase a)) (P.im (insert a' (A.erase a)) (ch hA (L r1) (L s'))) = rs _ (L' s') from funext fun x => (y5 x x.2).symm] at h7
    have h8 : Pb (r1, s') = Pb (T r1, T s') := h7
    rw [t1] at h8
    exact (congrArg Prod.snd (H.pi ⟨hr, h5⟩ ⟨hr, h4⟩ h8)).symm
  have e0 : ch hA' (L' r1) (L' s) = ch hA (L r1) (L s) := ch_of hA' z3 z4 z5
  have k3 : ∀ᶠ b in 𝓝 (r1, s), (∀ x ∈ insert a' (A.erase a), 0 < L' b.1 x) → G (ch hA' (L' b.1) (L' b.2)) = Pb b := by
    have hct := chl_cont hA' L'
    have h3 := hct.tendsto (r1, s)
    rw [e0] at h3
    filter_upwards [h3.eventually j3] with b h4 h5
    obtain ⟨-, h6, h7, h8⟩ := tube_at hoff hA' (L' b.2) h5
    rw [h4 h6, h7, h8]
    show Pb (T b.1, T b.2) = _
    rw [hT1]; rfl
  have k4 : ∀ᶠ r in 𝓝 r1, ∀ e ∈ A.erase a, 0 < L' r e := (pos_open L').mem_nhds fun e he => by
    rw [hL', Lnx_e L a (hqe e he), r0, mul_zero, add_zero]; exact rp e he
  have k5 : ∀ᶠ r in 𝓝 r1, ∀ᶠ b in 𝓝 (r, s), (∀ x ∈ insert a' (A.erase a), 0 < L' b.1 x) → G (ch hA' (L' b.1) (L' b.2)) = Pb b :=
    ((Continuous.prodMk_left s).tendsto r1).eventually k3.eventually_nhds
  obtain ⟨r, h3, h4, h5, h6⟩ := ((freq_pos (f := f) hv r0 (neg_ne_zero.2 (one_ne_zero (α := ℝ)))).and_eventually (k4.and (k5.and (H.o1.mem_nhds hr)))).exists
  have hpos : ∀ x ∈ insert a' (A.erase a), 0 < L' r x := fun x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [hL', Lnx_q]; rw [hf] at h3; linarith
    · exact h4 x hx
  refine cont hoff H hA' L' (b0 := (r, s)) ⟨h6, h2⟩ hpos ?_
  filter_upwards [h5, (continuous_fst.tendsto (r, s)).eventually ((pos_open L').mem_nhds hpos)] with b h7 h8 using h7 h8

/-- the steps of a run -/
theorem ring_run (hoff : OffA P) (H : BXm P K1 K2 G Pb) {A : Finset X} {a : X} (hA : A ∈ P.F) (ha : a ∈ A) {L : K →ₗ[ℝ] (X → ℝ)} {r1 s1 : K} (hr : r1 ∈ K1) (hs : s1 ∈ K2)
    (hT : TG K1 K2 G Pb hA L) (r0 : L r1 a = 0) (s0 : L s1 a = 0) (rp : ∀ e ∈ A.erase a, 0 < L r1 e) {v : K} (hv : L v a ≠ 0) {A' : Finset X} {a' : X} {k : ℕ} {d : X → ℝ} (h : Run P A a A' a' k d) :
    ∃ (hA' : A' ∈ P.F) (L' : K →ₗ[ℝ] (X → ℝ)), TG K1 K2 G Pb hA' L' ∧ a' ∈ A' ∧ A'.erase a' = A.erase a ∧ (∀ v, L' v a' = (-1) ^ k * L v a) ∧ ∀ v, ∀ e ∈ A.erase a, L' v e = L v e + d e * L v a := by
  induction h with
  | refl => exact ⟨hA, L, hT, ha, rfl, fun v => by simp, fun v e _ => by simp⟩
  | @step A1 A2 a1 a2 k d c _ hS ih =>
    obtain ⟨h1, L1, h2, h3, h4, h5, h6⟩ := ih
    obtain ⟨h7, h8⟩ := ring_step hoff H h1 hS hr hs h2 (by rw [h5, r0, mul_zero]) (by rw [h5, s0, mul_zero]) (fun e he => by
      rw [h4] at he; rw [h6 _ e he, r0, mul_zero, add_zero]; exact rp e he) (v := v) (by rw [h5]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hv)
    obtain ⟨-, hq, he2, -⟩ := hS
    have hqe : a2 ∉ A1.erase a1 := fun h => hq (Finset.mem_of_mem_erase h)
    refine ⟨h7, _, h8, by rw [he2]; exact Finset.mem_insert_self _ _, by rw [he2, Finset.erase_insert hqe, h4], fun v => ?_, fun v e he => ?_⟩
    · rw [Lnx_q, h5]; ring
    · rw [Lnx_e L1 a1 (fun h => hqe (by rw [h4, ← h]; exact he)), h5, h6 v e he]; ring

/-- **NO BAD WALL**: over the box no point of an open wall has the critical coordinate `0` -/
theorem nobad (hoff : OffA P) (H : BXm P K1 K2 G Pb) (hR : RingAx P G) {A : Finset X} {a : X} (hA : A ∈ P.F) (ha : a ∈ A) {L : K →ₗ[ℝ] (X → ℝ)} {R : (A → ℝ) →ₗ[ℝ] K} (hRi : ∀ u, rs A (L (R u)) = u) (hRl : ∀ v, R (rs A (L v)) = v)
    {r1 s1 : K} (hr : r1 ∈ K1) (hs : s1 ∈ K2) (hT : TG K1 K2 G Pb hA L) (r0 : L r1 a = 0) (s0 : L s1 a = 0) (rp : ∀ e ∈ A.erase a, 0 < L r1 e) : False := by
  obtain ⟨A', a', k, d, h1, h2, h3⟩ := hR A hA a ha
  have hv : L (R fun x => if x = ⟨a, ha⟩ then 1 else 0) a ≠ 0 := by
    have := congrFun (hRi fun x => if x = ⟨a, ha⟩ then 1 else 0) ⟨a, ha⟩
    rw [show L (R fun x => if x = ⟨a, ha⟩ then 1 else 0) a = _ from this]; simp
  obtain ⟨hA', L', k1, k2, k3, k4, k5⟩ := ring_run hoff H hA ha hr hs hT r0 s0 rp hv h1
  let w : K →ₗ[ℝ] (A → ℝ) := {
    toFun := fun v x => if (x : X) = a then (-1) ^ k * L v a else L v x - d x * ((-1) ^ k * L v a)
    map_add' := fun v w => funext fun x => by simp only [map_add, Pi.add_apply]; split_ifs <;> ring
    map_smul' := fun t v => funext fun x => by simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  let Φ : K →ₗ[ℝ] K := R ∘ₗ w
  have hw : ∀ v x, w v x = if (x : X) = a then (-1) ^ k * L v a else L v x - d x * ((-1) ^ k * L v a) := fun v x => rfl
  have sq : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  have f1 : ∀ v, L (Φ v) a = (-1) ^ k * L v a := fun v => by
    have := congrFun (hRi (w v)) ⟨a, ha⟩
    rw [hw, ite_eq_left rfl] at this; exact this
  have f2 : ∀ v, ∀ e ∈ A.erase a, L (Φ v) e = L v e - d e * ((-1) ^ k * L v a) := fun v e he => by
    obtain ⟨h4, h5⟩ := Finset.mem_erase.1 he
    have := congrFun (hRi (w v)) ⟨e, h5⟩
    rw [hw, ite_eq_right h4] at this; exact this
  have f3 : ∀ v, L v a = 0 → Φ v = v := fun v h0 => by
    have : w v = rs A (L v) := funext fun x => by
      rw [hw, h0]; split_ifs with h
      · show _ = L v x; rw [h, h0, mul_zero]
      · show _ = L v x; ring
    show R (w v) = v
    rw [this, hRl]
  have g1 : ∀ v, L' (Φ v) a' = L v a := fun v => by rw [k4, f1, ← mul_assoc, sq, one_mul]
  have g2 : ∀ v, ∀ e ∈ A.erase a, L' (Φ v) e = L v e := fun v e he => by rw [k5 _ e he, f1, f2 v e he]; ring
  have hΦ : Continuous Φ := Φ.continuous_of_finiteDimensional
  have e1 : ∀ᶠ r in 𝓝 r1, r ∈ K1 ∧ Φ r ∈ K1 ∧ ∀ e ∈ A.erase a, 0 < L r e :=
    Filter.Eventually.and (H.o1.mem_nhds hr) (Filter.Eventually.and ((hΦ.tendsto r1).eventually (H.o1.mem_nhds (by rw [f3 r1 r0]; exact hr))) ((pos_open L).mem_nhds rp))
  obtain ⟨r, h4, h5, h6, h7⟩ := ((freq_pos (f := (LinearMap.proj a : (X → ℝ) →ₗ[ℝ] ℝ) ∘ₗ L) hv r0 (one_ne_zero (α := ℝ))).and_eventually e1).exists
  have h4' : 0 < L r a := by rw [one_mul] at h4; exact h4
  have p1 : ∀ x ∈ A, 0 < L r x := fun x hx => by
    by_cases h : x = a
    · rw [h]; exact h4'
    · exact h7 x (Finset.mem_erase.2 ⟨h, hx⟩)
  have p2 : ∀ x ∈ A', 0 < L' (Φ r) x := fun x hx => by
    by_cases h : x = a'
    · rw [h, g1]; exact h4'
    · have : x ∈ A.erase a := k3 ▸ Finset.mem_erase.2 ⟨h, hx⟩
      rw [g2 r x this]; exact h7 x this
  obtain ⟨-, m1, m2, m3⟩ := tube_at hoff hA (L s1) p1
  obtain ⟨-, n1, n2, n3⟩ := tube_at hoff hA' (L' s1) p2
  have key := h3 _ _ ⟨m1, n1, by
      rw [show P.psi _ a = _ from congrFun m2 ⟨a, ha⟩, show P.psi _ a' = _ from congrFun n2 ⟨a', k2⟩]; exact (g1 r).symm, by
      rw [show P.im A _ a = _ from congrFun m3 ⟨a, ha⟩, show P.im A' _ a' = _ from congrFun n3 ⟨a', k2⟩]; show L s1 a = L' s1 a'; rw [k4, s0, mul_zero], fun e he => by
      have h8 := Finset.mem_of_mem_erase he
      have h9 : e ∈ A' := Finset.mem_of_mem_erase (k3 ▸ he)
      rw [show P.psi _ e = _ from congrFun m2 ⟨e, h8⟩, show P.psi _ e = _ from congrFun n2 ⟨e, h9⟩, show P.im A _ e = _ from congrFun m3 ⟨e, h8⟩, show P.im A' _ e = _ from congrFun n3 ⟨e, h9⟩]
      exact ⟨(g2 r e he).symm, by show L s1 e = L' s1 e; rw [k5 _ e he, s0, mul_zero, add_zero]⟩⟩
  rw [(hT (r, s1) ⟨h5, hs⟩ p1).self_of_nhds, (k1 (Φ r, s1) ⟨h6, hs⟩ p2).self_of_nhds] at key
  have h8 : r = Φ r := congrArg Prod.fst (H.pi ⟨h5, hs⟩ ⟨h6, hs⟩ key)
  have h9 : ((-1 : ℝ) ^ k) = 1 := by
    have := f1 r
    rw [← h8] at this
    have h10 : ((-1 : ℝ) ^ k - 1) * L r a = 0 := by linarith
    rcases mul_eq_zero.1 h10 with h | h
    · linarith
    · exact absurd h h4'.ne'
  rcases h2 with h | ⟨e, he, h⟩
  · rw [h.neg_one_pow] at h9; norm_num at h9
  · have := f2 r e he
    rw [← h8, h9, one_mul] at this
    have h10 : d e * L r a = 0 := by linarith
    exact (mul_ne_zero h h4'.ne') h10

end Ring

end GLUEM

namespace GLUEM

open FLATCHARTS Filter Topology

section Aux

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}

theorem off_dfull (hoff : OffA P) {z : E} {A B : Finset X} (h : P.At z A B) (hp : ∀ b ∈ B, 0 < P.phi z b) : P.Off z := hoff z fun A' B' h' a ha _ h0 => by
  have hs : B ⊆ B' := fun e he => by by_contra hn; exact (hp e he).ne' (h'.2.2 e hn)
  have e : B' = B := (Finset.eq_of_subset_of_card_le hs (by rw [P.cd (P.lkF h.1).2, P.cd (P.lkF h'.1).2])).symm
  subst e
  rw [PM.im_eq h'] at h0
  have h1 : ∀ b ∈ B', P.g A' a b * P.phi z b = 0 := by
    rcases P.rg h'.1 a ha with h2 | h2
    · exact (Finset.sum_eq_zero_iff_of_nonneg fun b hb => mul_nonneg (h2 b hb) (P.phi0 z b)).1 h0
    · exact (Finset.sum_eq_zero_iff_of_nonpos fun b hb => mul_nonpos_of_nonpos_of_nonneg (h2 b hb) (P.phi0 z b)).1 h0
  have h3 := P.GH h'.1 a ha a ha
  rw [Finset.sum_eq_zero fun b hb => by rw [(mul_eq_zero.1 (h1 b hb)).resolve_right (hp b hb).ne', zero_mul]] at h3
  simp at h3

/-- the imaginary part of a point whose second part comes from the local fan at `A` -/
theorem im_kap {A : Finset X} (hA : A ∈ P.F) {v : X → ℝ} {z : E} (h : P.phi z = kap hA (rs A v)) : ∀ a ∈ A, P.im A z a = v a := fun a ha => by
  obtain ⟨-, B, h1, h2, h3⟩ := kap_sp hA (rs A v)
  unfold PM.im
  rw [h, PM.sum_V (P.lkF h1).2 fun i hi => by rw [h2 i hi, mul_zero]]
  exact (h3 ⟨a, ha⟩).symm

end Aux

section Start

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {O : Type} [TopologicalSpace O] [T2Space O]

variable {K1 K2 : Set K} {G : E → O} {Pb : K × K → O}

/-- the first part over the point `r` of the box, from the local fan at `D` -/
noncomputable def XX {D : Finset X} (hD : D ∈ P.F) (M : K ≃ₗ[ℝ] (D → ℝ)) (r : K) : X → ℝ := kap (P := P.dual) hD (M r)

/-- the coordinates in the chart of `A` -/
def LA (P : PM X E) {D : Finset X} (M : K ≃ₗ[ℝ] (D → ℝ)) (A : Finset X) : K →ₗ[ℝ] (X → ℝ) where
  toFun v x := ∑ b : D, P.g A x b * M v b
  map_add' v w := funext fun x => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' t v := funext fun x => by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem LA_ap {D : Finset X} (M : K ≃ₗ[ℝ] (D → ℝ)) (A : Finset X) (v : K) (x : X) : LA P M A v x = ∑ b : D, P.g A x b * M v b := rfl

theorem LA_gm {D A : Finset X} (M : K ≃ₗ[ℝ] (D → ℝ)) (h : P.lk A D) (v : K) : rs A (LA P M A v) = gm h (M v) := rfl

/-- **a good row**: `φ0` has the support `D`, and `G = Pb` on the row of `s0` -/
structure ST (P : PM X E) (K1 K2 : Set K) (G : E → O) (Pb : K × K → O) {D : Finset X} (hD : D ∈ P.F) (M : K ≃ₗ[ℝ] (D → ℝ)) (φ0 : X → ℝ) (s0 : K) : Prop where
  pp : ∀ b ∈ D, 0 < φ0 b
  p0 : ∀ i, i ∉ D → φ0 i = 0
  ms : M s0 = rs D φ0
  hs : s0 ∈ K2
  row : ∀ r ∈ K1, ∀ᶠ r' in 𝓝 r, G (pt P (XX hD M r') φ0) = Pb (r', s0)

variable {D : Finset X} {hD : D ∈ P.F} {M : K ≃ₗ[ℝ] (D → ℝ)} {φ0 : X → ℝ} {s0 : K}

theorem XX_cont (hD : D ∈ P.F) (M : K ≃ₗ[ℝ] (D → ℝ)) : Continuous (XX hD M) := (kap_cont (P := P.dual) hD).comp (M.toLinearMap.continuous_of_finiteDimensional)

theorem XX_ex (hD : D ∈ P.F) (M : K ≃ₗ[ℝ] (D → ℝ)) (r : K) : (∀ i, 0 ≤ XX hD M r i) ∧ ∃ A, P.lk A D ∧ ∀ i, i ∉ A → XX hD M r i = 0 := by
  obtain ⟨h0, A, h1, h2, -⟩ := kap_sp (P := P.dual) hD (M r)
  exact ⟨h0, A, h1, h2⟩

/-- the first part in the chart of a facet that holds its support -/
theorem XX_LA (hD : D ∈ P.F) (M : K ≃ₗ[ℝ] (D → ℝ)) {A : Finset X} (h : P.lk A D) {r : K} (hr : ∀ i, i ∉ A → XX hD M r i = 0) : ∀ a ∈ A, XX hD M r a = LA P M A r a := by
  obtain ⟨h0, A', h1, h2, h3⟩ := kap_sp (P := P.dual) hD (M r)
  have h1' : P.lk A' D := h1
  have e : M r = (gm h).symm (rs A (XX hD M r)) := funext fun b => by
    rw [h3 b]
    show ∑ a ∈ A', P.h D b a * XX hD M r a = ∑ a : A, P.h D b a * XX hD M r a
    rw [Finset.sum_coe_sort A fun a => P.h D b a * XX hD M r a, ← PM.sum_V (P.lkF h1').1 fun i hi => by rw [show XX hD M r i = 0 from h2 i hi, mul_zero],
      ← PM.sum_V (P.lkF h).1 fun i hi => by rw [hr i hi, mul_zero]]
  intro a ha
  have := congrFun (LA_gm (P := P) M h r) ⟨a, ha⟩
  rw [show LA P M A r a = _ from this, e, LinearEquiv.apply_symm_apply]; rfl

/-- a point with coordinates `≥ 0` in the chart of `A` has its first part in the cone of `A` -/
theorem XX_of (hD : D ∈ P.F) (M : K ≃ₗ[ℝ] (D → ℝ)) {A : Finset X} (h : P.lk A D) {r : K} (hr : ∀ a ∈ A, 0 ≤ LA P M A r a) : XX hD M r = ex0 A (LA P M A r) := by
  refine kap_un (P := P.dual) hD (B := A) h (fun i => by unfold ex0; split_ifs with hi; exacts [hr i hi, le_rfl]) (fun i hi => ite_eq_right hi) fun b => ?_
  have e : M r = (gm h).symm (rs A (LA P M A r)) := by rw [LA_gm M h, LinearEquiv.symm_apply_apply]
  rw [e]
  show ∑ a : A, P.h D b a * LA P M A r a = ∑ a ∈ A, P.h D b a * ex0 A (LA P M A r) a
  rw [Finset.sum_coe_sort A fun a => P.h D b a * LA P M A r a]
  exact Finset.sum_congr rfl fun a ha => by unfold ex0; rw [ite_eq_left ha]

/-- the row point -/
theorem rowpt (S : ST P K1 K2 G Pb hD M φ0 s0) {A : Finset X} (h : P.lk A D) {r : K} (hr : ∀ i, i ∉ A → XX hD M r i = 0) :
    P.At (pt P (XX hD M r) φ0) A D ∧ P.psi (pt P (XX hD M r) φ0) = XX hD M r ∧ P.phi (pt P (XX hD M r) φ0) = φ0 :=
  pt_sp h (XX_ex hD M r).1 (fun i => by by_cases hi : i ∈ D; exacts [(S.pp i hi).le, (S.p0 i hi).ge]) hr S.p0

theorem row_im (S : ST P K1 K2 G Pb hD M φ0 s0) {A : Finset X} (h : P.lk A D) {r : K} (hr : ∀ i, i ∉ A → XX hD M r i = 0) : ∀ a ∈ A, P.im A (pt P (XX hD M r) φ0) a = LA P M A s0 a := fun a ha => by
  obtain ⟨h1, -, h3⟩ := rowpt S h hr
  rw [PM.im_eq h1, h3, LA_ap, S.ms, ← Finset.sum_coe_sort D]; rfl

/-- **the tubes over the good row** -/
theorem tubes (hoff : OffA P) (H : BXm P K1 K2 G Pb) (S : ST P K1 K2 G Pb hD M φ0 s0) {A : Finset X} (h : P.lk A D) {r : K} (hr : r ∈ K1) (hp : ∀ a ∈ A, 0 < LA P M A r a) : TG K1 K2 G Pb (P.lkF h).1 (LA P M A) := by
  have hA := (P.lkF h).1
  have on : ∀ r', (∀ a ∈ A, 0 < LA P M A r' a) → ch hA (LA P M A r') (LA P M A s0) = pt P (XX hD M r') φ0 := fun r' h1 => by
    have h2 : ∀ i, i ∉ A → XX hD M r' i = 0 := fun i hi => by rw [XX_of hD M h fun a ha => (h1 a ha).le]; exact ite_eq_right hi
    obtain ⟨k1, k2, k3⟩ := rowpt S h h2
    exact ch_of hA k1 (fun a ha => by rw [k2]; exact (XX_LA hD M h h2 a ha).symm) fun a ha => (row_im S h h2 a ha).symm
  refine cont hoff H hA (LA P M A) (b0 := (r, s0)) ⟨hr, S.hs⟩ hp ?_
  obtain ⟨z1, ⟨B, z2⟩, z3, z4⟩ := tube_at hoff hA (LA P M A s0) hp
  have e1 : G (ch hA (LA P M A r) (LA P M A s0)) = Pb (r, s0) := by rw [on r hp]; exact (S.row r hr).self_of_nhds
  obtain ⟨J, j1, j2, j3⟩ := fl' H z1 ⟨hr, S.hs⟩ e1 z2
  let T : K →ₗ[ℝ] K := J ∘ₗ rsl A ∘ₗ LA P M A
  have t1 : T r = r := by rw [z3] at j1; exact j1
  have t2 : T s0 = s0 := by rw [z4] at j2; exact j2
  have hTc : Continuous T := T.continuous_of_finiteDimensional
  have k1 : ∀ᶠ b' in 𝓝 (r, s0), G (ch hA (LA P M A b'.1) (LA P M A b'.2)) = Pb (T b'.1, T b'.2) := by
    filter_upwards [((chl_cont hA (LA P M A)).tendsto (r, s0)).eventually j3, (continuous_fst.tendsto (r, s0)).eventually ((pos_open (LA P M A)).mem_nhds hp)] with b' h1 h2
    obtain ⟨-, h3, h4, h5⟩ := tube_at hoff hA (LA P M A b'.2) h2
    rw [h1 h3, h4, h5]; rfl
  have hT : T = LinearMap.id := by
    refine lin_ext (x := r) ?_
    filter_upwards [((Continuous.prodMk_left s0).tendsto r).eventually k1, S.row r hr, (pos_open (LA P M A)).mem_nhds hp, H.o1.mem_nhds hr, (hTc.tendsto r).eventually (H.o1.mem_nhds (by rw [t1]; exact hr))] with r' h1 h2 h3 h4 h5
    have h6 : G (ch hA (LA P M A r') (LA P M A s0)) = Pb (T r', T s0) := h1
    rw [on r' h3, h2, t2] at h6
    exact (congrArg Prod.fst (H.pi ⟨h4, S.hs⟩ ⟨h5, S.hs⟩ h6)).symm
  rw [hT] at k1; exact k1

/-- the inverse of the coordinates -/
noncomputable def RA {A : Finset X} (M : K ≃ₗ[ℝ] (D → ℝ)) (h : P.lk A D) : (A → ℝ) →ₗ[ℝ] K := ((gm h).symm.trans M.symm).toLinearMap

theorem RA_i {A : Finset X} (M : K ≃ₗ[ℝ] (D → ℝ)) (h : P.lk A D) (u : A → ℝ) : rs A (LA P M A (RA M h u)) = u := by
  rw [LA_gm M h]; simp [RA]

theorem RA_l {A : Finset X} (M : K ≃ₗ[ℝ] (D → ℝ)) (h : P.lk A D) (v : K) : RA M h (rs A (LA P M A v)) = v := by
  rw [LA_gm M h]; simp [RA]

/-- near a point of the box over the wall `a` of `A` there is a point over the open wall -/
theorem wallpt (H : BXm P K1 K2 G Pb) {A : Finset X} (h : P.lk A D) {r : K} (hr : r ∈ K1) (hX : ∀ i, i ∉ A → XX hD M r i = 0) {a : X} (ha : a ∈ A) (h0 : XX hD M r a = 0) :
    ∃ r1 ∈ K1, LA P M A r1 a = 0 ∧ ∀ e ∈ A.erase a, 0 < LA P M A r1 e := by
  let u : ℝ → A → ℝ := fun t x => LA P M A r x + if (x : X) = a then 0 else t
  have hu : Continuous u := continuous_pi fun x => by
    by_cases hx : (x : X) = a
    · simp only [u, ite_eq_left hx]; exact continuous_const
    · simp only [u, ite_eq_right hx]; fun_prop
  have h1 : Continuous fun t => RA M h (u t) := ((RA M h).continuous_of_finiteDimensional).comp hu
  have h2 := h1.tendsto 0
  have h3 : RA M h (u 0) = r := by
    rw [show u 0 = rs A (LA P M A r) from funext fun x => by simp [u, rs], RA_l]
  rw [h3] at h2
  obtain ⟨t, h4, h5⟩ := (((h2.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually (H.o1.mem_nhds hr)).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  have ht : (0 : ℝ) < t := h5
  have h6 : ∀ x (hx : x ∈ A), LA P M A (RA M h (u t)) x = LA P M A r x + if x = a then 0 else t := fun x hx => congrFun (RA_i M h (u t)) ⟨x, hx⟩
  refine ⟨_, h4, ?_, fun e he => ?_⟩
  · rw [h6 a ha, ite_eq_left rfl, add_zero, ← XX_LA hD M h hX a ha, h0]
  · obtain ⟨h7, h8⟩ := Finset.mem_erase.1 he
    rw [h6 e h8, ite_eq_right h7, ← XX_LA hD M h hX e h8]
    exact add_pos_of_nonneg_of_pos ((XX_ex hD M r).1 e) ht

/-- **one sign over the whole box** -/
theorem sgn (hoff : OffA P) (H : BXm P K1 K2 G Pb) (hR : RingAx P G) (S : ST P K1 K2 G Pb hD M φ0 s0) {A : Finset X} (h : P.lk A D) {a : X} (ha : a ∈ A) {r1 : K} (hr : r1 ∈ K1) (r0 : LA P M A r1 a = 0) (rp : ∀ e ∈ A.erase a, 0 < LA P M A r1 e) :
    ∃ σ : Bool, (∀ s ∈ K2, 0 < bsg σ * LA P M A s a) ∧ ∀ b ∈ D, 0 ≤ bsg σ * P.g A a b := by
  have hA := (P.lkF h).1
  have hv : LA P M A (RA M h fun x => if x = ⟨a, ha⟩ then 1 else 0) a ≠ 0 := by
    have := congrFun (RA_i M h fun x => if x = ⟨a, ha⟩ then 1 else 0) ⟨a, ha⟩
    rw [show LA P M A (RA M h fun x => if x = ⟨a, ha⟩ then 1 else 0) a = _ from this]; simp
  let f : K →ₗ[ℝ] ℝ := (LinearMap.proj a : (X → ℝ) →ₗ[ℝ] ℝ) ∘ₗ LA P M A
  have hf : ∀ x, f x = LA P M A x a := fun x => rfl
  have hfc : Continuous f := f.continuous_of_finiteDimensional
  obtain ⟨r, h1, h2, h3⟩ := ((freq_pos (f := f) hv r0 (one_ne_zero (α := ℝ))).and_eventually (Filter.Eventually.and (H.o1.mem_nhds hr) ((pos_open (LA P M A)).mem_nhds rp))).exists
  have hT := tubes hoff H S h h2 fun x hx => by
    by_cases hxa : x = a
    · rw [one_mul] at h1; rw [hxa]; exact h1
    · exact h3 x (Finset.mem_erase.2 ⟨hxa, hx⟩)
  have hne : ∀ s ∈ K2, f s ≠ 0 := fun s hs h0 => nobad hoff H hR hA ha (RA_i M h) (RA_l M h) hr hs hT r0 h0 rp
  have h4 : ∃ σ : Bool, 0 < bsg σ * f s0 := by
    rcases lt_or_gt_of_ne (hne s0 S.hs) with h5 | h5
    · exact ⟨false, by simp only [bsg]; simpa using h5⟩
    · exact ⟨true, by simp only [bsg]; simpa using h5⟩
  obtain ⟨σ, hσ⟩ := h4
  have hbs : bsg σ ≠ 0 := by cases σ <;> simp [bsg]
  refine ⟨σ, fun s hs => ?_, ?_⟩
  · show 0 < bsg σ * f s
    by_contra hn
    obtain ⟨s', hs', h6⟩ := H.c2.isPreconnected.intermediate_value hs S.hs ((continuous_const.mul hfc).continuousOn (s := K2)) ⟨not_lt.1 hn, hσ.le⟩
    exact (mul_ne_zero hbs (hne s' hs')) h6
  · have h5 : ∀ i, i ∉ A → XX hD M r1 i = 0 := fun i hi => by
      rw [XX_of hD M h fun x hx => by
        by_cases hxa : x = a
        · rw [hxa, r0]
        · exact (rp x (Finset.mem_erase.2 ⟨hxa, hx⟩)).le]
      exact ite_eq_right hi
    exact row_sgn (rowpt S h h5).1 ha (by rw [row_im S h h5 a ha]; exact hσ)

/-- the second part over the point `s` of the box, seen from the chart of `A` -/
noncomputable def QQ {A : Finset X} (M : K ≃ₗ[ℝ] (D → ℝ)) (h : P.lk A D) (s : K) : X → ℝ := kap (P.lkF h).1 (rs A (LA P M A s))

/-- the change of the chart over an open wall -/
theorem wallstep (hoff : OffA P) (H : BXm P K1 K2 G Pb) (hR : RingAx P G) (S : ST P K1 K2 G Pb hD M φ0 s0) {A : Finset X} (h : P.lk A D) {a : X} (ha : a ∈ A) {r1 : K} (hr : r1 ∈ K1) (r0 : LA P M A r1 a = 0) (rp : ∀ e ∈ A.erase a, 0 < LA P M A r1 e)
    {s : K} (hs : s ∈ K2) {A' B : Finset X} (hB : ∀ i, i ∉ B → QQ M h s i = 0) (hAB : P.lk A B) (hA'B : P.lk A' B) (hne : A' ≠ A) (hsub : A.erase a ⊆ A') : ∃ h' : P.lk A' D, ∀ t ∈ K2, QQ M h t = QQ M h' t := by
  obtain ⟨σ, h1, h2⟩ := sgn hoff H hR S h ha hr r0 rp
  have hA := (P.lkF h).1
  obtain ⟨q, c, hq⟩ := P.flA hA a ha σ
  have pz : ∀ t ∈ K2, ∀ B, P.lk A B → (∀ i, i ∉ B → QQ M h t i = 0) → P.At (pt P 0 (QQ M h t)) A B ∧ P.psi (pt P 0 (QQ M h t)) = 0 ∧ P.phi (pt P 0 (QQ M h t)) = QQ M h t ∧ (∀ x ∈ A, P.im A (pt P 0 (QQ M h t)) x = LA P M A t x) ∧ ∀ b ∈ B, 0 ≤ bsg σ * P.g A a b := by
    intro t ht B hB h3
    obtain ⟨k1, k2, k3⟩ := pt_sp hB (p := 0) (q := QQ M h t) (fun _ => le_rfl) (kap_sp hA _).1 (fun _ _ => rfl) h3
    have k4 := im_kap hA (v := LA P M A t) k3
    exact ⟨k1, k2, k3, k4, row_sgn k1 ha (by rw [k4 a ha]; exact h1 t ht)⟩
  obtain ⟨-, -, -, -, m5⟩ := pz s hs B hAB hB
  obtain ⟨hqA, -, -, u⟩ := hq B hAB m5
  have e : A' = insert q (A.erase a) := u A' hA'B hne hsub
  obtain ⟨-, n1, n2, -⟩ := hq D h h2
  subst e
  refine ⟨n1, fun t ht => ?_⟩
  obtain ⟨-, B', o1, o2, -⟩ := kap_sp hA (rs A (LA P M A t))
  obtain ⟨p1, p2, p3, p4, p5⟩ := pz t ht B' o1 o2
  obtain ⟨-, v1, v2, -⟩ := hq B' o1 p5
  obtain ⟨w1, w2, w3, w4⟩ := PM.change p1 ha (by rw [p2]; rfl) hqA v1 v2
  have fl := PM.g_flip h ha hqA n1 n2
  symm
  refine kap_un (P.lkF n1).1 v1 (kap_sp hA _).1 o2 fun x => ?_
  have key : P.im (insert q (A.erase a)) (pt P 0 (QQ M h t)) x = LA P M (insert q (A.erase a)) t x := by
    rcases Finset.mem_insert.1 x.2 with hx | hx
    · rw [hx, w3, p4 a ha, LA_ap, LA_ap, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => by rw [(fl b b.2).1]; ring
    · rw [w4 x hx, p4 a ha, p4 x (Finset.mem_of_mem_erase hx), LA_ap, LA_ap, LA_ap, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by rw [(fl b b.2).2 x hx]; ring
  rw [PM.im_eq w1, p3] at key
  exact key.symm

/-- the second part does not depend on the facet, at one first part -/
theorem same (hoff : OffA P) (H : BXm P K1 K2 G Pb) (hR : RingAx P G) (S : ST P K1 K2 G Pb hD M φ0 s0) {r : K} (hr : r ∈ K1) {A : Finset X} (h : P.lk A D) (hA : ∀ i, i ∉ A → XX hD M r i = 0) {A' : Finset X} (h' : P.lk A' D) (hA' : ∀ i, i ∉ A' → XX hD M r i = 0) :
    ∀ t ∈ K2, QQ M h t = QQ M h' t := by
  obtain ⟨k1, k2, k3⟩ := rowpt S h hA
  have key := PM.chain k1 (rowpt S h' hA').1
  suffices ∀ A1, Relation.ReflTransGen (P.St1 (pt P (XX hD M r) φ0)) A A1 → ∃ h1 : P.lk A1 D, (∀ i, i ∉ A1 → XX hD M r i = 0) ∧ ∀ t ∈ K2, QQ M h t = QQ M h1 t from (this A' key).choose_spec.2
  intro A1 hc
  induction hc with
  | refl => exact ⟨h, hA, fun _ _ => rfl⟩
  | @tail A1 A2 _ h1 ih =>
    obtain ⟨m1, m2, m3⟩ := ih
    obtain ⟨B, a, n1, n2, n3, n4, n5, n6⟩ := h1
    rw [k2] at n4
    have hB : B = D := by
      have : D ⊆ B := fun e he => by by_contra hn; have := n1.2.2 e hn; rw [k3] at this; exact (S.pp e he).ne' this
      exact (Finset.eq_of_subset_of_card_le this (by rw [P.cd (P.lkF h).2, P.cd (P.lkF n1.1).2])).symm
    subst hB
    obtain ⟨r1, o1, o2, o3⟩ := wallpt H m1 hr m2 n3 n4
    have hs0 : ∀ i, i ∉ B → QQ M m1 s0 i = 0 := fun i hi => by
      have : QQ M m1 s0 = φ0 := kap_un (P.lkF m1).1 m1 (fun i => by by_cases hi : i ∈ B; exacts [(S.pp i hi).le, (S.p0 i hi).ge]) S.p0 fun x => by
        show LA P M A1 s0 x = _
        rw [LA_ap, S.ms, ← Finset.sum_coe_sort B]; rfl
      rw [this]; exact S.p0 i hi
    obtain ⟨p1, p2⟩ := wallstep hoff H hR S m1 n3 o1 o2 o3 S.hs hs0 m1 n2.1 n5 n6
    exact ⟨p1, fun i hi => by have := n2.2.1 i hi; rwa [k2] at this, fun t ht => (m3 t ht).trans (p2 t ht)⟩

end Start

end GLUEM

namespace GLUEM

open FLATCHARTS Filter Topology

section Start

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {O : Type} [TopologicalSpace O] [T2Space O]

variable {K1 K2 : Set K} {G : E → O} {Pb : K × K → O}

variable {D : Finset X} {hD : D ∈ P.F} {M : K ≃ₗ[ℝ] (D → ℝ)} {φ0 : X → ℝ} {s0 : K}

variable (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i)

include c1 c2 in
/-- the facets at a first part near `X r` are at `X r` -/
theorem XX_near (S : ST P K1 K2 G Pb hD M φ0 s0) (r : K) : ∀ᶠ r' in 𝓝 r, ∀ A, P.lk A D → (∀ i, i ∉ A → XX hD M r' i = 0) → ∀ i, i ∉ A → XX hD M r i = 0 := by
  have hc : Continuous fun r' => pt P (XX hD M r') φ0 := (pt_cont (P := P)).comp ((XX_cont hD M).prodMk continuous_const)
  filter_upwards [(hc.tendsto r).eventually (PM.near c1 c2 _)] with r' h1 A h h2
  obtain ⟨A0, h3, h4⟩ := (XX_ex hD M r).2
  have h5 := (h1 A D (rowpt S h h2).1).2.1
  rwa [(rowpt S h3 h4).2.1] at h5

include c1 c2 in
/-- **the second part does not depend on the facet and on the first part** -/
theorem allsame (hoff : OffA P) (H : BXm P K1 K2 G Pb) (hR : RingAx P G) (S : ST P K1 K2 G Pb hD M φ0 s0) {r0 : K} (hr0 : r0 ∈ K1) {A0 : Finset X} (h0 : P.lk A0 D) (hA0 : ∀ i, i ∉ A0 → XX hD M r0 i = 0) :
    ∀ r ∈ K1, ∀ A, ∀ h : P.lk A D, (∀ i, i ∉ A → XX hD M r i = 0) → ∀ t ∈ K2, QQ M h t = QQ M h0 t := by
  let p : K → Prop := fun r => ∀ A, ∀ h : P.lk A D, (∀ i, i ∉ A → XX hD M r i = 0) → ∀ t ∈ K2, QQ M h t = QQ M h0 t
  have hop : ∀ r, p r → ∀ᶠ r' in 𝓝 r, p r' := fun r hr => (XX_near c1 c2 S r).mono fun r' h1 A h h2 => hr A h (h1 A h h2)
  suffices hh : K1 ⊆ {r | ∀ᶠ r' in 𝓝 r, p r'} from fun r hr => (hh hr).self_of_nhds
  refine H.c1.isPreconnected.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨r0, hr0, hop r0 fun A h h1 t ht => same hoff H hR S hr0 h h1 h0 hA0 t ht⟩ ?_
  rintro r ⟨hrc, hr⟩
  have hfr : ∃ᶠ r' in 𝓝 r, ∀ᶠ r'' in 𝓝 r', p r'' := mem_closure_iff_frequently.1 hrc
  obtain ⟨r', h1, h2⟩ := (hfr.and_eventually (XX_near c1 c2 S r)).exists
  obtain ⟨A1, h3, h4⟩ := (XX_ex hD M r').2
  refine hop r fun A h h5 t ht => ?_
  rw [same hoff H hR S hr h h5 h3 (h2 A1 h3 h4) t ht]
  exact h1.self_of_nhds A1 h3 h4 t ht

include c1 c2 in
/-- **the whole box**: the point with the first part over `r` and the second part over `s` is off the mirrors, and `G` has the value `Pb (r, s)` there -/
theorem allbox (hoff : OffA P) (H : BXm P K1 K2 G Pb) (hR : RingAx P G) (S : ST P K1 K2 G Pb hD M φ0 s0) {r0 : K} (hr0 : r0 ∈ K1) {A0 : Finset X} (h0 : P.lk A0 D) (hA0 : ∀ i, i ∉ A0 → XX hD M r0 i = 0) :
    ∀ r ∈ K1, ∀ s ∈ K2, P.Off (pt P (XX hD M r) (QQ M h0 s)) ∧ G (pt P (XX hD M r) (QQ M h0 s)) = Pb (r, s) := by
  have hall := allsame c1 c2 hoff H hR S hr0 h0 hA0
  intro r hr s hs
  obtain ⟨x0, A, h, hA⟩ := XX_ex hD M r
  have at' : ∀ A, ∀ h : P.lk A D, (∀ i, i ∉ A → XX hD M r i = 0) → P.psi (pt P (XX hD M r) (QQ M h0 s)) = XX hD M r ∧ P.phi (pt P (XX hD M r) (QQ M h0 s)) = QQ M h0 s ∧ (∃ B, P.At (pt P (XX hD M r) (QQ M h0 s)) A B) ∧ ∀ a ∈ A, P.im A (pt P (XX hD M r) (QQ M h0 s)) a = LA P M A s a := by
    intro A h hA
    rw [← hall r hr A h hA s hs]
    obtain ⟨k0, B, k1, k2, -⟩ := kap_sp (P.lkF h).1 (rs A (LA P M A s))
    obtain ⟨m1, m2, m3⟩ := pt_sp k1 (p := XX hD M r) (q := QQ M h s) x0 k0 hA k2
    exact ⟨m2, m3, ⟨B, m1⟩, im_kap (P.lkF h).1 (v := LA P M A s) m3⟩
  obtain ⟨m2, m3, ⟨B, m1⟩, -⟩ := at' A h hA
  have hO : P.Off (pt P (XX hD M r) (QQ M h0 s)) := hoff _ fun A' B' h' => by
    have hc := PM.chain m1 h'
    have hl : ∀ A1, Relation.ReflTransGen (P.St1 (pt P (XX hD M r) (QQ M h0 s))) A A1 → P.lk A1 D ∧ ∀ i, i ∉ A1 → XX hD M r i = 0 := by
      intro A1 hc
      induction hc with
      | refl => exact ⟨h, hA⟩
      | @tail A1 A2 _ h1 ih =>
        obtain ⟨n1, n2⟩ := ih
        obtain ⟨B1, a, o1, o2, o3, o4, o5, o6⟩ := h1
        rw [m2] at o4
        obtain ⟨r1, q1, q2, q3⟩ := wallpt H n1 hr n2 o3 o4
        obtain ⟨u1, -⟩ := wallstep hoff H hR S n1 o3 q1 q2 q3 hs (by rw [hall r hr A1 n1 n2 s hs, ← m3]; exact o1.2.2) o1.1 o2.1 o5 o6
        exact ⟨u1, fun i hi => by have := o2.2.1 i hi; rwa [m2] at this⟩
    obtain ⟨n1, n2⟩ := hl A' hc
    intro a ha h3
    rw [m2] at h3
    obtain ⟨r1, q1, q2, q3⟩ := wallpt H n1 hr n2 ha h3
    obtain ⟨σ, u1, -⟩ := sgn hoff H hR S n1 ha q1 q2 q3
    rw [(at' A' n1 n2).2.2.2 a ha]
    intro h4
    have := u1 s hs
    rw [h4, mul_zero] at this; exact lt_irrefl _ this
  refine ⟨hO, ?_⟩
  let u : ℝ → A → ℝ := fun t x => LA P M A r x + t
  have hu : Continuous u := by fun_prop
  have h1 : Continuous fun t => RA M h (u t) := ((RA M h).continuous_of_finiteDimensional).comp hu
  have h2 := h1.tendsto 0
  have h3 : RA M h (u 0) = r := by rw [show u 0 = rs A (LA P M A r) from funext fun x => by simp [u, rs], RA_l]
  rw [h3] at h2
  have h4 := h2.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hF : Continuous fun r' => pt P (XX hD M r') (QQ M h0 s) := (pt_cont (P := P)).comp ((XX_cont hD M).prodMk continuous_const)
  refine tendsto_nhds_unique_of_eventuallyEq (((H.gc _ hO).tendsto).comp ((hF.tendsto r).comp h4)) (((H.pc.continuousAt ((H.o1.prod H.o2).mem_nhds ⟨hr, hs⟩)).tendsto).comp (((Continuous.prodMk_left s).tendsto r).comp h4)) ?_
  filter_upwards [h4.eventually (H.o1.mem_nhds hr), self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t h5 h6
  have ht : (0 : ℝ) < t := h6
  have h7 : ∀ x ∈ A, 0 < LA P M A (RA M h (u t)) x := fun x hx => by
    rw [show LA P M A (RA M h (u t)) x = _ from congrFun (RA_i M h (u t)) ⟨x, hx⟩]
    show 0 < LA P M A r x + t
    rw [← XX_LA hD M h hA x hx]; exact add_pos_of_nonneg_of_pos (x0 x) ht
  have h8 : XX hD M (RA M h (u t)) = ex0 A (LA P M A (RA M h (u t))) := XX_of hD M h fun x hx => (h7 x hx).le
  have h9 := (tubes hoff H S h h5 h7 (RA M h (u t), s) ⟨h5, hs⟩ h7).self_of_nhds
  show G (pt P (XX hD M (RA M h (u t))) (QQ M h0 s)) = Pb (RA M h (u t), s)
  rw [← h9, ← hall _ h5 A h (fun i hi => by rw [h8]; exact ite_eq_right hi) s hs, h8]
  rfl

end Start

end GLUEM

namespace GLUEM

open FLATCHARTS Filter Topology

section Sec

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {O : Type} [TopologicalSpace O] [T2Space O]

variable {K1 K2 : Set K} {G : E → O} {Pb : K × K → O}

variable (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i)

/-- the coordinates in the local fan, read back from the point -/
theorem im_kap' {A : Finset X} (hA : A ∈ P.F) {q : A → ℝ} {z : E} (h : P.phi z = kap hA q) : rs A (P.im A z) = q := funext fun a => by
  obtain ⟨-, B, h1, h2, h3⟩ := kap_sp hA q
  show P.im A z a = q a
  unfold PM.im
  rw [h, PM.sum_V (P.lkF h1).2 fun i hi => by rw [h2 i hi, mul_zero]]
  exact (h3 a).symm

/-- **the good row through a point with full supports** -/
theorem start (hoff : OffA P) (H : BXm P K1 K2 G Pb) {z0 : E} {C D : Finset X} (h : P.At z0 C D) (hψ : ∀ a ∈ C, 0 < P.psi z0 a) (hφ : ∀ b ∈ D, 0 < P.phi z0 b) {r0 s0 : K} (hr0 : r0 ∈ K1) (hs0 : s0 ∈ K2) (hG : G z0 = Pb (r0, s0)) :
    ∃ M : K ≃ₗ[ℝ] (D → ℝ), ST P K1 K2 G Pb (P.lkF h.1).2 M (P.phi z0) s0 ∧ XX (P.lkF h.1).2 M r0 = P.psi z0 ∧ QQ M h.1 s0 = P.phi z0 := by
  have hD := (P.lkF h.1).2
  obtain ⟨J, j0, j1, j2, j3⟩ := H.fl z0 (off_full hoff h hψ) (r0, s0) ⟨hr0, hs0⟩ hG C D h
  let Je : (C → ℝ) ≃ₗ[ℝ] K := LinearEquiv.ofBijective J j0
  let M : K ≃ₗ[ℝ] (D → ℝ) := Je.symm.trans (gm h.1).symm
  have hJ : ∀ v, J (gm h.1 (M v)) = v := fun v => by
    show Je (gm h.1 ((gm h.1).symm (Je.symm v))) = v
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hinj : ∀ {u w : D → ℝ}, J (gm h.1 u) = J (gm h.1 w) → u = w := fun e => (gm h.1).injective (j0.1 e)
  have ms : M s0 = rs D (P.phi z0) := hinj (by rw [hJ, im_gm h]; exact j2.symm)
  have mr : M r0 = rs D (P.re D z0) := hinj (by rw [hJ, re_gm h.1 h.2.1]; exact j1.symm)
  have hX0 : XX hD M r0 = P.psi z0 := kap_un (P := P.dual) hD (B := C) h.1 (P.psi0 z0) h.2.1 fun b => by
    rw [mr]; exact PM.re_eq h D b
  have hpt : ∀ r A, P.lk A D → (∀ i, i ∉ A → XX hD M r i = 0) → P.At (pt P (XX hD M r) (P.phi z0)) A D ∧ P.psi (pt P (XX hD M r) (P.phi z0)) = XX hD M r ∧ P.phi (pt P (XX hD M r) (P.phi z0)) = P.phi z0 := fun r A hA hr =>
    pt_sp hA (XX_ex hD M r).1 (P.phi0 z0) hr h.2.2
  have hre : ∀ r, rs D (P.re D (pt P (XX hD M r) (P.phi z0))) = M r := fun r => by
    obtain ⟨-, A, hA, hr⟩ := XX_ex hD M r
    exact im_kap' (P := P.dual) hD (z := pt P (XX hD M r) (P.phi z0)) (hpt r A hA hr).2.1
  have him : ∀ r A' x, P.im A' (pt P (XX hD M r) (P.phi z0)) x = P.im A' z0 x := fun r A' x => by
    obtain ⟨-, A, hA, hr⟩ := XX_ex hD M r
    unfold PM.im; rw [(hpt r A hA hr).2.2]
  have hc : Continuous fun r => pt P (XX hD M r) (P.phi z0) := (pt_cont (P := P)).comp ((XX_cont hD M).prodMk continuous_const)
  have near : ∀ r ∈ K1, G (pt P (XX hD M r) (P.phi z0)) = Pb (r, s0) → ∃ T : K →ₗ[ℝ] K, T r = r ∧ ∀ᶠ r' in 𝓝 r, G (pt P (XX hD M r') (P.phi z0)) = Pb (T r', s0) := by
    intro r hr e
    obtain ⟨-, A, hA, hrA⟩ := XX_ex hD M r
    obtain ⟨k1, k2, k3⟩ := hpt r A hA hrA
    obtain ⟨J', -, i1, i2, i3⟩ := H.fl _ (off_dfull hoff k1 fun b hb => by rw [k3]; exact hφ b hb) (r, s0) ⟨hr, hs0⟩ e A D k1
    refine ⟨J' ∘ₗ (gm hA).toLinearMap ∘ₗ M.toLinearMap, ?_, ?_⟩
    · show J' (gm hA (M r)) = r
      rw [← hre r, re_gm hA k1.2.1]; exact i1
    · filter_upwards [(hc.tendsto r).eventually i3] with r' h1
      rw [h1, hre r', show rs A (P.im A (pt P (XX hD M r') (P.phi z0))) = rs A (P.im A (pt P (XX hD M r) (P.phi z0))) from funext fun x => (him r' A x).trans (him r A x).symm, i2]
      rfl
  have hrow : ∀ r ∈ K1, ∀ᶠ r' in 𝓝 r, G (pt P (XX hD M r') (P.phi z0)) = Pb (r', s0) := by
    suffices hh : K1 ⊆ {r | ∀ᶠ r' in 𝓝 r, G (pt P (XX hD M r') (P.phi z0)) = Pb (r', s0)} from fun r hr => hh hr
    refine H.c1.isPreconnected.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨r0, hr0, ?_⟩ ?_
    · have e0 : pt P (XX hD M r0) (P.phi z0) = z0 := by rw [hX0, pt_self]
      have h1 := hc.tendsto r0
      rw [e0] at h1
      show ∀ᶠ r' in 𝓝 r0, _
      filter_upwards [h1.eventually j3] with r' h2
      rw [h2, hre r', hJ, show rs C (P.im C (pt P (XX hD M r') (P.phi z0))) = rs C (P.im C z0) from funext fun x => him r' C x, j2]
    · rintro r ⟨hrc, hr⟩
      have hfr : ∃ᶠ r' in 𝓝 r, ∀ᶠ r'' in 𝓝 r', G (pt P (XX hD M r'') (P.phi z0)) = Pb (r'', s0) := mem_closure_iff_frequently.1 hrc
      obtain ⟨-, A, hA, hrA⟩ := XX_ex hD M r
      obtain ⟨k1, k2, k3⟩ := hpt r A hA hrA
      have hO : P.Off (pt P (XX hD M r) (P.phi z0)) := off_dfull hoff k1 fun b hb => by rw [k3]; exact hφ b hb
      have e : G (pt P (XX hD M r) (P.phi z0)) = Pb (r, s0) :=
        tendsto_nhds_unique_of_frequently_eq (((H.gc _ hO).tendsto).comp (hc.tendsto r)) (((H.pc.continuousAt ((H.o1.prod H.o2).mem_nhds ⟨hr, hs0⟩)).tendsto).comp ((Continuous.prodMk_left s0).tendsto r)) (hfr.mono fun r' h => h.self_of_nhds)
      obtain ⟨T, t1, t2⟩ := near r hr e
      have hTc : Continuous T := T.continuous_of_finiteDimensional
      have hT : T = LinearMap.id := by
        have t3 : ∀ᶠ r' in 𝓝 r, r' ∈ K1 ∧ T r' ∈ K1 := Filter.Eventually.and (H.o1.mem_nhds hr) ((hTc.tendsto r).eventually (H.o1.mem_nhds (by rw [t1]; exact hr)))
        obtain ⟨r1, h1, h2⟩ := (hfr.and_eventually (t2.and t3).eventually_nhds).exists
        refine lin_ext (x := r1) ?_
        filter_upwards [h1, h2] with r' h3 ⟨h4, h5, h6⟩
        exact (congrArg Prod.fst (H.pi ⟨h5, hs0⟩ ⟨h6, hs0⟩ (h3.symm.trans h4))).symm
      show ∀ᶠ r' in 𝓝 r, _
      rw [hT] at t2; exact t2
  refine ⟨M, ⟨hφ, h.2.2, ms, hs0, hrow⟩, hX0, ?_⟩
  refine kap_un (P.lkF h.1).1 h.1 (P.phi0 z0) h.2.2 fun a => ?_
  rw [LA_gm M h.1, ms, gm_ap]
  exact Finset.sum_coe_sort D fun b => P.g C a b * P.phi z0 b

/-- the points with full supports are dense -/
theorem full_dense {z0 : E} {A B : Finset X} (h : P.At z0 A B) : ∃ᶠ z in 𝓝 z0, P.At z A B ∧ (∀ a ∈ A, 0 < P.psi z a) ∧ ∀ b ∈ B, 0 < P.phi z b := by
  let p : ℝ → X → ℝ := fun t i => P.psi z0 i + if i ∈ A then t else 0
  let q : ℝ → X → ℝ := fun t i => P.phi z0 i + if i ∈ B then t else 0
  have hp : Continuous p := continuous_pi fun i => by
    by_cases hi : i ∈ A
    · simp only [p, ite_eq_left hi]; fun_prop
    · simp only [p, ite_eq_right hi]; fun_prop
  have hq : Continuous q := continuous_pi fun i => by
    by_cases hi : i ∈ B
    · simp only [q, ite_eq_left hi]; fun_prop
    · simp only [q, ite_eq_right hi]; fun_prop
  have h1 : Continuous fun t => pt P (p t) (q t) := (pt_cont (P := P)).comp (hp.prodMk hq)
  have h2 := h1.tendsto 0
  have h3 : pt P (p 0) (q 0) = z0 := by
    rw [show p 0 = P.psi z0 from funext fun i => by simp [p], show q 0 = P.phi z0 from funext fun i => by simp [q], pt_self]
  rw [h3] at h2
  refine (h2.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).frequently (Filter.Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
  have ht' : (0 : ℝ) < t := ht
  obtain ⟨k1, k2, k3⟩ := pt_sp h.1 (p := p t) (q := q t) (fun i => add_nonneg (P.psi0 z0 i) (by split_ifs <;> linarith)) (fun i => add_nonneg (P.phi0 z0 i) (by split_ifs <;> linarith))
    (fun i hi => by simp only [p, ite_eq_right hi, h.2.1 i hi, add_zero]) (fun i hi => by simp only [q, ite_eq_right hi, h.2.2 i hi, add_zero])
  refine ⟨k1, fun a ha => ?_, fun b hb => ?_⟩
  · rw [k2]; simp only [p, ite_eq_left ha]; linarith [P.psi0 z0 a]
  · rw [k3]; simp only [q, ite_eq_left hb]; linarith [P.phi0 z0 b]

variable [T2Space E]

include c1 c2 in
/-- **THE SECTION OVER THE BOX** through each point over the box -/
theorem sec (hoff : OffA P) (hop : IsOpen {z | P.Off z}) (H : BXm P K1 K2 G Pb) (hR : RingAx P G) {z0 : E} (hz0 : P.Off z0) {b0 : K × K} (hb0 : b0 ∈ K1 ×ˢ K2) (hG : G z0 = Pb b0) :
    ∃ F : K × K → E, ContinuousOn F (K1 ×ˢ K2) ∧ F b0 = z0 ∧ ∀ b ∈ K1 ×ˢ K2, P.Off (F b) ∧ G (F b) = Pb b := by
  obtain ⟨A, B, h⟩ := P.at_ex z0
  obtain ⟨J, j0, j1, j2, j3⟩ := H.fl z0 hz0 b0 hb0 hG A B h
  obtain ⟨e, e1, e2, -⟩ := PM.flat_homeo hz0 c1 c2 h
  let Je : (A → ℝ) ≃ₗ[ℝ] K := LinearEquiv.ofBijective J j0
  have hJc : Continuous Je.symm := Je.symm.toLinearMap.continuous_of_finiteDimensional
  have hJJ : ∀ v, J (Je.symm v) = v := Je.apply_symm_apply
  have hJJ' : ∀ v, Je.symm (J v) = v := Je.symm_apply_apply
  let β : E → K × K := fun z => (J (gm h.1 (rs B (P.re B z))), J (rs A (P.im A z)))
  let w : K × K → A → ℂ := fun b a => (Je.symm b.1 a : ℝ) + Complex.I * (Je.symm b.2 a : ℝ)
  have hw : Continuous w := continuous_pi fun a => (Complex.continuous_ofReal.comp ((continuous_apply a).comp (hJc.comp continuous_fst))).add (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply a).comp (hJc.comp continuous_snd))))
  have hwβ : ∀ z, w (β z) = e z := fun z => by
    rw [e2]; funext a
    show ((Je.symm (J _) a : ℝ) : ℂ) + Complex.I * ((Je.symm (J _) a : ℝ) : ℂ) = _
    rw [hJJ', hJJ']
    show ((∑ b : B, P.g A a b * P.re B z b : ℝ) : ℂ) + _ = ((∑ b ∈ B, P.g A a b * P.re B z b : ℝ) : ℂ) + _
    rw [Finset.sum_coe_sort B fun b => P.g A a b * P.re B z b]; rfl
  have hβw : ∀ z b, e z = w b → β z = b := fun z b hz => by
    rw [← hwβ] at hz
    have h1 : ∀ a, Je.symm (β z).1 a = Je.symm b.1 a ∧ Je.symm (β z).2 a = Je.symm b.2 a := fun a => by
      have h2 := congrFun hz a
      have h3 := congrArg Complex.re h2
      have h4 := congrArg Complex.im h2
      simp only [w, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at h3 h4
      constructor <;> linarith
    exact Prod.ext (Je.symm.injective (funext fun a => (h1 a).1)) (Je.symm.injective (funext fun a => (h1 a).2))
  have hβ0 : β z0 = b0 := Prod.ext (by show J _ = _; rw [re_gm h.1 h.2.1]; exact j1) j2
  have hcr : ∀ b, Continuous fun z => P.re B z b := fun b => by unfold PM.re; exact continuous_finsetSum _ fun a _ => continuous_const.mul (c1 a)
  have hci : ∀ a, Continuous fun z => P.im A z a := fun a => by unfold PM.im; exact continuous_finsetSum _ fun b _ => continuous_const.mul (c2 b)
  have hβc : Continuous β := by
    have hJ' : Continuous J := J.continuous_of_finiteDimensional
    have hg : Continuous (gm h.1) := (gm h.1).toLinearMap.continuous_of_finiteDimensional
    exact (hJ'.comp (hg.comp (continuous_pi fun b => hcr b))).prodMk (hJ'.comp (continuous_pi fun a => hci a))
  let σ : K × K → E := fun b => e.symm (w b)
  have hw0 : w b0 = e z0 := by rw [← hβ0, hwβ]
  have hσ0 : σ b0 = z0 := by show e.symm (w b0) = z0; rw [hw0, e.left_inv e1]
  have hwt : ∀ᶠ b in 𝓝 b0, w b ∈ e.target := (hw.tendsto b0).eventually (e.open_target.mem_nhds (by rw [hw0]; exact e.map_source e1))
  have hσt : Tendsto σ (𝓝 b0) (𝓝 z0) := by
    have h1 := e.tendsto_symm e1
    rw [← hw0] at h1
    exact h1.comp (hw.tendsto b0)
  have h4 : ∀ᶠ b in 𝓝 b0, w b ∈ e.target ∧ b ∈ K1 ×ˢ K2 ∧ P.Off (σ b) ∧ G (σ b) = Pb b := by
    refine hwt.and (Filter.Eventually.and ((H.o1.prod H.o2).mem_nhds hb0) (Filter.Eventually.and (hσt.eventually (hop.mem_nhds hz0)) ?_))
    filter_upwards [hσt.eventually j3, hwt] with b h1 h2
    rw [h1]
    show Pb (β (σ b)) = _
    rw [hβw (σ b) b (e.right_inv h2)]
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h4
  have hσc : ContinuousOn σ (Metric.ball b0 ε) := e.continuousOn_symm.comp hw.continuousOn fun b hbb => (hb b hbb).1
  obtain ⟨z1, ⟨k1, k2, k3⟩, k4, k5⟩ := ((full_dense h).and_eventually (Filter.Eventually.and ((hβc.tendsto z0).eventually (Metric.ball_mem_nhds _ hε)) (e.open_source.mem_nhds e1))).exists
  rw [hβ0] at k4
  have hσ1 : σ (β z1) = z1 := by show e.symm (w (β z1)) = z1; rw [hwβ, e.left_inv k5]
  obtain ⟨-, ⟨l1, l2⟩, l3, l4⟩ := hb _ k4
  rw [hσ1] at l3 l4
  obtain ⟨M, S, m1, m2⟩ := start hoff H k1 k2 k3 l1 l2 l4
  have hbox := allbox c1 c2 hoff H hR S l1 k1.1 (fun i hi => by rw [m1]; exact k1.2.1 i hi)
  let F : K × K → E := fun b => pt P (XX (P.lkF k1.1).2 M b.1) (QQ M k1.1 b.2)
  have hQc : Continuous (QQ M k1.1) := (kap_cont _).comp ((rs_cont A).comp (lcont (LA P M A)))
  have hFc : Continuous F := (pt_cont (P := P)).comp (((XX_cont (P := P) (P.lkF k1.1).2 M).comp continuous_fst).prodMk (hQc.comp continuous_snd))
  have hF1 : F (β z1) = z1 := by show pt P (XX _ M (β z1).1) (QQ M k1.1 (β z1).2) = z1; rw [m1, m2, pt_self]
  refine ⟨F, hFc.continuousOn, ?_, fun b hbb => hbox b.1 hbb.1 b.2 hbb.2⟩
  have loc : ∀ b ∈ Metric.ball b0 ε, F b = σ b → ∀ᶠ b' in 𝓝 b, F b' = σ b' := by
    intro b hbb hFσ
    obtain ⟨-, p1, p2, p3⟩ := hb b hbb
    obtain ⟨A', B', h'⟩ := P.at_ex (σ b)
    obtain ⟨J', i0, i1, i2, i3⟩ := H.fl _ p2 b p1 p3 A' B' h'
    obtain ⟨e', f1, f2, -⟩ := PM.flat_homeo p2 c1 c2 h'
    let β' : E → K × K := fun z => (J' (gm h'.1 (rs B' (P.re B' z))), J' (rs A' (P.im A' z)))
    have hβ' : Continuous β' := by
      have hJ' : Continuous J' := J'.continuous_of_finiteDimensional
      have hg : Continuous (gm h'.1) := (gm h'.1).toLinearMap.continuous_of_finiteDimensional
      exact (hJ'.comp (hg.comp (continuous_pi fun b => by show Continuous fun z => P.re B' z b; unfold PM.re; exact continuous_finsetSum _ fun a _ => continuous_const.mul (c1 a)))).prodMk
        (hJ'.comp (continuous_pi fun a => by show Continuous fun z => P.im A' z a; unfold PM.im; exact continuous_finsetSum _ fun b _ => continuous_const.mul (c2 b)))
    have hβ'0 : β' (σ b) = b := Prod.ext (by show J' _ = _; rw [re_gm h'.1 h'.2.1]; exact i1) i2
    have good : ∀ᶠ z in 𝓝 (σ b), G z = Pb (β' z) ∧ β' z ∈ K1 ×ˢ K2 ∧ z ∈ e'.source :=
      i3.and (Filter.Eventually.and ((hβ'.tendsto (σ b)).eventually ((H.o1.prod H.o2).mem_nhds (by rw [hβ'0]; exact p1))) (e'.open_source.mem_nhds f1))
    have q1 : Tendsto F (𝓝 b) (𝓝 (σ b)) := by rw [← hFσ]; exact hFc.tendsto b
    have q2 : Tendsto σ (𝓝 b) (𝓝 (σ b)) := (hσc.continuousAt (Metric.isOpen_ball.mem_nhds hbb)).tendsto
    filter_upwards [q1.eventually good, q2.eventually good, Metric.isOpen_ball.mem_nhds hbb] with b' ⟨u1, u2, u3⟩ ⟨v1, v2, v3⟩ hb'
    obtain ⟨-, w1, -, w3⟩ := hb b' hb'
    have x1 : β' (F b') = β' (σ b') := H.pi u2 v2 (by rw [← u1, ← v1, w3, (hbox b'.1 w1.1 b'.2 w1.2).2])
    refine e'.injOn u3 v3 ?_
    rw [f2, f2]; funext a
    have x2 := (gm h'.1).injective (i0.1 (congrArg Prod.fst x1))
    have x3 := i0.1 (congrArg Prod.snd x1)
    have x4 := congrFun x3 a
    show ((∑ b ∈ B', P.g A' a b * P.re B' (F b') b : ℝ) : ℂ) + Complex.I * (P.im A' (F b') a : ℂ) = ((∑ b ∈ B', P.g A' a b * P.re B' (σ b') b : ℝ) : ℂ) + Complex.I * (P.im A' (σ b') a : ℂ)
    rw [show P.im A' (F b') a = P.im A' (σ b') a from x4, Finset.sum_congr rfl fun b hbB => by rw [show P.re B' (F b') b = P.re B' (σ b') b from congrFun x2 ⟨b, hbB⟩]]
  have hagree : Metric.ball b0 ε ⊆ {b | ∀ᶠ b' in 𝓝 b, F b' = σ b'} := by
    refine (convex_ball b0 ε).isPreconnected.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨β z1, k4, loc _ k4 (by rw [hF1, hσ1])⟩ ?_
    rintro b ⟨hbc, hbb⟩
    refine loc b hbb ?_
    exact tendsto_nhds_unique_of_frequently_eq (hFc.tendsto b) (hσc.continuousAt (Metric.isOpen_ball.mem_nhds hbb)).tendsto ((mem_closure_iff_frequently.1 hbc).mono fun b' h => h.self_of_nhds)
  exact ((hagree (Metric.mem_ball_self hε)).self_of_nhds).trans hσ0

end Sec

end GLUEM

namespace GLUEM

open F1 F16 FUSSPL VIII11M FLATCHARTS Filter Topology

section Turn

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "RM" => FIVEFLIPS.Rem χ st m

local notation "AD" => FIVEFLIPS.Add χ st m

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C C' N : Set (ℤ × B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {b b₁ : ℤ × B} {c : ℝ} {g : (ℤ × B) →₀ ℝ}

include hM hst in
/-- two lifts of `C` give one vertex if and only if they have one label -/
theorem vx_iff (hA : Fct χ st m C y f A) {a a' : ℤ × B} (ha : a ∈ C) : cl χ st m a (y a) = cl χ st m a' (y a') ↔ SL χ st m a a' := by
  constructor
  · intro h
    have h1 : ((a', y a') : (ℤ × B) × V) ∈ cl χ st m a (y a) := h ▸ ⟨0, by rw [sh_zero', mul_zero, sgv_even (by simp)]⟩
    obtain ⟨k, hk⟩ := h1
    exact ⟨k, congrArg Prod.fst hk⟩
  · rintro ⟨k, rfl⟩; exact (FIVEFLIPS.vtx_lift hM χ hst hA ha k).symm

include hM hst hm2 in
/-- the facet after a flip, with the same vectors at the other labels -/
theorem adv (hA : Fct χ st m C y f A) (hb : b ∈ C) (hn : FIVEFLIPS.IsNext χ st m (RM C b) b b₁ c g) :
    ∃ y₁ f₁ A₁, Fct χ st m (AD (RM C b) b₁) y₁ f₁ A₁ ∧ (∀ e ∈ RM C b, y₁ e = y e) ∧ y₁ b₁ = (∑ e ∈ g.support, g e • y e) - y b := by
  have hm : 1 ≤ m := by omega
  obtain ⟨K, hK⟩ := K_ex hM χ hm hst hA.clu C
  have hr : ∀ a ∈ C, 0 ≤ b.1 - a.1 → b.1 - a.1 ≤ LL - 1 → 0 ≤ K b a := by
    intro a ha h1 h2
    have h3 := FIVEFLIPS.K_same χ hM hA.clu.1 hK ha b ((mem_Wn χ).2 ⟨hb, by omega, by omega⟩)
    rw [h3]; split_ifs <;> norm_num
  obtain ⟨y₁, f₁, A₁, h1, h2, h3, -⟩ := FIVEFLIPS.next_link χ hM hm2 hst hA hA (lk_self hM χ hm hst hA) hK hb hn hr
  exact ⟨y₁, f₁, A₁, h1, h2, h3⟩

include hM hst hm2 in
/-- **one step of the model is one flip of the cluster** -/
theorem stp (S : Finset Cl) (hA : Fct χ st m C y f (S : Set Cl)) (hb : b ∈ C) (hn : FIVEFLIPS.IsNext χ st m (RM C b) b b₁ c g) :
    ∃ (y₁ : ℤ × B → V) (f₁ : ℤ → W) (S₁ : Finset Cl), Fct χ st m (AD (RM C b) b₁) y₁ f₁ (S₁ : Set Cl) ∧ (∀ e ∈ RM C b, y₁ e = y e) ∧
      Stp (MP hM χ hm2 hst) S (cl χ st m b (y b)) S₁ (cl χ st m b₁ (y₁ b₁)) (cfe χ st m y g) ∧ y₁ b₁ = (∑ e ∈ g.support, g e • y e) - y b := by
  have hm : 1 ≤ m := by omega
  have hL := two_h hM χ hm2
  obtain ⟨y₁, f₁, A₁, h1, h2, h3⟩ := adv hM χ hm2 hst hA hb hn
  have hq : nwv χ st m y b b₁ g = cl χ st m b₁ (y₁ b₁) := by unfold nwv; rw [h3]; rfl
  obtain ⟨p1, hC₁⟩ := (FIVEFLIPS.cpl_iff hM χ hm hst _ _).1 hn.cpl₁
  have hnN := FIVEFLIPS.nin hM χ hst hA.clu.1 hb hC₁
  have hbS : cl χ st m b (y b) ∈ S := Finset.mem_coe.1 ((hA.vec _).2 ⟨b, hb, rfl⟩)
  have hlo := hn.lo
  have hhi := hn.hi
  have ho := ord_pos hM χ
  have hnS : cl χ st m b₁ (y₁ b₁) ∉ S := fun h => by
    obtain ⟨e, he, h4⟩ := (hA.vec _).1 (Finset.mem_coe.2 h)
    have h5 : SL χ st m b₁ e := by
      have h6 : ((e, y e) : (ℤ × B) × V) ∈ cl χ st m b₁ (y₁ b₁) := h4 ▸ ⟨0, by rw [sh_zero', mul_zero, sgv_even (by simp)]⟩
      obtain ⟨k, hk⟩ := h6; exact ⟨k, congrArg Prod.fst hk⟩
    have h6 := SL_symm hM χ hst h5
    have h7 : b₁ ∈ C := by obtain ⟨k, rfl⟩ := h6; exact hA.clu.1.sh e he k
    by_cases h8 : SL χ st m b b₁
    · have := SL_win hM χ h8 (by omega) (by omega)
      rw [this] at hlo; omega
    · exact hnN ⟨h7, h8⟩
  have hset : A₁ = ((insert (cl χ st m b₁ (y₁ b₁)) (S.erase (cl χ st m b (y b))) : Finset Cl) : Set Cl) := by
    ext v
    rw [h1.vec, Finset.mem_coe, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨a, h4 | h4, rfl⟩
      · right
        refine ⟨fun h5 => h4.2 ?_, ?_⟩
        · rw [h2 a h4] at h5; exact (vx_iff hM χ hst hA hb).1 h5.symm
        · rw [h2 a h4]; exact Finset.mem_coe.1 ((hA.vec _).2 ⟨a, h4.1, rfl⟩)
      · left; exact ((vx_iff hM χ hst h1 (FIVEFLIPS.mem_add χ b₁)).2 h4).symm
    · rintro (rfl | ⟨h4, h5⟩)
      · exact ⟨b₁, FIVEFLIPS.mem_add χ b₁, rfl⟩
      · obtain ⟨a, ha, rfl⟩ := (hA.vec _).1 (Finset.mem_coe.2 h5)
        have h6 : a ∈ RM C b := ⟨ha, fun h => h4 ((vx_iff hM χ hst hA hb).2 h).symm⟩
        exact ⟨a, Or.inl h6, by rw [h2 a h6]⟩
  refine ⟨y₁, f₁, _, by rw [← hset]; exact h1, h2, ⟨hbS, hnS, rfl, fun D hD hr => ?_⟩, h3⟩
  obtain ⟨-, k1, k2, -⟩ := flipA_ex hM χ hm2 hst hA hb false hn D hD fun d hd => by
    have : gV χ st m (S : Set Cl) (cl χ st m b (y b)) d ≤ 0 := hr d hd
    simp only [bsg]; simpa using this
  rw [hq] at k1 k2
  exact ⟨k1, k2⟩

include hM hst in
/-- a flip without coefficients goes exactly `h` steps up -/
theorem time_h (hb : IsPl χ b) (hb₁ : IsPl χ b₁) (h0 : dv χ b₁ = -dv χ b) (hlo : b.1 + 2 ≤ b₁.1) (hhi : b₁.1 ≤ b.1 + χ.order) : b₁.1 = b.1 + χ.order := by
  by_contra hne
  have e : (up χ st b).1 = b.1 + χ.order := rfl
  have h1 := FIVEFLIPS.bk_np hM χ hb₁ (up_pl' hM χ hst hb) (by rw [e]; omega) (by rw [e]; omega)
  have h2 : bk χ b₁ (up χ st b) = 1 := by
    unfold bk
    rw [h0, lv_up hM χ hst, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
    exact (e1 hM χ rfl).trans (if_pos rfl)
  linarith

/-- the state of the turn round the wall `b` of `C`: `j` steps were made and the complement is `b'` -/
structure TS (S : Finset Cl) (C : Set (ℤ × B)) (y : ℤ × B → V) (b : ℤ × B) (j : ℕ) (C' : Set (ℤ × B)) (y' : ℤ × B → V) (f' : ℤ → W) (S' : Finset Cl) (b' : ℤ × B) (d : Cl → ℝ) : Prop where
  fct : Fct χ st m C' y' f' (S' : Set Cl)
  mem : b' ∈ C'
  rem : RM C' b' = RM C b
  same : ∀ e ∈ RM C b, y' e = y e
  run : Run (MP hM χ hm2 hst) S (cl χ st m b (y b)) S' (cl χ st m b' (y' b')) j d
  lo : b.1 ≤ b'.1
  hi : b'.1 < b.1 + LL ∨ b' = shk χ st m 1 b
  z1 : ∀ e ∈ RM C b, b'.1 ≤ e.1 → e.1 < b.1 + LL → d (cl χ st m e (y e)) = 0
  z2 : (∀ e ∈ RM C b, d (cl χ st m e (y e)) = 0) → b'.1 = b.1 + j * χ.order

include hM hst in
/-- the coefficient at the vertex of a lift in the window -/
theorem cfe_win (hA : Fct χ st m C y f A) {e : ℤ × B} (he : e ∈ C) {s : ℤ} (h1 : s ≤ e.1) (h2 : e.1 < s + LL) (hg : ∀ x ∈ g.support, x ∈ C ∧ s ≤ x.1 ∧ x.1 < s + LL) : cfe χ st m y g (cl χ st m e (y e)) = g e := by
  classical
  unfold cfe
  refine (Finset.sum_congr rfl (g := fun x => if x = e then g x else 0) fun x hx => ?_).trans ?_
  · obtain ⟨h4, h5, h6⟩ := hg x hx
    by_cases h : x = e
    · rw [h]; simp
    · rw [ite_eq_right h, ite_eq_right fun h7 => h (SL_win hM χ ((vx_iff hM χ hst hA h4).1 h7) (by omega) (by omega))]
  · rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (Finsupp.notMem_support_iff.1 h).symm

include hM hst hm2 in
/-- one more step of the turn -/
theorem ts_step {S S' : Finset Cl} {j : ℕ} {b' : ℤ × B} {d : Cl → ℝ} (hC : IsCl χ st m C) (hb : b ∈ C) (T : TS hM χ hm2 hst S C y b j C' y' f' S' b' d) (hlt : b'.1 < b.1 + LL) :
    ∃ C₁ y₁ f₁ S₁ b₁ d₁, TS hM χ hm2 hst S C y b (j + 1) C₁ y₁ f₁ S₁ b₁ d₁ ∧ b'.1 < b₁.1 := by
  have hm : 1 ≤ m := by omega
  have hL := two_h hM χ hm2
  have ho := ord_pos hM χ
  have hsh : (shk χ st m 1 b).1 = b.1 + LL := by rw [sh_fst']; ring
  obtain ⟨⟨b₁, c, g, hn⟩, -, hu⟩ := FIVEFLIPS.flip1 χ hM hm2 hst C' T.fct.clu b' T.mem
  obtain ⟨u1, ⟨rfl, u2⟩, u3⟩ := hu b₁ c g hn
  obtain ⟨y₁, f₁, S₁, k1, k2, k3, -⟩ := stp hM χ hm2 hst S' T.fct T.mem hn
  obtain ⟨p1, hC₁⟩ := (FIVEFLIPS.cpl_iff hM χ hm hst _ _).1 hn.cpl₁
  have hnN := FIVEFLIPS.nin hM χ hst T.fct.clu.1 T.mem hC₁
  have hlo := hn.lo
  have hhi := hn.hi
  have hsup : ∀ x ∈ g.support, x ∈ RM C b ∧ b'.1 < x.1 ∧ x.1 < b₁.1 := fun x hx => by rw [← T.rem]; exact hn.sup x hx
  have hcp : VIII11C.Cpl χ (VIII11J.om M) st m (RM C' b') (shk χ st m 1 b) := by
    rw [T.rem, FIVEFLIPS.cpl_iff hM χ hm hst]
    refine ⟨sh_pl' hM χ hst (hC.1.pl b hb) 1, ?_⟩
    have : AD (RM C b) (shk χ st m 1 b) = C := by
      conv_rhs => rw [← FIVEFLIPS.add_rem χ hC.1 hb]
      ext x
      exact or_congr_right ⟨fun h => SL_trans hM χ hst ⟨1, rfl⟩ h, fun h => SL_trans hM χ hst (SL_symm hM χ hst ⟨1, rfl⟩) h⟩
    rw [this]; exact hC
  have hover : b₁.1 < b.1 + LL ∨ b₁ = shk χ st m 1 b := by
    by_cases h : b₁.1 < b.1 + LL
    · exact Or.inl h
    · rcases u1 _ hcp (by omega) (by omega) with h1 | h1
      · rw [← h1, hsh] at hlt; omega
      · exact Or.inr h1.symm
  have hb1le : b₁.1 ≤ b.1 + LL := by rcases hover with h | h; exacts [h.le, by rw [h, hsh]]
  have hTl := T.lo
  have hN : ∀ e ∈ RM C b, e ∈ C' := fun e he => by rw [← T.rem] at he; exact he.1
  have hcf : ∀ e ∈ RM C b, b.1 ≤ e.1 → e.1 < b.1 + LL → cfe χ st m y' g (cl χ st m e (y e)) = g e := fun e he h1 h2 => by
    rw [← T.same e he]
    exact cfe_win hM χ hst T.fct (hN e he) h1 h2 fun x hx => by
      obtain ⟨h3, h4, h5⟩ := hsup x hx; exact ⟨hN x h3, by omega, by omega⟩
  have hg0 : ∀ e : ℤ × B, e.1 ≤ b'.1 ∨ b₁.1 ≤ e.1 → g e = 0 := fun e h => by
    by_contra hne
    obtain ⟨-, h4, h5⟩ := hsup e (Finsupp.mem_support_iff.2 hne); omega
  have sg1 : ((-1 : ℝ) ^ j) ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨_, y₁, f₁, S₁, b₁, _, ⟨k1, FIVEFLIPS.mem_add χ b₁, ?_, fun e he => ?_, .step T.run k3, by omega, hover, fun e he h1 h2 => ?_, fun hz => ?_⟩, by omega⟩
  · rw [← T.rem]
    ext x; constructor
    · rintro ⟨h1 | h1, h2⟩; exacts [h1, absurd h1 h2]
    · refine fun h1 => ⟨Or.inl h1, fun h2 => hnN ?_⟩
      obtain ⟨k, rfl⟩ := SL_symm hM χ hst h2
      exact (FIVEFLIPS.rem_pc hM χ hst T.fct.clu.1 b').sh x h1 k
  · rw [k2 e (by rw [T.rem]; exact he), T.same e he]
  · rw [T.z1 e he (by omega) h2, hcf e he (by omega) h2, hg0 e (Or.inr h1)]; ring
  · have h1 : ∀ e ∈ RM C b, b.1 ≤ e.1 → e.1 < b.1 + LL → d (cl χ st m e (y e)) = 0 ∧ g e = 0 := fun e he h1 h2 => by
      have h3 := hz e he
      rw [hcf e he h1 h2] at h3
      by_cases h4 : b'.1 ≤ e.1
      · have h5 := T.z1 e he h4 h2
        rw [h5, zero_add] at h3
        exact ⟨h5, (mul_eq_zero.1 h3).resolve_left sg1⟩
      · have h5 := hg0 e (Or.inl (by omega))
        rw [h5, mul_zero, add_zero] at h3
        exact ⟨h3, h5⟩
    have h2 : ∀ e ∈ RM C b, d (cl χ st m e (y e)) = 0 := fun e he => by
      obtain ⟨k, h3, h4⟩ := win_ex hM χ (st := st) (m := m) b.1 e
      have h5 : cl χ st m (shk χ st m k e) (y (shk χ st m k e)) = cl χ st m e (y e) := by
        rw [← T.same e he, ← T.same _ ((FIVEFLIPS.rem_pc hM χ hst hC.1 b).sh e he k)]
        exact FIVEFLIPS.vtx_lift hM χ hst T.fct (hN e he) k
      rw [← h5]
      exact (h1 _ ((FIVEFLIPS.rem_pc hM χ hst hC.1 b).sh e he k) h3 (by omega)).1
    have h3 : g = 0 := by
      ext e
      by_contra hne
      obtain ⟨h4, h5, h6⟩ := hsup e (Finsupp.mem_support_iff.2 hne)
      exact hne (h1 e h4 (by omega) (by omega)).2
    have h4 : dv χ b₁ = -dv χ b' := by
      have := u2; rw [h3, Finsupp.sum_zero_index] at this
      exact eq_neg_of_add_eq_zero_right this
    have h5 := time_h hM χ hst (T.fct.clu.1.pl _ T.mem) p1 h4 hlo hhi
    rw [h5, T.z2 h2]; push_cast; ring

include hM hst hm2 in
/-- the whole turn -/
theorem ts_all (S : Finset Cl) (hA : Fct χ st m C y f (S : Set Cl)) (hb : b ∈ C) : ∃ j C' y' f' S' d, TS hM χ hm2 hst S C y b j C' y' f' S' (shk χ st m 1 b) d := by
  have hL := L_pos hM χ (m := m)
  have key : ∀ n : ℕ, (∃ j C' y' f' S' d, TS hM χ hm2 hst S C y b j C' y' f' S' (shk χ st m 1 b) d) ∨ ∃ j C' y' f' S' b' d, TS hM χ hm2 hst S C y b j C' y' f' S' b' d ∧ b.1 + n ≤ b'.1 := by
    intro n
    induction n with
    | zero => exact Or.inr ⟨0, C, y, f, S, b, fun _ => 0, ⟨hA, hb, rfl, fun _ _ => rfl, .refl, le_rfl, Or.inl (by omega), fun _ _ _ _ => rfl, fun _ => by simp⟩, by simp⟩
    | succ n ih =>
      rcases ih with h | ⟨j, C', y', f', S', b', d, T, h⟩
      · exact Or.inl h
      · rcases T.hi with h1 | h1
        · obtain ⟨C₁, y₁, f₁, S₁, b₁, d₁, T₁, h2⟩ := ts_step hM χ hm2 hst hA.clu hb T h1
          exact Or.inr ⟨_, _, _, _, _, _, _, T₁, by push_cast; omega⟩
        · subst h1; exact Or.inl ⟨_, _, _, _, _, _, T⟩
  rcases key ((LL).toNat + 1) with h | ⟨j, C', y', f', S', b', d, T, h⟩
  · exact h
  · rcases T.hi with h1 | h1
    · exfalso
      have : (((LL).toNat + 1 : ℕ) : ℤ) = LL + 1 := by push_cast; rw [Int.toNat_of_nonneg hL.le]
      rw [this] at h; omega
    · subst h1; exact ⟨_, _, _, _, _, _, T⟩

include hM hst hm2 in
/-- two facets over one cluster differ by one element of the group -/
theorem two_f (hA : Fct χ st m C y f A) (hA' : Fct χ st m C y' f' A') : ∃ w : W, ∀ a ∈ C, y' a = ρ cs w (y a) := by
  refine ⟨f' 0 * (f 0)⁻¹, ?_⟩
  refine FIVEFLIPS.vec_agree hM χ hst hA'.clu.1 hA'.clu.1 (y := y') (y' := fun a => ρ cs (f' 0 * (f 0)⁻¹) (y a)) hA'.tw ?_ subset_rfl subset_rfl (fun x hx k => hA'.clu.1.sh x hx k) 0 fun a ha h1 h2 => ?_
  · exact (FLATCHARTS.fct_W χ (f' 0 * (f 0)⁻¹) hA).tw
  · have h3 : a ∈ Wn χ m C 0 := (mem_Wn χ).2 ⟨ha, h1, h2⟩
    show y' a = ρ cs (f' 0 * (f 0)⁻¹) (y a)
    rw [hA'.el 0 a h3, hA.el 0 a h3, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]

include hM hst hm2 in
/-- **THE RING OF A WALL of the level-`m` fan**, `h ≥ 3`: the axiom `RingAx` for each map that is constant on the `W`-orbits -/
theorem ringMP {O : Type} (h3 : 3 ≤ χ.order) {G : V × V → O} (hG : ∀ (w : W) z, G (FUSSRAY.wL cs w z) = G z) : RingAx (MP hM χ hm2 hst) G := by
  have hm : 1 ≤ m := by omega
  intro S hS a ha
  obtain ⟨C, y, f, hA⟩ := fct_of hM χ hm hst hS
  obtain ⟨b, hb, rfl⟩ := (hA.vec _).1 (Finset.mem_coe.2 ha)
  obtain ⟨j, C', y', f', S', d, T⟩ := ts_all hM χ hm2 hst S hA hb
  have hN := FIVEFLIPS.rem_pc hM χ hst hA.clu.1 b
  have hC' : C' = C := by
    rw [← FIVEFLIPS.add_rem χ T.fct.clu.1 T.mem, T.rem]
    conv_rhs => rw [← FIVEFLIPS.add_rem χ hA.clu.1 hb]
    ext x
    exact or_congr_right ⟨fun h => SL_trans hM χ hst ⟨1, rfl⟩ h, fun h => SL_trans hM χ hst (SL_symm hM χ hst ⟨1, rfl⟩) h⟩
  have hF := T.fct
  rw [hC'] at hF
  obtain ⟨w, hw⟩ := two_f hM χ hm2 hst hA hF
  have hcl : ∀ a ∈ C, Wa cs w (cl χ st m a (y a)) = cl χ st m a (y' a) := fun a ha => by rw [hw a ha]; exact Wa_cl χ w a (y a)
  have hlast : cl χ st m (shk χ st m 1 b) (y' (shk χ st m 1 b)) = Wa cs w (cl χ st m b (y b)) := by
    rw [hcl b hb]; exact FIVEFLIPS.vtx_lift hM χ hst hF hb 1
  have hfix : ∀ e ∈ S.erase (cl χ st m b (y b)), Wa cs w e = e := fun e he => by
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 he
    obtain ⟨a, ha, rfl⟩ := (hA.vec _).1 (Finset.mem_coe.2 h2)
    have : a ∈ RM C b := ⟨ha, fun h => h1 ((vx_iff hM χ hst hA hb).2 h).symm⟩
    rw [hcl a ha, T.same a this]
  refine ⟨S', _, j, d, T.run, Or.inr ?_, fun z z' ht => ?_⟩
  · by_contra hall
    push_neg at hall
    have h1 := T.z2 fun e he => hall _ (Finset.mem_erase.2 ⟨fun h => he.2 ((vx_iff hM χ hst hA hb).1 h.symm), Finset.mem_coe.1 ((hA.vec _).2 ⟨e, he.1, rfl⟩)⟩)
    have h2 : (shk χ st m 1 b).1 = b.1 + 1 * LL := sh_fst' χ 1 b
    rw [h2] at h1
    unfold Lp at h1
    have h4 : ((j : ℤ) - m) * χ.order = 2 := by linarith
    have h5 : (χ.order : ℤ) ∣ 2 := ⟨(j : ℤ) - m, by rw [mul_comm]; exact h4.symm⟩
    have := Int.le_of_dvd (by norm_num) h5
    omega
  · obtain ⟨t1, t2, t3, t4, t5⟩ := ht
    rw [hlast] at t3 t4
    have hSW : img (Wa cs w) S = S' := by
      apply Finset.coe_injective
      ext v
      rw [Finset.mem_coe, img_eq, Finset.mem_image, Finset.mem_coe, ← Finset.mem_coe (s := S'), hF.vec]
      constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨a, ha, rfl⟩ := (hA.vec _).1 (Finset.mem_coe.2 hu)
        exact ⟨a, ha, hcl a ha⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨_, Finset.mem_coe.1 ((hA.vec _).2 ⟨a, ha, rfl⟩), hcl a ha⟩
    have h5 := (flat5 hM χ hm2 hst).1 w z S (by rw [Stc_eq hM χ hm2 hst]; exact t1)
    rw [hSW, Stc_eq hM χ hm2 hst] at h5
    obtain ⟨n1, n2⟩ := h5
    have c := crd_all hM χ hm2 hst
    obtain ⟨E, hE⟩ := PM.chart (P := MP hM χ hm2 hst) c.1 c.2.1 ((mem_Fs hM χ hm hst).2 ((mem_Fs hM χ hm hst).1 (by obtain ⟨D, hD⟩ := t2; exact ((MP hM χ hm2 hst).lkF hD.1).1)))
    have key : (⟨z', t2⟩ : (MP hM χ hm2 hst).St S') = ⟨FUSSRAY.wL cs w z, n1⟩ := by
      apply E.injective
      apply Subtype.ext
      funext v
      rw [hE, hE]
      have hvS : (v : Cl) ∈ S' := v.2
      have hv' : (v : Cl) ∈ S.image (Wa cs w) := by rw [← img_eq, hSW]; exact hvS
      obtain ⟨u, hu, huv⟩ := Finset.mem_image.1 hv'
      have h6 := n2 u hu
      rw [QU_eq hM χ hm2 hst, QU_eq hM χ hm2 hst, huv] at h6
      refine Eq.trans ?_ h6.symm
      show _ = ((MP hM χ hm2 hst).psi z u : ℂ) + Complex.I * ((MP hM χ hm2 hst).im S z u : ℂ)
      by_cases h7 : u = cl χ st m b (y b)
      · subst h7; rw [← huv, ← t3, ← t4]
      · have h8 : u ∈ S.erase (cl χ st m b (y b)) := Finset.mem_erase.2 ⟨h7, hu⟩
        have h9 := t5 u h8
        rw [← huv, hfix u h8, ← h9.1, ← h9.2]
    rw [show z' = _ from congrArg Subtype.val key, hG]

end Turn

end GLUEM

namespace GLUEM

open FLATCHARTS Filter Topology

section Ro

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- the rotation by `θ` of the complexification `K + iK` of a real space, `(r, s) = r + i s` -/
noncomputable def ro (θ : ℝ) (w : K × K) : K × K := (Real.cos θ • w.1 - Real.sin θ • w.2, Real.sin θ • w.1 + Real.cos θ • w.2)

theorem ro_zero (w : K × K) : ro 0 w = w := by simp [ro]

theorem ro_add (s t : ℝ) (w : K × K) : ro (s + t) w = ro s (ro t w) := by
  unfold ro
  refine Prod.ext ?_ ?_ <;> simp only [Real.cos_add, Real.sin_add] <;> module

theorem ro_neg (t : ℝ) (w : K × K) : ro t (ro (-t) w) = w := by rw [← ro_add, add_neg_cancel, ro_zero]

theorem ro_cont : Continuous fun p : ℝ × (K × K) => ro p.1 p.2 := by unfold ro; fun_prop

theorem ro_cont' (θ : ℝ) : Continuous (ro (K := K) θ) := by unfold ro; fun_prop

/-- the rotation as a linear map -/
noncomputable def roL (θ : ℝ) : (K × K) →ₗ[ℝ] K × K where
  toFun := ro θ
  map_add' v w := by unfold ro; refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> module
  map_smul' c v := by unfold ro; refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply] <;> module

/-- a linear form that is positive at the two ends of an arc `[0, θ]`, `θ < π`, is positive on the arc -/
theorem arc_pos {f : K →ₗ[ℝ] ℝ} {w : K × K} {θ : ℝ} (hθ : θ < Real.pi) (h0 : 0 < f w.1) (h1 : 0 < f (ro θ w).1) {t : ℝ} (ht : t ∈ Set.Icc 0 θ) : 0 < f (ro t w).1 := by
  obtain ⟨t0, t1⟩ := ht
  rcases t0.eq_or_lt with rfl | t0
  · rwa [ro_zero]
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith) hθ
  have key : Real.sin θ * f (ro t w).1 = Real.sin (θ - t) * f w.1 + Real.sin t * f (ro θ w).1 := by
    unfold ro
    simp only [map_sub, map_smul, smul_eq_mul, Real.sin_sub]
    have := Real.sin_sq_add_cos_sq t
    ring
  have h2 : 0 ≤ Real.sin (θ - t) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h3 : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith)
  have h4 : 0 < Real.sin θ * f (ro t w).1 := by rw [key]; exact add_pos_of_nonneg_of_pos (mul_nonneg h2 h0.le) (mul_pos h3 h1)
  exact (mul_pos_iff_of_pos_left hs).1 h4

end Ro

/-- **a flat structure**: a local class `Fl` of maps `K + iK → O` with the identity theorem, and a rotation of `O` that belongs to the rotation of `K + iK` -/
structure FS (K O : Type) [NormedAddCommGroup K] [NormedSpace ℝ K] where
  Fl : (K × K → O) → K × K → Prop
  rot : ℝ → O → O
  congr : ∀ {Φ Φ' w}, Φ =ᶠ[𝓝 w] Φ' → Fl Φ w → Fl Φ' w
  uniq : ∀ {Φ Φ' N w}, IsOpen N → IsPreconnected N → (∀ w ∈ N, Fl Φ w) → (∀ w ∈ N, Fl Φ' w) → w ∈ N → Φ =ᶠ[𝓝 w] Φ' → Set.EqOn Φ Φ' N
  rotF : ∀ {Φ w} θ, Fl Φ (ro (-θ) w) → Fl (fun w => rot θ (Φ (ro (-θ) w))) w
  hom : ∀ {Φ w}, Fl Φ w → ∀ᶠ t in 𝓝 (0 : ℝ), Φ (ro t w) = rot t (Φ w)
  rot0 : ∀ o, rot 0 o = o
  rotA : ∀ s t o, rot (s + t) o = rot s (rot t o)

section Path

variable {K O : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] (S : FS K O)

/-- homogeneity along an arc -/
theorem FS.path {Φ : K × K → O} {w : K × K} {θ : ℝ} (h0 : 0 ≤ θ) (h : ∀ t ∈ Set.Icc 0 θ, S.Fl Φ (ro t w)) : Φ (ro θ w) = S.rot θ (Φ w) := by
  have : PreconnectedSpace (Set.Icc 0 θ) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have hlc : IsLocallyConstant fun t : Set.Icc 0 θ => S.rot (-t.1) (Φ (ro t.1 w)) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
      have h1 : Tendsto (fun t' : Set.Icc 0 θ => t'.1 - t.1) (𝓝 t) (𝓝 0) := by
        have : Continuous fun t' : Set.Icc 0 θ => t'.1 - t.1 := by fun_prop
        simpa using this.tendsto t
      filter_upwards [h1.eventually (S.hom (h t.1 t.2))] with t' h2
      rw [← ro_add, sub_add_cancel] at h2
      rw [h2, ← S.rotA]; congr 1; ring
  have h1 := hlc.apply_eq_of_preconnectedSpace ⟨θ, h0, le_rfl⟩ ⟨0, le_rfl, h0⟩
  simp only [neg_zero, S.rot0, ro_zero] at h1
  rw [← h1, ← S.rotA, add_neg_cancel, S.rot0]

theorem FS.pass {Ψ F1 F2 Θ : K × K → O} {N R1 R2 : Set (K × K)} {w1 : K × K} (hN : IsOpen N) (hNc : Convex ℝ N) (hΨ : ∀ w ∈ N, S.Fl Ψ w) (o1 : IsOpen R1) (o2 : IsOpen R2) (k2 : Convex ℝ R2)
    (f2 : ∀ w ∈ R2, S.Fl F2 w) (hw : w1 ∈ N) (m1 : ∃ᶠ w in 𝓝 w1, w ∈ R1) (m2 : ∃ᶠ w in 𝓝 w1, w ∈ R2) (hΘ : ∀ᶠ w in 𝓝 w1, S.Fl Θ w) (e1 : ∀ᶠ w in 𝓝 w1, w ∈ R1 → F1 w = Θ w)
    (e2 : ∀ᶠ w in 𝓝 w1, w ∈ R2 → F2 w = Θ w) (h : ∀ w ∈ N ∩ R1, F1 w = Ψ w) : ∀ w ∈ N ∩ R2, F2 w = Ψ w := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hΘ.and (hN.mem_nhds hw))
  obtain ⟨w2, h1, h2, h3⟩ := (m1.and_eventually (Filter.Eventually.and e1.eventually_nhds (Metric.ball_mem_nhds w1 hε))).exists
  have h4 : Set.EqOn Θ Ψ (Metric.ball w1 ε) := by
    refine S.uniq Metric.isOpen_ball (convex_ball _ _).isPreconnected (fun w hw => (hb w hw).1) (fun w hw => hΨ w (hb w hw).2) h3 ?_
    filter_upwards [h2, o1.mem_nhds h1, hN.mem_nhds (hb w2 h3).2] with w h5 h6 h7
    rw [← h5 h6, h w ⟨h7, h6⟩]
  obtain ⟨w3, h5, h6, h7⟩ := (m2.and_eventually (Filter.Eventually.and e2.eventually_nhds (Metric.ball_mem_nhds w1 hε))).exists
  refine S.uniq (hN.inter o2) (hNc.inter k2).isPreconnected (fun w hw => f2 w hw.2) (fun w hw => hΨ w hw.1) ⟨(hb w3 h7).2, h5⟩ ?_
  filter_upwards [h6, o2.mem_nhds h5, Metric.isOpen_ball.mem_nhds h7] with w h8 h9 h10
  rw [h8 h9, h4 h10]

end Path

section Wall

variable {X K O : Type} [LinearOrder X] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] (S : FS K O)

/-- the tube `{Re > 0}` in the coordinates `L` -/
def TR (A : Finset X) (L : K →ₗ[ℝ] (X → ℝ)) : Set (K × K) := {w | ∀ a ∈ A, 0 < L w.1 a}

/-- the tube map of a facet in the coordinates `L`; `tb u v` is the value at `u + i v` -/
def FA (tb : (X → ℝ) → (X → ℝ) → O) (L : K →ₗ[ℝ] (X → ℝ)) (w : K × K) : O := tb (L w.1) (L w.2)

variable {A : Finset X} {L : K →ₗ[ℝ] (X → ℝ)}

/-- one coordinate -/
def co (L : K →ₗ[ℝ] (X → ℝ)) (a : X) : K →ₗ[ℝ] ℝ := (LinearMap.proj a : (X → ℝ) →ₗ[ℝ] ℝ) ∘ₗ L

theorem co_ap (L : K →ₗ[ℝ] (X → ℝ)) (a : X) (v : K) : co L a v = L v a := rfl

theorem TR_open : IsOpen (TR A L) := (pos_open L).preimage continuous_fst

theorem TR_convex : Convex ℝ (TR A L) := (pos_convex L).linear_preimage (LinearMap.fst ℝ K K)

/-- the arc between two points of a tube -/
theorem TR_arc {w : K × K} {θ : ℝ} (hθ : θ < Real.pi) (h0 : w ∈ TR A L) (h1 : ro θ w ∈ TR A L) {t : ℝ} (ht : t ∈ Set.Icc 0 θ) : ro t w ∈ TR A L :=
  fun a ha => arc_pos (f := co L a) hθ (h0 a ha) (h1 a ha) ht

variable {tb tb' : (X → ℝ) → (X → ℝ) → O} {a a' : X} {c : X → ℝ}

/-- small rotations -/
theorem small {p : ℝ → Prop} {f : K →ₗ[ℝ] ℝ} (w : K × K) (h : 0 < f w.1 ∨ f w.1 = 0 ∧ 0 < f w.2) : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < f (ro (-θ) w).1 := by
  have e : ∀ θ : ℝ, f (ro (-θ) w).1 = Real.cos θ * f w.1 + Real.sin θ * f w.2 := fun θ => by simp [ro]
  rcases h with h | ⟨h, h'⟩
  · have hc : Continuous fun θ : ℝ => f (ro (-θ) w).1 := by simp only [e]; fun_prop
    have h1 := hc.tendsto 0
    simp only [neg_zero, ro_zero] at h1
    exact (h1.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
    rw [e, h, mul_zero, zero_add]
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) h'

theorem small' {f : K →ₗ[ℝ] ℝ} (w : K × K) (h : 0 < f w.1 ∨ f w.1 = 0 ∧ f w.2 < 0) : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < f (ro θ w).1 := by
  have h1 := small (p := fun _ => True) (f := f) (w.1, -w.2) (h.imp_right fun h => ⟨h.1, by simpa using h.2⟩)
  filter_upwards [h1] with θ h2
  have : (ro (-θ) (w.1, -w.2)).1 = (ro θ w).1 := by simp [ro, sub_eq_add_neg]
  rwa [this] at h2

/-- **THE WALL**: over a point of the open wall `Re q_a = 0`, `Im q_a < 0`, `Re q_e > 0` the maps of the two tubes belong to one flat germ -/
theorem FS.wall (hq : a' ∉ A) (ha : a ∈ A) (hbi : ∀ u : A → ℝ, ∃ v, rs A (L v) = u) (f1 : ∀ w ∈ TR A L, S.Fl (FA tb L) w) (f2 : ∀ w ∈ TR (insert a' (A.erase a)) (Lnx L a a' c), S.Fl (FA tb' (Lnx L a a' c)) w)
    (fit : ∀ w ∈ TR A L, L w.2 a < 0 → (∀ e ∈ A.erase a, 0 < Lnx L a a' c w.2 e) → FA tb L w = S.rot (Real.pi / 2) (FA tb' (Lnx L a a' c) (ro (-(Real.pi / 2)) w)))
    {w : K × K} (h0 : L w.1 a = 0) (h1 : L w.2 a < 0) (h2 : ∀ e ∈ A.erase a, 0 < L w.1 e) :
    ∃ Θ : K × K → O, (∀ᶠ w' in 𝓝 w, S.Fl Θ w') ∧ (∀ᶠ w' in 𝓝 w, w' ∈ TR A L → FA tb L w' = Θ w') ∧ ∀ᶠ w' in 𝓝 w, w' ∈ TR (insert a' (A.erase a)) (Lnx L a a' c) → FA tb' (Lnx L a a' c) w' = Θ w' := by
  set L' := Lnx L a a' c with hL'
  set A' := insert a' (A.erase a) with hA'
  have hqe : ∀ e ∈ A.erase a, e ≠ a' := fun e he h => hq (h ▸ Finset.mem_of_mem_erase he)
  obtain ⟨s, hs⟩ := hbi fun x => if (x : X) = a then L w.2 a else |c x * L w.2 a| + 1
  have s1 : L s a = L w.2 a := by have := congrFun hs ⟨a, ha⟩; simpa [rs] using this
  have s2 : ∀ e ∈ A.erase a, 0 < L' s e := fun e he => by
    obtain ⟨h3, h4⟩ := Finset.mem_erase.1 he
    have : L s e = |c e * L w.2 a| + 1 := by have := congrFun hs ⟨e, h4⟩; simpa [rs, h3] using this
    rw [hL', Lnx_e L a (hqe e he), this, s1]
    have := neg_abs_le (c e * L w.2 a); linarith
  have D1 : ∀ w' : K × K, L w'.1 a = 0 → L w'.2 a < 0 → (∀ e ∈ A.erase a, 0 < L w'.1 e) → ∀ᶠ θ in 𝓝[>] (0 : ℝ), ro θ w' ∈ TR A L ∧ ro (-θ) w' ∈ TR A' L' := fun w' g0 g1 g2 => by
    refine Filter.Eventually.and ((Filter.eventually_all_finset A).2 fun x hx => ?_) ((Filter.eventually_all_finset A').2 fun x hx => ?_)
    · refine small' (f := co L x) w' ?_
      by_cases h : x = a
      · right; rw [h]; exact ⟨g0, g1⟩
      · left; exact g2 x (Finset.mem_erase.2 ⟨h, hx⟩)
    · refine small (p := fun _ => True) (f := co L' x) w' ?_
      rcases Finset.mem_insert.1 hx with rfl | hx
      · right; rw [co_ap, co_ap, hL', Lnx_q, Lnx_q, g0]; exact ⟨neg_zero, by linarith⟩
      · left; rw [co_ap, hL', Lnx_e L a (hqe x hx), g0, mul_zero, add_zero]; exact g2 x hx
  obtain ⟨θ, ⟨h3, h4⟩, ⟨h5, h6⟩, hθ0, hθ1⟩ := ((D1 w h0 h1 h2).and ((D1 (w.1, s) h0 (by show L s a < 0; rw [s1]; exact h1) h2).and (Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 2 by positivity)))).exists
  have hpi := Real.pi_pos
  let Dθ : Set (K × K) := {w' | ro θ w' ∈ TR A L ∧ ro (-θ) w' ∈ TR A' L'}
  have Do : IsOpen Dθ := (TR_open.preimage (ro_cont' θ)).inter (TR_open.preimage (ro_cont' (-θ)))
  have Dc : Convex ℝ Dθ := (TR_convex.linear_preimage (roL θ)).inter (TR_convex.linear_preimage (roL (-θ)))
  let Θ1 : K × K → O := fun w' => S.rot (-θ) (FA tb L (ro (- -θ) w'))
  let Θ2 : K × K → O := fun w' => S.rot θ (FA tb' L' (ro (-θ) w'))
  have t1 : ∀ w' ∈ Dθ, S.Fl Θ1 w' := fun w' hw' => S.rotF (-θ) (f1 _ (by rw [neg_neg]; exact hw'.1))
  have t2 : ∀ w' ∈ Dθ, S.Fl Θ2 w' := fun w' hw' => S.rotF θ (f2 _ hw'.2)
  have u1 : ∀ w' ∈ Dθ, w' ∈ TR A L → FA tb L w' = Θ1 w' := fun w' hw' hr => by
    show _ = S.rot (-θ) (FA tb L (ro (- -θ) w'))
    rw [neg_neg, S.path hθ0.le fun t ht => f1 _ (TR_arc (by linarith) hr hw'.1 ht), ← S.rotA, neg_add_cancel, S.rot0]
  have u2 : ∀ w' ∈ Dθ, w' ∈ TR A' L' → FA tb' L' w' = Θ2 w' := fun w' hw' hr => by
    have := S.path (Φ := FA tb' L') (w := ro (-θ) w') hθ0.le fun t ht => f2 _ (TR_arc (by linarith) hw'.2 (by rw [ro_neg]; exact hr) ht)
    rwa [ro_neg] at this
  obtain ⟨v, hv⟩ := hbi fun _ => 1
  have hv' : co L a v ≠ 0 := by have := congrFun hv ⟨a, ha⟩; rw [show co L a v = 1 from this]; norm_num
  have hct : Continuous fun r : K => (r, s) := by fun_prop
  have z1 : ∀ᶠ r in 𝓝 w.1, (r, s) ∈ Dθ ∧ ∀ e ∈ A.erase a, 0 < L r e := Filter.Eventually.and ((hct.tendsto w.1).eventually (Do.mem_nhds ⟨h5, h6⟩)) ((pos_open L).mem_nhds h2)
  obtain ⟨r, h7, h8, h9⟩ := ((freq_pos (f := co L a) hv' h0 (one_ne_zero (α := ℝ))).and_eventually z1).exists
  rw [one_mul] at h7
  let N1 : Set (K × K) := Dθ ∩ (TR A L ∩ {w' | ro (-(Real.pi / 2)) w' ∈ TR A' L'})
  have hm : (r, s) ∈ N1 := by
    refine ⟨h8, fun x hx => ?_, fun x hx => ?_⟩
    · by_cases h : x = a
      · rw [h]; exact h7
      · exact h9 x (Finset.mem_erase.2 ⟨h, hx⟩)
    · have e : (ro (-(Real.pi / 2)) (r, s)).1 = s := by simp [ro]
      rw [e]
      rcases Finset.mem_insert.1 hx with rfl | hx
      · rw [hL', Lnx_q, s1]; linarith
      · exact s2 x hx
  have hN1 : IsOpen N1 := Do.inter (TR_open.inter (TR_open.preimage (ro_cont' _)))
  have key : Θ1 =ᶠ[𝓝 (r, s)] Θ2 := by
    filter_upwards [hN1.mem_nhds hm] with w' ⟨n1, n2, n3⟩
    have e : (ro (-(Real.pi / 2)) w').1 = w'.2 := by simp [ro]
    have n4 : ∀ x ∈ A', 0 < L' w'.2 x := fun x hx => by have := n3 x hx; rwa [e] at this
    rw [← u1 w' n1 n2, fit w' n2 (by have := n4 a' (Finset.mem_insert_self _ _); rw [hL', Lnx_q] at this; linarith) fun e he => n4 e (Finset.mem_insert_of_mem he)]
    have h10 := S.path (Φ := FA tb' L') (w := ro (-(Real.pi / 2)) w') (θ := Real.pi / 2 - θ) (by linarith) fun t ht => f2 _ (TR_arc (by linarith) n3 (by
      rw [← ro_add, show Real.pi / 2 - θ + -(Real.pi / 2) = -θ by ring]; exact n1.2) ht)
    rw [← ro_add, show Real.pi / 2 - θ + -(Real.pi / 2) = -θ by ring] at h10
    show _ = S.rot θ (FA tb' L' (ro (-θ) w'))
    rw [h10, ← S.rotA]; congr 1; ring
  have hE := S.uniq Do Dc.isPreconnected t1 t2 hm.1 key
  have hw : Dθ ∈ 𝓝 w := Do.mem_nhds ⟨h3, h4⟩
  refine ⟨Θ1, ?_, ?_, ?_⟩
  · filter_upwards [hw] with w' h using t1 w' h
  · filter_upwards [hw] with w' h using u1 w' h
  · filter_upwards [hw] with w' h h'; rw [hE h]; exact u2 w' h h'

end Wall

end GLUEM

namespace GLUEM

open FLATCHARTS Filter Topology

section Glue

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

variable {K O : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] (S : FS K O)

variable (tb : Finset X → (X → ℝ) → (X → ℝ) → O)

/-- **the tubes and their agreement**: `dep`: `tb A u v` depends only on the coordinates `u + iv` in `A`; `tube`: in each list of real coordinates the map of `A` is flat on `Re > 0`; `fit`: it fits the map of the next facet at each wall -/
structure TB (P : PM X E) (S : FS K O) (tb : Finset X → (X → ℝ) → (X → ℝ) → O) : Prop where
  dep : ∀ A ∈ P.F, ∀ u v u' v' : X → ℝ, (∀ a ∈ A, 0 < u a) → (∀ a ∈ A, u' a = u a ∧ v' a = v a) → tb A u' v' = tb A u v
  tube : ∀ A ∈ P.F, ∀ L : K →ₗ[ℝ] (X → ℝ), (Function.Bijective fun v => rs A (L v)) → ∀ w ∈ TR A L, S.Fl (FA (tb A) L) w
  fit : ∀ A ∈ P.F, ∀ a ∈ A, ∃ A' a' c, Stp P A a A' a' c ∧ ∀ u v u' v' : X → ℝ, (∀ x ∈ A, 0 < u x) → v a < 0 → (u' a' = -u a ∧ v' a' = -v a) → (∀ e ∈ A.erase a, u' e = u e + c e * u a ∧ v' e = v e + c e * v a) →
    (∀ e ∈ A.erase a, 0 < v' e) → tb A u v = S.rot (Real.pi / 2) (tb A' v' (-u'))

variable (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i)

include c1 c2 in
/-- the facet at `z0` with positive imaginary parts at the zero coordinates -/
theorem ref_ex {z0 : E} (hO : P.Off z0) {A0 B0 : Finset X} (h : P.At z0 A0 B0) : ∃ A1, P.At z0 A1 B0 ∧ ∀ a ∈ A1, P.psi z0 a = 0 → 0 < P.im A1 z0 a := by
  have hB := (P.lkF h.1).2
  let q : ℝ → B0 → ℝ := fun ε b => P.re B0 z0 b + ε * P.phi z0 b
  let zz : ℝ → E := fun ε => pt P (kap (P := P.dual) hB (q ε)) (P.phi z0)
  have hq : Continuous q := by fun_prop
  have hz : Continuous zz := (pt_cont (P := P)).comp (((kap_cont (P := P.dual) hB).comp hq).prodMk continuous_const)
  have e0 : zz 0 = z0 := by
    have : kap (P := P.dual) hB (q 0) = P.psi z0 := kap_un (P := P.dual) hB (B := A0) h.1 (P.psi0 z0) h.2.1 fun b => by
      show P.re B0 z0 b + 0 * _ = _; rw [zero_mul, add_zero]; exact PM.re_eq h B0 b
    show pt P (kap (P := P.dual) hB (q 0)) (P.phi z0) = z0
    rw [this, pt_self]
  have h1 := hz.tendsto 0
  rw [e0] at h1
  obtain ⟨ε, h2, h3⟩ := (((h1.eventually (PM.near c1 c2 z0)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  have hε : (0 : ℝ) < ε := h3
  obtain ⟨k0, A1, k1, k2, k3⟩ := kap_sp (P := P.dual) hB (q ε)
  have k1' : P.lk A1 B0 := k1
  obtain ⟨m1, m2, m3⟩ := pt_sp k1' k0 (P.phi0 z0) k2 h.2.2
  have m4 := h2 A1 B0 m1
  refine ⟨A1, m4, fun a ha h0 => ?_⟩
  have h5 : P.psi (zz ε) a = ∑ b ∈ B0, P.g A1 a b * P.re B0 (zz ε) b := PM.psi_re m1 ha
  have h6 : ∀ b (hb : b ∈ B0), P.re B0 (zz ε) b = q ε ⟨b, hb⟩ := fun b hb => by
    rw [PM.re_eq m1, m2]; exact (k3 ⟨b, hb⟩).symm
  have h7 : P.psi (zz ε) a = P.psi z0 a + ε * P.im A1 z0 a := by
    rw [h5, PM.psi_re m4 ha, PM.im_eq m4, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b hb => by rw [h6 b hb]; show _ * (P.re B0 z0 b + ε * P.phi z0 b) = _; ring
  have h8 : 0 ≤ ε * P.im A1 z0 a := by have := P.psi0 (zz ε) a; rw [h7, h0, zero_add] at this; exact this
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right h8 hε) (Ne.symm ((hO A1 B0 m4).1 a ha h0))

variable {A0 B0 : Finset X}

/-- the coordinates of `K` at the second facet -/
noncomputable def MM (h : P.lk A0 B0) (J : (A0 → ℝ) ≃ₗ[ℝ] K) : K ≃ₗ[ℝ] (B0 → ℝ) := J.symm.trans (gm h).symm

/-- the chart at `z0`, with values in `K + iK` -/
noncomputable def be (h : P.lk A0 B0) (J : (A0 → ℝ) ≃ₗ[ℝ] K) (z : E) : K × K := (J (gm h (rs B0 (P.re B0 z))), J (rs A0 (P.im A0 z)))

include c1 c2 in
theorem be_cont (h : P.lk A0 B0) (J : (A0 → ℝ) ≃ₗ[ℝ] K) : Continuous (be h J) := by
  have hJ : Continuous J := J.toLinearMap.continuous_of_finiteDimensional
  have hg : Continuous (gm h) := (gm h).toLinearMap.continuous_of_finiteDimensional
  exact (hJ.comp (hg.comp (continuous_pi fun b => by show Continuous fun z => P.re B0 z b; unfold PM.re; exact continuous_finsetSum _ fun a _ => continuous_const.mul (c1 a)))).prodMk
    (hJ.comp (continuous_pi fun a => by show Continuous fun z => P.im A0 z a; unfold PM.im; exact continuous_finsetSum _ fun b _ => continuous_const.mul (c2 b)))

/-- the coordinates of a facet at `z0` are real linear in the chart -/
theorem co_eq {z0 : E} (hO : P.Off z0) (h : P.At z0 A0 B0) (J : (A0 → ℝ) ≃ₗ[ℝ] K) {z : E} {A B : Finset X} (h0 : P.At z0 A B) (hz : P.At z A B) :
    ∀ a ∈ A, LA P (MM h.1 J) A (be h.1 J z).1 a = P.psi z a ∧ LA P (MM h.1 J) A (be h.1 J z).2 a = P.im A z a := by
  intro a ha
  have hA := PM.all_lk hO h0 h
  have hB := PM.all_lk hO h h0
  constructor
  · have e : MM h.1 J (be h.1 J z).1 = rs B0 (P.re B0 z) := by unfold MM be; simp
    rw [LA_ap, e, PM.psi_re' hA.1 hz.2.1 ha]
    exact Finset.sum_coe_sort B0 fun b => P.g A a b * P.re B0 z b
  · have e : ∀ b : B0, MM h.1 J (be h.1 J z).2 b = ∑ a' ∈ A0, P.h B0 b a' * P.im A0 z a' := fun b => by
      have : MM h.1 J (be h.1 J z).2 = (gm h.1).symm (rs A0 (P.im A0 z)) := by unfold MM be; simp
      rw [this]
      exact Finset.sum_coe_sort A0 fun a' => P.h B0 b a' * P.im A0 z a'
    rw [LA_ap, Finset.sum_congr rfl fun b _ => by rw [e b], Finset.sum_coe_sort B0 fun b => P.g A a b * ∑ a' ∈ A0, P.h B0 b a' * P.im A0 z a', PM.im_eq hz]
    rw [Finset.sum_congr rfl fun b hb => (by rw [← PM.T_eq hO hA hB b hb a ha] : P.g A a b * P.phi z b = _)]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm' (t' := A0) (s' := fun _ => B0) (by simp [and_comm]), Finset.sum_comm (s := B) (t := A0)]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_comm (s := B) (t := B0)]
    refine Finset.sum_congr rfl fun b' _ => ?_
    unfold PM.im
    rw [PM.sum_V (P.lkF hz.1).2 fun i hi => by rw [hz.2.2 i hi, mul_zero], Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- the change of the coordinates by one step -/
theorem LA_next (M : K ≃ₗ[ℝ] (B0 → ℝ)) {A A' : Finset X} {a a' : X} {c : X → ℝ} (h : P.lk A B0) (hS : Stp P A a A' a' c) (hr : ∀ b ∈ B0, P.g A a b ≤ 0) (v : K) : ∀ x ∈ A', LA P M A' v x = Lnx (LA P M A) a a' c v x := by
  obtain ⟨ha, hq, rfl, hB⟩ := hS
  obtain ⟨k1, k2⟩ := hB B0 h hr
  have fl := PM.g_flip h ha hq k1 k2
  intro x hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · rw [Lnx_q, LA_ap, LA_ap, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [(fl b b.2).1]; ring
  · rw [Lnx_e _ a (show x ≠ a' from fun e => hq (by rw [← e]; exact Finset.mem_of_mem_erase hx)), LA_ap, LA_ap, LA_ap, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [(fl b b.2).2 x hx]; ring

theorem LA_bij (M : K ≃ₗ[ℝ] (B0 → ℝ)) {A : Finset X} (h : P.lk A B0) : Function.Bijective fun v => rs A (LA P M A v) := by
  have : (fun v => rs A (LA P M A v)) = fun v => gm h (M v) := funext fun v => LA_gm M h v
  rw [this]; exact (gm h).bijective.comp M.bijective

/-- "the map of the tube of `A` is `Ψ`" on `N` -/
def Agr (tb : Finset X → (X → ℝ) → (X → ℝ) → O) (M : K ≃ₗ[ℝ] (B0 → ℝ)) (N : Set (K × K)) (Ψ : K × K → O) (P : PM X E) (A : Finset X) : Prop := ∀ w ∈ N ∩ TR A (LA P M A), FA (tb A) (LA P M A) w = Ψ w

variable {S tb}

/-- **one step at the point `w0`** -/
theorem agr_step (T : TB P S tb) (M : K ≃ₗ[ℝ] (B0 → ℝ)) {N : Set (K × K)} {Ψ : K × K → O} (hN : IsOpen N) (hNc : Convex ℝ N) (hΨ : ∀ w ∈ N, S.Fl Ψ w) {w0 : K × K} (hw0 : w0 ∈ N)
    {A A' : Finset X} {a : X} (h : P.lk A B0) (h' : P.lk A' B0) (ha : a ∈ A) (hne : A' ≠ A) (hs : A.erase a ⊆ A') (h1 : ∀ x ∈ A, 0 ≤ LA P M A w0.1 x) (h2 : LA P M A w0.1 a = 0) (h3 : LA P M A w0.2 a < 0) (hr : ∀ b ∈ B0, P.g A a b ≤ 0) :
    Agr tb M N Ψ P A ↔ Agr tb M N Ψ P A' := by
  have hAF := (P.lkF h).1
  obtain ⟨A'', a', c, hS, hfit⟩ := T.fit A hAF a ha
  have hA'' : A' = A'' := by
    obtain ⟨q, c', hu⟩ := P.flA hAF a ha false
    obtain ⟨-, -, -, u⟩ := hu B0 h fun b hb => by simp only [bsg]; simpa using hr b hb
    have hne' : A'' ≠ A := fun e => hS.2.1 (by rw [← e, hS.2.2.1]; exact Finset.mem_insert_self _ _)
    rw [u A' h' hne hs, u A'' (hS.2.2.2 B0 h hr).1 hne' (by rw [hS.2.2.1]; exact Finset.subset_insert _ _)]
  subst hA''
  have hLn := fun v => LA_next (P := P) M h hS hr v
  obtain ⟨-, hq, hA', -⟩ := hS
  set L := LA P M A with hL
  set L' := Lnx L a a' c with hL'
  have hbi := LA_bij (P := P) M h
  have hqe : ∀ e ∈ A.erase a, e ≠ a' := fun e he h => hq (h ▸ Finset.mem_of_mem_erase he)
  have r1 : TR A' (LA P M A') = TR A' L' := by
    ext w; exact forall₂_congr fun x hx => by rw [hLn w.1 x hx]
  have r2 : ∀ w ∈ TR A' L', FA (tb A') (LA P M A') w = FA (tb A') L' w := fun w hw => T.dep A' (P.lkF h').1 _ _ _ _ hw fun x hx => ⟨hLn w.1 x hx, hLn w.2 x hx⟩
  have bi' : Function.Bijective fun v => rs A' (L' v) := by
    have : (fun v => rs A' (L' v)) = fun v => rs A' (LA P M A' v) := funext fun v => funext fun x => (hLn v x x.2).symm
    rw [this]; exact LA_bij (P := P) M h'
  have f1 := T.tube A hAF L hbi
  have f2 := T.tube A' (P.lkF h').1 L' bi'
  obtain ⟨v, hv⟩ := hbi.2 fun x => if (x : X) = a then 0 else 1
  obtain ⟨v2, hv2⟩ := hbi.2 fun _ => 1
  have v1 : ∀ x (hx : x ∈ A), L v x = if x = a then 0 else 1 := fun x hx => congrFun hv ⟨x, hx⟩
  have c3 : Continuous fun t : ℝ => ((w0.1 + t • v, w0.2) : K × K) := by fun_prop
  have c4 := c3.tendsto 0
  simp only [zero_smul, add_zero] at c4
  obtain ⟨t, h4, h5⟩ := (((c4.eventually (hN.mem_nhds hw0)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  have ht : (0 : ℝ) < t := h5
  set w1 : K × K := (w0.1 + t • v, w0.2) with hw1
  have g0 : L w1.1 a = 0 := by simp only [hw1, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [h2, v1 a ha]; simp
  have g2 : ∀ e ∈ A.erase a, 0 < L w1.1 e := fun e he => by
    obtain ⟨h6, h7⟩ := Finset.mem_erase.1 he
    simp only [hw1, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [v1 e h7, ite_eq_right h6, mul_one]; exact add_pos_of_nonneg_of_pos (h1 e h7) ht
  have hv' : co L a v2 ≠ 0 := by have := congrFun hv2 ⟨a, ha⟩; rw [show co L a v2 = 1 from this]; norm_num
  have c5 : Continuous fun r : K => ((r, w1.2) : K × K) := by fun_prop
  have m1 : ∃ᶠ w in 𝓝 w1, w ∈ TR A L := by
    refine (c5.tendsto w1.1).frequently (((freq_pos (f := co L a) hv' g0 (one_ne_zero (α := ℝ))).and_eventually ((pos_open L).mem_nhds g2)).mono fun r hr x hx => ?_)
    by_cases h : x = a
    · have := hr.1; rw [one_mul] at this; rw [h]; exact this
    · exact hr.2 x (Finset.mem_erase.2 ⟨h, hx⟩)
  have m2 : ∃ᶠ w in 𝓝 w1, w ∈ TR A' L' := by
    have k1 : ∀ᶠ r in 𝓝 w1.1, ∀ e ∈ A.erase a, 0 < L' r e := (pos_open L').mem_nhds fun e he => by rw [hL', Lnx_e L a (hqe e he), g0, mul_zero, add_zero]; exact g2 e he
    refine (c5.tendsto w1.1).frequently (((freq_pos (f := co L a) hv' g0 (neg_ne_zero.2 (one_ne_zero (α := ℝ)))).and_eventually k1).mono fun r hr x hx => ?_)
    rw [hA'] at hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · have := hr.1; rw [co_ap] at this; show 0 < L' r x; rw [hL', Lnx_q]; linarith
    · exact hr.2 x hx
  have hfit' : ∀ w ∈ TR A L, L w.2 a < 0 → (∀ e ∈ A.erase a, 0 < Lnx L a a' c w.2 e) → FA (tb A) L w = S.rot (Real.pi / 2) (FA (tb A') (Lnx L a a' c) (ro (-(Real.pi / 2)) w)) := fun w k1 k2 k3 => by
    have k4 := hfit (L w.1) (L w.2) (L' w.1) (L' w.2) k1 k2 ⟨Lnx_q L a a' c w.1, Lnx_q L a a' c w.2⟩ (fun e he => ⟨Lnx_e L a (hqe e he) c w.1, Lnx_e L a (hqe e he) c w.2⟩) k3
    unfold FA
    rw [k4]
    congr 2
    · simp [ro, hL']
    · simp [ro, hL']
  have f2' : ∀ w ∈ TR (insert a' (A.erase a)) (Lnx L a a' c), S.Fl (FA (tb A') (Lnx L a a' c)) w := by rw [← hA']; exact f2
  obtain ⟨Θ, t1, t2, t3⟩ := S.wall hq ha hbi.2 f1 f2' hfit' g0 h3 g2
  rw [← hA'] at t3
  unfold Agr
  rw [r1]
  constructor
  · intro hh w hw
    rw [r2 w hw.2]
    exact S.pass hN hNc hΨ TR_open TR_open TR_convex f2 h4 m1 m2 t1 t2 t3 hh w hw
  · intro hh
    exact S.pass hN hNc hΨ TR_open TR_open TR_convex f1 h4 m2 m1 t1 t3 t2 fun w hw => by rw [← r2 w hw.2]; exact hh w hw

include c1 c2 in
/-- **THE LOCAL CLAIM**: near a point off the mirrors the maps of all tubes are one flat map of the chart -/
theorem local_glue (T : TB P S tb) {z0 : E} (hO : P.Off z0) (h : P.At z0 A0 B0) (J : (A0 → ℝ) ≃ₗ[ℝ] K) :
    ∃ Ψ : K × K → O, (∀ᶠ w in 𝓝 (be h.1 J z0), S.Fl Ψ w) ∧ ∀ᶠ z in 𝓝 z0, ∀ A, z ∈ P.St A → (∀ a ∈ A, 0 < P.psi z a) → tb A (P.psi z) (P.im A z) = Ψ (be h.1 J z) := by
  set M := MM h.1 J with hM
  set w0 := be h.1 J z0 with hw0
  have hc := fun {A B : Finset X} (h0 : P.At z0 A B) => co_eq hO h J h0 h0
  obtain ⟨A1, k1, k2⟩ := ref_ex c1 c2 hO h
  have hF1 := (P.lkF k1.1).1
  set L1 := LA P M A1 with hL1
  have p1 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ro (-θ) w0 ∈ TR A1 L1 := (Filter.eventually_all_finset A1).2 fun x hx => by
    obtain ⟨k3, k4⟩ := hc k1 x hx
    refine small (p := fun _ => True) (f := co L1 x) w0 ?_
    rw [co_ap, co_ap, k3, k4]
    rcases (P.psi0 z0 x).eq_or_lt with h5 | h5
    · exact Or.inr ⟨h5.symm, k2 x hx h5.symm⟩
    · exact Or.inl h5
  obtain ⟨θ, h1, h2, h3⟩ := (p1.and (Ioo_mem_nhdsGT Real.pi_pos)).exists
  let Ψ : K × K → O := fun w => S.rot θ (FA (tb A1) L1 (ro (-θ) w))
  have f1 := T.tube A1 hF1 L1 (LA_bij (P := P) M k1.1)
  have hD : {w | ro (-θ) w ∈ TR A1 L1} ∈ 𝓝 w0 := (TR_open.preimage (ro_cont' (-θ))).mem_nhds h1
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hD
  set N := Metric.ball w0 ε with hNdef
  have hΨ : ∀ w ∈ N, S.Fl Ψ w := fun w hw => S.rotF θ (f1 _ (hb hw))
  have a1 : Agr tb M N Ψ P A1 := fun w hw => by
    have := S.path (Φ := FA (tb A1) L1) (w := ro (-θ) w) h2.le fun t ht => f1 _ (TR_arc h3 (hb hw.1) (by rw [ro_neg]; exact hw.2) ht)
    rwa [ro_neg] at this
  have all : ∀ A, Relation.ReflTransGen (P.St1 z0) A1 A → P.At z0 A B0 ∧ Agr tb M N Ψ P A := by
    intro A hch
    induction hch with
    | refl => exact ⟨k1, a1⟩
    | @tail A A' _ hst ih =>
      obtain ⟨i1, i2⟩ := ih
      obtain ⟨B, a, j1, j2, j3, j4, j5, j6⟩ := hst
      have i1' := PM.all_lk hO j2 h
      have hi := (hO A B0 i1).1 a j3 j4
      refine ⟨i1', ?_⟩
      have hnn : ∀ {A : Finset X}, P.At z0 A B0 → ∀ x ∈ A, 0 ≤ LA P M A w0.1 x := fun hA x hx => by rw [(hc hA x hx).1]; exact P.psi0 z0 x
      rcases lt_or_gt_of_ne hi with hi | hi
      · refine (agr_step T M Metric.isOpen_ball (convex_ball _ _) hΨ (Metric.mem_ball_self hε) i1.1 i1'.1 j3 j5 j6 (hnn i1) (by rw [(hc i1 a j3).1, j4]) (by rw [(hc i1 a j3).2]; exact hi) fun b hb => ?_).1 i2
        have := row_sgn i1 j3 (s := false) (by simp only [bsg]; simpa using hi) b hb
        simpa [bsg] using this
      · obtain ⟨q, c, hu⟩ := P.flA (P.lkF i1.1).1 a j3 true
        obtain ⟨u1, u2, u3, u4⟩ := hu B0 i1.1 (row_sgn i1 j3 (s := true) (by simp only [bsg]; simpa using hi))
        have e := u4 A' i1'.1 j5 j6
        obtain ⟨n1, n2, n3, -⟩ := PM.change i1 j3 j4 u1 u2 u3
        rw [← e] at n1 n3
        have hqA : q ∈ A' := by rw [e]; exact Finset.mem_insert_self _ _
        have her : A'.erase q = A.erase a := by rw [e, Finset.erase_insert fun h => u1 (Finset.mem_of_mem_erase h)]
        have hi' : P.im A' z0 q < 0 := by rw [n3]; linarith
        refine (agr_step T M Metric.isOpen_ball (convex_ball _ _) hΨ (Metric.mem_ball_self hε) i1'.1 i1.1 hqA j5.symm (by rw [her]; exact Finset.erase_subset _ _) (hnn i1') (by rw [(hc i1' q hqA).1, n2]) (by rw [(hc i1' q hqA).2]; exact hi') fun b hb => ?_).2 i2
        have := row_sgn i1' hqA (s := false) (by simp only [bsg]; simpa using hi') b hb
        simpa [bsg] using this
  refine ⟨Ψ, ?_, ?_⟩
  · filter_upwards [Metric.ball_mem_nhds w0 hε] with w hw using hΨ w hw
  · filter_upwards [((be_cont c1 c2 h.1 J).tendsto z0).eventually (Metric.ball_mem_nhds _ hε), PM.near c1 c2 z0] with z hz1 hz2 A hz3 hz4
    obtain ⟨B, hz5⟩ := hz3
    have hz6 := hz2 A B hz5
    have hz7 := co_eq hO h J hz6 hz5
    have hz8 : be h.1 J z ∈ TR A (LA P M A) := fun x hx => by rw [(hz7 x hx).1]; exact hz4 x hx
    rw [← (all A (PM.chain k1 hz6)).2 _ ⟨hz1, hz8⟩]
    exact T.dep A (P.lkF hz5.1).1 _ _ _ _ hz8 fun x hx => ⟨(hz7 x hx).1.symm, (hz7 x hx).2.symm⟩

end Glue

end GLUEM

namespace GLUEM

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsFramem TFramem frame_an frame_inv near_lift near_right)

open HREALM (IsRealFormm)

open CLMAXI (rv rv_emb ev_iff)

open Topology Filter

section Sol

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

theorem sol_ev {f : (B → ℂ) → ℂ} {z₀ : B → ℂ} (h : IsSolm cs χ m f z₀) : ∀ᶠ z in 𝓝 z₀, IsSolm cs χ m f z := by
  filter_upwards [h.1.eventually_analyticAt, h.2.eventually_nhds] with z h1 h2 using ⟨h1, h2⟩

/-- the solutions are invariant under the scalings of `V_ℂ` -/
theorem sol_scale {f : (B → ℂ) → ℂ} {z₀ : B → ℂ} (l : ℂ) (hf : IsSolm cs χ m f (l • z₀)) : IsSolm cs χ m (fun z => f (l • z)) z₀ := by
  let L : (B → ℂ) →L[ℂ] (B → ℂ) := l • ContinuousLinearMap.id ℂ (B → ℂ)
  have hLa : ∀ z, L z = l • z := fun z => rfl
  have hL : Tendsto L (𝓝 z₀) (𝓝 (l • z₀)) := L.continuous.tendsto _
  have ha : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ f (L z) := hL.eventually hf.1.eventually_analyticAt
  refine ⟨AnalyticAt.comp (g := f) (f := L) hf.1 (L.analyticAt z₀), ?_⟩
  have h1 : ∀ᶠ z in 𝓝 z₀, fderiv ℂ (fun z => f (L z)) z = (fderiv ℂ f (L z)).comp L := by
    filter_upwards [ha] with z hz
    exact (hz.differentiableAt.hasFDerivAt.comp z L.hasFDerivAt).fderiv
  filter_upwards [h1.eventually_nhds, ha, hL.eventually hf.2] with z h2 h3 h4
  constructor
  · intro ξ η
    have h5 : (fun w => fderiv ℂ (fun z => f (L z)) w η) =ᶠ[𝓝 z] fun w => fderiv ℂ f (L w) (L η) := by
      filter_upwards [h2] with w hw
      rw [hw]; rfl
    have h6 : DifferentiableAt ℂ (fun w => fderiv ℂ f w (L η)) (L z) := (h3.fderiv.differentiableAt).clm_apply (differentiableAt_const _)
    have h7 : fderiv ℂ (fun w => fderiv ℂ f (L w) (L η)) z = (fderiv ℂ (fun w => fderiv ℂ f w (L η)) (L z)).comp L := (h6.hasFDerivAt.comp z L.hasFDerivAt).fderiv
    show fderiv ℂ (fun w => fderiv ℂ (fun z => f (L z)) w η) z ξ = ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then (m : ℂ) * (pr M u.1 ξ * pr M u.1 η / pr M u.1 z * fderiv ℂ (fun z => f (L z)) z (cv u.1)) else 0
    rw [h5.fderiv_eq, h7, ContinuousLinearMap.comp_apply, h4.1, h2.self_of_nhds]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : IsNonneg u.1
    · rw [ite_eq_left hu, ite_eq_left hu, ContinuousLinearMap.comp_apply, hLa, hLa, hLa, hLa, map_smul, map_smul, map_smul, map_smul]
      simp only [smul_eq_mul]
      by_cases h0 : pr M u.1 z = 0
      · rw [h0]; simp
      by_cases hl : l = 0
      · rw [hl]; simp
      field_simp
    · rw [ite_eq_right hu, ite_eq_right hu]
  · show fderiv ℂ (fun z => f (L z)) z z = _
    rw [h2.self_of_nhds, ContinuousLinearMap.comp_apply, h4.2]; rfl

/-- a linear combination of solutions is a solution -/
theorem sol_lin {G : (B → ℂ) → B → ℂ} {z₀ : B → ℂ} (hG : ∀ i, IsSolm cs χ m (fun z => G z i) z₀) (a : B → ℂ) : IsSolm cs χ m (fun z => ∑ i, a i * G z i) z₀ := by
  have h0 : IsSolm cs χ m (fun _ => 0) z₀ := ⟨analyticAt_const, Eventually.of_forall fun z => ⟨fun ξ η => by simp, by simp⟩⟩
  have h := (SOLM.sol_comb cs χ m h0 hG fun i => -a i).1
  have e : (fun z => (0 : ℂ) - ∑ i, -a i * G z i) = fun z => ∑ i, a i * G z i := by
    funext z; simp [Finset.sum_neg_distrib]
  rwa [e] at h

/-- a frame at `e^s e` gives a frame at `e`, with a linear change of the coordinates -/
theorem frame_scale {g : (B → ℂ) → B → ℂ} {e e₁ : Reg cs} {s : ℂ} (h1 : vc cs e₁.1 = Complex.exp s • vc cs e.1) (h : IsFramem cs χ m g e₁) (L : (B → ℂ) ≃ₗ[ℂ] (B → ℂ)) :
    IsFramem cs χ m (fun z => L (g (Complex.exp s • z))) e := by
  have hs : ∀ i, IsSolm cs χ m (fun z => g (Complex.exp s • z) i) (vc cs e.1) := fun i => sol_scale (Complex.exp s) (f := fun z => g z i) (h1 ▸ h.1 i)
  constructor
  · intro i
    have h2 := sol_lin (G := fun z => g (Complex.exp s • z)) hs fun j => L (Pi.single j 1) i
    refine (congrArg (fun f => IsSolm cs χ m f (vc cs e.1)) (funext fun z => ?_)).mpr h2
    show L (g (Complex.exp s • z)) i = _
    generalize g (Complex.exp s • z) = v
    have h3 : v = ∑ j, v j • (Pi.single j 1 : B → ℂ) := by funext l; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h3]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  · obtain ⟨E, hE⟩ := h.2
    let S : (B → ℂ) ≃L[ℂ] (B → ℂ) := (LinearEquiv.smulOfNeZero ℂ (B → ℂ) (Complex.exp s) (Complex.exp_ne_zero s)).toContinuousLinearEquiv
    let L' : (B → ℂ) ≃L[ℂ] (B → ℂ) := L.toContinuousLinearEquiv
    refine ⟨(S.trans E).trans L', ?_⟩
    have h2 : HasFDerivAt g (E : (B → ℂ) →L[ℂ] (B → ℂ)) (S (vc cs e.1)) := by
      have h3 : S (vc cs e.1) = vc cs e₁.1 := h1.symm
      rw [hE, h3]
      exact (frame_an h).differentiableAt.hasFDerivAt
    have h4 := (L' : (B → ℂ) →L[ℂ] (B → ℂ)).hasFDerivAt.comp (vc cs e.1) (h2.comp (vc cs e.1) (S : (B → ℂ) →L[ℂ] (B → ℂ)).hasFDerivAt)
    exact h4.fderiv.symm

/-- the factor `2/(m h + 2)` -/
noncomputable def lamm (χ : Bicolouring cs) (m : ℕ) : ℂ := 2 / ((m : ℂ) * (χ.order : ℂ) + 2)

theorem dne (χ : Bicolouring cs) (m : ℕ) : ((m : ℂ) * (χ.order : ℂ) + 2) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (m * χ.order + 1))

/-- the Euler equation near a point, uniform in the point -/
theorem eulerU {g : (B → ℂ) → B → ℂ} {z₀ : B → ℂ} (h : ∀ i, IsSolm cs χ m (fun z => g z i) z₀) :
    ∀ᶠ p : ℝ × (B → ℂ) in 𝓝 (0, z₀), g (Complex.exp (lamm χ m * ((p.1 : ℂ) * Complex.I)) • p.2) = Complex.exp ((p.1 : ℂ) * Complex.I) • g p.2 := by
  let γ : ℝ × (B → ℂ) → B → ℂ := fun p => Complex.exp (lamm χ m * ((p.1 : ℂ) * Complex.I)) • p.2
  have hγ : Continuous γ := by
    show Continuous fun p : ℝ × (B → ℂ) => Complex.exp (lamm χ m * ((p.1 : ℂ) * Complex.I)) • p.2
    fun_prop
  have hγ0 : ∀ z, γ (0, z) = z := fun z => by show Complex.exp (lamm χ m * (((0 : ℝ) : ℂ) * Complex.I)) • z = _; simp
  have h1 : ∀ᶠ z in 𝓝 z₀, ∀ i, IsSolm cs χ m (fun z => g z i) z := eventually_all.2 fun i => sol_ev (h i)
  have h2 : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ∀ i, IsSolm cs χ m (fun z => g z i) (γ p) := (hγ.tendsto (0, z₀)).eventually (by rw [hγ0]; exact h1)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 h2
  filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), z₀) hδ] with p hp
  obtain ⟨t, z⟩ := p
  rw [← ball_prod_same] at hp hb
  have hd : ∀ t ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (fun t : ℝ => Complex.exp (-((t : ℂ) * Complex.I)) • g (γ (t, z))) 0 t := by
    intro t ht
    have hs := hb (t, z) ⟨ht, hp.2⟩
    have a1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I t := by
      have := ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
      simpa using this
    have a2 : HasDerivAt (fun t => γ (t, z)) ((lamm χ m * Complex.I) • γ (t, z)) t := by
      have := (a1.const_mul (lamm χ m)).cexp.smul_const z
      convert this using 1
      show _ • (_ • _) = _
      rw [smul_smul, mul_comm]
    have a3 : DifferentiableAt ℂ g (γ (t, z)) := differentiableAt_pi.2 fun i => (hs i).1.differentiableAt
    have a4 : HasDerivAt (fun t => g (γ (t, z))) (Complex.I • g (γ (t, z))) t := by
      have b1 : HasFDerivAt (𝕜 := ℝ) g ((fderiv ℂ g (γ (t, z))).restrictScalars ℝ) (γ (t, z)) := a3.hasFDerivAt.restrictScalars ℝ
      have b2 : HasDerivAt (fun t => g (γ (t, z))) _ t := b1.comp_hasDerivAt t a2
      convert b2 using 1
      show _ = fderiv ℂ g (γ (t, z)) ((lamm χ m * Complex.I) • γ (t, z))
      funext i
      rw [map_smul, Pi.smul_apply, Pi.smul_apply, CLFOLDOPP.fd_coord (fun i => (hs i).1.differentiableAt), (hs i).2.self_of_nhds.2, smul_eq_mul, smul_eq_mul]
      have := dne χ m
      unfold lamm
      field_simp
    have a5 : HasDerivAt (fun t : ℝ => Complex.exp (-((t : ℂ) * Complex.I))) (Complex.exp (-((t : ℂ) * Complex.I)) * -Complex.I) t := a1.neg.cexp
    have a6 := a5.smul a4
    convert a6 using 1
    rw [smul_smul, ← add_smul]
    have : Complex.exp (-((t : ℂ) * Complex.I)) * Complex.I + Complex.exp (-((t : ℂ) * Complex.I)) * -Complex.I = 0 := by ring
    rw [this, zero_smul]
  have h5 := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℝ) δ).isPreconnected (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) hp.1 (Metric.mem_ball_self hδ)
  simp only [hγ0, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_smul] at h5
  rw [← h5, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]

/-- `q` is a real frame at `e` -/
def RFm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (q : (B → ℂ) → B → ℂ) (e : Reg cs) : Prop :=
  IsFramem cs χ m q e ∧ ∀ f, f ∈ R e ↔ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, (c i : ℂ) * q z i

theorem frame_ev {g : (B → ℂ) → B → ℂ} {e : Reg cs} (h : IsFramem cs χ m g e) : ∀ᶠ e' in 𝓝 e, IsFramem cs χ m g e' := by
  have h1 : ∀ᶠ z in 𝓝 (vc cs e.1), (∀ i, IsSolm cs χ m (fun z => g z i) z) ∧ (fderiv ℂ g z).IsInvertible := by
    refine (eventually_all.2 fun i => sol_ev (h.1 i)).and ?_
    obtain ⟨E, hE⟩ := h.2
    have h2 : ContinuousAt (fderiv ℂ g) (vc cs e.1) := (frame_an h).fderiv.continuousAt
    have h3 := E.nhds
    rw [hE] at h3
    filter_upwards [h2.eventually h3] with z hz
    obtain ⟨E', hE'⟩ := hz
    exact ⟨E', hE'⟩
  exact ev_iff.2 h1

variable {R : Reg cs → Set ((B → ℂ) → ℂ)}

theorem rf_near (hR : IsRealFormm cs χ m R) (e : Reg cs) : ∃ q, ∀ᶠ e' in 𝓝 e, RFm cs χ m R q e' := by
  obtain ⟨q, h1, h2⟩ := hR.1 e
  exact ⟨q, (frame_ev h1).and h2⟩

/-- `R e` is closed under real combinations -/
theorem rf_comb (hR : IsRealFormm cs χ m R) {e : Reg cs} {g : (B → ℂ) → B → ℂ} (hg : ∀ i, (fun z => g z i) ∈ R e) (N : Matrix B B ℝ) (i : B) :
    (fun z => (N.map ((↑) : ℝ → ℂ)).mulVec (g z) i) ∈ R e := by
  obtain ⟨q, hq⟩ := rf_near hR e
  have h1 := hq.self_of_nhds.2
  obtain ⟨C, hC⟩ := CLMAXI.real_mat (q := q) fun i => (h1 _).1 (hg i)
  refine (h1 _).2 ⟨fun j => (N * C) i j, hC.mono fun z hz => ?_⟩
  simp only [hz]
  rw [Matrix.mulVec_mulVec, ← map_mulc]; rfl

/-- `e^s e` -/
noncomputable def mr (cs : CoxeterSystem M W) (s : ℂ) (e : Reg cs) : Reg cs := ⟨mv cs s e.1, reg_mv cs e.2⟩

theorem mr_cont : Continuous fun p : ℂ × Reg cs => mr cs p.1 p.2 := ((mv_cont cs).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem mr_zero (e : Reg cs) : mr cs 0 e = e := Subtype.ext (mv_zero cs e.1)

theorem mr_add (s t : ℂ) (e : Reg cs) : mr cs (s + t) e = mr cs s (mr cs t e) := Subtype.ext (mv_add cs s t e.1)

theorem vc_mr (s : ℂ) (e : Reg cs) : vc cs (mr cs s e).1 = Complex.exp s • vc cs e.1 := vc_mv cs s e.1

/-- **a real form is invariant under the rotation**: for `f ∈ R e` the function `e^(iθ) f(e^(-iλθ) z)` is in `R (e^(iλθ) e)`, `λ = 2/(m h + 2)` -/
theorem real_rot (hR : IsRealFormm cs χ m R) {e : Reg cs} {f : (B → ℂ) → ℂ} (hf : f ∈ R e) (θ : ℝ) :
    (fun z => Complex.exp ((θ : ℂ) * Complex.I) * f (Complex.exp (-(lamm χ m * ((θ : ℂ) * Complex.I))) • z)) ∈ R (mr cs (lamm χ m * ((θ : ℂ) * Complex.I)) e) := by
  let E : ℝ → Reg cs := fun t => mr cs (lamm χ m * ((t : ℂ) * Complex.I)) e
  let F : ℝ → (B → ℂ) → ℂ := fun t z => Complex.exp ((t : ℂ) * Complex.I) * f (Complex.exp (-(lamm χ m * ((t : ℂ) * Complex.I))) • z)
  have hE : Continuous E := (mr_cont (cs := cs)).comp ((by fun_prop : Continuous fun t : ℝ => lamm χ m * ((t : ℂ) * Complex.I)).prodMk continuous_const)
  have hEs : ∀ s t, vc cs (E (s + t)).1 = Complex.exp (lamm χ m * ((s : ℂ) * Complex.I)) • vc cs (E t).1 := fun s t => by
    show vc cs (mr cs _ e).1 = _ • vc cs (mr cs _ e).1
    rw [vc_mr, vc_mr, smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring
  have hFs : ∀ s t z, F (s + t) z = Complex.exp ((s : ℂ) * Complex.I) * F t (Complex.exp (-(lamm χ m * ((s : ℂ) * Complex.I))) • z) := fun s t z => by
    show _ * f _ = _ * (_ * f _)
    have k1 : Complex.exp (((s + t : ℝ) : ℂ) * Complex.I) = Complex.exp ((s : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have k2 : Complex.exp (-(lamm χ m * (((s + t : ℝ) : ℂ) * Complex.I))) • z = Complex.exp (-(lamm χ m * ((t : ℂ) * Complex.I))) • Complex.exp (-(lamm χ m * ((s : ℂ) * Complex.I))) • z := by
      rw [smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [k1, k2, mul_assoc]
  have loc : IsLocallyConstant fun t => (F t ∈ R (E t) : Prop) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
    obtain ⟨q, hq⟩ := rf_near hR (E t₀)
    have a1 := (eulerU hq.self_of_nhds.1.1).curry_nhds
    have a2 : Tendsto (fun t : ℝ => t - t₀) (𝓝 t₀) (𝓝 0) := by
      have : Continuous fun t : ℝ => t - t₀ := by fun_prop
      simpa using this.tendsto t₀
    filter_upwards [(hE.tendsto t₀).eventually hq, a2.eventually a1] with t b1 b2
    set s := t - t₀ with hs
    have ht : t = s + t₀ := by rw [hs]; ring
    have b3 := hq.self_of_nhds.2
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨c, hc⟩ := (b1.2 _).1 h
      refine (b3 _).2 ⟨c, ?_⟩
      have b4 : Tendsto (fun z : B → ℂ => Complex.exp (lamm χ m * ((s : ℂ) * Complex.I)) • z) (𝓝 (vc cs (E t₀).1)) (𝓝 (vc cs (E t).1)) := by
        have : Continuous fun z : B → ℂ => Complex.exp (lamm χ m * ((s : ℂ) * Complex.I)) • z := continuous_const_smul _
        have h5 := this.tendsto (vc cs (E t₀).1)
        rwa [← hEs, ← ht] at h5
      filter_upwards [b4.eventually hc, b2] with z h1 h2
      rw [ht, hFs, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul] at h1
      simp only [h2, Pi.smul_apply, smul_eq_mul] at h1
      have h3 := Complex.exp_ne_zero ((s : ℂ) * Complex.I)
      refine mul_left_cancel₀ h3 (h1.trans ?_)
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    · obtain ⟨c, hc⟩ := (b3 _).1 h
      refine (b1.2 _).2 ⟨c, ?_⟩
      have b4 : Tendsto (fun z : B → ℂ => Complex.exp (-(lamm χ m * ((s : ℂ) * Complex.I))) • z) (𝓝 (vc cs (E t).1)) (𝓝 (vc cs (E t₀).1)) := by
        have : Continuous fun z : B → ℂ => Complex.exp (-(lamm χ m * ((s : ℂ) * Complex.I))) • z := continuous_const_smul _
        have h5 := this.tendsto (vc cs (E t).1)
        have h6 : Complex.exp (-(lamm χ m * ((s : ℂ) * Complex.I))) • vc cs (E t).1 = vc cs (E t₀).1 := by
          rw [ht, hEs, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]
        rwa [h6] at h5
      filter_upwards [b4.eventually hc, b4.eventually b2] with z h1 h2
      rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul] at h2
      rw [ht, hFs, h1, h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  have h0 : F 0 ∈ R (E 0) := by
    have e1 : E 0 = e := by show mr cs _ e = e; rw [Complex.ofReal_zero, zero_mul, mul_zero, mr_zero]
    have e2 : F 0 = f := funext fun z => by show _ * f _ = _; simp
    rw [e1, e2]; exact hf
  exact (loc.apply_eq_of_preconnectedSpace θ 0).mpr h0

theorem mo_ap (s : ℂ) (e : Reg cs) : mo cs s (oc cs e) = oc cs (mr cs s e) := rfl

theorem mo_add (s t : ℂ) (x : Orb cs) : mo cs (s + t) x = mo cs s (mo cs t x) := by
  obtain ⟨e, rfl⟩ := oc_surj cs x
  rw [mo_ap, mo_ap, mo_ap, mr_add]

theorem mo_zero (x : Orb cs) : mo cs 0 x = x := by
  obtain ⟨e, rfl⟩ := oc_surj cs x
  rw [mo_ap, mr_zero]

/-- **flat germ with real frames** at `w`: `Γ` is continuous at `w` and for each lift `e` of `Γ w` there is a frame with all coordinates in `R e` -/
def Fg (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (Γ : (B → ℂ) → Orb cs) (w : B → ℂ) : Prop :=
  ContinuousAt Γ w ∧ ∀ e, Γ w = oc cs e → ∃ g, TFramem cs χ m Γ w e g ∧ ∀ i, (fun z => g z i) ∈ R e

variable {Γ Γ' : (B → ℂ) → Orb cs} {w : B → ℂ}

theorem fg_congr (h : Γ =ᶠ[𝓝 w] Γ') (hf : Fg cs χ m R Γ w) : Fg cs χ m R Γ' w := by
  refine ⟨hf.1.congr h, fun e he => ?_⟩
  obtain ⟨g, ⟨h1, h2, h3⟩, h4⟩ := hf.2 e (h.self_of_nhds.trans he)
  refine ⟨g, ⟨he, h2, ?_⟩, h4⟩
  filter_upwards [h3, (continuous_fst.tendsto (w, e)).eventually h] with q h4 h5 h6
  exact h4 (h5.trans h6)

/-- homogeneity -/
theorem fg_hom (hf : Fg cs χ m R Γ w) : ∀ᶠ t : ℝ in 𝓝 0, Γ (Complex.exp ((t : ℂ) * Complex.I) • w) = mo cs (lamm χ m * ((t : ℂ) * Complex.I)) (Γ w) := by
  obtain ⟨e, he⟩ := oc_surj cs (Γ w)
  obtain ⟨g, hg, -⟩ := hf.2 e he.symm
  obtain ⟨H, hH1, hH2⟩ := frame_inv hg.2.1
  have hS : ∀ᶠ e' in 𝓝 e, rv cs e' ∈ H.source := ev_iff.2 (H.open_source.mem_nhds hH1)
  obtain ⟨e0, -⟩ := near_right hg hf.1
  have h3 : Tendsto (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) • w) (𝓝 0) (𝓝 w) := by
    have : Continuous fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) • w := by fun_prop
    simpa using this.tendsto 0
  have h4 : Tendsto (fun t : ℝ => mr cs (lamm χ m * ((t : ℂ) * Complex.I)) e) (𝓝 0) (𝓝 e) := by
    have : Continuous fun t : ℝ => mr cs (lamm χ m * ((t : ℂ) * Complex.I)) e :=
      (mr_cont (cs := cs)).comp ((by fun_prop : Continuous fun t : ℝ => lamm χ m * ((t : ℂ) * Complex.I)).prodMk continuous_const)
    have h5 := this.tendsto 0
    rwa [Complex.ofReal_zero, zero_mul, mul_zero, mr_zero] at h5
  have h5 : ∀ᶠ t : ℝ in 𝓝 0, g (Complex.exp (lamm χ m * ((t : ℂ) * Complex.I)) • vc cs e.1) = Complex.exp ((t : ℂ) * Complex.I) • g (vc cs e.1) :=
    ((Continuous.prodMk_left (vc cs e.1)).tendsto (0 : ℝ)).eventually (eulerU hg.2.1.1)
  filter_upwards [h3.eventually (near_lift hg hf.1 hS), h4.eventually hS, h5] with t ⟨e', a1, a2, a3⟩ a4 a5
  have : e' = mr cs (lamm χ m * ((t : ℂ) * Complex.I)) e := rv_emb.injective (H.injOn a1 a4 (by
    rw [hH2, hH2, a3]
    show _ = g (vc cs (mr cs _ e).1)
    rw [vc_mr, a5]; exact congrArg _ e0.symm))
  rw [← a2, this, ← he, mo_ap]

/-- a real linear change of the coordinates -/
theorem fg_lin (hR : IsRealFormm cs χ m R) {N K : Matrix B B ℝ} (h1 : N * K = 1) (h2 : K * N = 1) (hf : Fg cs χ m R Γ ((N.map ((↑) : ℝ → ℂ)).mulVec w)) :
    Fg cs χ m R (fun w => Γ ((N.map ((↑) : ℝ → ℂ)).mulVec w)) w := by
  have mc : ∀ N : Matrix B B ℝ, Continuous fun w : B → ℂ => (N.map ((↑) : ℝ → ℂ)).mulVec w := fun N => (Matrix.mulVecLin (N.map ((↑) : ℝ → ℂ))).continuous_of_finiteDimensional
  have i1 : ∀ v : B → ℂ, (K.map ((↑) : ℝ → ℂ)).mulVec ((N.map ((↑) : ℝ → ℂ)).mulVec v) = v := fun v => by rw [Matrix.mulVec_mulVec, ← map_mulc, h2]; simp
  have i2 : ∀ v : B → ℂ, (N.map ((↑) : ℝ → ℂ)).mulVec ((K.map ((↑) : ℝ → ℂ)).mulVec v) = v := fun v => by rw [Matrix.mulVec_mulVec, ← map_mulc, h1]; simp
  let L : (B → ℂ) ≃ₗ[ℂ] (B → ℂ) := { Matrix.mulVecLin (K.map ((↑) : ℝ → ℂ)) with invFun := (N.map ((↑) : ℝ → ℂ)).mulVec, left_inv := i2, right_inv := i1 }
  have hL : ∀ v, L v = (K.map ((↑) : ℝ → ℂ)).mulVec v := fun v => rfl
  refine ⟨ContinuousAt.comp (g := Γ) (f := fun w => (N.map ((↑) : ℝ → ℂ)).mulVec w) hf.1 (mc N).continuousAt, fun e he => ?_⟩
  obtain ⟨g, ⟨g1, g2, g3⟩, g4⟩ := hf.2 e he
  refine ⟨fun z => (K.map ((↑) : ℝ → ℂ)).mulVec (g z), ⟨he, ?_, ?_⟩, fun i => rf_comb hR g4 K i⟩
  · have := frame_scale (e := e) (s := 0) (by simp) g2 L
    simpa only [Complex.exp_zero, one_smul, hL] using this
  · have hc : Continuous fun p : (B → ℂ) × Reg cs => ((N.map ((↑) : ℝ → ℂ)).mulVec p.1, p.2) := ((mc N).comp continuous_fst).prodMk continuous_snd
    filter_upwards [(hc.tendsto (w, e)).eventually g3] with p h3 h4
    rw [h3 h4]; exact i1 _

/-- the rotated germ -/
theorem fg_rot (hR : IsRealFormm cs χ m R) (θ : ℝ) (hf : Fg cs χ m R Γ (Complex.exp (-((θ : ℂ) * Complex.I)) • w)) :
    Fg cs χ m R (fun w => mo cs (lamm χ m * ((θ : ℂ) * Complex.I)) (Γ (Complex.exp (-((θ : ℂ) * Complex.I)) • w))) w := by
  set s := lamm χ m * ((θ : ℂ) * Complex.I) with hs
  have c0 : Continuous fun w : B → ℂ => Complex.exp (-((θ : ℂ) * Complex.I)) • w := continuous_const_smul _
  have back : ∀ {x : Orb cs} {e : Reg cs}, mo cs s x = oc cs e → x = oc cs (mr cs (-s) e) := fun {x e} h => by
    rw [← mo_ap, ← h, ← mo_add, neg_add_cancel, mo_zero]
  refine ⟨((mo_cont cs).comp (Continuous.prodMk_right s)).continuousAt.comp (ContinuousAt.comp (g := Γ) (f := fun w => Complex.exp (-((θ : ℂ) * Complex.I)) • w) hf.1 c0.continuousAt), fun e he => ?_⟩
  obtain ⟨g, ⟨g1, g2, g3⟩, g4⟩ := hf.2 _ (back he)
  refine ⟨fun z => Complex.exp ((θ : ℂ) * Complex.I) • g (Complex.exp (-s) • z), ⟨he, ?_, ?_⟩, fun i => ?_⟩
  · exact frame_scale (vc_mr (-s) e) g2 (LinearEquiv.smulOfNeZero ℂ (B → ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) (Complex.exp_ne_zero _))
  · have hc : Continuous fun p : (B → ℂ) × Reg cs => (Complex.exp (-((θ : ℂ) * Complex.I)) • p.1, mr cs (-s) p.2) := (c0.comp continuous_fst).prodMk ((mr_cont (cs := cs)).comp (continuous_const.prodMk continuous_snd))
    filter_upwards [(hc.tendsto (w, e)).eventually g3] with p h3 h4
    have h5 := h3 (back h4)
    rw [vc_mr] at h5
    show Complex.exp _ • g (Complex.exp (-s) • vc cs p.2.1) = p.1
    rw [h5, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
  · have h5 := real_rot hR (g4 i) θ
    rw [← hs, ← mr_add, add_neg_cancel, mr_zero] at h5
    exact h5

/-- the identity theorem -/
theorem fg_uniq (hM : IsIrreducible M) {N : Set (B → ℂ)} (hN : IsOpen N) (hc : IsPreconnected N) (h : ∀ w ∈ N, Fg cs χ m R Γ w) (h' : ∀ w ∈ N, Fg cs χ m R Γ' w) (hw : w ∈ N) (he : Γ =ᶠ[𝓝 w] Γ') : Set.EqOn Γ Γ' N :=
  ORTHM.uniq_cont hM hN hc (fun w hw => (h w hw).1.continuousWithinAt) (fun w hw => (h' w hw).1.continuousWithinAt) (fun w hw e he => ((h w hw).2 e he).imp fun _ h => h.1)
    (fun w hw e he => ((h' w hw).2 e he).imp fun _ h => h.1) hw he

theorem cx_ro (θ : ℝ) (p : (B → ℝ) × (B → ℝ)) : cxH (ro θ p) = Complex.exp ((θ : ℂ) * Complex.I) • cxH p := by
  funext i
  show (((Real.cos θ • p.1 - Real.sin θ • p.2) i : ℝ) : ℂ) + (((Real.sin θ • p.1 + Real.cos θ • p.2) i : ℝ) : ℂ) * Complex.I = _ * ((p.1 i : ℂ) + (p.2 i : ℂ) * Complex.I)
  rw [Complex.exp_mul_I]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  linear_combination (-(Complex.sin (θ : ℂ)) * (p.2 i : ℂ)) * Complex.I_mul_I

/-- **the flat structure of the solutions of level `m`**, with frames in the real form `R` -/
noncomputable def FSm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (hM : IsIrreducible M) (R : Reg cs → Set ((B → ℂ) → ℂ)) (hR : IsRealFormm cs χ m R) : FS (B → ℝ) (Orb cs) where
  Fl Φ p := Fg cs χ m R (fun w => Φ (cxH.symm w)) (cxH p)
  rot θ := mo cs (lamm χ m * ((θ : ℂ) * Complex.I))
  congr {Φ Φ' p} h hf := fg_congr (by
    have h1 := cxH.symm.continuous.tendsto (cxH p)
    rw [Homeomorph.symm_apply_apply] at h1
    exact h1.eventually h) hf
  uniq {Φ Φ' N p} hN hc h h' hp he := fun x hx => by
    have h1 := cxH.symm.continuous.tendsto (cxH p)
    rw [Homeomorph.symm_apply_apply] at h1
    have := fg_uniq hM (N := cxH '' N) (cxH.isOpenMap _ hN) (hc.image _ cxH.continuous.continuousOn) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) (by rintro _ ⟨x, hx, rfl⟩; exact h' x hx) (Set.mem_image_of_mem _ hp) (h1.eventually he)
      (Set.mem_image_of_mem _ hx)
    simpa only [Homeomorph.symm_apply_apply] using this
  rotF {Φ p} θ hf := by
    have e : ∀ w : B → ℂ, ro (-θ) (cxH.symm w) = cxH.symm (Complex.exp (-((θ : ℂ) * Complex.I)) • w) := fun w => by
      rw [Homeomorph.eq_symm_apply, cx_ro, Homeomorph.apply_symm_apply]; push_cast; rw [neg_mul]
    have h1 : Fg cs χ m R (fun w => Φ (cxH.symm w)) (Complex.exp (-((θ : ℂ) * Complex.I)) • cxH p) := by
      have := e (cxH p)
      rw [Homeomorph.symm_apply_apply] at this
      rw [this, Homeomorph.apply_symm_apply] at hf; exact hf
    have h2 := fg_rot hR θ h1
    simp only [e]; exact h2
  hom {Φ p} hf := by
    filter_upwards [fg_hom hf] with t ht
    rw [← cx_ro, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply] at ht
    exact ht
  rot0 o := by rw [Complex.ofReal_zero, zero_mul, mul_zero, mo_zero]
  rotA s t o := by rw [← mo_add]; congr 1; push_cast; ring

theorem fsm_cts (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) {Φ : (B → ℝ) × (B → ℝ) → Orb cs} {p} (h : (FSm cs χ m hM R hR).Fl Φ p) : ContinuousAt Φ p := by
  have h1 : ContinuousAt (fun x => (fun w => Φ (cxH.symm w)) (cxH x)) p := ContinuousAt.comp (g := fun w => Φ (cxH.symm w)) h.1 cxH.continuous.continuousAt
  simpa only [Homeomorph.symm_apply_apply] using h1

end Sol

end GLUEM

namespace GLUEM

open FLATCHARTS Filter Topology

section Glob

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

variable {K O : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [TopologicalSpace O] [T2Space O] {S : FS K O}

variable {tb : Finset X → (X → ℝ) → (X → ℝ) → O}

variable (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i)

/-- `Φ z` is the value of the tube at `z`, for the points with a full first part -/
def Ful (P : PM X E) (tb : Finset X → (X → ℝ) → (X → ℝ) → O) (Φ : E → O) (z : E) : Prop := ∀ A, z ∈ P.St A → (∀ a ∈ A, 0 < P.psi z a) → tb A (P.psi z) (P.im A z) = Φ z

omit [T2Space O] in
theorem ful_freq (z0 : E) : ∃ᶠ z in 𝓝 z0, ∃ A, z ∈ P.St A ∧ ∀ a ∈ A, 0 < P.psi z a := by
  obtain ⟨A, B, h⟩ := P.at_ex z0
  exact (full_dense h).mono fun z hz => ⟨A, ⟨B, hz.1⟩, hz.2.1⟩

/-- two continuous maps with the values of the tubes are equal -/
theorem ful_uniq {Φ Φ' : E → O} {z : E} (h : ContinuousAt Φ z) (h' : ContinuousAt Φ' z) (k : ∀ᶠ z' in 𝓝 z, Ful P tb Φ z') (k' : ∀ᶠ z' in 𝓝 z, Ful P tb Φ' z') : Φ z = Φ' z :=
  tendsto_nhds_unique_of_frequently_eq h.tendsto h'.tendsto (((ful_freq (P := P) z).and_eventually (k.and k')).mono fun z' ⟨⟨A, h1, h2⟩, h3, h4⟩ => (h3 A h1 h2).symm.trans (h4 A h1 h2))

include c1 c2 in
/-- **THE GLUING**: one map `G` with the values of all tubes, and near each point off the mirrors it is a flat map of the chart -/
theorem glob_ex [Nonempty O] (hoff : OffA P) (hop : IsOpen {z | P.Off z}) (cts : ∀ {Φ : K × K → O} {w}, S.Fl Φ w → ContinuousAt Φ w) (T : TB P S tb) (hJ : ∀ A ∈ P.F, Nonempty ((A → ℝ) ≃ₗ[ℝ] K)) :
    ∃ G : E → O, (∀ z, P.Off z → Ful P tb G z) ∧ (∀ z z', ¬ P.Off z → ¬ P.Off z' → G z = G z') ∧
      ∀ z0, P.Off z0 → ∀ A0 B0 (h : P.At z0 A0 B0) (J : (A0 → ℝ) ≃ₗ[ℝ] K), ∃ Ψ : K × K → O, (∀ᶠ w in 𝓝 (be h.1 J z0), S.Fl Ψ w) ∧ ∀ᶠ z in 𝓝 z0, G z = Ψ (be h.1 J z) := by
  classical
  have key : ∀ z0, P.Off z0 → ∃ Φ : E → O, ∀ᶠ z in 𝓝 z0, ContinuousAt Φ z ∧ Ful P tb Φ z := fun z0 h0 => by
    obtain ⟨A0, B0, h⟩ := P.at_ex z0
    obtain ⟨J⟩ := hJ A0 (P.lkF h.1).1
    obtain ⟨Ψ, h1, h2⟩ := local_glue c1 c2 T h0 h J
    refine ⟨fun z => Ψ (be h.1 J z), ?_⟩
    filter_upwards [((be_cont c1 c2 h.1 J).tendsto z0).eventually h1, h2] with z h3 h4
    exact ⟨ContinuousAt.comp (g := Ψ) (cts h3) (be_cont c1 c2 h.1 J).continuousAt, h4⟩
  choose Φ hΦ using key
  let G : E → O := fun z => if h : P.Off z then Φ z h z else Classical.arbitrary O
  have hG : ∀ z (h : P.Off z), G z = Φ z h z := fun z h => dif_pos h
  have main : ∀ z0, P.Off z0 → ∀ Φ' : E → O, (∀ᶠ z in 𝓝 z0, ContinuousAt Φ' z ∧ Ful P tb Φ' z) → ∀ᶠ z in 𝓝 z0, G z = Φ' z := fun z0 h0 Φ' h => by
    filter_upwards [h.eventually_nhds, hop.mem_nhds h0] with z h1 h2
    rw [hG z h2]
    exact ful_uniq (hΦ z h2).self_of_nhds.1 h1.self_of_nhds.1 ((hΦ z h2).mono fun _ h => h.2) (h1.mono fun _ h => h.2)
  refine ⟨G, fun z h A h1 h2 => ?_, fun z z' h h' => by simp only [G]; rw [dif_neg h, dif_neg h'], fun z0 h0 A0 B0 h J => ?_⟩
  · rw [hG z h]; exact (hΦ z h).self_of_nhds.2 A h1 h2
  · obtain ⟨Ψ, h1, h2⟩ := local_glue c1 c2 T h0 h J
    refine ⟨Ψ, h1, main z0 h0 (fun z => Ψ (be h.1 J z)) ?_⟩
    filter_upwards [((be_cont c1 c2 h.1 J).tendsto z0).eventually h1, h2] with z h3 h4
    exact ⟨ContinuousAt.comp (g := Ψ) (cts h3) (be_cont c1 c2 h.1 J).continuousAt, h4⟩

/-- **the glued map does not see a symmetry of the tubes** -/
theorem glob_inv {G : E → O} (hop : IsOpen {z | P.Off z}) (g1 : ∀ z, P.Off z → Ful P tb G z) (g2 : ∀ z z', ¬ P.Off z → ¬ P.Off z' → G z = G z') (g3 : ∀ z, P.Off z → ContinuousAt G z)
    {σ : E → E} (hσ : Continuous σ) (ho : ∀ z, P.Off (σ z) ↔ P.Off z)
    (hs : ∀ z A, z ∈ P.St A → (∀ a ∈ A, 0 < P.psi z a) → ∃ A', σ z ∈ P.St A' ∧ (∀ a ∈ A', 0 < P.psi (σ z) a) ∧ tb A' (P.psi (σ z)) (P.im A' (σ z)) = tb A (P.psi z) (P.im A z)) (z : E) : G (σ z) = G z := by
  by_cases h : P.Off z
  · refine tendsto_nhds_unique_of_frequently_eq ((g3 _ ((ho z).2 h)).tendsto.comp (hσ.tendsto z)) (g3 z h).tendsto (((ful_freq (P := P) z).and_eventually (hop.mem_nhds h)).mono fun z' ⟨⟨A, h1, h2⟩, h3⟩ => ?_)
    obtain ⟨A', h4, h5, h6⟩ := hs z' A h1 h2
    show G (σ z') = G z'
    rw [← g1 (σ z') ((ho z').2 h3) A' h4 h5, h6, g1 z' h3 A h1 h2]
  · exact g2 _ _ (fun h' => h ((ho z).1 h')) h

end Glob

end GLUEM

namespace GLUEM

open F1 F16 FUSSPL VIII11M FLATCHARTS Filter Topology

section Br

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C C' : Set (ℤ × B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {b b' : ℤ × B} {c₀ : ℤ × B → ℝ}

include hM hst hm2 in
/-- **a wall of clusters gives a wall of facets that is one step of the model** -/
theorem wall_stp (S : Finset Cl) (hA : Fct χ st m C y f (S : Set Cl)) (h : TUBE.WallC χ st m C C' b b' c₀) :
    ∃ (S₁ : Finset Cl) (v' : Cl) (c : Cl → ℝ), TUBE.WallF χ st m (S : Set Cl) (S₁ : Set Cl) (cl χ st m b (y b)) v' c ∧ Stp (MP hM χ hm2 hst) S (cl χ st m b (y b)) S₁ v' c ∧ S₁ ∈ (MP hM χ hm2 hst).F := by
  have hm : 1 ≤ m := by omega
  have hL := two_h hM χ hm2
  have ho := ord_pos hM χ
  have hlo := h.nx.lo
  have hhi := h.nx.hi
  let g : (ℤ × B) →₀ ℝ := Finsupp.onFinset (Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1) (fun e => if e ∈ Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1 then c₀ e else 0) fun e he => by
    by_contra hn; exact he (if_neg hn)
  have g1 : ∀ e ∈ Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1, g e = c₀ e := fun e he => if_pos he
  have g2 : g.support ⊆ Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1 := Finsupp.support_onFinset_subset
  have gs : ∀ F : ℤ × B → V, (g.sum fun e r => r • F e) = ∑ e ∈ Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1, c₀ e • F e := fun F => by
    refine (Finsupp.sum_of_support_subset g g2 (fun e r => r • F e) fun i _ => zero_smul ℝ _).trans ?_
    exact Finset.sum_congr rfl fun e he => by rw [g1 e he]
  have hn : FIVEFLIPS.IsNext χ st m (FIVEFLIPS.Rem χ st m C b) b b' 1 g := by
    refine ⟨(FIVEFLIPS.cpl_iff hM χ hm hst _ _).2 ⟨h.nx.pl, h.nx.cl⟩, (FIVEFLIPS.cpl_iff hM χ hm hst _ _).2 ⟨h.nx.pl', h.nx.cl'⟩, hlo, hhi, one_pos, fun e he => ?_, ?_, by rw [h.nx.brk]; norm_num⟩
    · have h1 := g2 he
      refine ⟨((mem_Wn χ).1 h1).1, h.bt e h1 ?_⟩
      rw [← g1 e h1]; exact Finsupp.mem_support_iff.1 he
    · rw [gs, ← h.dr, one_smul]; abel
  obtain ⟨y₁, f₁, S₁, k1, k2, k3, k4⟩ := stp hM χ hm2 hst S hA h.mem hn
  rw [← h.eq] at k1
  obtain ⟨h1, h2, h3, h4, h5⟩ := TUBE.wc_facts hM χ hm hst h
  have hw : ∀ e ∈ Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1, y e = ρ cs (f b.1) (lv χ e) := fun e he => by
    have k := (mem_Wn χ).1 he
    exact hA.el b.1 e ((mem_Wn χ).2 ⟨k.1.1, k.2⟩)
  have hyb : y b = ρ cs (f b.1) (lv χ b) := hA.el b.1 b ((mem_Wn χ).2 ⟨h.mem, le_rfl, by omega⟩)
  have hyb' : y₁ b' = ρ cs (f b.1) (lv χ b') := by
    have e1 : (∑ e ∈ g.support, g e • y e) = ∑ e ∈ Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1, c₀ e • y e := gs y
    rw [k4, e1, Finset.sum_congr rfl fun e he => by rw [hw e he, ← map_smul], ← map_sum, ← h.lr, hyb, ← map_sub, add_sub_cancel_left]
  have he : f₁ b.1 = f b.1 := by
    refine el_uniq χ hM hm hst h1 b.1 fun a ha => ?_
    rw [← k1.el b.1 a ha]
    obtain ⟨a1, a2, a3⟩ := (mem_Wn χ).1 ha
    by_cases h7 : SL χ st m b' a
    · have := SL_win hM χ h7 (by omega) (by omega)
      rw [← this]; exact hyb'
    · have h8 : a ∈ FIVEFLIPS.Rem χ st m C b := by rw [← h3]; exact ⟨a1, h7⟩
      rw [k2 a h8]; exact hw a ((mem_Wn χ).2 ⟨h8, a2, a3⟩)
  obtain ⟨c, hc, hd⟩ := TUBE.wd_core hM χ hm hst h hA k1 he
  refine ⟨S₁, _, c, hc, ?_⟩
  obtain ⟨t1, t2, t3, t4⟩ := k3
  have hce : ∀ e ∈ S.erase (cl χ st m b (y b)), cfe χ st m y g e = c e := fun e he => by
    obtain ⟨x1, x2⟩ := Finset.mem_erase.1 he
    obtain ⟨a, ha, rfl⟩ := (hA.vec _).1 (Finset.mem_coe.2 x2)
    have x3 : a ∈ FIVEFLIPS.Rem χ st m C b := ⟨ha, fun h9 => x1 ((vx_iff hM χ hst hA h.mem).2 h9).symm⟩
    obtain ⟨k, hk⟩ := win_ex hM χ (st := st) (m := m) b.1 a
    have x4 : shk χ st m k a ∈ FIVEFLIPS.Rem χ st m C b := (FIVEFLIPS.rem_pc hM χ hst hA.clu.1 b).sh a x3 k
    have x5 : shk χ st m k a ∈ Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1 := (mem_Wn χ).2 ⟨x4, hk⟩
    rw [← FIVEFLIPS.vtx_lift hM χ hst hA ha k, hd.hc _ x4, cfe_win hM χ hst hA x4.1 hk.1 (by omega) fun x hx => ?_, g1 _ x5]
    have x6 := (mem_Wn χ).1 (g2 hx)
    exact ⟨x6.1.1, x6.2.1, by omega⟩
  refine ⟨⟨t1, t2, t3, fun D hD hr => ?_⟩, (mem_Fs hM χ hm hst).2 ((TUBE.over_fcs hM χ hm hst).1 ⟨_, (TUBE.over_iff hM χ hm hst).2 ⟨_, _, k1⟩⟩)⟩
  obtain ⟨r1, r2⟩ := t4 D hD hr
  exact ⟨r1, fun d hd => (r2 d hd).trans (by rw [Finset.sum_congr rfl fun e he => by rw [hce e he]])⟩

include hM hst hm2 in
/-- `Off` in the model is "on no mirror" -/
theorem off_iff (z : V × V) : (MP hM χ hm2 hst).Off z ↔ ¬ OnMir cs z := by
  have F := flat3 hM χ hm2 hst
  constructor
  · intro h h1
    obtain ⟨S, h2, a, ha, h3, h4⟩ := (F.2.2.2.2.1 z).1 h1
    rw [Stc_eq hM χ hm2 hst] at h2
    obtain ⟨D, hD⟩ := h2
    rw [QU_im hM χ hm2 hst] at h4
    exact (h S D hD).1 a ha h3 h4
  · intro h S D hD
    refine ⟨fun a ha h1 h2 => h ((F.2.2.2.2.1 z).2 ⟨S, ?_, a, ha, h1, ?_⟩), fun a ha h1 h2 => h ((F.2.2.2.2.2 z).2 ⟨D, ?_, a, ha, h1, ?_⟩)⟩
    · rw [Stc_eq hM χ hm2 hst]; exact ⟨D, hD⟩
    · rw [QU_im hM χ hm2 hst]; exact h2
    · rw [Std_eq hM χ hm2 hst]; exact ⟨S, (PM.At_dual _).2 hD⟩
    · rw [QL_re hM χ hm2 hst]; exact h2

include hM hst hm2 in
theorem offA_MP : OffA (MP hM χ hm2 hst) := fun z h => (off_iff hM χ hm2 hst z).2 fun h1 => by
  obtain ⟨S, h2, a, ha, h3, h4⟩ := ((flat3 hM χ hm2 hst).2.2.2.2.1 z).1 h1
  rw [Stc_eq hM χ hm2 hst] at h2
  obtain ⟨D, hD⟩ := h2
  rw [QU_im hM χ hm2 hst] at h4
  exact h S D hD a ha h3 h4

theorem rho_cont (w : W) : Continuous (ρ cs w : V → V) := LinearMap.continuous_of_finiteDimensional _

/-- the points on the mirrors are a closed set -/
theorem mir_closed : IsClosed {z : V × V | OnMir cs z} := by
  have : {z : V × V | OnMir cs z} = ⋃ w : {w : W // IsRf cs w}, {z : V × V | ρ cs w.1 z.1 = z.1 ∧ ρ cs w.1 z.2 = z.2} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨w, h, h'⟩ => ⟨⟨w, h⟩, h'⟩, fun ⟨w, h'⟩ => ⟨w.1, w.2, h'⟩⟩
  rw [this]
  exact isClosed_iUnion_of_finite fun w => (isClosed_eq ((rho_cont w.1).comp continuous_fst) continuous_fst).inter (isClosed_eq ((rho_cont w.1).comp continuous_snd) continuous_snd)

theorem wL_cont (w : W) : Continuous (FUSSRAY.wL cs w : V × V → V × V) := LinearMap.continuous_of_finiteDimensional _

theorem mir_W (w : W) (z : V × V) : OnMir cs (FUSSRAY.wL cs w z) ↔ OnMir cs z := by
  have key : ∀ (w : W) (z : V × V), OnMir cs z → OnMir cs (FUSSRAY.wL cs w z) := by
    rintro w z ⟨r, ⟨g, i, h0⟩, h1, h2⟩
    have hh : ∀ x : V, ρ cs r x = x → ρ cs (w * r * w⁻¹) (ρ cs w x) = ρ cs w x := fun x hx => by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Module.End.mul_apply, hx]
    exact ⟨w * r * w⁻¹, ⟨w * g, i, by rw [h0]; group⟩, hh _ h1, hh _ h2⟩
  refine ⟨fun h => ?_, key w z⟩
  have h1 := key w⁻¹ _ h
  have h2 : FUSSRAY.wL cs w⁻¹ (FUSSRAY.wL cs w z) = z := by
    refine Prod.ext ?_ ?_
    · show ρ cs w⁻¹ (ρ cs w z.1) = z.1; rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    · show ρ cs w⁻¹ (ρ cs w z.2) = z.2; rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  rwa [h2] at h1

end Br

end GLUEM

namespace GLUEM

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS

open HREALM (IsRealFormm)

open ORTHM (TFramem)

open Filter Topology

section Br

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRealFormm cs χ m R)

variable {G : Set (Set ((ℤ × B) × (B →₀ ℝ))) → (Set ((ℤ × B) × (B →₀ ℝ)) → ℂ) → Orb cs}

/-- the map of the facet `S` at the coordinates `u + i v` -/
noncomputable def tbm (G : Set (Set ((ℤ × B) × (B →₀ ℝ))) → (Set ((ℤ × B) × (B →₀ ℝ)) → ℂ) → Orb cs) (S : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (u v : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ) : Orb cs :=
  G (S : Set Cl) fun x => (u x : ℂ) + (v x : ℂ) * Complex.I

include hM hst hm2 in
theorem enum_ex {S : Finset Cl} (hS : S ∈ (MP hM χ hm2 hst).F) : Nonempty (B ≃ S) := ⟨(Fintype.equivOfCardEq (by rw [Fintype.card_coe]; exact ((MP hM χ hm2 hst).cd hS).symm))⟩

theorem rot_of {x y : Orb cs} (h : TUBE.RotM cs χ m x y) : y = mo cs (lamm χ m * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) x := by
  obtain ⟨e, e', rfl, rfl, h⟩ := h
  have k : lamm χ m * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = ((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I := by
    unfold lamm
    have := dne χ m
    push_cast
    field_simp
  rw [mo_ap]
  congr 1
  apply Subtype.ext
  rw [h, k]
  show _ = mv cs _ e.1
  generalize Real.pi / ((m : ℝ) * χ.order + 2) = r
  unfold mv
  have h1 : ((r : ℂ) * Complex.I).re = 0 := by simp
  have h2 : ((r : ℂ) * Complex.I).im = r := by simp
  rw [h1, h2, Real.exp_zero, one_smul]

include hM hst hm2 in
theorem tb_MP (hG : TUBE.FamF χ st m (TUBE.RotM cs χ m) (fun Φ => IsTubem cs χ m R Φ (RH B)) (Fcs χ st m) G) : TB (MP hM χ hm2 hst) (FSm cs χ m hM R hR) (tbm G) := by
  have hm : 1 ≤ m := by omega
  have hmem : ∀ {S : Finset Cl}, S ∈ (MP hM χ hm2 hst).F → (S : Set Cl) ∈ Fcs χ st m := fun h => (mem_Fs hM χ hm hst).1 h
  have hen : ∀ {S : Finset Cl}, S ∈ (MP hM χ hm2 hst).F → ∃ (e : B ≃ S) (Φ : (B → ℂ) → Orb cs), IsTubem cs χ m R Φ (RH B) ∧ ∀ q, (∀ a ∈ (S : Set Cl), 0 < (q a).re) → G S q = Φ fun i => q (e i) := fun {S} hS => by
    obtain ⟨e⟩ := enum_ex hM χ hm2 hst hS
    obtain ⟨Φ, h1, h2⟩ := hG.tube S (hmem hS) (fun i => (e i : Cl)) (Subtype.val_injective.comp e.injective) (by
      ext x; constructor
      · rintro ⟨i, rfl⟩; exact Finset.mem_coe.2 (e i).2
      · intro hx; exact ⟨e.symm ⟨x, Finset.mem_coe.1 hx⟩, by simp⟩)
    exact ⟨e, Φ, h1, h2⟩
  have rr : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I).re = x := fun x y => by simp
  have ri : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I).im = y := fun x y => by simp
  refine ⟨fun S hS u v u' v' h0 h => ?_, fun S hS L hL w hw => ?_, fun S hS a ha => ?_⟩
  · obtain ⟨e, Φ, h1, h2⟩ := hen hS
    unfold tbm
    rw [h2 (fun x => (u x : ℂ) + (v x : ℂ) * Complex.I) fun a ha => by rw [rr]; exact h0 a (Finset.mem_coe.1 ha),
      h2 (fun x => (u' x : ℂ) + (v' x : ℂ) * Complex.I) fun a ha => by rw [rr, (h a (Finset.mem_coe.1 ha)).1]; exact h0 a (Finset.mem_coe.1 ha)]
    exact congrArg Φ (funext fun i => by rw [(h _ (e i).2).1, (h _ (e i).2).2])
  · obtain ⟨e, Φ, h1, h2⟩ := hen hS
    let Lv : (B → ℝ) →ₗ[ℝ] (B → ℝ) := LinearMap.pi fun i => (LinearMap.proj (e i : Cl) : (Cl → ℝ) →ₗ[ℝ] ℝ) ∘ₗ L
    have hLv : ∀ x i, Lv x i = L x (e i) := fun x i => rfl
    have hbi : Function.Bijective Lv := by
      constructor
      · intro x x' h
        refine hL.1 (funext fun a => ?_)
        have := congrFun h (e.symm a)
        rw [hLv, hLv, Equiv.apply_symm_apply] at this; exact this
      · intro t
        obtain ⟨x, hx⟩ := hL.2 fun a => t (e.symm a)
        refine ⟨x, funext fun i => ?_⟩
        rw [hLv]
        have := congrFun hx (e i); simpa [rs] using this
    let E := LinearEquiv.ofBijective Lv hbi
    let N := LinearMap.toMatrix' Lv
    let K := LinearMap.toMatrix' (E.symm : (B → ℝ) →ₗ[ℝ] (B → ℝ))
    have n1 : N * K = 1 := by
      rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]; congr 1
      exact LinearMap.ext fun x => E.apply_symm_apply x
    have n2 : K * N = 1 := by
      rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]; congr 1
      exact LinearMap.ext fun x => E.symm_apply_apply x
    have hN : ∀ p : (B → ℝ) × (B → ℝ), (N.map ((↑) : ℝ → ℂ)).mulVec (cxH p) = fun i => (L p.1 (e i) : ℂ) + (L p.2 (e i) : ℂ) * Complex.I := fun p => by
      show (N.map ((↑) : ℝ → ℂ)).mulVec (cx p.1 p.2) = _
      rw [cx_mul, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]; rfl
    have hO : IsOpen (RH B) := by
      have : RH B = ⋂ j, {w : B → ℂ | 0 < (w j).re} := by ext w; simp [RH]
      rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply j))
    have hin : ∀ p ∈ TR S L, (N.map ((↑) : ℝ → ℂ)).mulVec (cxH p) ∈ RH B := fun p hp i => by rw [hN]; show 0 < ((L p.1 (e i) : ℂ) + (L p.2 (e i) : ℂ) * Complex.I).re; rw [rr]; exact hp _ (e i).2
    have h3 : Fg cs χ m R Φ ((N.map ((↑) : ℝ → ℂ)).mulVec (cxH w)) := ⟨h1.1.continuousAt (hO.mem_nhds (hin w hw)), h1.2 _ (hin w hw)⟩
    have h4 := fg_lin hR n1 n2 h3
    show Fg cs χ m R (fun w' => FA (tbm G S) L (cxH.symm w')) (cxH w)
    refine fg_congr ?_ h4
    have h5 : ∀ᶠ w' in 𝓝 (cxH w), cxH.symm w' ∈ TR S L := cxH.symm.continuous.continuousAt.eventually (by rw [Homeomorph.symm_apply_apply]; exact TR_open.mem_nhds hw)
    filter_upwards [h5] with w' h6
    unfold FA tbm
    rw [h2 _ fun a ha => by rw [rr]; exact h6 a (Finset.mem_coe.1 ha)]
    have := hN (cxH.symm w')
    rw [Homeomorph.apply_symm_apply] at this
    rw [this]
  · obtain ⟨C, y, f, hA⟩ := fct_of hM χ hm hst hS
    obtain ⟨b, hb, rfl⟩ := (hA.vec _).1 (Finset.mem_coe.2 ha)
    obtain ⟨b', hb', -⟩ := (PERC.flips hM χ hm hst hA.clu hb).1
    obtain ⟨c₀, hc₀⟩ := TUBE.wallC_ex hM χ hm hst hA.clu hb hb'
    obtain ⟨S₁, v', c, h1, h2, hS₁⟩ := wall_stp hM χ hm2 hst S hA hc₀
    refine ⟨S₁, v', c, h2, fun u v u' w' h3 h4 h5 h6 h7 => ?_⟩
    have key := hG.fit S (hmem hS) S₁ (hmem hS₁) _ v' c h1 (fun x => (u x : ℂ) + (v x : ℂ) * Complex.I) (fun x => (u' x : ℂ) + (w' x : ℂ) * Complex.I)
      (by rw [h5.1, h5.2]; push_cast; ring) (fun e he hne => by
        obtain ⟨k1, k2⟩ := h6 e (Finset.mem_erase.2 ⟨hne, Finset.mem_coe.1 he⟩); rw [k1, k2]; push_cast; ring)
      (fun a ha => by rw [rr]; exact h3 a (Finset.mem_coe.1 ha)) (by rw [ri]; exact h4) (fun e he hne => by rw [ri]; exact h7 e (Finset.mem_erase.2 ⟨hne, Finset.mem_coe.1 he⟩))
    show tbm G S u v = mo cs _ _
    rw [show tbm G S u v = G S (fun x => (u x : ℂ) + (v x : ℂ) * Complex.I) from rfl, rot_of χ key]
    congr 2
    funext x
    show -Complex.I * ((u' x : ℂ) + (w' x : ℂ) * Complex.I) = (w' x : ℂ) + ((-u' x : ℝ) : ℂ) * Complex.I
    push_cast
    linear_combination (-(w' x : ℂ)) * Complex.I_mul_I

include hM hst hm2 in
/-- **the group moves the tubes to the tubes** -/
theorem inv_MP (hI : TUBE.InvF cs (Fcs χ st m) G) (w : W) (z : V × V) (S : Finset Cl) (hz : z ∈ (MP hM χ hm2 hst).St S) (hp : ∀ a ∈ S, 0 < (MP hM χ hm2 hst).psi z a) :
    ∃ S', FUSSRAY.wL cs w z ∈ (MP hM χ hm2 hst).St S' ∧ (∀ a ∈ S', 0 < (MP hM χ hm2 hst).psi (FUSSRAY.wL cs w z) a) ∧
      tbm G S' ((MP hM χ hm2 hst).psi (FUSSRAY.wL cs w z)) ((MP hM χ hm2 hst).im S' (FUSSRAY.wL cs w z)) = tbm G S ((MP hM χ hm2 hst).psi z) ((MP hM χ hm2 hst).im S z) := by
  have hm : 1 ≤ m := by omega
  have hS : (S : Set Cl) ∈ Fcs χ st m := by obtain ⟨D, hD⟩ := hz; exact (mem_Fs hM χ hm hst).1 ((MP hM χ hm2 hst).lkF hD.1).1
  obtain ⟨n1, n2⟩ := (flat5 hM χ hm2 hst).1 w z S (by rw [Stc_eq hM χ hm2 hst]; exact hz)
  rw [Stc_eq hM χ hm2 hst] at n1
  have key : ∀ a ∈ S, (MP hM χ hm2 hst).psi (FUSSRAY.wL cs w z) (Wa cs w a) = (MP hM χ hm2 hst).psi z a ∧ (MP hM χ hm2 hst).im (img (Wa cs w) S) (FUSSRAY.wL cs w z) (Wa cs w a) = (MP hM χ hm2 hst).im S z a := fun a ha => by
    have h1 := n2 a ha
    rw [QU_eq hM χ hm2 hst, QU_eq hM χ hm2 hst, PM.QA, PM.QA] at h1
    have h2 := congrArg Complex.re h1
    have h3 := congrArg Complex.im h1
    simp at h2 h3
    exact ⟨h2, h3⟩
  have hc : ((img (Wa cs w) S : Finset Cl) : Set Cl) = Wa cs w '' (S : Set Cl) := by rw [img_eq, Finset.coe_image]
  refine ⟨_, n1, fun a ha => ?_, ?_⟩
  · rw [img_eq] at ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
    rw [(key u hu).1]; exact hp u hu
  · unfold tbm
    rw [hc]
    refine hI S hS w _ _ (fun a ha => ?_) fun a ha => ?_
    · have := hp a (Finset.mem_coe.1 ha); simpa using this
    · rw [(key a (Finset.mem_coe.1 ha)).1, (key a (Finset.mem_coe.1 ha)).2]

end Br

end GLUEM

namespace GLUEM

open FLATCHARTS Filter Topology

section Cov

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {O : Type} [TopologicalSpace O] [T2Space O]

variable {K1 K2 : Set K} {G : E → O} {Pb : K × K → O}

variable (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i)

include c1 c2 in
/-- the map is injective near each point over the box -/
theorem inj_near (H : BXm P K1 K2 G Pb) {z0 : E} (hz0 : P.Off z0) {b0 : K × K} (hb0 : b0 ∈ K1 ×ˢ K2) (hG : G z0 = Pb b0) : ∃ U ∈ 𝓝 z0, Set.InjOn G U := by
  obtain ⟨A, B, h⟩ := P.at_ex z0
  obtain ⟨J, j0, j1, j2, j3⟩ := H.fl z0 hz0 b0 hb0 hG A B h
  obtain ⟨e, e1, e2, -⟩ := PM.flat_homeo hz0 c1 c2 h
  let Je : (A → ℝ) ≃ₗ[ℝ] K := LinearEquiv.ofBijective J j0
  have hb : ∀ z, be h.1 Je z = (J (gm h.1 (rs B (P.re B z))), J (rs A (P.im A z))) := fun z => rfl
  have h0 : be h.1 Je z0 = b0 := by rw [hb, re_gm h.1 h.2.1, j1, j2]
  have h1 : ∀ᶠ z in 𝓝 z0, be h.1 Je z ∈ K1 ×ˢ K2 := ((be_cont c1 c2 h.1 Je).tendsto z0).eventually (by rw [h0]; exact (H.o1.prod H.o2).mem_nhds hb0)
  refine ⟨{z | (z ∈ e.source ∧ G z = Pb (be h.1 Je z)) ∧ be h.1 Je z ∈ K1 ×ˢ K2}, Filter.Eventually.and (Filter.Eventually.and (e.open_source.mem_nhds e1) j3) h1, ?_⟩
  rintro z ⟨⟨k1, k2⟩, k3⟩ z' ⟨⟨l1, l2⟩, l3⟩ hh
  have h2 := H.pi k3 l3 (by rw [← k2, ← l2, hh])
  have h3 : gm h.1 (rs B (P.re B z)) = gm h.1 (rs B (P.re B z')) := j0.1 (congrArg Prod.fst h2)
  have h4 : rs A (P.im A z) = rs A (P.im A z') := j0.1 (congrArg Prod.snd h2)
  refine e.injOn k1 l1 ?_
  rw [e2, e2]
  funext a
  have h5 := congrFun h3 a
  have h6 : P.im A z a = P.im A z' a := congrFun h4 a
  rw [gm_ap, gm_ap] at h5
  unfold PM.QF
  rw [h6, ← Finset.sum_coe_sort B, ← Finset.sum_coe_sort B]
  exact congrArg (fun x : ℝ => (x : ℂ) + Complex.I * (P.im A z' a : ℂ)) h5

include c1 c2 in
/-- **the abstract covering theorem**: if each point of `O` is in the open image of a box, the map is a local homeomorphism and a covering map on the points off the mirrors -/
theorem cov_abs (hoff : OffA P) (hop : IsOpen {z | P.Off z}) (hR : RingAx P G)
    (hbox : ∀ o : O, ∃ (K1 K2 : Set K) (Pb : K × K → O), BXm P K1 K2 G Pb ∧ (∃ b0 ∈ K1 ×ˢ K2, Pb b0 = o) ∧ ∀ V ⊆ K1 ×ˢ K2, IsOpen V → IsOpen (Pb '' V)) :
    IsLocalHomeomorph (fun z : {z // P.Off z} => G z.1) ∧ IsCoveringMap (fun z : {z // P.Off z} => G z.1) := by
  have hl : IsLocalHomeomorph (fun z : {z // P.Off z} => G z.1) := by
    have hc : Continuous fun z : {z // P.Off z} => G z.1 := by
      obtain hz | ⟨⟨z, hz⟩⟩ := isEmpty_or_nonempty {z // P.Off z}
      · exact continuous_of_const fun x => (hz.false x).elim
      · obtain ⟨K1, K2, Pb, H, -⟩ := hbox (G z)
        exact continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := G) (H.gc x.1 x.2) continuous_subtype_val.continuousAt
    have ho : IsOpenMap fun z : {z // P.Off z} => G z.1 := by
      refine IsOpenMap.of_nhds_le fun z s hs => ?_
      obtain ⟨K1, K2, Pb, H, ⟨b0, hb0, hb⟩, hPo⟩ := hbox (G z.1)
      obtain ⟨F, f1, f2, f3⟩ := sec c1 c2 hoff hop H hR z.2 hb0 hb.symm
      have hbo : IsOpen (K1 ×ˢ K2) := H.o1.prod H.o2
      obtain ⟨U, hU, hUo, hzU⟩ := mem_nhds_iff.1 (mem_map.1 hs)
      obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hUo
      have h1 : IsOpen (K1 ×ˢ K2 ∩ F ⁻¹' U') := f1.isOpen_inter_preimage hbo hU'
      refine mem_of_superset ((hPo _ Set.inter_subset_left h1).mem_nhds ⟨b0, ⟨hb0, by show F b0 ∈ U'; rw [f2]; exact hzU⟩, hb⟩) ?_
      rintro _ ⟨b, ⟨k1, k2⟩, rfl⟩
      obtain ⟨k3, k4⟩ := f3 b k1
      rw [← k4]
      exact hU (show (⟨F b, k3⟩ : {z // P.Off z}) ∈ _ from k2)
    refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun z => ?_
    obtain ⟨K1, K2, Pb, H, ⟨b0, hb0, hb⟩, -⟩ := hbox (G z.1)
    obtain ⟨V, hV, hi⟩ := inj_near c1 c2 H z.2 hb0 hb.symm
    obtain ⟨U, hUV, hUo, hsU⟩ := mem_nhds_iff.1 hV
    have hU' : IsOpen (Subtype.val ⁻¹' U : Set {z // P.Off z}) := hUo.preimage continuous_subtype_val
    exact ⟨_, hU'.mem_nhds hsU, IsOpenEmbedding.of_continuous_injective_isOpenMap (hc.comp continuous_subtype_val)
      (fun a b h => Subtype.ext (Subtype.ext (hi (hUV a.2) (hUV b.2) h))) (ho.comp hU'.isOpenMap_subtype_val)⟩
  refine ⟨hl, fun o => ?_⟩
  obtain ⟨K1, K2, Pb, H, ⟨b0, hb0, hb⟩, hPo⟩ := hbox o
  have hbo : IsOpen (K1 ×ˢ K2) := H.o1.prod H.o2
  have : PreconnectedSpace (K1 ×ˢ K2 : Set (K × K)) := isPreconnected_iff_preconnectedSpace.1 (H.c1.isPreconnected.prod H.c2.isPreconnected)
  have hPe : IsOpenEmbedding fun b : (K1 ×ˢ K2 : Set (K × K)) => Pb b.1 := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuousOn_iff_continuous_domRestrict.1 H.pc) (fun b b' h => Subtype.ext (H.pi b.2 b'.2 h)) fun V hV => ?_
    have := hPo (Subtype.val '' V) (by rintro _ ⟨b, -, rfl⟩; exact b.2) (hbo.isOpenMap_subtype_val V hV)
    rwa [Set.image_image] at this
  have h7 := CLCOVER.ec hPe hl (fun s b hsb => by
    obtain ⟨F, f1, f2, f3⟩ := sec c1 c2 hoff hop H hR s.2 b.2 hsb
    exact ⟨fun b' => ⟨F b'.1, (f3 _ b'.2).1⟩, (continuousOn_iff_continuous_domRestrict.1 f1).subtype_mk _, Subtype.ext f2, fun b' => (f3 _ b'.2).2⟩) ⟨b0, hb0⟩
  rwa [show Pb b0 = o from hb] at h7

end Cov

section Quot

/-- **the quotient by a finite group**: a covering map that is constant on the orbits of a finite group gives a covering map of the orbit space -/
theorem cov_quot {S Q O : Type} [TopologicalSpace S] [TopologicalSpace Q] [TopologicalSpace O] {G : S → O} (hl : IsLocalHomeomorph G) (h : IsCoveringMap G) {π : S → Q} (hπ : IsOpenQuotientMap π) {Gq : Q → O} (hq : ∀ s, Gq (π s) = G s) :
    IsLocalHomeomorph Gq := by
  have hc : Continuous Gq := hπ.isQuotientMap.continuous_iff.2 (by rw [show Gq ∘ π = G from funext hq]; exact hl.continuous)
  have ho : IsOpenMap Gq := fun U hU => by
    have : Gq '' U = G '' (π ⁻¹' U) := by
      ext o; constructor
      · rintro ⟨q, hqU, rfl⟩; obtain ⟨s, rfl⟩ := hπ.surjective q; exact ⟨s, hqU, (hq s).symm⟩
      · rintro ⟨s, hs, rfl⟩; exact ⟨π s, hs, hq s⟩
    rw [this]; exact hl.isOpenMap _ (hU.preimage hπ.continuous)
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun q => ?_
  obtain ⟨s, rfl⟩ := hπ.surjective q
  obtain ⟨U, hU, he⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.1 hl s
  obtain ⟨V, hVU, hVo, hsV⟩ := mem_nhds_iff.1 hU
  have hV' : IsOpen (π '' V) := hπ.isOpenMap _ hVo
  refine ⟨π '' V, hV'.mem_nhds ⟨s, hsV, rfl⟩, IsOpenEmbedding.of_continuous_injective_isOpenMap (hc.comp continuous_subtype_val) ?_ (ho.comp hV'.isOpenMap_subtype_val)⟩
  rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩ hab
  have h1 : G a = G b := by rw [← hq a, ← hq b]; exact hab
  have h2 := he.injective (a₁ := ⟨a, hVU ha⟩) (a₂ := ⟨b, hVU hb⟩) h1
  exact Subtype.ext (congrArg π (congrArg Subtype.val h2))

end Quot

end GLUEM

namespace GLUEM

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsFramem TFramem frame_an frame_inv near_lift near_right)

open HREALM (IsRealFormm)

open CLMAXI (rv rv_emb ev_iff)

open FLATCHARTS (PM)

open Topology Filter

section Fr

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

/-- the coefficients of a combination of a frame are unique -/
theorem frame_uniq {g : (B → ℂ) → B → ℂ} {e : Reg cs} (h : IsFramem cs χ m g e) {c d : B → ℂ} (hcd : ∀ᶠ z in 𝓝 (vc cs e.1), ∑ i, c i * g z i = ∑ i, d i * g z i) : c = d := by
  obtain ⟨E, hE⟩ := h.2
  have h1 : ∀ c : B → ℂ, ∀ w, fderiv ℂ (fun z => ∑ i, c i * g z i) (vc cs e.1) w = ∑ i, c i * E w i := fun c w => by
    have h2 : HasFDerivAt (fun z => ∑ i, c i * g z i) (∑ i, c i • fderiv ℂ (fun z => g z i) (vc cs e.1)) (vc cs e.1) :=
      HasFDerivAt.fun_sum fun i _ => (h.1 i).1.differentiableAt.hasFDerivAt.const_mul (c i)
    rw [h2.fderiv, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.smul_apply, smul_eq_mul, ← fd_coord (fun i => (h.1 i).1.differentiableAt) w i, ← hE]; rfl
  funext j
  have h3 := h1 c (E.symm (Pi.single j 1))
  have hcd' : (fun z => ∑ i, c i * g z i) =ᶠ[𝓝 (vc cs e.1)] fun z => ∑ i, d i * g z i := hcd
  rw [hcd'.fderiv_eq, h1 d, ContinuousLinearEquiv.apply_symm_apply] at h3
  simpa [Pi.single_apply] using h3.symm

/-- two frames with a real change of frame: the real matrix is invertible -/
theorem frame_unit {g q : (B → ℂ) → B → ℂ} {e : Reg cs} (hg : IsFramem cs χ m g e) (hq : IsFramem cs χ m q e) {N : Matrix B B ℝ}
    (h : ∀ᶠ z in 𝓝 (vc cs e.1), g z = (N.map ((↑) : ℝ → ℂ)).mulVec (q z)) : IsUnit N := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hvN⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  apply hv
  have h1 : (fun i => (v i : ℂ)) = 0 := by
    refine frame_uniq hg (h.mono fun z hz => ?_)
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    have h2 : ∑ i, (v i : ℂ) * g z i = ∑ j, ((Matrix.vecMul v N j : ℝ) : ℂ) * q z j := by
      rw [hz]
      simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.map_apply, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [h2, hvN]; simp
  funext i
  have h2 := congrFun h1 i
  simp only [Pi.zero_apply] at h2 ⊢
  exact_mod_cast h2

end Fr

section Box

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {R : Reg cs → Set ((B → ℂ) → ℂ)}

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

variable (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i)

include c1 c2 in
/-- **the boxes from the real frames**: for a map `G` that is flat with frames in `R` in the charts, each point of the orbit space is in the open image of a box -/
theorem box_ex (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) {G : E → Orb cs} (hJ : ∀ A ∈ P.F, Nonempty ((A → ℝ) ≃ₗ[ℝ] (B → ℝ)))
    (hG : ∀ z0, P.Off z0 → ∀ A0 B0 (h : P.At z0 A0 B0) (J : (A0 → ℝ) ≃ₗ[ℝ] (B → ℝ)), ∃ Ψ : (B → ℝ) × (B → ℝ) → Orb cs, (∀ᶠ w in 𝓝 (be h.1 J z0), (FSm cs χ m hM R hR).Fl Ψ w) ∧ ∀ᶠ z in 𝓝 z0, G z = Ψ (be h.1 J z)) (o : Orb cs) :
    ∃ (K1 K2 : Set (B → ℝ)) (Pb : (B → ℝ) × (B → ℝ) → Orb cs), BXm P K1 K2 G Pb ∧ (∃ b0 ∈ K1 ×ˢ K2, Pb b0 = o) ∧ ∀ V ⊆ K1 ×ˢ K2, IsOpen V → IsOpen (Pb '' V) := by
  obtain ⟨e, rfl⟩ := oc_surj cs o
  obtain ⟨q, hq⟩ := rf_near hR e
  obtain ⟨H, hH1, hH2⟩ := frame_inv hq.self_of_nhds.1
  obtain ⟨Ue, hUe, hUi⟩ := CLCOVER.oc_inj hM χ e
  have : Nonempty (Reg cs) := ⟨e⟩
  let K : OpenPartialHomeomorph (Reg cs) ((B → ℝ) × (B → ℝ)) := (rv_emb.toOpenPartialHomeomorph (rv cs)).trans (H.transHomeomorph cxH.symm)
  have hKs : ∀ e', e' ∈ K.source ↔ rv cs e' ∈ H.source := fun e' => by simp [K]
  have hKe : ∀ e', cxH (K e') = q (rv cs e') := fun e' => by
    show cxH (cxH.symm (H (rv cs e'))) = _
    rw [Homeomorph.apply_symm_apply, hH2]
  have heK : e ∈ K.source := (hKs e).2 hH1
  have hsy : Tendsto K.symm (𝓝 (K e)) (𝓝 e) := K.tendsto_symm heK
  have h3 : ∀ᶠ b in 𝓝 (K e), b ∈ K.target ∧ RFm cs χ m R q (K.symm b) ∧ K.symm b ∈ Ue := Filter.Eventually.and (K.open_target.mem_nhds (K.map_source heK)) ((hsy.eventually hq).and (hsy hUe))
  obtain ⟨U1, hU1, U2, hU2, hUU⟩ := mem_nhds_prod_iff.1 h3
  obtain ⟨ε1, hε1, hb1⟩ := Metric.mem_nhds_iff.1 hU1
  obtain ⟨ε2, hε2, hb2⟩ := Metric.mem_nhds_iff.1 hU2
  set K1 := Metric.ball (K e).1 ε1
  set K2 := Metric.ball (K e).2 ε2
  have hbox : ∀ b ∈ K1 ×ˢ K2, b ∈ K.target ∧ RFm cs χ m R q (K.symm b) ∧ K.symm b ∈ Ue := fun b hb => hUU ⟨hb1 hb.1, hb2 hb.2⟩
  have hqb : ∀ b ∈ K.target, q (rv cs (K.symm b)) = cxH b := fun b hb => by rw [← hKe, K.right_inv hb]
  let Pb : (B → ℝ) × (B → ℝ) → Orb cs := fun b => oc cs (K.symm b)
  have hsymm : Continuous fun w : B → ℂ => cxH.symm w := cxH.symm.continuous
  refine ⟨K1, K2, Pb, ⟨Metric.isOpen_ball, Metric.isOpen_ball, convex_ball _ _, convex_ball _ _, fun z hz => ?_, ?_, fun b hb b' hb' h => ?_, fun z hz b hb hzb A D h => ?_⟩,
    ⟨K e, ⟨Metric.mem_ball_self hε1, Metric.mem_ball_self hε2⟩, by show oc cs (K.symm (K e)) = _; rw [K.left_inv heK]⟩, fun V hV hVo => ?_⟩
  · obtain ⟨A, D, h⟩ := P.at_ex z
    obtain ⟨J⟩ := hJ A (P.lkF h.1).1
    obtain ⟨Ψ, k1, k2⟩ := hG z hz A D h J
    exact (ContinuousAt.comp (g := Ψ) (fsm_cts hM hR k1.self_of_nhds) (be_cont c1 c2 h.1 J).continuousAt).congr (k2.mono fun _ h => h.symm)
  · exact (oc_cont cs).comp_continuousOn (K.continuousOn_symm.mono fun b hb => (hbox b hb).1)
  · have h4 := hUi (hbox b hb).2.2 (hbox b' hb').2.2 h
    rw [← K.right_inv (hbox b hb).1, h4, K.right_inv (hbox b' hb').1]
  · obtain ⟨hbt, hRF, -⟩ := hbox b hb
    obtain ⟨J⟩ := hJ A (P.lkF h.1).1
    obtain ⟨Ψ, k1, k2⟩ := hG z hz A D h J
    have k3 : Fg cs χ m R (fun w => Ψ (cxH.symm w)) (cxH (be h.1 J z)) := k1.self_of_nhds
    have k4 : (fun w => Ψ (cxH.symm w)) (cxH (be h.1 J z)) = oc cs (K.symm b) := by
      show Ψ (cxH.symm (cxH (be h.1 J z))) = _
      rw [Homeomorph.symm_apply_apply, ← k2.self_of_nhds]; exact hzb
    obtain ⟨g, hF, hr⟩ := k3.2 _ k4
    obtain ⟨N, hN⟩ := CLMAXI.real_mat (q := q) fun i => (hRF.2 _).1 (hr i)
    have hu : IsUnit N := frame_unit hF.2.1 hRF.1 hN
    have hN' : ∀ᶠ e' in 𝓝 (K.symm b), g (rv cs e') = (N.map ((↑) : ℝ → ℂ)).mulVec (q (rv cs e')) := ev_iff.2 hN
    have g0 : g (rv cs (K.symm b)) = cxH (be h.1 J z) := hF.2.2.self_of_nhds k4
    have hNa : ∀ b : (B → ℝ) × (B → ℝ), (N.map ((↑) : ℝ → ℂ)).mulVec (cxH b) = cxH (N.mulVec b.1, N.mulVec b.2) := fun b => cx_mul N b.1 b.2
    have n1 : ∀ v, N⁻¹.mulVec (N.mulVec v) = v := fun v => by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul N ((Matrix.isUnit_iff_isUnit_det N).1 hu), Matrix.one_mulVec]
    have n2 : ∀ v, N.mulVec (N⁻¹.mulVec v) = v := fun v => by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv N ((Matrix.isUnit_iff_isUnit_det N).1 hu), Matrix.one_mulVec]
    have hb0 : be h.1 J z = (N.mulVec b.1, N.mulVec b.2) := by
      apply cxH.injective
      rw [← g0, hN'.self_of_nhds, hqb b hbt, hNa]
    have b1 : J (rs A (P.psi z)) = N.mulVec b.1 := by have := congrArg Prod.fst hb0; rwa [show (be h.1 J z).1 = J (gm h.1 (rs D (P.re D z))) from rfl, re_gm h.1 h.2.1] at this
    have b2 : J (rs A (P.im A z)) = N.mulVec b.2 := congrArg Prod.snd hb0
    refine ⟨N⁻¹.mulVecLin ∘ₗ J.toLinearMap, ⟨fun x x' hx => J.injective ?_, fun v => ⟨J.symm (N.mulVec v), ?_⟩⟩, ?_, ?_, ?_⟩
    · have := congrArg N.mulVec (show N⁻¹.mulVec (J x) = N⁻¹.mulVec (J x') from hx)
      rwa [n2, n2] at this
    · show N⁻¹.mulVec (J (J.symm (N.mulVec v))) = v; rw [LinearEquiv.apply_symm_apply, n1]
    · show N⁻¹.mulVec (J (rs A (P.psi z))) = _; rw [b1, n1]
    · show N⁻¹.mulVec (J (rs A (P.im A z))) = _; rw [b2, n1]
    · have l1 : ∀ᶠ e' in 𝓝 (K.symm b), e' ∈ K.source ∧ g (rv cs e') = (N.map ((↑) : ℝ → ℂ)).mulVec (q (rv cs e')) := Filter.Eventually.and (K.open_source.mem_nhds (K.map_target hbt)) hN'
      have l2 := near_lift hF k3.1 l1
      have l3 : Tendsto (fun z' => cxH (be h.1 J z')) (𝓝 z) (𝓝 (cxH (be h.1 J z))) := (cxH.continuous.comp (be_cont c1 c2 h.1 J)).tendsto z
      filter_upwards [k2, l3.eventually l2] with z' m1 ⟨e', ⟨m2, m3⟩, m4, m5⟩
      have m6 : K e' = (N⁻¹.mulVec (be h.1 J z').1, N⁻¹.mulVec (be h.1 J z').2) := by
        have m7 : be h.1 J z' = (N.mulVec (K e').1, N.mulVec (K e').2) := by
          apply cxH.injective
          rw [← m5, m3, ← hKe, hNa]
        rw [m7, n1, n1]
      rw [m1]
      show _ = oc cs (K.symm (N⁻¹.mulVec (be h.1 J z').1, N⁻¹.mulVec (be h.1 J z').2))
      rw [← m6, K.left_inv m2, m4]
      show _ = Ψ (cxH.symm (cxH (be h.1 J z')))
      rw [Homeomorph.symm_apply_apply]
  · have h5 := K.isOpen_image_symm_of_subset_target hVo fun b hb => (hbox b (hV hb)).1
    have h6 := (oc_quot cs).isOpenMap _ h5
    rwa [Set.image_image] at h6

end Box

end GLUEM

namespace GLUEM

open FLATCHARTS Filter Topology

section CovQ

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {O : Type} [TopologicalSpace O] [T2Space O]

variable {G : E → O}

variable (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i)

include c1 c2 in
/-- **the covering of the orbit space**: `π` is an open quotient map of the points off the mirrors onto a Hausdorff space and `G` is constant on its fibres -/
theorem cov_q (hoff : OffA P) (hop : IsOpen {z | P.Off z}) (hR : RingAx P G)
    (hbox : ∀ o : O, ∃ (K1 K2 : Set K) (Pb : K × K → O), BXm P K1 K2 G Pb ∧ (∃ b0 ∈ K1 ×ˢ K2, Pb b0 = o) ∧ ∀ V ⊆ K1 ×ˢ K2, IsOpen V → IsOpen (Pb '' V))
    {Q : Type} [TopologicalSpace Q] [T2Space Q] {π : {z // P.Off z} → Q} (hπ : IsOpenQuotientMap π) {Gq : Q → O} (hq : ∀ s, Gq (π s) = G s.1) : IsCoveringMap Gq := by
  obtain ⟨hl, hcov⟩ := cov_abs c1 c2 hoff hop hR hbox
  have hlq := cov_quot hl hcov hπ hq
  intro o
  obtain ⟨K1, K2, Pb, H, ⟨b0, hb0, hb⟩, hPo⟩ := hbox o
  have hbo : IsOpen (K1 ×ˢ K2) := H.o1.prod H.o2
  have : PreconnectedSpace (K1 ×ˢ K2 : Set (K × K)) := isPreconnected_iff_preconnectedSpace.1 (H.c1.isPreconnected.prod H.c2.isPreconnected)
  have hPe : IsOpenEmbedding fun b : (K1 ×ˢ K2 : Set (K × K)) => Pb b.1 := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuousOn_iff_continuous_domRestrict.1 H.pc) (fun b b' h => Subtype.ext (H.pi b.2 b'.2 h)) fun V hV => ?_
    have := hPo (Subtype.val '' V) (by rintro _ ⟨b, -, rfl⟩; exact b.2) (hbo.isOpenMap_subtype_val V hV)
    rwa [Set.image_image] at this
  have h7 := CLCOVER.ec hPe hlq (fun x b hsb => by
    obtain ⟨s, rfl⟩ := hπ.surjective x
    obtain ⟨F, f1, f2, f3⟩ := sec c1 c2 hoff hop H hR s.2 b.2 ((hq s).symm.trans hsb)
    exact ⟨fun b' => π ⟨F b'.1, (f3 _ b'.2).1⟩, hπ.continuous.comp ((continuousOn_iff_continuous_domRestrict.1 f1).subtype_mk _), congrArg π (Subtype.ext f2), fun b' => (hq _).trans (f3 _ b'.2).2⟩) ⟨b0, hb0⟩
  rwa [show Pb b0 = o from hb] at h7

end CovQ

end GLUEM

namespace GLUEM

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS

open HREALM (IsRealFormm)

open ORTHM (IsFramem)

open Filter Topology

section Prf6

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

theorem symm_smul (w : W) (e : VC cs) : (toVC cs).symm (w • e) = FUSSRAY.wL cs w ((toVC cs).symm e) := by
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  rw [CLCHART.smul_toVC, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  rfl

/-- the regular part is the part off the mirrors -/
theorem reg_iff (e : VC cs) : e ∈ Reg cs ↔ ¬ OnMir cs ((toVC cs).symm e) := by
  have key : ∀ w : W, w • e = e ↔ F16.CoxeterSystem.geometricRepresentation cs w ((toVC cs).symm e).1 = ((toVC cs).symm e).1 ∧ F16.CoxeterSystem.geometricRepresentation cs w ((toVC cs).symm e).2 = ((toVC cs).symm e).2 := fun w => by
    rw [← (toVC cs).symm.injective.eq_iff, symm_smul]; exact Prod.ext_iff
  constructor
  · rintro h ⟨w, ⟨u, i, rfl⟩, h1⟩
    exact h _ ⟨u, i, rfl⟩ ((key _).2 h1)
  · rintro h t ⟨u, i, rfl⟩ he
    exact h ⟨_, ⟨u, i, rfl⟩, (key _).1 he⟩

theorem symm_cont : Continuous (toVC cs).symm := LinearMap.continuous_of_finiteDimensional (toVC cs).symm.toLinearMap

/-- the glued map in the form `IsFlatm` -/
theorem flatm (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B} (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRealFormm cs χ m R) {Γ : (B →₀ ℝ) × (B →₀ ℝ) → Orb cs} (gc : ∀ z, (MP hM χ hm2 hst).Off z → ContinuousAt Γ z) (hinv : ∀ (w : W) z, Γ (FUSSRAY.wL cs w z) = Γ z)
    (g3 : ∀ z0, (MP hM χ hm2 hst).Off z0 → ∀ A0 B0 (h : (MP hM χ hm2 hst).At z0 A0 B0) (J : (A0 → ℝ) ≃ₗ[ℝ] (B → ℝ)), ∃ Ψ : (B → ℝ) × (B → ℝ) → Orb cs, (∀ᶠ w in 𝓝 (be h.1 J z0), (FSm cs χ m hM R hR).Fl Ψ w) ∧ ∀ᶠ z in 𝓝 z0, Γ z = Ψ (be h.1 J z)) :
    IsFlatm cs χ st m R fun e : Reg cs => Γ ((toVC cs).symm e.1) := by
  have hoff : ∀ e : Reg cs, (MP hM χ hm2 hst).Off ((toVC cs).symm e.1) := fun e => (off_iff hM χ hm2 hst _).2 ((reg_iff e.1).1 e.2)
  have cs1 : Continuous fun e : Reg cs => (toVC cs).symm e.1 := symm_cont.comp continuous_subtype_val
  refine ⟨continuous_iff_continuousAt.2 fun e => ContinuousAt.comp (g := Γ) (gc _ (hoff e)) cs1.continuousAt, fun w e => ?_, fun z₀ e he A D hl hz x => ?_⟩
  · show Γ ((toVC cs).symm (w • e.1)) = _
    rw [symm_smul, hinv]
  · have h : (MP hM χ hm2 hst).At ((toVC cs).symm z₀.1) A D := (tau_iff hM χ hm2 hst hl _).1 hz
    have c := crd_all hM χ hm2 hst
    let J : (A → ℝ) ≃ₗ[ℝ] (B → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ x
    obtain ⟨Ψ, k1, k2⟩ := g3 _ (hoff z₀) A D h J
    have k3 : Fg cs χ m R (fun w => Ψ (cxH.symm w)) (cxH (be h.1 J ((toVC cs).symm z₀.1))) := k1.self_of_nhds
    obtain ⟨g, ⟨-, hF, hN⟩, hr⟩ := k3.2 e (by
      show Ψ (cxH.symm (cxH (be h.1 J ((toVC cs).symm z₀.1)))) = _
      rw [Homeomorph.symm_apply_apply, ← k2.self_of_nhds]; exact he)
    refine ⟨g, hF, hr, ?_⟩
    have hc : Continuous fun p : Reg cs × Reg cs => (cxH (be h.1 J ((toVC cs).symm p.1.1)), p.2) :=
      (cxH.continuous.comp ((be_cont c.1 c.2.1 h.1 J).comp (cs1.comp continuous_fst))).prodMk continuous_snd
    filter_upwards [(hc.tendsto (z₀, e)).eventually hN, ((cs1.comp continuous_fst).tendsto (z₀, e)).eventually k2] with p h1 h2 h3 i
    have h4 := h1 (by
      show Ψ (cxH.symm (cxH (be h.1 J ((toVC cs).symm p.1.1)))) = _
      rw [Homeomorph.symm_apply_apply]; exact h2.symm.trans h3)
    rw [h4]
    show Qz cs χ st m A D ((toVC cs).symm p.1.1) (x i) = ((gm h.1 (rs D ((MP hM χ hm2 hst).re D ((toVC cs).symm p.1.1))) (x i) : ℝ) : ℂ) + (((MP hM χ hm2 hst).im A ((toVC cs).symm p.1.1) (x i) : ℝ) : ℂ) * Complex.I
    unfold Qz
    rw [QU_im hM χ hm2 hst, gm_ap, ← Finset.sum_coe_sort D]
    congr 2
    exact congrArg _ (funext fun b => by beta_reduce; rw [QL_re hM χ hm2 hst]; rfl)

end Prf6

section Prf

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- the quotient map -/
theorem moq : IsOpenQuotientMap (Quotient.mk (moS cs)) := by
  refine ⟨Quotient.mk_surjective, continuous_quot_mk, fun U hU => ?_⟩
  show IsOpen (Quotient.mk (moS cs) ⁻¹' (Quotient.mk (moS cs) '' U))
  have : Quotient.mk (moS cs) ⁻¹' (Quotient.mk (moS cs) '' U) = ⋃ w : W, (fun z : Mo cs => (⟨FUSSRAY.wL cs w z.1, fun h => z.2 ((mir_W w z.1).1 h)⟩ : Mo cs)) ⁻¹' U := by
    ext z
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨u, hu, h⟩
      obtain ⟨w, hw⟩ := Quotient.exact h.symm
      exact ⟨w, by rwa [show (⟨FUSSRAY.wL cs w z.1, fun h => z.2 ((mir_W w z.1).1 h)⟩ : Mo cs) = u from Subtype.ext hw]⟩
    · rintro ⟨w, hw⟩
      exact ⟨_, hw, (Quotient.sound (s := moS cs) ⟨w, rfl⟩ : Quotient.mk (moS cs) z = _).symm⟩
  rw [this]
  exact isOpen_iUnion fun w => hU.preimage (((wL_cont w).comp continuous_subtype_val).subtype_mk _)

/-- the orbit space is Hausdorff -/
theorem mo_t2 : T2Space (MoW cs) := by
  refine (t2Space_iff_of_isOpenQuotientMap moq).2 ?_
  have : {q : Mo cs × Mo cs | Quotient.mk (moS cs) q.1 = Quotient.mk (moS cs) q.2} = ⋃ w : W, {q : Mo cs × Mo cs | FUSSRAY.wL cs w q.1.1 = q.2.1} := by
    ext q
    simp only [Set.mem_iUnion]
    exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  rw [this]
  exact isClosed_iUnion_of_finite fun w => isClosed_eq ((wL_cont w).comp (continuous_subtype_val.comp continuous_fst)) (continuous_subtype_val.comp continuous_snd)

theorem glueM (hM : F16.IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) : GLUE cs χ st m := by
  intro R G hR hG hI
  obtain ⟨t1, -, t3⟩ := CLMAXI.orb_top hM χ
  have hm : 1 ≤ m := by omega
  have c := crd_all hM χ hm2 hst
  have c1 : ∀ i, Continuous fun z => (MP hM χ hm2 hst).psi z i := c.1
  have c2 : ∀ i, Continuous fun z => (MP hM χ hm2 hst).phi z i := c.2.1
  have hoff := offA_MP hM χ hm2 hst
  have hiff := off_iff hM χ hm2 hst
  have hset : {z | (MP hM χ hm2 hst).Off z} = {z | ¬ OnMir cs z} := Set.ext hiff
  have hop : IsOpen {z | (MP hM χ hm2 hst).Off z} := by rw [hset]; exact mir_closed.isOpen_compl
  have T := tb_MP hM χ hm2 hst hR hG
  have hJ : ∀ A ∈ (MP hM χ hm2 hst).F, Nonempty ((A → ℝ) ≃ₗ[ℝ] (B → ℝ)) := fun A hA => by
    obtain ⟨e⟩ := enum_ex hM χ hm2 hst hA; exact ⟨LinearEquiv.funCongrLeft ℝ ℝ e⟩
  have hne : Nonempty (Orb cs) := by
    obtain ⟨z, -⟩ := off_ex hM χ hm2 hst
    exact ⟨G ∅ fun _ => 0⟩
  obtain ⟨Γ, g1, g2, g3⟩ := glob_ex c1 c2 hoff hop (fsm_cts hM hR) T hJ
  have gc : ∀ z, (MP hM χ hm2 hst).Off z → ContinuousAt Γ z := fun z hz => by
    obtain ⟨A, D, h⟩ := (MP hM χ hm2 hst).at_ex z
    obtain ⟨J⟩ := hJ A ((MP hM χ hm2 hst).lkF h.1).1
    obtain ⟨Ψ, k1, k2⟩ := g3 z hz A D h J
    exact (ContinuousAt.comp (g := Ψ) (fsm_cts hM hR k1.self_of_nhds) (be_cont c1 c2 h.1 J).continuousAt).congr (k2.mono fun _ h => h.symm)
  have hinv : ∀ (w : W) z, Γ (FUSSRAY.wL cs w z) = Γ z := fun w => glob_inv hop g1 g2 gc (wL_cont w) (fun z => by rw [hiff, hiff, mir_W]) (inv_MP hM χ hm2 hst hI w)
  have hval : ∀ (A : Finset Cl) z, tbm G A ((MP hM χ hm2 hst).psi z) ((MP hM χ hm2 hst).im A z) = G (A : Set Cl) (QU χ st m A z) := fun A z => by
    unfold tbm; congr 1; funext a; rw [QU_eq hM χ hm2 hst, PM.QA, mul_comm Complex.I]
  have hful : ∀ (A : Finset Cl) z, z ∈ (MP hM χ hm2 hst).St A → (∀ a ∈ A, 0 < (MP hM χ hm2 hst).psi z a) → (MP hM χ hm2 hst).Off z := fun A z ⟨D, hD⟩ hp => off_full hoff hD hp
  have hR' := ringMP hM χ hm2 hst (CLSLICE.three_le cs χ hM h2) hinv
  have hbox := box_ex c1 c2 hM hR hJ g3
  obtain ⟨-, hcov⟩ := cov_abs c1 c2 hoff hop hR' hbox
  let H : Mo cs ≃ₜ {z // (MP hM χ hm2 hst).Off z} := Homeomorph.setCongr hset.symm
  have hH : ∀ z, (H z).1 = z.1 := fun z => rfl
  have hcov' : IsCoveringMap (fun z : Mo cs => Γ z.1) := hcov.comp_homeomorph H
  have hsurj : Function.Surjective fun z : Mo cs => Γ z.1 := by
    obtain ⟨z, hz⟩ := off_ex hM χ hm2 hst
    exact Set.range_eq_univ.1 (IsClopen.eq_univ ⟨CLCOVER.cov_range hcov', hcov'.isOpenMap.isOpen_range⟩ ⟨_, ⟨z, hz⟩, rfl⟩)
  refine ⟨Γ, fun A z hz hp => ?_, fun z hz => (gc z ((hiff z).2 hz)).continuousWithinAt, fun z₀ hz₀ S hS => ?_, hinv, fun Γ' k1 k2 z hz => ?_, ⟨hcov', hsurj⟩, ?_, reg_iff, flatm hM χ hm2 hst hR gc hinv g3⟩
  · rw [Stc_eq hM χ hm2 hst] at hz
    rw [← g1 z (hful A z hz hp) A hz hp, hval]
  ·
    obtain ⟨T', -, e, e1, e2, e3, e4, -, -, e7⟩ := (flat4 hM χ hm2 hst hz₀).2 S hS
    refine ⟨e, e1, e3, fun A hA => ⟨T' A, e4 A hA⟩, fun v => ?_⟩
    have hz0 := (hiff z₀).2 hz₀
    rw [Stc_eq hM χ hm2 hst] at hS
    obtain ⟨D, hD⟩ := hS
    let J : (S → ℝ) ≃ₗ[ℝ] (B → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ v
    obtain ⟨Ψ, k1, k2⟩ := g3 z₀ hz0 S D hD J
    have k3 : ∀ᶠ z in 𝓝 z₀, (MP hM χ hm2 hst).QF S D z = e z := by
      refine e7 _ ?_ fun A hA => ?_
      · filter_upwards [PM.near c1 c2 z₀] with z hz hzS a'
        rw [Stc_eq hM χ hm2 hst] at hzS
        obtain ⟨D', hD'⟩ := hzS
        rw [QU_eq hM χ hm2 hst, PM.QF, PM.QA, PM.psi_re' hD.1 hD'.2.1 a'.2]
      · rw [Stc_eq hM χ hm2 hst] at hA
        obtain ⟨D1, hD1⟩ := hA
        refine ⟨fun a' a => ∑ b' ∈ D, (MP hM χ hm2 hst).g S a' b' * (MP hM χ hm2 hst).h D b' a, ?_⟩
        filter_upwards [PM.near c1 c2 z₀] with z hz hzA a'
        rw [Stc_eq hM χ hm2 hst] at hzA
        obtain ⟨D', hD'⟩ := hzA
        rw [PM.glue hz0 hD (hz A D' hD') hD' a', ← Finset.sum_coe_sort A]
        unfold PM.TQ
        exact Finset.sum_congr rfl fun a _ => by rw [QU_eq hM χ hm2 hst]
    have k4 : ∀ z, cxH (be hD.1 J z) = fun i => (MP hM χ hm2 hst).QF S D z (v i) := fun z => by
      funext i
      show ((gm hD.1 (rs D ((MP hM χ hm2 hst).re D z)) (v i) : ℝ) : ℂ) + (((MP hM χ hm2 hst).im S z (v i) : ℝ) : ℂ) * Complex.I = _
      rw [gm_ap, PM.QF, mul_comm Complex.I, ← Finset.sum_coe_sort D]; rfl
    obtain ⟨N, hN1, hN2, hN3⟩ := mem_nhds_iff.1 k1
    refine ⟨fun w => Ψ (cxH.symm w), cxH '' N, cxH.isOpenMap _ hN2, ⟨_, hN3, by rw [k4, k3.self_of_nhds]⟩, ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact (hN1 hx : Fg cs χ m R _ _).1.continuousWithinAt
    · rintro _ ⟨x, hx, rfl⟩; exact (hN1 hx : Fg cs χ m R _ _).2
    · filter_upwards [k2, k3] with z h1 h3
      rw [h1, ← h3, ← k4, Homeomorph.symm_apply_apply]
  ·
    have hz' := (hiff z).2 hz
    have hopen : IsOpen {z | ¬ OnMir cs z} := mir_closed.isOpen_compl
    refine ful_uniq (P := MP hM χ hm2 hst) (tb := tbm G) (k2.continuousAt (hopen.mem_nhds hz)) (gc z hz') (Eventually.of_forall fun z' A h1 h3 => ?_) (Filter.Eventually.mono (p := fun z' => (MP hM χ hm2 hst).Off z') (hop.mem_nhds hz') g1)
    rw [hval]; exact (k1 A z' (by rw [Stc_eq hM χ hm2 hst]; exact h1) h3).symm
  · have := mo_t2 (cs := cs)
    let Γq : MoW cs → Orb cs := Quotient.lift (fun z : Mo cs => Γ z.1) fun z z' ⟨w, h⟩ => by show Γ z.1 = Γ z'.1; rw [← h, hinv]
    have hq : ∀ z : Mo cs, Γq (Quotient.mk (moS cs) z) = Γ z.1 := fun z => rfl
    refine ⟨Γq, hq, ?_, fun o => ?_⟩
    · exact cov_q c1 c2 hoff hop hR' hbox (π := Quotient.mk (moS cs) ∘ H.symm) (moq.comp H.symm.isOpenQuotientMap) fun s => rfl
    · obtain ⟨z, hz⟩ := hsurj o; exact ⟨Quotient.mk (moS cs) z, hz⟩

end Prf

theorem unitProof_GLUEM : UNIT_GLUEM := fun cs hM h2 χ m hm st hst => glueM hM h2 χ hm hst

end GLUEM
