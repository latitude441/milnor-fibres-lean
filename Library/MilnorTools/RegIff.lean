/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FlatHomeo
public import Library.MilnorTools.PfSum
public import Library.MilnorTools.ZeroIff

@[expose] public section

/-!
# Coordinates of a point in a product of fans

Setting. A point of a product of fans is in a cone that is a product of cones, one pair of linked facets for each component. Its coordinates are the coefficients at the rays of the cone, and `0` at all other rays.

HAND PROOF.
1. (`rep`, `co_rep`) A point is the sum of its coordinates times the rays. In one cone the rays are linearly independent, and the coordinates do not depend on the cone.
2. (`new`, `co_new`) Let nonnegative numbers be `0` where the coordinates of a point `z` are `0`. Then they are the coordinates of a point in the same cones, by step 1.
3. So a positive factor multiplies all coordinates, and a translation along a ray with a positive coordinate changes this coordinate only.
4. (`reg_iff`) An element of the group fixes `z` if and only if it keeps each ray with a positive coordinate. So whether `z` is regular depends only on the set of the rays with coordinate `0`, and the points of steps 2 and 3 are regular if `z` is regular and no new coordinate becomes `0`.
5. (`QF_lin`) The flat chart is linear in the coordinates of one cone. So a translation along a ray adds a constant to it.
6. The regular points are dense. With a small scaling, each point with coordinates `≤ 1` is a limit of regular points with coordinates `≤ 1`.
`unitProof_REGCONE` is step 4 for two points with the same zero coordinates.

FIDELITY. This is a support file. It states no printed result.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

set_option linter.unusedSimpArgs false

set_option linter.style.haveILetI false

namespace FANDAT

open Topology Filter Set

open F1 F16 FUSSPL VIII11M FLATCHARTS

section Abs

variable {κ : Type} [Fintype κ] [DecidableEq κ] {X E : κ → Type} [∀ c, LinearOrder (X c)] [∀ c, AddCommGroup (E c)] [∀ c, Module ℝ (E c)] (P : ∀ c, PM (X c) (E c))
  {M' : Type} [NormedAddCommGroup M'] [NormedSpace ℝ M'] (e : M' ≃ₗ[ℝ] ∀ c, E c)

/-- the rays of the product fan: a component `c`, a copy (`false`: `ρ_1`, `true`: `ρ_2`), a vertex -/
abbrev Ix : Type := Σ c, Bool × (P c).V

/-- the vector of a ray, in the space `M'` that carries the product -/
noncomputable def ray (i : Ix P) : M' := e.symm (Pi.single i.1 (if i.2.1 then (P i.1).r2 i.2.2 else (P i.1).r1 i.2.2))

/-- the coordinate of a point at a ray -/
def co (p : M') (i : Ix P) : ℝ := if i.2.1 then (P i.1).phi (e p i.1) i.2.2 else (P i.1).psi (e p i.1) i.2.2

/-- the points whose components are in the sets `R c` -/
def RR (R : ∀ c, Set (E c)) : Set M' := {p | ∀ c, e p c ∈ R c}

/-- `R` depends only on the cone: it sees only which coordinates are `0` -/
def Cone (P : ∀ c, PM (X c) (E c)) (R : ∀ c, Set (E c)) : Prop :=
  ∀ c z z', (∀ a, (P c).psi z a = 0 ↔ (P c).psi z' a = 0) → (∀ a, (P c).phi z a = 0 ↔ (P c).phi z' a = 0) → z ∈ R c → z' ∈ R c

end Abs

/-- **(FANDAT)**, the fan side of the staircase and of the translations, on the WHOLE product fan (`S = univ`): (1) the data of `STAIR`; (2) the coordinates scale; (3) the translation along a ray with a positive coordinate changes this coordinate only, stays in the same cones, and carries regular points to regular points and back;
(4) the full flat chart is shifted by a constant; (5) the regular points with coordinates `≤ 1` are dense in the part `≤ 1`. -/
def UNIT_FANDAT : Prop :=
  ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {X E : κ → Type} [∀ c, LinearOrder (X c)] [∀ c, AddCommGroup (E c)] [∀ c, Module ℝ (E c)] (P : ∀ c, PM (X c) (E c))
    {M' : Type} [NormedAddCommGroup M'] [NormedSpace ℝ M'] [FiniteDimensional ℝ M'] (e : M' ≃ₗ[ℝ] ∀ c, E c) (R : ∀ c, Set (E c)),
    (∀ c a, Continuous fun p => (P c).psi (e p c) a) → (∀ c a, Continuous fun p => (P c).phi (e p c) a) → Cone P R →
    STAIR.Dat (ray P e) (co P e) univ (RR e R) ∧
    (∀ p (l : ℝ), 0 ≤ l → co P e (l • p) = fun i => l * co P e p i) ∧
    (∀ p i (s : ℝ), 0 < co P e p i → -co P e p i < s →
      (∀ k, co P e (p + s • ray P e i) k = co P e p k + if k = i then s else 0) ∧ (p + s • ray P e i ∈ RR e R ↔ p ∈ RR e R) ∧
      (∀ c A B, (P c).At (e p c) A B → (P c).At (e (p + s • ray P e i) c) A B) ∧
      ∀ c A B, (P c).QF A B (e (p + s • ray P e i) c) = (P c).QF A B (e p c) + (s : ℂ) • (P c).QF A B (e (ray P e i) c)) ∧
    (Dense (RR e R) → STAIR.KK (co P e) univ ⊆ closure (STAIR.KK (co P e) univ ∩ RR e R))

/-- the regular points of the fan of a Coxeter group depend only on the cone -/
def UNIT_REGCONE : Prop :=
  ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → ∀ st : B → B,
    (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) →
    ∀ z z' : (B →₀ ℝ) × (B →₀ ℝ), (∀ a, psiV χ st m z a = 0 ↔ psiV χ st m z' a = 0) → (∀ a, phiV χ st m z a = 0 ↔ phiV χ st m z' a = 0) → (OnMir cs z ↔ OnMir cs z')

end FANDAT

namespace FANDAT

open Topology Filter Set

open F1 F16 FUSSPL VIII11M FLATCHARTS

section One

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}

theorem supp_V (z : E) {a : X} (h : a ∉ P.V) : P.psi z a = 0 ∧ P.phi z a = 0 := by
  obtain ⟨A, B, hl⟩ := P.at_ex z
  have hF := P.lkF hl.1
  exact ⟨hl.2.1 a fun ha => h (PM.sub_V hF.1 ha), hl.2.2 a fun ha => h (PM.sub_V hF.2 ha)⟩

theorem rep (z : E) : z = ∑ a ∈ P.V, P.psi z a • P.r1 a + ∑ b ∈ P.V, P.phi z b • P.r2 b := by
  obtain ⟨A, B, hl⟩ := P.at_ex z
  have hF := P.lkF hl.1
  rw [PM.sum_V hF.1 fun i hi => by rw [hl.2.1 i hi, zero_smul], PM.sum_V hF.2 fun i hi => by rw [hl.2.2 i hi, zero_smul]]
  exact hl.eq

/-- new coordinates on the same cone -/
theorem new (z : E) {t t' : X → ℝ} (h0 : ∀ a, 0 ≤ t a) (h0' : ∀ a, 0 ≤ t' a) (h1 : ∀ a, P.psi z a = 0 → t a = 0) (h1' : ∀ a, P.phi z a = 0 → t' a = 0) {z' : E}
    (e : z' = ∑ a ∈ P.V, t a • P.r1 a + ∑ b ∈ P.V, t' b • P.r2 b) : P.psi z' = t ∧ P.phi z' = t' ∧ ∀ A B, P.At z A B → P.At z' A B := by
  have key : ∀ A B, P.At z A B → P.psi z' = t ∧ P.phi z' = t' := fun A B hl => by
    have hF := P.lkF hl.1
    have k1 : ∀ i, i ∉ A → t i = 0 := fun i hi => h1 i (hl.2.1 i hi)
    have k2 : ∀ i, i ∉ B → t' i = 0 := fun i hi => h1' i (hl.2.2 i hi)
    refine P.uni hl.1 t t' h0 h0' k1 k2 z' ?_
    rw [e, PM.sum_V hF.1 fun i hi => by rw [k1 i hi, zero_smul], PM.sum_V hF.2 fun i hi => by rw [k2 i hi, zero_smul]]
  obtain ⟨A, B, hl⟩ := P.at_ex z
  obtain ⟨a1, a2⟩ := key A B hl
  exact ⟨a1, a2, fun A B h => ⟨h.1, fun i hi => by rw [a1]; exact h1 i (h.2.1 i hi), fun i hi => by rw [a2]; exact h1' i (h.2.2 i hi)⟩⟩

/-- the full flat chart is linear in the coordinates -/
theorem QF_lin (A B : Finset X) {z z' z'' : E} {s : ℝ} (h1 : ∀ a, P.psi z' a = P.psi z a + s * P.psi z'' a) (h2 : ∀ a, P.phi z' a = P.phi z a + s * P.phi z'' a) : P.QF A B z' = P.QF A B z + (s : ℂ) • P.QF A B z'' := by
  have e1 : ∀ b, P.re B z' b = P.re B z b + s * P.re B z'' b := fun b => by
    unfold PM.re; rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => by rw [h1]; ring
  have e2 : ∀ a, P.im A z' a = P.im A z a + s * P.im A z'' a := fun a => by
    unfold PM.im; rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => by rw [h2]; ring
  funext a
  have e3 : ∑ b ∈ B, P.g A a b * P.re B z' b = ∑ b ∈ B, P.g A a b * P.re B z b + s * ∑ b ∈ B, P.g A a b * P.re B z'' b := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => by rw [e1]; ring
  show ((∑ b ∈ B, P.g A a b * P.re B z' b : ℝ) : ℂ) + Complex.I * P.im A z' a = (((∑ b ∈ B, P.g A a b * P.re B z b : ℝ) : ℂ) + Complex.I * P.im A z a) + (s : ℂ) * (((∑ b ∈ B, P.g A a b * P.re B z'' b : ℝ) : ℂ) + Complex.I * P.im A z'' a)
  rw [e3, e2]; push_cast; ring

/-- the coordinates of the rays -/
theorem ray1 {a : X} (ha : a ∈ P.V) : P.psi (P.r1 a) = (fun i => if i = a then 1 else 0) ∧ P.phi (P.r1 a) = fun _ => 0 := by
  obtain ⟨A, hA, haA⟩ := Finset.mem_biUnion.1 ha
  have haA : a ∈ A := haA
  refine P.uni (P.self hA) _ _ (fun i => by split_ifs <;> norm_num) (fun _ => le_rfl) (fun i hi => if_neg fun h : i = a => hi (h ▸ haA)) (fun _ _ => rfl) _ ?_
  simp [haA]

theorem ray2 {a : X} (ha : a ∈ P.V) : P.psi (P.r2 a) = (fun _ => 0) ∧ P.phi (P.r2 a) = fun i => if i = a then 1 else 0 := by
  obtain ⟨A, hA, haA⟩ := Finset.mem_biUnion.1 ha
  have haA : a ∈ A := haA
  refine P.uni (P.self hA) _ _ (fun _ => le_rfl) (fun i => by split_ifs <;> norm_num) (fun _ _ => rfl) (fun i hi => if_neg fun h : i = a => hi (h ▸ haA)) _ ?_
  simp [haA]

theorem zero_c : P.psi (0 : E) = (fun _ => 0) ∧ P.phi (0 : E) = fun _ => 0 := by
  obtain ⟨A, B, hl⟩ := P.at_ex (0 : E)
  exact P.uni hl.1 _ _ (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => rfl) (fun _ _ => rfl) _ (by simp)

end One

section Abs

variable {κ : Type} [Fintype κ] [DecidableEq κ] {X E : κ → Type} [∀ c, LinearOrder (X c)] [∀ c, AddCommGroup (E c)] [∀ c, Module ℝ (E c)] {P : ∀ c, PM (X c) (E c)}
  {M' : Type} [NormedAddCommGroup M'] [NormedSpace ℝ M'] {e : M' ≃ₗ[ℝ] ∀ c, E c}

/-- the extension by `0` of the coordinates of one component and one copy -/
noncomputable def xt (P : ∀ c, PM (X c) (E c)) (t : Ix P → ℝ) (c : κ) (b : Bool) (a : X c) : ℝ := if h : a ∈ (P c).V then t ⟨c, b, a, h⟩ else 0

theorem xt_at (t : Ix P → ℝ) (c : κ) (b : Bool) (a : (P c).V) : xt P t c b a = t ⟨c, b, a⟩ := by unfold xt; rw [dif_pos a.2]

theorem e_pt (t : Ix P → ℝ) (c : κ) : e (STAIR.pt (ray P e) t) c = ∑ a ∈ (P c).V, xt P t c false a • (P c).r1 a + ∑ a ∈ (P c).V, xt P t c true a • (P c).r2 a := by
  unfold STAIR.pt ray
  rw [map_sum, Finset.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
  · rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm, ← Finset.sum_coe_sort (P c).V, ← Finset.sum_coe_sort (P c).V]
    congr 1 <;> exact Finset.sum_congr rfl fun a _ => by rw [map_smul, e.apply_symm_apply, xt_at]; simp
  · intro d _ hd
    exact Finset.sum_eq_zero fun x _ => by rw [map_smul, e.apply_symm_apply, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hd), smul_zero]

theorem co_nn (p : M') (i : Ix P) : 0 ≤ co P e p i := by unfold co; split_ifs; exacts [(P i.1).phi0 _ _, (P i.1).psi0 _ _]

theorem co_new (p : M') {t : Ix P → ℝ} (h0 : ∀ i, 0 ≤ t i) (h1 : ∀ i, co P e p i = 0 → t i = 0) :
    co P e (STAIR.pt (ray P e) t) = t ∧ ∀ c, (P c).psi (e (STAIR.pt (ray P e) t) c) = xt P t c false ∧ (P c).phi (e (STAIR.pt (ray P e) t) c) = xt P t c true ∧
      ∀ A B, (P c).At (e p c) A B → (P c).At (e (STAIR.pt (ray P e) t) c) A B := by
  have key := fun c => new (P := P c) (e p c) (t := xt P t c false) (t' := xt P t c true) (fun a => by unfold xt; split_ifs; exacts [h0 _, le_rfl]) (fun a => by unfold xt; split_ifs; exacts [h0 _, le_rfl])
    (fun a ha => by unfold xt; split_ifs with h; exacts [h1 ⟨c, false, a, h⟩ ha, rfl]) (fun a ha => by unfold xt; split_ifs with h; exacts [h1 ⟨c, true, a, h⟩ ha, rfl]) (e_pt (e := e) t c)
  refine ⟨funext fun ⟨c, b, a⟩ => ?_, key⟩
  cases b
  · show (P c).psi _ a = _; rw [(key c).1, xt_at]
  · show (P c).phi _ a = _; rw [(key c).2.1, xt_at]

theorem co_rep (p : M') : STAIR.pt (ray P e) (co P e p) = p := by
  apply e.injective
  funext c
  rw [e_pt]
  conv_rhs => rw [rep (P := P c) (e p c)]
  congr 1 <;> exact Finset.sum_congr rfl fun a ha => by rw [show a = ((⟨a, ha⟩ : (P c).V) : X c) from rfl, xt_at]; rfl

theorem reg_iff {R : ∀ c, Set (E c)} (hR : Cone P R) {p p' : M'} (h : ∀ i, co P e p i = 0 ↔ co P e p' i = 0) (hp : p ∈ RR e R) : p' ∈ RR e R := fun c => by
  refine hR c _ _ (fun a => ?_) (fun a => ?_) (hp c)
  · by_cases ha : a ∈ (P c).V
    · exact h ⟨c, false, a, ha⟩
    · rw [(supp_V _ ha).1, (supp_V _ ha).1]
  · by_cases ha : a ∈ (P c).V
    · exact h ⟨c, true, a, ha⟩
    · rw [(supp_V _ ha).2, (supp_V _ ha).2]

theorem co_ray (i : Ix P) : (∀ k, co P e (ray P e i) k = if k = i then 1 else 0) ∧ ray P e i = STAIR.pt (ray P e) (fun k => if k = i then 1 else 0) := by
  have h2 : ray P e i = STAIR.pt (ray P e) (fun k => if k = i then 1 else 0) := by
    unfold STAIR.pt
    rw [Finset.sum_eq_single i (fun k _ hk => by beta_reduce; rw [if_neg hk, zero_smul]) (fun h => absurd (Finset.mem_univ _) h)]
    beta_reduce; rw [if_pos rfl, one_smul]
  refine ⟨fun ⟨d, b', a'⟩ => ?_, h2⟩
  obtain ⟨c, b, a⟩ := i
  by_cases hd : d = c
  · subst hd
    have h : ((⟨d, b', a'⟩ : Ix P) = ⟨d, b, a⟩) ↔ b' = b ∧ (a' : X d) = a := ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, fun ⟨k1, k2⟩ => by cases k1; cases Subtype.ext k2; rfl⟩
    rw [if_congr h rfl rfl]
    unfold co ray
    simp only [e.apply_symm_apply, Pi.single_eq_same]
    cases b <;> cases b' <;> simp only [(ray1 a.2).1, (ray1 a.2).2, (ray2 a.2).1, (ray2 a.2).2] <;> simp [(ray1 a.2).1, (ray1 a.2).2, (ray2 a.2).1, (ray2 a.2).2]
  · unfold co ray
    simp only [e.apply_symm_apply, Pi.single_eq_of_ne hd]
    rw [if_neg (fun h => hd (congrArg Sigma.fst h))]
    cases b' <;> simp [zero_c]

end Abs

theorem unitProof_FANDAT : UNIT_FANDAT := by
  intro κ _ _ X E _ _ _ P M' _ _ _ e R c1 c2 hR
  classical
  have ct : Continuous (co P e) := continuous_pi fun ⟨c, b, a⟩ => by
    cases b
    · exact c1 c a
    · exact c2 c a
  have scal : ∀ p (l : ℝ), 0 ≤ l → co P e (l • p) = fun i => l * co P e p i := fun p l hl => by
    have h := (co_new p (t := fun i => l * co P e p i) (fun i => mul_nonneg hl (co_nn p i)) (fun i hi => by rw [hi, mul_zero])).1
    rwa [show STAIR.pt (ray P e) (fun i => l * co P e p i) = l • p by
      conv_rhs => rw [← co_rep (P := P) (e := e) p]
      unfold STAIR.pt; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [mul_smul]] at h
  refine ⟨⟨ct, co_nn, co_rep, isClosed_univ, fun p _ t h0 h1 => ⟨mem_univ _, (co_new p h0 h1).1⟩, fun p _ hp t h0 h1 => ?_⟩, scal, fun p i s hi hs => ?_, fun hd p hp => ?_⟩
  · have h := (co_new p h0 fun i hi => (h1 i).1 hi).1
    exact reg_iff hR (fun i => by rw [h]; exact h1 i) hp
  · set t : Ix P → ℝ := fun k => co P e p k + if k = i then s else 0 with ht
    have t0 : ∀ k, 0 ≤ t k := fun k => by
      by_cases hk : k = i
      · subst hk; simp only [ht, if_true]; linarith
      · simp only [ht, if_neg hk, add_zero]; exact co_nn p k
    have t1 : ∀ k, co P e p k = 0 ↔ t k = 0 := fun k => by
      by_cases hk : k = i
      · subst hk; simp only [ht, if_true]; constructor <;> intro h <;> linarith
      · simp only [ht, if_neg hk, add_zero]
    have hq : p + s • ray P e i = STAIR.pt (ray P e) t := by
      conv_lhs => rw [← co_rep (P := P) (e := e) p]
      unfold STAIR.pt
      simp only [ht, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    obtain ⟨k1, k2⟩ := co_new p t0 fun k => (t1 k).1
    rw [hq]
    refine ⟨fun k => by rw [k1], ⟨fun h => reg_iff hR (fun k => by rw [k1]; exact (t1 k).symm) h, fun h => reg_iff hR (fun k => by rw [k1]; exact t1 k) h⟩, fun c A B h => (k2 c).2.2 A B h, fun c A B => ?_⟩
    have cr := (co_ray (P := P) (e := e) i).1
    refine QF_lin A B (fun a => ?_) (fun a => ?_)
    · by_cases ha : a ∈ (P c).V
      · have h1 := congrFun k1 ⟨c, false, a, ha⟩
        have h2 := cr ⟨c, false, a, ha⟩
        change (P c).psi _ a = co P e p ⟨c, false, a, ha⟩ + _ at h1
        change (P c).psi _ a = _ at h2
        rw [h1, h2]; split_ifs <;> simp <;> rfl
      · rw [(supp_V _ ha).1, (supp_V _ ha).1, (supp_V _ ha).1]; simp
    · by_cases ha : a ∈ (P c).V
      · have h1 := congrFun k1 ⟨c, true, a, ha⟩
        have h2 := cr ⟨c, true, a, ha⟩
        change (P c).phi _ a = co P e p ⟨c, true, a, ha⟩ + _ at h1
        change (P c).phi _ a = _ at h2
        rw [h1, h2]; split_ifs <;> simp <;> rfl
      · rw [(supp_V _ ha).2, (supp_V _ ha).2, (supp_V _ ha).2]; simp
  ·
    have hlt : ∀ l : ℝ, 0 ≤ l → l < 1 → l • p ∈ closure (STAIR.KK (co P e) univ ∩ RR e R) := fun l h0 h1 => by
      have ho : IsOpen {q : M' | ∀ i, co P e q i < 1} := by
        simp only [setOf_forall]
        exact isOpen_iInter_of_finite fun i => isOpen_lt ((continuous_apply i).comp ct) continuous_const
      have hm : l • p ∈ {q : M' | ∀ i, co P e q i < 1} := fun i => by
        rw [scal p l h0]
        have h2 := hp.2 i
        have h3 := co_nn (P := P) (e := e) p i
        show l * co P e p i < 1
        nlinarith
      refine closure_mono ?_ (hd.open_subset_closure_inter ho hm)
      exact fun q hq => ⟨⟨mem_univ _, fun i => (hq.1 i).le⟩, hq.2⟩
    have hc : Tendsto (fun l : ℝ => l • p) (𝓝[<] 1) (𝓝 p) := by
      have h : Continuous fun l : ℝ => l • p := by fun_prop
      have h1 := h.tendsto 1
      rw [one_smul] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine isClosed_closure.mem_of_tendsto hc ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with l hl using hlt l hl.1.le hl.2

theorem unitProof_REGCONE : UNIT_REGCONE := by
  intro B W _ _ _ _ M cs hM χ m hm2 st hst z z' h1 h2
  have key : ∀ w : W, FUSSRAY.wL cs w z = z ↔ FUSSRAY.wL cs w z' = z' := fun w => by
    rw [fix_iff' hM χ hm2 hst, fix_iff' hM χ hm2 hst]
    exact forall_congr' fun x => by simp only [ne_eq, h1 x, h2 x]
  unfold OnMir
  exact exists_congr fun w => and_congr_right fun _ => by rw [← mir_wL, ← mir_wL]; exact key w

end FANDAT
