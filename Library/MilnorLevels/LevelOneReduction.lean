/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevels.CircleCoordinates
public import Library.MilnorLevels.FanLevelOne
public import Library.MilnorLevels.RankTwoPlanes
public import Library.MilnorTools.HopfGeTwo

@[expose] public section

/-!
# From a complete fan to the homotopy type of the Milnor fibre, with level one

HAND PROOF. (1) `half`: in the complete fan of the two copies of `CPF^(m)(W)`, keep the coordinates of a point at the rays of the first copy and drop the others. This is continuous on each closed cone and commutes with the group. It gives an
equivariant homotopy equivalence between `|CPF^(m)(W)|` and the cone of the first copy without the origin (`cpf_cone`). (2) The number of spheres in the wedge is known for each `m ≥ 1` (`rows_all`; for `m = 1` through the
cluster complex). (3) `good_near`: let an invariant form of degree `mh + 2` have a positive real part on this cone away from the origin. The part of the cone in the unit sphere is compact, so each near form also has a positive real part.
In a pencil with one good form only finitely many members are not good (`bad_B`), so a near member is good. Hence a form with positive real part gives a good form with positive real part (`form_71`, `form_of_key`). (4) Rank one
(`form_one`): the form `± x^(2m+2)` works. (5) Rank two and `m = 1` (`form_two`): take `z₁ z₂ (z₁^h + z₂^h)` in the two isotropic coordinates of the plane. On a cone with the rays `ev(t)` and `ev(t + 1 + κh)`, `κ = 0` or `1`, its
value is a polynomial in the two coordinates `a, b ≥ 0`. The coefficients have a real part that is not negative, and those of the pure powers are positive (`coeff_nn`, `edge_val`, `edge_pos`). The invariance under `W` gives the other
cones.

FIDELITY. This is a support file; it states no printed result.
-/


set_option autoImplicit false

section PartLA

noncomputable section

namespace LEVONE

open F1 F74 MILROT

/-- a complete fan in linear coordinates -/
theorem fan_lin {U N ι : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup N] [Module ℝ N] [LinearOrder ι] {ρ : ι → U} {Φ : Finset (Finset ι)} (h : IsCompleteFan ⊤ ρ Φ) (e : U ≃ₗ[ℝ] N) :
    IsCompleteFan (⊤ : Submodule ℝ N) (fun a => e (ρ a)) Φ := by
  have hc : ∀ (c : Finset ι) (x : U), e x ∈ coneOf (fun a => e (ρ a)) c ↔ x ∈ coneOf ρ c := fun c x => by
    constructor
    · rintro ⟨l, hl, h1⟩
      exact ⟨l, hl, e.injective (by rw [h1, map_sum]; exact Finset.sum_congr rfl fun a _ => (map_smul e _ _).symm)⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨l, hl, by rw [map_sum]; exact Finset.sum_congr rfl fun a _ => map_smul e _ _⟩
  refine ⟨h.1, fun _ _ _ _ => trivial, fun c hc' => ?_, fun c h1 c' h2 => ?_, fun x _ => ?_⟩
  · exact (h.2.2.1 c hc').map' e.toLinearMap (LinearMap.ker_eq_bot.2 e.injective)
  · ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [Set.mem_inter_iff, hc, hc, hc, ← h.2.2.2.1 c h1 c' h2]; rfl
  · obtain ⟨y, rfl⟩ := e.surjective x
    obtain ⟨c, h1, h2⟩ := h.2.2.2.2 y trivial
    exact ⟨c, h1, (hc c y).2 h2⟩

section Half

variable {N ι : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [LinearOrder ι] {r : ι → N} {Φ : Finset (Finset ι)}

/-- `x` has the coordinates `l` in the cone `c` -/
def Rep (r : ι → N) (Φ : Finset (Finset ι)) (x : N) (c : Finset ι) (l : ι → ℝ) : Prop := c ∈ Φ ∧ (∀ a, 0 ≤ l a) ∧ (∀ a, a ∉ c → l a = 0) ∧ x = ∑ a ∈ c, l a • r a

theorem rep_ex (h : IsCompleteFan (⊤ : Submodule ℝ N) r Φ) (x : N) : ∃ c l, Rep r Φ x c l := by
  classical
  obtain ⟨c, hc, l, hl, e⟩ := h.2.2.2.2 x trivial
  refine ⟨c, fun a => if a ∈ c then l a else 0, hc, fun a => ?_, fun a ha => if_neg ha, e.trans (Finset.sum_congr rfl fun a ha => by dsimp only; rw [if_pos ha])⟩
  dsimp only; split_ifs with h1; exacts [hl a h1, le_rfl]

theorem rep_uq (h : IsCompleteFan (⊤ : Submodule ℝ N) r Φ) {x : N} {c c' : Finset ι} {l l' : ι → ℝ} (h1 : Rep r Φ x c l) (h2 : Rep r Φ x c' l') : l = l' :=
  fan_uq h h1.1 h2.1 h1.2.1 h2.2.1 h1.2.2.1 h2.2.2.1 (h1.2.2.2.symm.trans h2.2.2.2)

open Classical in
/-- **the retraction**: keep the coordinates with `S`, drop the others -/
def half (r : ι → N) (Φ : Finset (Finset ι)) (S : ι → Prop) (h : IsCompleteFan (⊤ : Submodule ℝ N) r Φ) (x : N) : N :=
  ∑ a ∈ (rep_ex h x).choose, (if S a then (rep_ex h x).choose_spec.choose a else 0) • r a

variable (S : ι → Prop) (h : IsCompleteFan (⊤ : Submodule ℝ N) r Φ)

open Classical in
theorem half_rep {x : N} {c : Finset ι} {l : ι → ℝ} (h1 : Rep r Φ x c l) : half r Φ S h x = ∑ a ∈ c, (if S a then l a else 0) • r a := by
  have h2 := (rep_ex h x).choose_spec.choose_spec
  have h3 := rep_uq h h2 h1
  unfold half
  rw [h3] at h2 ⊢
  have k : ∀ d : Finset ι, (∀ a, a ∉ d → l a = 0) → d ⊆ (rep_ex h x).choose ∪ c → ∑ a ∈ d, (if S a then l a else 0) • r a = ∑ a ∈ (rep_ex h x).choose ∪ c, (if S a then l a else 0) • r a := fun d hd hs =>
    Finset.sum_subset hs fun a _ ha => by rw [hd a ha, ite_self, zero_smul]
  rw [k _ h2.2.2.1 Finset.subset_union_left, k c h1.2.2.1 Finset.subset_union_right]

open Classical in
theorem half_cone {c : Finset ι} (hc : c ∈ Φ) {l : ι → ℝ} (hl : ∀ a ∈ c, 0 ≤ l a) : half r Φ S h (∑ a ∈ c, l a • r a) = ∑ a ∈ c, (if S a then l a else 0) • r a := by
  have h1 : Rep r Φ (∑ a ∈ c, l a • r a) c (fun a => if a ∈ c then l a else 0) :=
    ⟨hc, fun a => by dsimp only; split_ifs with h1; exacts [hl a h1, le_rfl], fun a ha => if_neg ha, Finset.sum_congr rfl fun a ha => by dsimp only; rw [if_pos ha]⟩
  rw [half_rep S h h1]
  exact Finset.sum_congr rfl fun a ha => by rw [if_pos ha]

theorem half_cont : Continuous (half r Φ S h) := by
  classical
  refine (locallyFinite_of_finite fun c : Φ => coneOf r c.1).continuous (Set.eq_univ_of_forall fun x => ?_) (fun c => CIRCLELIFT.cone_closed h c.2) fun c => ?_
  · obtain ⟨c, hc, h1⟩ := h.2.2.2.2 x trivial
    exact Set.mem_iUnion.2 ⟨⟨c, hc⟩, h1⟩
  · obtain ⟨g, hg⟩ := CIRCLELIFT.exists_coord (h.2.2.1 c.1 c.2)
    have cg : Continuous g := g.continuous_of_finiteDimensional
    have cm : Continuous fun x : N => ∑ a ∈ c.1, (if S a then g x a else 0) • r a := continuous_finsetSum _ fun a _ => by
      refine Continuous.smul ?_ continuous_const
      by_cases ha : S a
      · simp only [if_pos ha]; exact (continuous_apply a).comp cg
      · simp only [if_neg ha]; exact continuous_const
    refine cm.continuousOn.congr ?_
    rintro x ⟨l, hl, rfl⟩
    rw [half_cone S h c.2 hl]
    exact Finset.sum_congr rfl fun a ha => by rw [hg l a ha]

/-- the retraction commutes with a linear map that permutes the cones and keeps the half -/
theorem half_eqv (T : N →ₗ[ℝ] N) (hT : Function.Injective T) (τ : ι → ι) (h1 : ∀ c ∈ Φ, c.image τ ∈ Φ) (h2 : ∀ c ∈ Φ, ∀ a ∈ c, T (r a) = r (τ a)) (h3 : ∀ a, S (τ a) ↔ S a) (x : N) :
    half r Φ S h (T x) = T (half r Φ S h x) := by
  classical
  obtain ⟨c, l, hc, l0, l1, rfl⟩ := rep_ex h x
  have hi : Set.InjOn τ (c : Set ι) := fun a ha b hb e => by
    have e1 : r a = r b := hT (by rw [h2 c hc a ha, h2 c hc b hb, e])
    exact congrArg Subtype.val ((h.2.2.1 c hc).injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) e1)
  let l' : ι → ℝ := fun b => ∑ a ∈ c with τ a = b, l a
  have hl' : ∀ a ∈ c, l' (τ a) = l a := fun a ha => by
    change ∑ b ∈ c with τ b = τ a, l b = l a
    refine (Finset.sum_eq_single a (fun b hb hne => ?_) fun h => (h (by simp [ha])).elim)
    exact absurd (hi (Finset.mem_filter.1 hb).1 ha (Finset.mem_filter.1 hb).2) hne
  have e1 : T (∑ a ∈ c, l a • r a) = ∑ b ∈ c.image τ, l' b • r b := by
    rw [Finset.sum_image hi, map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, h2 c hc a ha, hl' a ha]
  rw [e1, half_cone S h (h1 c hc) (l := l') (fun b _ => Finset.sum_nonneg fun a _ => l0 a), half_cone S h hc fun a _ => l0 a, Finset.sum_image hi, map_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [map_smul, h2 c hc a ha, hl' a ha]; simp only [h3 a]

theorem half_id {c : Finset ι} (hc : c ∈ Φ) (hS : ∀ a ∈ c, S a) {x : N} (hx : x ∈ coneOf r c) : half r Φ S h x = x := by
  classical
  obtain ⟨l, hl, rfl⟩ := hx
  rw [half_cone S h hc hl]
  exact Finset.sum_congr rfl fun a ha => by rw [if_pos (hS a ha)]

theorem half_mem (x : N) : ∃ c ∈ Φ, (∀ a ∈ c, S a) ∧ half r Φ S h x ∈ coneOf r c := by
  classical
  obtain ⟨c, l, hc, l0, l1, rfl⟩ := rep_ex h x
  refine ⟨c.filter S, h.1.2 c hc _ (Finset.filter_subset _ _), fun a ha => (Finset.mem_filter.1 ha).2, l, fun a _ => l0 a, ?_⟩
  rw [half_cone S h hc fun a _ => l0 a, Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ => by split_ifs; exacts [rfl, zero_smul _ _]

theorem half_zero {x : N} (hx : half r Φ S h x = 0) : ∃ c ∈ Φ, (∀ a ∈ c, ¬ S a) ∧ x ∈ coneOf r c := by
  classical
  obtain ⟨c, l, hc, l0, l1, rfl⟩ := rep_ex h x
  rw [half_cone S h hc fun a _ => l0 a] at hx
  have h1 : ∀ a ∈ c, (if S a then l a else 0) = 0 := fun a ha =>
    ROTCM.eq_of (h.2.2.1 c hc) (f := fun a => if S a then l a else 0) (g := fun _ => 0) (hx.trans (by simp)) ha
  refine ⟨c.filter fun a => ¬ S a, h.1.2 c hc _ (Finset.filter_subset _ _), fun a ha => (Finset.mem_filter.1 ha).2, l, fun a _ => l0 a, ?_⟩
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  by_cases h2 : S a
  · have := h1 a ha
    rw [if_pos h2] at this
    rw [this, zero_smul]; simp
  · rw [if_pos h2]

end Half

end LEVONE

end

end PartLA

section PartLB

noncomputable section

namespace LEVONE

open F1 F16 F18 F74 CLCHART MILROT FUSSRED

section Per

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)

include hM hm in
/-- **an invariant Fuss fan exists for every `m ≥ 1`** -/
theorem fan_all : ∃ Φ, FUSSRED.IsFussFan cs χ m Φ := by
  classical
  obtain ⟨Φ, h⟩ := FANONE.fan_ex cs hM χ hm
  refine ⟨Φ, h.fan, h.cop, h.setW, fun c hc => ?_⟩
  have hz : ∀ a : Cop Bool (FUSS.FussVtx B), FUSSA1.zt χ m (FUSSA1.zt χ m a) = lft (fun _ => (R3EVEN.fuR χ m)^[m * χ.order + 1]) a := by
    rintro ⟨b, v⟩; cases b <;> rfl
  have h1 : ∀ c ∈ Φ, c.image (lft (fun _ => (R3EVEN.fuR χ m)^[m * χ.order + 1])) ∈ Φ := fun c hc => by
    have h2 := h.setZ _ (h.setZ c hc)
    rw [Finset.image_image] at h2
    convert h2 using 2
    funext a; exact (hz a).symm
  have h3 : ∀ k : ℕ, c.image (lft (fun _ => (R3EVEN.fuR χ m)^[(m * χ.order + 1) * k])) ∈ Φ := fun k => by
    induction k with
    | zero =>
      have : c.image (lft (fun _ : Bool => (R3EVEN.fuR χ m)^[(m * χ.order + 1) * 0])) = c := by
        refine (Finset.image_congr (g := id) fun a _ => ?_).trans Finset.image_id
        rfl
      rw [this]; exact hc
    | succ k ih =>
      have h4 := h1 _ ih
      rw [Finset.image_image] at h4
      convert h4 using 2
      funext a
      obtain ⟨b, v⟩ := a
      change Cop.mk b _ = Cop.mk b _
      congr 1
      change (R3EVEN.fuR χ m)^[(m * χ.order + 1) * (k + 1)] v = (R3EVEN.fuR χ m)^[m * χ.order + 1] ((R3EVEN.fuR χ m)^[(m * χ.order + 1) * k] v)
      rw [← Function.iterate_add_apply]; congr 1; ring
  have h5 := h3 (m * χ.order + 1)
  convert h5 using 1
  refine Finset.image_congr fun a ha => ?_
  obtain ⟨b, v⟩ := a
  have hv : v ∈ verts (P1OF.cpfL cs χ m) := by
    have h6 : ({(⟨b, v⟩ : Cop Bool (FUSS.FussVtx B))} : Finset (Cop Bool (FUSS.FussVtx B))) ∈ Φ := h.fan.1.2 c hc _ (Finset.singleton_subset_iff.2 ha)
    have h7 := (h.cop b {v}).1 (by rw [Finset.image_singleton]; exact h6)
    exact (F18.JoinApi.mem_verts_iff _ _).2 h7
  have hR : ∀ n : ℕ, (R3EVEN.fuR χ m)^[(m * χ.order + 2) * n] v = v := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ, Function.iterate_add_apply, ((FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm).2.2.2.1 v hv).1, ih]
  change Cop.mk b _ = Cop.mk b _
  congr 1
  have e : (m * χ.order + 1) * (m * χ.order + 1) = 1 + (m * χ.order + 2) * (m * χ.order) := by ring
  rw [e]
  change R3EVEN.fuR χ m v = (R3EVEN.fuR χ m)^[1 + (m * χ.order + 2) * (m * χ.order)] v
  rw [Function.iterate_add_apply, hR]; rfl

/-- the fan -/
def FF : Finset (Finset (Cop Bool (FUSS.FussVtx B))) := (fan_all hM χ hm).choose

theorem FF_fan : FUSSRED.IsFussFan cs χ m (FF hM χ hm) := (fan_all hM χ hm).choose_spec

/-- the ray of a vertex of a copy, in complex coordinates -/
def rcv (χ : Bicolouring cs) (m : ℕ) (a : Cop Bool (FUSS.FussVtx B)) : B → ℂ := kap cs (FUSSRAY.ray χ m a.cp a.vx)

/-- `exp(πi/(mh+2))` -/
def eta (χ : Bicolouring cs) (m : ℕ) : ℂ := Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I)

theorem FF_c : IsCompleteFan (⊤ : Submodule ℝ (B → ℂ)) (rcv χ m) (FF hM χ hm) := fan_lin (FF_fan hM χ hm).1 (kap cs)

theorem FF_v {c : Finset (Cop Bool (FUSS.FussVtx B))} (hc : c ∈ FF hM χ hm) {a : Cop Bool (FUSS.FussVtx B)} (ha : a ∈ c) : a.vx ∈ verts (P1OF.cpfL cs χ m) := by
  obtain ⟨b, v⟩ := a
  have h7 := ((FF_fan hM χ hm).2.1 b {v}).1 (by rw [Finset.image_singleton]; exact (FF_fan hM χ hm).1.1.2 c hc _ (Finset.singleton_subset_iff.2 ha))
  exact (F18.JoinApi.mem_verts_iff _ _).2 h7

include hM hm in
theorem rcv_true {v : FUSS.FussVtx B} (hv : v ∈ verts (P1OF.cpfL cs χ m)) : rcv χ m ⟨true, v⟩ = eta χ m • rcv χ m ⟨false, v⟩ := by
  change kap cs (FUSSRAY.ray χ m true v) = eta χ m • kap cs (FUSSRAY.ray χ m false v)
  rw [← (((FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm).1 v hv).2.2.2.1), kap_rot]; rfl

include hM hm in
theorem rc_row (j : ℕ) (g : GG cs (m * χ.order + 2)) (hg : ((g.2 : ℂˣ) : ℂ)⁻¹ = Complex.exp (((2 * Real.pi * (j : ℝ) / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I)) {v : FUSS.FussVtx B} (hv : v ∈ verts (P1OF.cpfL cs χ m)) :
    rcv χ m ⟨false, FUSSRAY.rotT χ m (j, g.1) v⟩ = g • rcv χ m ⟨false, v⟩ := by
  have h1 := FUSSRAY.ray_row (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl hm (j, g.1) hv
  have h2 := congrArg (kap cs) h1
  have h3 : Complex.exp (((2 * Real.pi * (j : ℝ) / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) • rcv χ m ⟨false, FUSSRAY.rotT χ m (j, g.1) v⟩ = LINEZ.gC cs g.1 (rcv χ m ⟨false, v⟩) :=
    (kap_rot _ _).symm.trans (h2.trans (kap_W _ _))
  rw [← hg] at h3
  rw [gg_smul, ← h3, smul_smul, mul_inv_cancel₀ (Units.ne_zero _), one_smul]

include hM hm in
theorem rot_vert (p : ℕ × W) {v : FUSS.FussVtx B} (hv : v ∈ verts (P1OF.cpfL cs χ m)) : FUSSRAY.rotT χ m p v ∈ verts (P1OF.cpfL cs χ m) :=
  (FUSSRAY.Rit (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl hm p.1 (FUSSRAY.W_vert (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl hm p.2 hv)).1

include hM hm in
theorem rcv_row (g : GG cs (m * χ.order + 2)) {a : Cop Bool (FUSS.FussVtx B)} (hv : a.vx ∈ verts (P1OF.cpfL cs χ m)) :
    g • rcv χ m a = rcv χ m (lft (fun _ => FUSSRAY.rotT χ m (stpn χ g, g.1)) a) := by
  obtain ⟨b, v⟩ := a
  have h1 := rc_row hM χ hm _ g (stpn_spec χ g) hv
  cases b
  · exact h1.symm
  · change g • rcv χ m ⟨true, v⟩ = rcv χ m ⟨true, FUSSRAY.rotT χ m (stpn χ g, g.1) v⟩
    rw [rcv_true hM χ hm hv, rcv_true hM χ hm (rot_vert hM χ hm _ hv), h1, smul_comm]

/-- the cone over the first copy of `CPF^(m)(W)` -/
def Cone (χ : Bicolouring cs) (m : ℕ) : Set (B → ℂ) := {y | ∃ s ∈ P1OF.cpfL cs χ m, y ∈ coneOf (fun v => rcv χ m ⟨false, v⟩) s}

theorem cone_half (b : Bool) {c : Finset (Cop Bool (FUSS.FussVtx B))} (hc : c ∈ FF hM χ hm) (h : ∀ a ∈ c, a.cp = b) {y : B → ℂ} (hy : y ∈ coneOf (rcv χ m) c) :
    ∃ s ∈ P1OF.cpfL cs χ m, y ∈ coneOf (fun v => rcv χ m ⟨b, v⟩) s := by
  classical
  have e : (c.image Cop.vx).image (Cop.mk b) = c := by
    rw [Finset.image_image]
    refine (Finset.image_congr (g := id) fun a ha => ?_).trans Finset.image_id
    obtain ⟨b', v⟩ := a
    have := h _ ha
    change b' = b at this
    subst this; rfl
  refine ⟨c.image Cop.vx, ((FF_fan hM χ hm).2.1 b _).1 (by rw [e]; exact hc), ?_⟩
  rw [← e] at hy
  exact (cone_image _ b _ y).1 hy

/-- the retraction onto the cone -/
def rt0 (y : B → ℂ) : B → ℂ := half (rcv χ m) (FF hM χ hm) (fun a => a.cp = false) (FF_c hM χ hm) y

theorem rt0_cont : Continuous (rt0 hM χ hm) := half_cont _ (FF_c hM χ hm)

theorem rt0_G (g : GG cs (m * χ.order + 2)) (y : B → ℂ) : rt0 hM χ hm (g • y) = g • rt0 hM χ hm y := by
  refine half_eqv (fun a => a.cp = false) (FF_c hM χ hm) (DistribSMul.toLinearMap ℝ (B → ℂ) g) (MulAction.injective g) (lft (fun _ => FUSSRAY.rotT χ m (stpn χ g, g.1))) (fun c hc => ?_)
    (fun c hc a ha => rcv_row hM χ hm g (FF_v hM χ hm hc ha)) (fun a => Iff.rfl) y
  exact FUSSRED.fan_rot (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (FF_fan hM χ hm) (stpn χ g, g.1) hc

theorem rt0_mem (y : B → ℂ) : rt0 hM χ hm y ∈ Cone χ m := by
  obtain ⟨c, hc, h1, h2⟩ := half_mem (fun a : Cop Bool (FUSS.FussVtx B) => a.cp = false) (FF_c hM χ hm) y
  exact cone_half hM χ hm false hc h1 h2

theorem rt0_id {y : B → ℂ} (hy : y ∈ Cone χ m) : rt0 hM χ hm y = y := by
  classical
  obtain ⟨s, hs, h⟩ := hy
  refine half_id _ _ (((FF_fan hM χ hm).2.1 false s).2 hs) (fun a ha => ?_) ((cone_image (rcv χ m) false s y).2 h)
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 ha; rfl

theorem rt0_zero {y : B → ℂ} (hy : rt0 hM χ hm y = 0) : ∃ x ∈ Cone χ m, y = eta χ m • x := by
  obtain ⟨c, hc, h1, h2⟩ := half_zero (fun a : Cop Bool (FUSS.FussVtx B) => a.cp = false) (FF_c hM χ hm) hy
  obtain ⟨s, hs, l, hl, rfl⟩ := cone_half hM χ hm true hc (fun a ha => by simpa using h1 a ha) h2
  refine ⟨_, ⟨s, hs, l, hl, rfl⟩, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  dsimp only
  rw [rcv_true hM χ hm (FUSSRAY.face_vert (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl hm hs hv), smul_comm]

include hM hm in
theorem Cone_G (g : GG cs (m * χ.order + 2)) {y : B → ℂ} (hy : y ∈ Cone χ m) : g • y ∈ Cone χ m := by
  rw [← rt0_id hM χ hm hy, ← rt0_G]; exact rt0_mem hM χ hm _

end Per

end LEVONE

end

end PartLB

section PartLC

noncomputable section

namespace LEVONE

open F1 F16 F18 F74 CLCHART MILROT FUSSRED N3REC Module ROTCM ROTHTY

open scoped ContinuousMap

section Orb

attribute [local instance] F16.AtomOf.linearOrder

variable {V V' P : Type} [LinearOrder V] [LinearOrder V'] {X : Finset (Finset V)} {ν : V → V'} (hν : Function.Injective ν) {f : P → V → V} {f' : P → V' → V'} {H : Set P}
  (hX : IsComplex X) (hc : ∀ p ∈ H, ∀ v ∈ verts X, f' p (ν v) = ν (f p v))

/-- the map of the atoms -/
def em' {ν : V → V'} (hν : Function.Injective ν) : AtomOf V ↪ AtomOf V' := ⟨fun a => ⟨a.val.image ν⟩, fun a b h => by
  have := Finset.image_injective hν (AtomOf.mk.inj h)
  obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; dsimp only at this; rw [this]⟩

include hX in
theorem mem_v {s : Finset V} (hs : s ∈ X) {v : V} (hv : v ∈ s) : v ∈ verts X := (F18.JoinApi.mem_verts_iff _ _).2 (hX.2 s hs _ (Finset.singleton_subset_iff.2 hv))

include hν hX hc in
theorem inv_im {s : Finset V} (hs : s ∈ X) : (∀ T ∈ f' '' H, (s.image ν).image T = s.image ν) ↔ ∀ T ∈ f '' H, s.image T = s := by
  have h : ∀ p ∈ H, (s.image ν).image (f' p) = (s.image (f p)).image ν := fun p hp => by
    rw [Finset.image_image, Finset.image_image]; exact Finset.image_congr fun v hv => hc p hp v (mem_v hX hs hv)
  constructor
  · rintro hi _ ⟨p, hp, rfl⟩; exact Finset.image_injective hν (by rw [← h p hp]; exact hi _ ⟨p, hp, rfl⟩)
  · rintro hi _ ⟨p, hp, rfl⟩; rw [h p hp, hi _ ⟨p, hp, rfl⟩]

include hν in
theorem mem_im {s : Finset V} : s.image ν ∈ X.image (fun t => t.image ν) ↔ s ∈ X := by
  rw [Finset.mem_image]
  exact ⟨fun ⟨t, ht, e⟩ => Finset.image_injective hν e ▸ ht, fun h => ⟨s, h, rfl⟩⟩

include hν hX hc in
theorem atoms_im {a : Finset V'} : a ∈ atomsS (X.image fun t => t.image ν) (f' '' H) ↔ ∃ s ∈ atomsS X (f '' H), s.image ν = a := by
  constructor
  · intro ha
    obtain ⟨h1, h2, h3, h4⟩ := mem_atomsS.1 ha
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h1
    refine ⟨s, mem_atomsS.2 ⟨hs, Finset.image_nonempty.1 h2, (inv_im hν hX hc hs).1 h3, fun t ht hts htn hti => ?_⟩, rfl⟩
    exact Finset.image_injective hν (h4 _ ((mem_im hν).2 ht) (Finset.image_subset_image hts) (htn.image _) ((inv_im hν hX hc ht).2 hti))
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := mem_atomsS.1 hs
    refine mem_atomsS.2 ⟨(mem_im hν).2 h1, h2.image _, (inv_im hν hX hc h1).2 h3, fun t ht hts htn hti => ?_⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 ht
    rw [h4 r hr ((Finset.image_subset_image_iff hν).1 hts) (Finset.image_nonempty.1 htn) ((inv_im hν hX hc hr).1 hti)]

theorem un_im (A : Finset (AtomOf V)) : (A.map (em' hν)).biUnion AtomOf.val = (A.biUnion AtomOf.val).image ν := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hv⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨w, ⟨a, ha, hw⟩, rfl⟩
  · rintro ⟨w, ⟨a, ha, hw⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, Finset.mem_image_of_mem _ hw⟩

include hX hc in
/-- the orbit complex of the image of a complex -/
theorem orbit_im : orbitS (X.image fun t => t.image ν) (f' '' H) = (orbitS X (f '' H)).image (Finset.map (em' hν)) := by
  classical
  ext A
  refine Iff.trans mem_orbitS (Iff.trans ?_ Finset.mem_image.symm)
  constructor
  · rintro ⟨h1, h2⟩
    have hA : (((atomsS X (f '' H)).map (AtomOf.emb V)).filter fun a => em' hν a ∈ A).map (em' hν) = A := by
      ext x
      rw [Finset.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact (Finset.mem_filter.1 ha).2
      · intro hx
        obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 (h1 hx)
        obtain ⟨s, hs, rfl⟩ := (atoms_im hν hX hc).1 ht
        exact ⟨⟨s⟩, Finset.mem_filter.2 ⟨Finset.mem_map_of_mem _ hs, hx⟩, rfl⟩
    refine ⟨_, mem_orbitS.2 ⟨Finset.filter_subset _ _, ?_⟩, hA⟩
    rw [← hA, un_im hν] at h2
    exact (mem_im hν).1 h2
  · rintro ⟨A', hA', rfl⟩
    obtain ⟨h1, h2⟩ := mem_orbitS.1 hA'
    refine ⟨fun x hx => ?_, by rw [un_im hν]; exact (mem_im hν).2 h2⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 (h1 ha)
    exact Finset.mem_map.2 ⟨_, (atoms_im hν hX hc).2 ⟨t, ht, rfl⟩, rfl⟩

end Orb

section Count

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs)

local notation "J" => N3Mixed.jv (B := B)

/-- `(j, w) ↦ ((h+1) j, w)`: the rotation of `CPF(W)` turns against the rotation of `CPF^(1)(W)` -/
def flp (χ : Bicolouring cs) (p : ℕ × W) : ℕ × W := ((χ.order + 1) * p.1, p.2)

theorem rot_flp (j : ℕ) (z : (B →₀ ℝ) × (B →₀ ℝ)) :
    ROTCM.rotL B (2 * Real.pi * (j : ℝ) / (((1 : ℕ) : ℝ) * (χ.order : ℝ) + 2)) (ROTCM.rotL B (2 * Real.pi * (((χ.order + 1) * j : ℕ) : ℝ) / ((χ.order : ℝ) + 2)) z) = z := by
  apply (kap cs).injective
  rw [kap_rot, kap_rot, smul_smul, ← Complex.exp_add]
  have h : ((2 * Real.pi * (j : ℝ) / (((1 : ℕ) : ℝ) * (χ.order : ℝ) + 2) : ℝ) : ℂ) * Complex.I + ((2 * Real.pi * (((χ.order + 1) * j : ℕ) : ℝ) / ((χ.order : ℝ) + 2) : ℝ) : ℂ) * Complex.I = (j : ℕ) * (2 * Real.pi * Complex.I) := by
    have h0 : ((χ.order : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : χ.order + 2 ≠ 0)
    push_cast
    rw [one_mul]
    field_simp
    ring
  rw [h, Complex.exp_nat_mul_two_pi_mul_I, one_smul]

include hM in
/-- the rotation of `CPF^(1)(W)` in the model `CPF(W)` -/
theorem rot_one (p : ℕ × W) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : FUSSRAY.rotT χ 1 p (J v) = J (ROTCM.rowT χ (flp χ p) v) := by
  obtain ⟨⟨ω, k, hω, hk⟩, -⟩ := FANCOUNT.unitProof_FANCOUNT B W M cs hM χ
  obtain ⟨h1, h2⟩ := ROTCM.ray_row cs χ k hk false (flp χ p) (v := v) hv
  have h3 := rot_vert hM χ le_rfl p (FANONE.vert_one cs χ hM hv)
  have h4 : ROTCM.rotL B (2 * Real.pi * (p.1 : ℝ) / (((1 : ℕ) : ℝ) * (χ.order : ℝ) + 2)) (FUSSRAY.ray χ 1 false (FUSSRAY.rotT χ 1 p (J v))) = FUSSRAY.wL cs p.2 (FUSSRAY.ray χ 1 false (J v)) := FUSSRAY.ray_row (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl le_rfl p (FANONE.vert_one cs χ hM hv)
  have r1 : FUSSRAY.ray χ 1 false (J v) = xiRay χ k ⟨false, v⟩ := FANONE.ray_one cs χ hM hk ⟨false, v⟩ hv
  have r2 : FUSSRAY.ray χ 1 false (J (ROTCM.rowT χ (flp χ p) v)) = xiRay χ k ⟨false, ROTCM.rowT χ (flp χ p) v⟩ := FANONE.ray_one cs χ hM hk ⟨false, ROTCM.rowT χ (flp χ p) v⟩ h2
  have h5 : ROTCM.rotL B (2 * Real.pi * (p.1 : ℝ) / (((1 : ℕ) : ℝ) * (χ.order : ℝ) + 2)) (FUSSRAY.ray χ 1 false (J (ROTCM.rowT χ (flp χ p) v))) = FUSSRAY.wL cs p.2 (FUSSRAY.ray χ 1 false (J v)) := by
    rw [r2, h1, r1]
    exact rot_flp χ p.1 _
  have h6 := congrArg (kap cs) (h4.trans h5.symm)
  rw [kap_rot, kap_rot] at h6
  have h8 : FUSSRAY.ray χ 1 false (FUSSRAY.rotT χ 1 p (J v)) = FUSSRAY.ray χ 1 false (J (ROTCM.rowT χ (flp χ p) v)) := (kap cs).injective (smul_right_injective _ (Complex.exp_ne_zero _) h6)
  have h9 := FANONE.vert_one cs χ hM h2
  exact FUSSRAY.ray_inj' (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl (le_refl 1) h3 h9 h8

include hM in
/-- **the wedge count for every `m ≥ 1`** -/
theorem rows_all {m : ℕ} (hm : 1 ≤ m) (H : Set (ℕ × W)) :
    Nonempty (P7C55S.Realization (orbitS (FUSSRAY.cpfmOn cs χ m (ROTCM.fixSet cs ∅)) (FUSSRAY.rotT χ m '' H)) ≃ₕ
      P7C55S.SphereWedge ((finrank ℂ (ROTLEV.EM cs χ m ∅ H) : ℤ) - 1) ((m * χ.order + 1) ^ finrank ℂ (ROTLEV.EM cs χ m ∅ H))) := by
  rcases Nat.lt_or_ge m 2 with h | h
  · obtain rfl : m = 1 := by omega
    let Q := CoxFactor.mk B M W cs χ hM
    have h1 := (ROTHTY.unitProof_ROTHTY.2.1 Q ∅ (flp χ '' H)).1
    have e0 : ∀ x : B →₀ ℝ, x ∈ ROTCM.fixSet cs ∅ := fun x => by unfold ROTCM.fixSet; simp
    have e1 : ROTCM.cpfOn cs χ (ROTCM.fixSet cs ∅) = cpf cs χ := by
      ext t; unfold ROTCM.cpfOn; simp only [Finset.mem_filter]; exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ => e0 _⟩⟩
    have e2 : FUSSRAY.cpfmOn cs χ 1 (ROTCM.fixSet cs ∅) = P1OF.cpfL cs χ 1 := by
      ext t; unfold FUSSRAY.cpfmOn; simp only [Finset.mem_filter]; exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ => e0 _⟩⟩
    have e3 : P1OF.cpfL cs χ 1 = (cpf cs χ).image fun t => t.image J := by
      ext f
      rw [FANONE.faces_one cs χ hM, Finset.mem_image]
      exact exists_congr fun s => and_congr Iff.rfl eq_comm
    have hX : IsComplex (cpf cs χ) := F16.cpf_isComplex cs χ
    have e4 := orbit_im (X := cpf cs χ) (ν := J) N3Mixed.jv_inj (f := fun p => ROTCM.rowT χ (flp χ p)) (f' := FUSSRAY.rotT χ 1) (H := H) hX fun p _ v hv => rot_one hM χ p hv
    have e5 : (fun p => ROTCM.rowT χ (flp χ p)) '' H = ROTCM.rowT χ '' (flp χ '' H) := (Set.image_image _ _ _).symm
    have hr : finrank ℂ (ROTHOM.EF Q ∅ (flp χ '' H)) = finrank ℂ (ROTLEV.EM cs χ 1 ∅ H) := by
      have a1 := ROTLEV.finrank_EM cs χ 1 ∅ H
      have a2 := ROTHOM.finrank_rowFix Q (((fun g => ((0 : ℕ), g)) '' (∅ : Set W)) ∪ (flp χ '' H))
      have a3 : FUSSRAY.eigS χ 1 (ROTCM.fixSet cs ∅) H = ROTCM.rowFix χ (((fun g => ((0 : ℕ), g)) '' (∅ : Set W)) ∪ (flp χ '' H)) := by
        ext z
        refine (FUSSRAY.mem_eigS (Q := CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) (m := 1) (ROTCM.fixSet cs ∅) H z).trans (Iff.trans ?_ (ROTCM.mem_rowFix Q _ z).symm)
        rw [Set.image_empty, Set.empty_union]
        have key : ∀ p : ℕ × W, FUSSRAY.wL cs p.2 z = ROTCM.rotL B (2 * Real.pi * (p.1 : ℝ) / (((1 : ℕ) : ℝ) * (χ.order : ℝ) + 2)) z ↔ ROTCM.rowL χ (flp χ p) z = z := fun p => by
          have k1 : ROTCM.rowL χ (flp χ p) z = ROTCM.rotL B (2 * Real.pi * (((χ.order + 1) * p.1 : ℕ) : ℝ) / ((χ.order : ℝ) + 2)) (FUSSRAY.wL cs p.2 z) := rfl
          have inj : Function.Injective (ROTCM.rotL B (2 * Real.pi * (p.1 : ℝ) / (((1 : ℕ) : ℝ) * (χ.order : ℝ) + 2))) := fun x y hxy => by
            apply (kap cs).injective
            have h6 := congrArg (kap cs) hxy
            rw [kap_rot, kap_rot] at h6
            exact smul_right_injective _ (Complex.exp_ne_zero _) h6
          rw [k1]
          exact Iff.trans (by rw [rot_flp]) inj.eq_iff
        constructor
        · rintro ⟨-, h⟩ _ ⟨p, hp, rfl⟩; exact (key p).1 (h p hp)
        · intro h; exact ⟨⟨e0 _, e0 _⟩, fun p hp => (key p).2 (h _ ⟨p, hp, rfl⟩)⟩
      have a4 : finrank ℂ (ROTHOM.EF Q ∅ (flp χ '' H)) = finrank ℂ (ROTHOM.EC χ (((fun g => ((0 : ℕ), g)) '' (∅ : Set W)) ∪ (flp χ '' H))) := rfl
      rw [a4]
      rw [a3] at a1
      have a5 : 2 * finrank ℂ (ROTLEV.EM cs χ 1 ∅ H) = 2 * finrank ℂ (ROTHOM.EC χ (((fun g => ((0 : ℕ), g)) '' (∅ : Set W)) ∪ (flp χ '' H))) := a1.symm.trans a2
      omega
    rw [e2, e3, e4, e5]
    change Nonempty (P7C55S.Realization (orbitS (ROTCM.cpfOn cs χ (ROTCM.fixSet cs ∅)) (ROTCM.rowT χ '' (flp χ '' H))) ≃ₕ _) at h1
    rw [e1, hr] at h1
    obtain ⟨u⟩ := h1
    obtain ⟨v⟩ := ROTHTY.real_map (em' (N3Mixed.jv_inj (B := B))) (orbitS_isComplex (𝒯 := ROTCM.rowT χ '' (flp χ '' H)) hX)
    rw [one_mul]
    exact ⟨v.symm.trans u⟩
  · exact (ROTHTY.unitProof_ROTHTY.2.2.1 B W M cs hM χ m h ∅ H).1

end Count

end LEVONE

end

end PartLC

section PartLD

noncomputable section

namespace LEVONE

section RG

open Module F1 F16 F74 F18 FUSS P1OF ROTCM FUSSRAY ROTHTY MILROT

open scoped ContinuousMap

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Parts

variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ}

include hχ in
/-- the fixed part of the cone over the first copy, without 0, has the homotopy type of the complex of the rotation rows -/
theorem real_rows_all (hm1 : 1 ≤ m) (D : Set Q.G) (H : Set (ℕ × Q.G)) {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] (L : eigS χ m (fixSet Q.cs D) H ≃ₗ[ℝ] N) :
    Nonempty (P7C55S.Realization (orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (rotT χ m '' H)) ≃ₕ
      ↥{x : N | x ≠ 0 ∧ ∃ s ∈ P1OF.cpfL Q.cs χ m, ((L.symm x : eigS χ m (fixSet Q.cs D) H) : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) ∈ coneOf (fun v => ray χ m false v) s}) := by
  obtain ⟨Φ, hF⟩ := fan_all Q.irr χ hm1
  let H' : Set (ℕ × Q.G) := ((fun g => ((0 : ℕ), g)) '' D) ∪ H
  have hD : (fun g => R3EVEN.fuAct Q.cs g) '' D ∪ rotT χ m '' H = rotT χ m '' H' := by
    rw [Set.image_union, Set.image_image]; rfl
  have hK : orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (rotT χ m '' H) = orbitS (P1OF.cpfL Q.cs χ m) (rotT χ m '' H') := by
    rw [FUSSRED.orbitS_part (FUSSRED.mem_on Q hχ hm1 D), hD]
  let ℋ : Set ((FUSSRED.Cop Bool (FussVtx Q.B) → FUSSRED.Cop Bool (FussVtx Q.B)) × (((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) →ₗ[ℝ] ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)))) :=
    (fun p => (FUSSRED.lft fun _ => rotT χ m p, FUSSRED.lin Q (-FUSSRED.ang Q χ m p.1) p.2)) '' H'
  have hT := traceS hF.1 ℋ
    (by
      rintro _ ⟨p, _, rfl⟩ c hc ⟨b, v⟩ ha
      exact FUSSRED.ray_row' Q hχ hm1 b p (FUSSRED.fan_vert Q hχ hm1 hF hc ha))
    (by
      rintro _ ⟨p, _, rfl⟩ c hc
      exact FUSSRED.fan_rot Q hF p hc)
  have e1 : Prod.fst '' ℋ = FUSSRED.lft '' ((fun T => fun _ : Bool => T) '' (rotT χ m '' H')) := by simp only [ℋ, Set.image_image]
  have e2 : (⊤ ⊓ ⨅ σ ∈ Prod.snd '' ℋ, LinearMap.ker (σ - 1) : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) = eigS χ m (fixSet Q.cs D) H := by
    ext z
    rw [fix_iff, mem_eigS, FUSSRED.mem_YC]
    constructor
    · intro h
      have h' : ∀ p ∈ H', FUSSRED.lin Q (-FUSSRED.ang Q χ m p.1) p.2 z = z := fun p hp => h.2 _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨fun g hg => ?_, fun p hp => (FUSSRED.lin_fix Q _ _ z).1 (h' p (Or.inr hp))⟩
      have := (FUSSRED.lin_fix Q _ _ z).1 (h' (0, g) (Or.inl ⟨g, hg, rfl⟩))
      rw [this]; unfold FUSSRED.ang; rw [rotL_apply]; simp
    · rintro ⟨h1, h2⟩
      refine ⟨Submodule.mem_top, ?_⟩
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine (FUSSRED.lin_fix Q _ _ z).2 ?_
      rcases hp with ⟨g, hg, rfl⟩ | hp
      · rw [h1 g hg]; unfold FUSSRED.ang; rw [rotL_apply]; simp
      · exact h2 p hp
  rw [e1, e2] at hT
  have hcx := cpf_cx Q hχ hm1
  have i0 := half_eqM (𝒯 := (fun T => fun _ : Bool => T) '' (rotT χ m '' H')) hF.1.1 hF.2.1 false
  rw [FUSSRED.at_const, ← hK] at i0
  have hKc : IsComplex (orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (rotT χ m '' H)) := hK ▸ orbitS_isComplex hcx
  obtain ⟨e⟩ := half_real hT hKc (FUSSRED.atomEmb false) i0 L
  have e3 : Kc (orbitSum fun a : FUSSRED.Cop Bool (FussVtx Q.B) => ray χ m a.cp a.vx) (orbitS Φ (FUSSRED.lft '' ((fun T => fun _ : Bool => T) '' (rotT χ m '' H'))))
      (FUSSRED.hf Φ ((fun T => fun _ : Bool => T) '' (rotT χ m '' H')) false) L =
      {x : N | x ≠ 0 ∧ ∃ s ∈ P1OF.cpfL Q.cs χ m, ((L.symm x : eigS χ m (fixSet Q.cs D) H) : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) ∈ coneOf (fun v => ray χ m false v) s} := by
    ext x
    refine and_congr Iff.rfl ?_
    refine (orb_cone hF.1 _ hT (L.symm x).2).trans (exists_congr fun s => and_congr (hF.2.1 false s) ?_)
    exact cone_image (fun a : FUSSRED.Cop Bool (FussVtx Q.B) => ray χ m a.cp a.vx) false s _
  rw [e3] at e
  exact ⟨e⟩

end Parts

end RG

open F1 F16 F18 F74 CLCHART MILROT FUSSRED N3REC Module

open scoped ContinuousMap

section Per

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

/-- `Ψ` commutes with `W` and with multiplication by `exp(πi/(mh+2))` -/
structure IsEqv (χ : Bicolouring cs) (m : ℕ) (Ψ : (B → ℂ) ≃ₜ (B → ℂ)) : Prop where
  W : ∀ (w : W) z, Ψ (LINEZ.gC cs w z) = LINEZ.gC cs w (Ψ z)
  E : ∀ z, Ψ (eta χ m • z) = eta χ m • Ψ z

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {Ψ : (B → ℂ) ≃ₜ (B → ℂ)} (hΨ : IsEqv χ m Ψ)

theorem eta_pow : eta χ m ^ (m * χ.order + 2) = -1 := by
  unfold eta
  rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]; congr 1
  have : ((m : ℂ) * (χ.order : ℕ) + 2) ≠ 0 := by exact_mod_cast (by omega : m * χ.order + 2 ≠ 0)
  push_cast; field_simp

theorem eta_ne : eta χ m ≠ 1 := fun h => by
  have := eta_pow (m := m) χ
  rw [h, one_pow] at this; norm_num at this

include hΨ in
theorem ps_zero : Ψ 0 = 0 := by
  have h := hΨ.E 0
  rw [smul_zero] at h
  have h2 : (eta χ m - 1) • Ψ 0 = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
  exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (eta_ne χ))

include hΨ in
theorem ps_ne {z : B → ℂ} : Ψ z ≠ 0 ↔ z ≠ 0 :=
  not_congr ⟨fun h => Ψ.injective (h.trans (ps_zero χ hΨ).symm), fun h => by rw [h, ps_zero χ hΨ]⟩

include hΨ in
theorem ps_rot (j : ℕ) (z : B → ℂ) : Ψ (Complex.exp (((2 * Real.pi * (j : ℝ) / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) • z) = Complex.exp (((2 * Real.pi * (j : ℝ) / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) • Ψ z := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : Complex.exp (((2 * Real.pi * ((j + 1 : ℕ) : ℝ) / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) =
        eta χ m * (eta χ m * Complex.exp (((2 * Real.pi * (j : ℝ) / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I)) := by
      unfold eta
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [e, mul_smul, mul_smul, hΨ.E, hΨ.E, ih, mul_smul, mul_smul]

include hΨ in
theorem ps_G (g : GG cs (m * χ.order + 2)) (z : B → ℂ) : Ψ (g • z) = g • Ψ z := by
  rw [gg_smul, gg_smul]
  obtain ⟨j, hj⟩ := root_ex χ g.2
  rw [hj, ps_rot χ hΨ, hΨ.W]

include hΨ in
theorem psi_G (g : GG cs (m * χ.order + 2)) (z : B → ℂ) : Ψ.symm (g • z) = g • Ψ.symm z :=
  Ψ.injective (by rw [Homeomorph.apply_symm_apply, ps_G χ hΨ, Homeomorph.apply_symm_apply])

/-- the inverse image under `Ψ` of the cone over the first copy of `CPF^(m)(W)`, without `0`, as an invariant set -/
def KP : SubMulAction (GG cs (m * χ.order + 2)) (B → ℂ) := ⟨{z | z ≠ 0 ∧ Ψ z ∈ Cone χ m}, fun g z hz =>
  ⟨fun h => hz.1 ((smul_eq_zero_iff_eq g).1 h), by change Ψ (g • z) ∈ _; rw [ps_G χ hΨ]; exact Cone_G hM χ hm g hz.2⟩⟩

/-- the retraction in the coordinates of the source of `Ψ` -/
def rr1 (z : B → ℂ) : B → ℂ := Ψ.symm (rt0 hM χ hm (Ψ z))

theorem rr1_cont : Continuous (rr1 hM χ hm (Ψ := Ψ)) := Ψ.symm.continuous.comp ((rt0_cont hM χ hm).comp Ψ.continuous)

include hΨ in
theorem rr1_G (g : GG cs (m * χ.order + 2)) (z : B → ℂ) : rr1 hM χ hm (Ψ := Ψ) (g • z) = g • rr1 hM χ hm (Ψ := Ψ) z := by
  unfold rr1; rw [ps_G χ hΨ, rt0_G, psi_G χ hΨ]

theorem rr1_id {z : B → ℂ} (hz : z ∈ KP hM χ hm hΨ) : rr1 hM χ hm (Ψ := Ψ) z = z := by
  unfold rr1; rw [rt0_id hM χ hm hz.2, Homeomorph.symm_apply_apply]

theorem rr1_mem {z : B → ℂ} (hz : rr1 hM χ hm (Ψ := Ψ) z ≠ 0) : rr1 hM χ hm (Ψ := Ψ) z ∈ KP hM χ hm hΨ :=
  ⟨hz, by unfold rr1; rw [Homeomorph.apply_symm_apply]; exact rt0_mem hM χ hm _⟩

theorem rr1_zero {z : B → ℂ} (h0 : z ≠ 0) (hz : rr1 hM χ hm (Ψ := Ψ) z = 0) : ∃ y ∈ KP hM χ hm hΨ, z = eta χ m • y := by
  have h1 : rt0 hM χ hm (Ψ z) = 0 := by
    have h2 := congrArg Ψ hz
    unfold rr1 at h2
    rwa [Homeomorph.apply_symm_apply, ps_zero χ hΨ] at h2
  obtain ⟨x, hx, e⟩ := rt0_zero hM χ hm h1
  have e2 : z = eta χ m • Ψ.symm x := Ψ.injective (by rw [hΨ.E, Homeomorph.apply_symm_apply, e])
  exact ⟨_, ⟨fun h => h0 (by rw [e2, h, smul_zero]), by rw [Homeomorph.apply_symm_apply]; exact hx⟩, e2⟩

include hM in
theorem fin_eig (H : Subgroup (GG cs (m * χ.order + 2))) : finrank ℂ (ROTLEV.EM cs χ m ∅ (prs χ H)) = finrank ℂ (fxS (Z := B → ℂ) H) := by
  obtain ⟨L, -⟩ := lin_eig hM χ H
  have h1 := ROTLEV.finrank_EM cs χ m ∅ (prs χ H)
  have h2 : finrank ℝ ((fxS (Z := B → ℂ) H).restrictScalars ℝ) = 2 * finrank ℂ (fxS (Z := B → ℂ) H) := finrank_real_of_complex (fxS (Z := B → ℂ) H)
  have h3 := L.finrank_eq
  omega

theorem KP_wedge (H : Subgroup (GG cs (m * χ.order + 2))) :
    Nonempty (Fx H (KP hM χ hm hΨ) ≃ₕ P7C55S.SphereWedge ((finrank ℂ (fxS (Z := B → ℂ) H) : ℤ) - 1) ((m * χ.order + 1) ^ finrank ℂ (fxS (Z := B → ℂ) H))) := by
  obtain ⟨L, hL⟩ := lin_eig hM χ H
  have h1 := rows_all hM χ hm (prs χ H)
  rw [fin_eig hM χ H] at h1
  obtain ⟨u⟩ := h1
  obtain ⟨v⟩ := real_rows_all (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl hm ∅ (prs χ H) L
  have hfix : ∀ z : B → ℂ, z ∈ fxS (Z := B → ℂ) H ↔ Ψ z ∈ fxS (Z := B → ℂ) H := fun z => by
    constructor
    · intro h g hg; rw [← ps_G χ hΨ, h g hg]
    · intro h g hg; exact Ψ.injective (by rw [ps_G χ hΨ, h g hg])
  have hT1 : ∀ x : Fx H (KP hM χ hm hΨ), Ψ x.1.1 ∈ (fxS (Z := B → ℂ) H).restrictScalars ℝ := fun x => (hfix _).1 fun g hg => congrArg Subtype.val (x.2 g hg)
  let T : Set ((fxS (Z := B → ℂ) H).restrictScalars ℝ) := {x | x ≠ 0 ∧ ∃ s ∈ P1OF.cpfL cs χ m, ((L.symm x : FUSSRAY.eigS χ m (ROTCM.fixSet cs ∅) (prs χ H)) : (B →₀ ℝ) × (B →₀ ℝ)) ∈ F74.coneOf (fun v => FUSSRAY.ray χ m false v) s}
  have hc : ∀ (s : Finset (FUSS.FussVtx B)) (y : (B →₀ ℝ) × (B →₀ ℝ)), y ∈ coneOf (fun v => FUSSRAY.ray χ m false v) s ↔ kap cs y ∈ coneOf (fun v => rcv χ m ⟨false, v⟩) s := fun s y => by
    constructor
    · rintro ⟨l, hl, rfl⟩; exact ⟨l, hl, by rw [map_sum]; exact Finset.sum_congr rfl fun a _ => map_smul (kap cs) _ _⟩
    · rintro ⟨l, hl, h1⟩; exact ⟨l, hl, (kap cs).injective (by rw [h1, map_sum]; exact Finset.sum_congr rfl fun a _ => (map_smul (kap cs) _ _).symm)⟩
  have hT : ∀ x, x ∈ T ↔ (x : B → ℂ) ≠ 0 ∧ (x : B → ℂ) ∈ Cone χ m := fun x => by
    refine and_congr (not_congr Subtype.ext_iff) (exists_congr fun s => and_congr Iff.rfl ?_)
    rw [hc, hL]
  have hT2 : ∀ x : Fx H (KP hM χ hm hΨ), (⟨Ψ x.1.1, hT1 x⟩ : (fxS (Z := B → ℂ) H).restrictScalars ℝ) ∈ T := fun x =>
    (hT _).2 ⟨(ps_ne χ hΨ).2 x.1.2.1, x.1.2.2⟩
  have hT3 : ∀ y : T, Ψ.symm y.1.1 ∈ KP hM χ hm hΨ := fun y => by
    have h2 := (hT y.1).1 y.2
    refine ⟨fun h => h2.1 ?_, by rw [Homeomorph.apply_symm_apply]; exact h2.2⟩
    have := congrArg Ψ h
    rwa [Homeomorph.apply_symm_apply, ps_zero χ hΨ] at this
  have hT4 : ∀ y : T, (⟨Ψ.symm y.1.1, hT3 y⟩ : KP hM χ hm hΨ) ∈ Fx H (KP hM χ hm hΨ) := fun y g hg => Subtype.ext ((hfix _).2 (by rw [Homeomorph.apply_symm_apply]; exact y.1.2) g hg)
  have c1 : Continuous fun x : Fx H (KP hM χ hm hΨ) => (⟨Ψ x.1.1, hT1 x⟩ : (fxS (Z := B → ℂ) H).restrictScalars ℝ) := (Ψ.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk hT1
  have c2 : Continuous fun y : T => (⟨Ψ.symm y.1.1, hT3 y⟩ : KP hM χ hm hΨ) := (Ψ.symm.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk hT3
  let E : Fx H (KP hM χ hm hΨ) ≃ₜ T :=
    { toFun := fun x => ⟨⟨Ψ x.1.1, hT1 x⟩, hT2 x⟩
      invFun := fun y => ⟨⟨Ψ.symm y.1.1, hT3 y⟩, hT4 y⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (Ψ.symm_apply_apply _))
      right_inv := fun y => Subtype.ext (Subtype.ext (Ψ.apply_symm_apply _))
      continuous_toFun := c1.subtype_mk hT2
      continuous_invFun := c2.subtype_mk hT4 }
  exact ⟨E.toHomotopyEquiv.trans (v.symm.trans u)⟩

end Per

end LEVONE

end

end PartLD

section PartLE

noncomputable section

namespace LEVONE

open F1 F16 F18 F74 CLCHART MILROT N3REC HXP3T95HT

open MvPolynomial (eval pderiv)

section Per

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)

include hM hm in
theorem rc_inj {v v' : FUSS.FussVtx B} (hv : v ∈ verts (P1OF.cpfL cs χ m)) (hv' : v' ∈ verts (P1OF.cpfL cs χ m)) (h : rc χ (m := m) v = rc χ (m := m) v') : v = v' :=
  FUSSRAY.ray_inj' (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl hm hv hv' ((kap cs).injective h)

/-- the vertex `R^j (w v)` for `ζ^(-1) = exp(2πij/D)` -/
def mvx (g : GG cs (m * χ.order + 2)) (v : VT χ m) : VT χ m := ⟨FUSSRAY.rotT χ m (stpn χ g, g.1) (vv v), rot_vert hM χ hm _ (vv_mem v)⟩

theorem mvx_rc (g : GG cs (m * χ.order + 2)) (v : VT χ m) : rc χ (m := m) (vv (mvx hM χ hm g v)) = g • rc χ (m := m) (vv v) := rc_row hM χ hm _ g (stpn_spec χ g) (vv_mem v)

include hM hm in
theorem vt_ext {v v' : VT χ m} (h : rc χ (m := m) (vv v) = rc χ (m := m) (vv v')) : v = v' := vv_inj (rc_inj hM χ hm (vv_mem v) (vv_mem v') h)

/-- the action of `W × μ_D` on the vertices: `(w, ζ) v = R^j (w v)` for `ζ^(-1) = exp(2πij/D)` -/
@[reducible] def vtA : MulAction (GG cs (m * χ.order + 2)) (VT χ m) where
  smul g v := mvx hM χ hm g v
  one_smul v := vt_ext hM χ hm ((mvx_rc hM χ hm 1 v).trans (one_smul _ _))
  mul_smul g g' v := vt_ext hM χ hm (by
    refine (mvx_rc hM χ hm (g * g') v).trans ?_
    rw [mul_smul, ← mvx_rc hM χ hm g' v, ← mvx_rc hM χ hm g (mvx hM χ hm g' v)]
    rfl)

include hM hm in
theorem kx_fan : ∃ Φ, FUSSRED.IsFussFan cs χ m Φ := fan_all hM χ hm

theorem mvx_kx (g : GG cs (m * χ.order + 2)) {s : Finset (VT χ m)} (hs : s ∈ Kx χ m) : s.image (mvx hM χ hm g) ∈ Kx χ m := by
  obtain ⟨Φ, hF⟩ := kx_fan hM χ hm
  have h1 := (hF.2.1 false _).2 (mem_Kx.1 hs)
  have h2 := FUSSRED.fan_rot (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) hF (stpn χ g, g.1) h1
  refine mem_Kx.2 ((hF.2.1 false _).1 ?_)
  convert h2 using 1
  ext a
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩

include hM hm in
theorem kx_empty : ∅ ∈ Kx χ m := mem_Kx.2 (by
  rw [Finset.image_empty]
  exact (FUSSRAY.cpf_cx (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl hm).1)

include hM hm in
theorem kx_uq {s t : Finset (VT χ m)} (hs : s ∈ Kx χ m) (ht : t ∈ Kx χ m) {a b : VT χ m → ℝ} (a0 : ∀ v, 0 ≤ a v) (b0 : ∀ v, 0 ≤ b v) (a1 : ∀ v, v ∉ s → a v = 0) (b1 : ∀ v, v ∉ t → b v = 0)
    (e : ∑ v, a v • rc χ (m := m) (vv v) = ∑ v, b v • rc χ (m := m) (vv v)) : a = b := by
  classical
  obtain ⟨Φ, hF⟩ := kx_fan hM χ hm
  let ι : VT χ m → FUSSRED.Cop Bool (FUSS.FussVtx B) := fun v => ⟨false, vv v⟩
  have ιi : Function.Injective ι := fun x y h => vv_inj (congrArg FUSSRED.Cop.vx h)
  have im : ∀ u : Finset (VT χ m), u ∈ Kx χ m → u.image ι ∈ Φ := fun u hu => by
    have h1 := (hF.2.1 false _).2 (mem_Kx.1 hu)
    convert h1 using 1
    ext c; simp only [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩
  let ex : (VT χ m → ℝ) → FUSSRED.Cop Bool (FUSS.FussVtx B) → ℝ := fun c x => if h : ∃ v, ι v = x then c h.choose else 0
  have ex1 : ∀ c v, ex c (ι v) = c v := fun c v => by
    have h : ∃ v', ι v' = ι v := ⟨v, rfl⟩
    change (if h : ∃ v', ι v' = ι v then c h.choose else 0) = _
    rw [dif_pos h, ιi h.choose_spec]
  have ex0 : ∀ c, (∀ v, 0 ≤ c v) → ∀ x, 0 ≤ ex c x := fun c hc x => by
    change 0 ≤ (if h : ∃ v', ι v' = x then c h.choose else 0)
    split_ifs with h; exacts [hc _, le_rfl]
  have ex2 : ∀ c (u : Finset (VT χ m)), (∀ v, v ∉ u → c v = 0) → ∀ x, x ∉ u.image ι → ex c x = 0 := fun c u hc x hx => by
    change (if h : ∃ v', ι v' = x then c h.choose else 0) = 0
    split_ifs with h
    · refine hc _ fun h' => hx ?_
      rw [← h.choose_spec]; exact Finset.mem_image_of_mem _ h'
    · rfl
  have ex3 : ∀ c (u : Finset (VT χ m)), (∀ v, v ∉ u → c v = 0) → ∑ v, c v • rc χ (m := m) (vv v) = kap cs (∑ x ∈ u.image ι, ex c x • FUSSRAY.ray χ m x.cp x.vx) := fun c u hc => by
    rw [Finset.sum_image ιi.injOn, map_sum]
    refine (Finset.sum_subset (Finset.subset_univ u) fun v _ hv => by rw [hc v hv, zero_smul]).symm.trans (Finset.sum_congr rfl fun v _ => ?_)
    rw [ex1, map_smul]; rfl
  rw [ex3 a s a1, ex3 b t b1] at e
  have h := fan_uq hF.1 (im s hs) (im t ht) (ex0 a a0) (ex0 b b0) (ex2 a s a1) (ex2 b t b1) ((kap cs).injective e)
  funext v
  rw [← ex1 a v, h, ex1]

theorem cone_kap (s : Finset (FUSS.FussVtx B)) (z : B → ℂ) : z ∈ coneOf (fun v => rcv χ m ⟨false, v⟩) s ↔ (kap cs).symm z ∈ coneOf (fun v => FUSSRAY.ray χ m false v) s := by
  constructor
  · rintro ⟨l, hl, h1⟩; exact ⟨l, hl, (kap cs).injective (by rw [LinearEquiv.apply_symm_apply, h1, map_sum]; exact Finset.sum_congr rfl fun a _ => (map_smul (kap cs) _ _).symm)⟩
  · rintro ⟨l, hl, h1⟩
    refine ⟨l, hl, ?_⟩
    have h2 := congrArg (kap cs) h1
    rw [LinearEquiv.apply_symm_apply, map_sum] at h2
    rw [h2]; exact Finset.sum_congr rfl fun a _ => map_smul (kap cs) _ _

variable {Ψ : (B → ℂ) ≃ₜ (B → ℂ)} (hΨ : IsEqv χ m Ψ)

/-- the image of `K(Ψ)` under `Ψ`: the cone over the complex -/
def CC : SubMulAction (GG cs (m * χ.order + 2)) (B → ℂ) :=
  ⟨{z | Ψ.symm z ∈ KP hM χ hm hΨ}, fun g z hz => by
    change Ψ.symm (g • z) ∈ KP hM χ hm hΨ
    rw [psi_G χ hΨ]; exact (KP hM χ hm hΨ).smul_mem g hz⟩

theorem CC_iff (z : B → ℂ) : z ∈ CC hM χ hm hΨ ↔ z ≠ 0 ∧ ∃ s ∈ Kx χ m, z ∈ F74.coneOf (fun v => rc χ (m := m) (vv v)) s := by
  classical
  refine Iff.trans (b := Ψ.symm z ≠ 0 ∧ ∃ s ∈ P1OF.cpfL cs χ m, (kap cs).symm z ∈ coneOf (fun v => FUSSRAY.ray χ m false v) s) (and_congr Iff.rfl ?_) ?_
  · rw [Homeomorph.apply_symm_apply]
    exact exists_congr fun s => and_congr Iff.rfl (cone_kap χ s z)
  have h1 : Ψ.symm z ≠ 0 ↔ z ≠ 0 := by
    rw [← ps_ne χ hΨ, Homeomorph.apply_symm_apply]
  refine and_congr h1 ?_
  constructor
  · rintro ⟨s, hs, l, hl, e⟩
    have hv : ∀ v ∈ s, v ∈ verts (P1OF.cpfL cs χ m) := fun v hv => FUSSRAY.face_vert (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl hm hs hv
    let s' : Finset (VT χ m) := Finset.univ.filter fun v => vv v ∈ s
    have hs' : s'.image vv = s := by
      ext v; simp only [Finset.mem_image, s', Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rintro ⟨v, h, rfl⟩; exact h, fun h => ⟨⟨v, hv v h⟩, h, rfl⟩⟩
    refine ⟨s', mem_Kx.2 (by rw [hs']; exact hs), fun v => l (vv v), fun v hv => hl _ (by rw [← hs']; exact Finset.mem_image_of_mem _ hv), ?_⟩
    have e' := congrArg (kap cs) e
    rw [LinearEquiv.apply_symm_apply] at e'
    rw [e', ← hs', Finset.sum_image vv_inj.injOn, map_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [map_smul]; rfl
  · rintro ⟨s, hs, l, hl, e⟩
    let l' : FUSS.FussVtx B → ℝ := fun x => if h : ∃ v : VT χ m, vv v = x then l h.choose else 0
    have hl' : ∀ v : VT χ m, l' (vv v) = l v := fun v => by
      have h : ∃ v' : VT χ m, vv v' = vv v := ⟨v, rfl⟩
      change (if h : ∃ v' : VT χ m, vv v' = vv v then l h.choose else 0) = _
      rw [dif_pos h, vv_inj h.choose_spec]
    refine ⟨s.image vv, mem_Kx.1 hs, l', fun x hx => ?_, (kap cs).injective ?_⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      rw [hl']; exact hl v hv
    · rw [LinearEquiv.apply_symm_apply, e, Finset.sum_image vv_inj.injOn, map_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [hl', map_smul]; rfl

/-- **THE COMPLEX AND THE PERIOD CONE.** `|CPF^(m)(W)|` and `K_1 - 0` are `(W × μ_D)`-homotopy equivalent; `exp(2πi/D)` acts on the complex as `R^(-1)`. -/
theorem cpf_cone : letI := vtA hM χ hm; haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨fun g _ hs => mvx_kx hM χ hm g hs⟩
    GEquiv (GG cs (m * χ.order + 2)) (R (Kx χ m)) (KP hM χ hm hΨ) := by
  letI := vtA hM χ hm
  haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨fun g _ hs => mvx_kx hM χ hm g hs⟩
  haveI : NeZero (m * χ.order + 2) := ⟨by omega⟩
  obtain ⟨F, -, hF⟩ := cplx_he (G := GG cs (m * χ.order + 2)) (L := Kx χ m) (fun v => rc χ (m := m) (vv v)) (fun g v => mvx_rc hM χ hm g v) (kx_empty hM χ hm)
    (fun s hs t ht a b a0 b0 a1 b1 e => kx_uq hM χ hm hs ht a0 b0 a1 b1 e) (CC hM χ hm hΨ) (CC_iff hM χ hm hΨ)
  have he : ∀ z : KP hM χ hm hΨ, Ψ z.1 ∈ CC hM χ hm hΨ := fun z => by
    change Ψ.symm (Ψ z.1) ∈ KP hM χ hm hΨ; rw [Homeomorph.symm_apply_apply]; exact z.2
  let e : CC hM χ hm hΨ ≃ₜ KP hM χ hm hΨ :=
    { toFun := fun z => ⟨Ψ.symm z.1, z.2⟩
      invFun := fun z => ⟨Ψ z.1, he z⟩
      left_inv := fun z => Subtype.ext (Ψ.apply_symm_apply _)
      right_inv := fun z => Subtype.ext (Ψ.symm_apply_apply _)
      continuous_toFun := (Ψ.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (Ψ.continuous.comp continuous_subtype_val).subtype_mk he }
  exact hF.gequiv.trans (N3RATL.GEq.of_homeo e fun g z => Subtype.ext (psi_G χ hΨ g z.1))

/-- the second action: `(w, ζ)` acts as `(w, ζ^(-1))` in the first one -/
@[reducible] def vtB : MulAction (GG cs (m * χ.order + 2)) (VT χ m) := letI := vtA hM χ hm; MulAction.compHom _ (twg cs (m * χ.order + 2))

theorem vtA_inv : letI := vtA hM χ hm; GInv (GG cs (m * χ.order + 2)) (Kx χ m) := letI := vtA hM χ hm; ⟨fun g _ hs => mvx_kx hM χ hm g hs⟩

theorem vtB_inv : letI := vtB hM χ hm; GInv (GG cs (m * χ.order + 2)) (Kx χ m) := letI := vtB hM χ hm; ⟨fun g _ hs => mvx_kx hM χ hm (twg cs _ g) hs⟩

theorem sign_two {Q : MvPolynomial B ℂ} (hQ : IsGood cs (m * χ.order + 2) Q)
    (h : letI := vtA hM χ hm; haveI := vtA_inv hM χ hm; GEquiv (GG cs (m * χ.order + 2)) (R (Kx χ m)) hQ.cj.Lev) :
    letI := vtB hM χ hm; haveI := vtB_inv hM χ hm; GEquiv (GG cs (m * χ.order + 2)) (R (Kx χ m)) hQ.Lev := by
  refine ge_twist _ _ (twg cs (m * χ.order + 2)) (fun g x => Subtype.ext (funext fun v => ?_)) (levC hQ) (fun g y => Subtype.ext (twg_cj (by omega) g y.1)) h
  rfl

theorem mvx_W (g : GG cs (m * χ.order + 2)) (v : VT χ m) (h : g.2 = 1) : vv (mvx hM χ hm g v) = R3EVEN.fuAct cs g.1 (vv v) :=
  rc_inj hM χ hm (vv_mem _) (rot_vert hM χ hm (0, g.1) (vv_mem v)) ((mvx_rc hM χ hm g v).trans (rc_row hM χ hm 0 g (by rw [h]; simp) (vv_mem v)).symm)

theorem mvx_R (g : GG cs (m * χ.order + 2)) (v : VT χ m) (h : g.1 = 1) (h2 : ((g.2 : ℂˣ) : ℂ)⁻¹ = Complex.exp (2 * Real.pi * Complex.I / ((m * χ.order + 2 : ℕ) : ℂ))) : vv (mvx hM χ hm g v) = R3EVEN.fuR χ m (vv v) := by
  have h3 : FUSSRAY.rotT χ m (1, g.1) (vv v) = R3EVEN.fuR χ m (vv v) := by
    rw [h]; change R3EVEN.fuR χ m (R3EVEN.fuAct cs 1 (vv v)) = _; rw [MILROT.act_one]
  rw [← h3]
  refine rc_inj hM χ hm (vv_mem _) (rot_vert hM χ hm (1, g.1) (vv_mem v)) ((mvx_rc hM χ hm g v).trans (rc_row hM χ hm 1 g ?_ (vv_mem v)).symm)
  rw [h2]; congr 1; push_cast; ring

theorem vtA_rot : IsRot χ m false (vtA hM χ hm) where
  W g v h := mvx_W hM χ hm g v h
  R g v h h2 := by
    change (R3EVEN.fuR χ m (vv (mvx hM χ hm g v)) = vv v)
    letI := vtA hM χ hm
    have h4 : (g⁻¹ : GG cs (m * χ.order + 2)).1 = 1 := by change g.1⁻¹ = 1; rw [h, inv_one]
    have h5 : (((g⁻¹ : GG cs (m * χ.order + 2)).2 : ℂˣ) : ℂ)⁻¹ = Complex.exp (2 * Real.pi * Complex.I / ((m * χ.order + 2 : ℕ) : ℂ)) := by
      rw [← h2]; change (((g.2⁻¹ : rootsOfUnity _ ℂ) : ℂˣ) : ℂ)⁻¹ = _
      rw [Subgroup.coe_inv, Units.val_inv_eq_inv_val, inv_inv]
    rw [← mvx_R hM χ hm g⁻¹ (mvx hM χ hm g v) h4 h5]
    exact congrArg vv (inv_smul_smul g v)
  inv g t ht := mvx_kx hM χ hm g ht

theorem vtB_rot : IsRot χ m true (vtB hM χ hm) where
  W g v h := mvx_W hM χ hm (twg cs _ g) v (by change g.2⁻¹ = 1; rw [h, inv_one])
  R g v h h2 := by
    change vv (mvx hM χ hm (twg cs _ g) v) = R3EVEN.fuR χ m (vv v)
    refine mvx_R hM χ hm (twg cs _ g) v h ?_
    rw [← h2]; change (((g.2⁻¹ : rootsOfUnity _ ℂ) : ℂˣ) : ℂ)⁻¹ = _
    rw [Subgroup.coe_inv, Units.val_inv_eq_inv_val, inv_inv]
  inv g t ht := mvx_kx hM χ hm (twg cs _ g) ht

end Per

end LEVONE

end

end PartLE

section PartLF

noncomputable section

namespace LEVONE

open F1 F16 F18 F74 CLCHART MILROT Topology

open MvPolynomial (eval pderiv C rename)

section Bad

variable {B : Type} [Fintype B]

/-- a pencil with one member whose only critical point is `0` has finitely many other members -/
theorem bad_B {t : ℕ} {p q : MvPolynomial B ℂ} (hp : p.IsHomogeneous (t + 1)) (hq : q.IsHomogeneous (t + 1)) (h : ∀ x : B → ℂ, (∀ i, eval x (pderiv i p) = 0) → x = 0) :
    {z : ℂ | ¬ ∀ x : B → ℂ, (∀ i, eval x (pderiv i (p + C z * q)) = 0) → x = 0}.Finite := by
  classical
  let σ : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  have key : ∀ f : MvPolynomial B ℂ, (∀ x : B → ℂ, (∀ i, eval x (pderiv i f) = 0) → x = 0) ↔ N3LAST.OnlyZero (N3LAST.grad (rename σ f)) := fun f => by
    have e : ∀ (y : Fin (Fintype.card B) → ℂ) (i : B), eval y (pderiv (σ i) (rename σ f)) = eval (y ∘ σ) (pderiv i f) := fun y i => by
      rw [MvPolynomial.pderiv_rename σ.injective, MvPolynomial.eval_rename]
    constructor
    · intro h y hy
      have h1 := h (y ∘ σ) fun i => by rw [← e]; exact hy (σ i)
      funext j
      have := congrFun h1 (σ.symm j)
      simpa using this
    · intro h x hx
      have h1 := h (x ∘ σ.symm) fun j => by
        change eval (x ∘ σ.symm) (pderiv j (rename σ f)) = 0
        rw [← σ.apply_symm_apply j, e]
        have h2 : (x ∘ σ.symm) ∘ σ = x := by funext i; simp
        rw [h2]; exact hx _
      funext i
      have := congrFun h1 (σ i)
      simpa using this
  have h1 := N3RATL.bad_fin (n := Fintype.card B) (t := t) (p := rename σ p) (q := rename σ q) hp.rename_isHomogeneous hq.rename_isHomogeneous ((key p).1 h)
  refine h1.subset fun z hz h2 => hz ((key _).2 ?_)
  rw [map_add, map_mul, MvPolynomial.rename_C]; exact h2

end Bad

section Per

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

/-- `Ψ` maps each ray `ℝ_{>0} z` into a ray -/
def IsRad (Ψ : (B → ℂ) ≃ₜ (B → ℂ)) : Prop := ∀ t : ℝ, 0 < t → ∀ z, ∃ s : ℝ, 0 < s ∧ Ψ (t • z) = s • Ψ z

/-- a `W`-invariant form of degree `D` -/
structure IsInv (cs : CoxeterSystem M W) (D : ℕ) (P : MvPolynomial B ℂ) : Prop where
  hom : P.IsHomogeneous D
  inv : ∀ (w : W) z, eval (LINEZ.gC cs w z) P = eval z P

theorem ev_real {D : ℕ} {P : MvPolynomial B ℂ} (h : P.IsHomogeneous D) (t : ℝ) (z : B → ℂ) : eval (t • z) P = ((t ^ D : ℝ) : ℂ) * eval z P := by
  have e : t • z = (t : ℂ) • z := (algebraMap_smul ℂ t z).symm
  rw [e, ev_smul h]; push_cast; rfl

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {Ψ : (B → ℂ) ≃ₜ (B → ℂ)} (hΨ : IsEqv χ m Ψ) (hR : IsRad Ψ)

theorem Cone_pos {y : B → ℂ} (hy : y ∈ Cone χ m) {t : ℝ} (ht : 0 ≤ t) : t • y ∈ Cone χ m := by
  obtain ⟨s, hs, h⟩ := hy; exact ⟨s, hs, cone_pos h ht⟩

include hM hm in
theorem Cone_closed : IsClosed (Cone χ m) := by
  have e : Cone χ m = {y | rt0 hM χ hm y = y} := Set.ext fun y => ⟨fun h => rt0_id hM χ hm h, fun h => by rw [← h]; exact rt0_mem hM χ hm y⟩
  rw [e]; exact isClosed_eq (rt0_cont hM χ hm) continuous_id

include hR in
theorem KP_pos {z : B → ℂ} (hz : z ∈ KP hM χ hm hΨ) {t : ℝ} (ht : 0 < t) : t • z ∈ KP hM χ hm hΨ := by
  obtain ⟨s, hs, e⟩ := hR t ht z
  exact ⟨smul_ne_zero ht.ne' hz.1, by rw [e]; exact Cone_pos χ hz.2 hs.le⟩

/-- the points of the cone of norm one -/
def KS : Set (B → ℂ) := {z | ‖z‖ = 1 ∧ Ψ z ∈ Cone χ m}

theorem KS_sub {z : B → ℂ} (hz : z ∈ KS χ (m := m) (Ψ := Ψ)) : z ∈ KP hM χ hm hΨ := ⟨fun h => by have := hz.1; rw [h, norm_zero] at this; exact zero_ne_one this, hz.2⟩

include hM hm in
theorem KS_compact : IsCompact (KS χ (m := m) (Ψ := Ψ)) := by
  have e : KS χ (m := m) (Ψ := Ψ) = Metric.sphere (0 : B → ℂ) 1 ∩ Ψ ⁻¹' Cone χ m := Set.ext fun z => by simp [KS]
  rw [e]; exact (isCompact_sphere _ _).inter_right ((Cone_closed hM χ hm).preimage Ψ.continuous)

include hR in
/-- each point of the cone is a positive multiple of a point of norm one -/
theorem KS_ex {z : B → ℂ} (hz : z ∈ KP hM χ hm hΨ) : ∃ y ∈ KS χ (m := m) (Ψ := Ψ), ∃ t : ℝ, 0 < t ∧ z = t • y := by
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz.1
  refine ⟨‖z‖⁻¹ • z, ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne'], (KP_pos hM χ hm hΨ hR hz (inv_pos.2 h0)).2⟩, ‖z‖, h0, by rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul]⟩

include hR in
/-- positivity on the points of norm one gives positivity on the cone -/
theorem pos_of_KS {D : ℕ} {P : MvPolynomial B ℂ} (hP : P.IsHomogeneous D) (h : ∀ z ∈ KS χ (m := m) (Ψ := Ψ), 0 < (eval z P).re) : ∀ z ∈ KP hM χ hm hΨ, 0 < (eval z P).re := fun z hz => by
  obtain ⟨y, hy, t, ht, rfl⟩ := KS_ex hM χ hm hΨ hR hz
  rw [ev_real hP, Complex.re_ofReal_mul]; exact mul_pos (pow_pos ht _) (h y hy)

/-- on a compact set: `0 ≤ a`, and `0 < b` where `a = 0`; then `0 < a + ε b` for some `ε > 0` -/
theorem comp_eps {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) (h0 : ∀ x ∈ K, 0 ≤ a x) (h1 : ∀ x ∈ K, a x = 0 → 0 < b x) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ → ∀ x ∈ K, 0 < a x + ε * b x := by
  have hK' : IsCompact (K ∩ {x | b x ≤ 0}) := hK.inter_right (isClosed_le hb continuous_const)
  obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn (f := b) hb.continuousOn
  have hd : ∃ d : ℝ, 0 < d ∧ ∀ x ∈ K, b x ≤ 0 → d ≤ a x := by
    rcases (K ∩ {x | b x ≤ 0}).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx hx' => absurd (show x ∈ K ∩ {x | b x ≤ 0} from ⟨hx, hx'⟩) (by rw [h]; exact Set.notMem_empty x)⟩
    · obtain ⟨x0, hx0, hm⟩ := hK'.exists_isMinOn h ha.continuousOn
      exact ⟨a x0, lt_of_le_of_ne (h0 _ hx0.1) fun h2 => absurd (h1 _ hx0.1 h2.symm) (not_lt.2 hx0.2), fun x hx hx' => hm ⟨hx, hx'⟩⟩
  obtain ⟨d, hd0, hd⟩ := hd
  refine ⟨d / (|c| + 1), by positivity, fun ε he he' x hx => ?_⟩
  rcases le_or_gt (b x) 0 with h | h
  · have h2 : |b x| ≤ c := by have := hc x hx; rwa [Real.norm_eq_abs] at this
    have h3 := hd x hx h
    have h4 : ε * (|c| + 1) < d := by rwa [lt_div_iff₀ (by positivity)] at he'
    have h5 : -(b x) ≤ |c| := (neg_le_abs _).trans (h2.trans (le_abs_self c))
    nlinarith
  · have := h0 x hx
    have := mul_pos he h
    linarith

include hR in
/-- **the perturbation to a good form** -/
theorem good_near {D : ℕ} (hD : D ≠ 0) {f Q : MvPolynomial B ℂ} (hf : IsInv cs D f) (hQ : IsGood cs D Q) (hpos : ∀ z ∈ KP hM χ hm hΨ, 0 < (eval z f).re) :
    ∃ P, IsGood cs D P ∧ ∀ z ∈ KP hM χ hm hΨ, 0 < (eval z P).re := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD
  obtain ⟨ε₀, h0, h1⟩ := comp_eps (KS_compact hM χ hm (Ψ := Ψ)) (a := fun z => (eval z f).re) (b := fun z => (eval z Q).re) (Complex.continuous_re.comp (ev_smooth f).continuous) (Complex.continuous_re.comp (ev_smooth Q).continuous)
    (fun z hz => (hpos z (KS_sub hM χ hm hΨ hz)).le) fun z hz h => absurd h (hpos z (KS_sub hM χ hm hΨ hz)).ne'
  have hfin := bad_B hQ.hom hf.hom hQ.crit
  have hinf : (Set.Ioi (1 / ε₀)).Infinite := Set.Ioi_infinite _
  obtain ⟨s, hs, hs'⟩ : ∃ s ∈ Set.Ioi (1 / ε₀), ((s : ℝ) : ℂ) ∉ {z : ℂ | ¬ ∀ x : B → ℂ, (∀ i, eval x (pderiv i (Q + C z * f)) = 0) → x = 0} := by
    by_contra hcon
    exact hinf ((hfin.preimage (Complex.ofReal_injective.injOn)).subset fun s hs => by_contra fun h => hcon ⟨s, hs, h⟩)
  have hs0 : 0 < s := (one_div_pos.2 h0).trans hs
  have hc : ∀ x : B → ℂ, (∀ i, eval x (pderiv i (Q + C ((s : ℝ) : ℂ) * f)) = 0) → x = 0 := by simpa using hs'
  refine ⟨Q + C ((s : ℝ) : ℂ) * f, ⟨hQ.hom.add (by simpa using (MvPolynomial.isHomogeneous_C B ((s : ℝ) : ℂ)).mul hf.hom), fun w z => by simp only [map_add, map_mul, MvPolynomial.eval_C]; rw [hQ.inv, hf.inv], hc⟩, ?_⟩
  refine pos_of_KS hM χ hm hΨ hR (hQ.hom.add (by simpa using (MvPolynomial.isHomogeneous_C B ((s : ℝ) : ℂ)).mul hf.hom)) fun z hz => ?_
  have h2 := h1 (1 / s) (one_div_pos.2 hs0) (by rw [Set.mem_Ioi, div_lt_iff₀ h0] at hs; rw [div_lt_iff₀ hs0]; linarith) z hz
  simp only [map_add, map_mul, MvPolynomial.eval_C, Complex.add_re, Complex.re_ofReal_mul]
  have h3 : (eval z Q).re + s * (eval z f).re = s * ((eval z f).re + 1 / s * (eval z Q).re) := by field_simp; ring
  rw [h3]; exact mul_pos hs0 h2

/-- two steps of `comp_eps` -/
theorem comp_two {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {a b c : X → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (h0 : ∀ x ∈ K, 0 ≤ c x)
    (h1 : ∀ x ∈ K, c x = 0 → 0 ≤ a x ∧ (a x = 0 → 0 < b x)) : ∃ ε β : ℝ, 0 < ε ∧ 0 < β ∧ ∀ x ∈ K, 0 < a x + ε * b x + β * c x := by
  have hK0 : IsCompact (K ∩ {x | c x = 0}) := hK.inter_right (isClosed_eq hc continuous_const)
  obtain ⟨ε₀, e0, e1⟩ := comp_eps hK0 ha hb (fun x hx => (h1 x hx.1 hx.2).1) fun x hx => (h1 x hx.1 hx.2).2
  have e2 := e1 (ε₀ / 2) (half_pos e0) (half_lt_self e0)
  obtain ⟨β₀, b0, b1⟩ := comp_eps hK (a := c) (b := fun x => a x + ε₀ / 2 * b x) hc (ha.add (continuous_const.mul hb)) h0 fun x hx h => e2 x ⟨hx, h⟩
  have b2 := b1 (β₀ / 2) (half_pos b0) (half_lt_self b0)
  refine ⟨ε₀ / 2, 2 / β₀, half_pos e0, by positivity, fun x hx => ?_⟩
  have h3 : a x + ε₀ / 2 * b x + 2 / β₀ * c x = 2 / β₀ * (c x + β₀ / 2 * (a x + ε₀ / 2 * b x)) := by field_simp; ring
  rw [h3]; exact mul_pos (by positivity) (b2 x hx)

theorem inv_add {D : ℕ} {P Q : MvPolynomial B ℂ} (h : IsInv cs D P) (h' : IsInv cs D Q) : IsInv cs D (P + Q) := ⟨h.hom.add h'.hom, fun w z => by rw [map_add, map_add, h.inv, h'.inv]⟩

theorem inv_C {D : ℕ} {P : MvPolynomial B ℂ} (h : IsInv cs D P) (c : ℂ) : IsInv cs D (C c * P) :=
  ⟨by simpa using (MvPolynomial.isHomogeneous_C B c).mul h.hom, fun w z => by rw [map_mul, map_mul, h.inv, MvPolynomial.eval_C, MvPolynomial.eval_C]⟩

theorem inv_sq {D d k : ℕ} (hd : 0 < k → 2 * d = D) {r : Fin k → MvPolynomial B ℂ} (hr : ∀ a, IsInv cs d (r a)) : IsInv cs D (∑ a, r a ^ 2) :=
  ⟨MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ => by have := (hr a).hom.pow 2; rwa [mul_comm, hd (Nat.pos_of_ne_zero fun h => by subst h; exact a.elim0)] at this, fun w z => by
    rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun a _ => by rw [map_pow, map_pow, (hr a).inv]⟩

theorem re_sq {k : ℕ} (r : Fin k → MvPolynomial B ℂ) (z : B → ℂ) (h : ∀ a, (eval z (r a)).im = 0) : (eval z (∑ a, r a ^ 2)).re = ∑ a, (eval z (r a)).re ^ 2 := by
  rw [map_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_pow, sq, Complex.mul_re, h a]; ring

include hR in
/-- **the compactness step 7.1**: `f = F₀ + ε F₁ + β ∑ r_a²` -/
theorem form_71 {D d k : ℕ} (hd : 0 < k → 2 * d = D) {F₀ F₁ : MvPolynomial B ℂ} {r : Fin k → MvPolynomial B ℂ} (h0 : IsInv cs D F₀) (h1 : IsInv cs D F₁) (hr : ∀ a, IsInv cs d (r a))
    (hre : ∀ z ∈ KP hM χ hm hΨ, ∀ a, (eval z (r a)).im = 0) (hp : ∀ z ∈ KP hM χ hm hΨ, (∀ a, eval z (r a) = 0) → 0 ≤ (eval z F₀).re ∧ ((eval z F₀).re = 0 → 0 < (eval z F₁).re)) :
    ∃ ε β : ℝ, 0 < ε ∧ 0 < β ∧ IsInv cs D (F₀ + C (ε : ℂ) * F₁ + C (β : ℂ) * ∑ a, r a ^ 2) ∧ ∀ z ∈ KP hM χ hm hΨ, 0 < (eval z (F₀ + C (ε : ℂ) * F₁ + C (β : ℂ) * ∑ a, r a ^ 2)).re := by
  have cr : ∀ P : MvPolynomial B ℂ, Continuous fun z : B → ℂ => (eval z P).re := fun P => Complex.continuous_re.comp (ev_smooth P).continuous
  obtain ⟨ε, β, he, hb, h⟩ := comp_two (KS_compact hM χ hm (Ψ := Ψ)) (cr F₀) (cr F₁) (cr (∑ a, r a ^ 2))
    (fun z hz => by rw [re_sq r z (hre z (KS_sub hM χ hm hΨ hz))]; exact Finset.sum_nonneg fun a _ => sq_nonneg _)
    (fun z hz h => by
      have hz' := KS_sub hM χ hm hΨ hz
      rw [re_sq r z (hre z hz')] at h
      refine hp z hz' fun a => ?_
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).1 h a (Finset.mem_univ a)
      exact Complex.ext ((pow_eq_zero_iff two_ne_zero).1 h3) (hre z hz' a))
  have hh := inv_add (inv_add h0 (inv_C h1 (ε : ℂ))) (inv_C (inv_sq hd hr) (β : ℂ))
  refine ⟨ε, β, he, hb, hh, pos_of_KS hM χ hm hΨ hR hh.hom fun z hz => ?_⟩
  have h2 := h z hz
  rw [map_add, map_add, map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  exact h2

end Per

end LEVONE

end

end PartLF

section PartLG

noncomputable section

namespace LEVONE

open F1 F16 F18 F74 CLCHART MILROT Topology

open MvPolynomial (eval pderiv C X)

section Per

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

/-- **THE KEY SENTENCE at the level `m`** (for `m = 1`: the period map extended over the mirrors, with Proposition 6.2 of the hand proof). There are a homeomorphism `Ψ` of `V_ℂ` that commutes with `W` and with
`exp(πi/(mh+2))` and maps rays to rays, and `W`-invariant forms `F₀`, `F₁` of degree `mh+2` and `r_1, ..., r_k` of degree `(mh+2)/2` (`k = 0` is allowed, and it is the only case if `mh` is odd), such that at each point `z` with `Ψ z` in the cone over the first copy of
`CPF^(m)(W)`, `z ≠ 0`: the numbers `r_a(z)` are real; and if all of them are `0`, then `Re F₀(z) ≥ 0`, and `Re F₁(z) > 0` if `Re F₀(z) = 0`. -/
def KEY (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) : Prop :=
  ∃ Ψ : (B → ℂ) ≃ₜ (B → ℂ), IsEqv χ m Ψ ∧ IsRad Ψ ∧ ∃ (d k : ℕ) (F₀ F₁ : MvPolynomial B ℂ) (r : Fin k → MvPolynomial B ℂ),
    (0 < k → 2 * d = m * χ.order + 2) ∧ IsInv cs (m * χ.order + 2) F₀ ∧ IsInv cs (m * χ.order + 2) F₁ ∧ (∀ a, IsInv cs d (r a)) ∧
    ∀ z : B → ℂ, z ≠ 0 → Ψ z ∈ Cone χ m → (∀ a, (eval z (r a)).im = 0) ∧ ((∀ a, eval z (r a) = 0) → 0 ≤ (eval z F₀).re ∧ ((eval z F₀).re = 0 → 0 < (eval z F₁).re))

/-- **THE FORM SENTENCE at the level `m`** (Theorem A of the hand proof for `m = 1`): one `W`-invariant form of degree `mh+2` with positive real part on the period cone without `0` -/
def FORM (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) : Prop :=
  ∃ Ψ : (B → ℂ) ≃ₜ (B → ℂ), IsEqv χ m Ψ ∧ IsRad Ψ ∧ ∃ f : MvPolynomial B ℂ, IsInv cs (m * χ.order + 2) f ∧ ∀ z : B → ℂ, z ≠ 0 → Ψ z ∈ Cone χ m → 0 < (eval z f).re

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)

include hM hm in
/-- the key sentence gives the form sentence (step 7.1) -/
theorem form_of_key (h : KEY cs χ m) : FORM cs χ m := by
  obtain ⟨Ψ, h1, h2, d, k, F₀, F₁, r, hd, h3, h4, h5, h6⟩ := h
  obtain ⟨ε, β, -, -, a, b⟩ := form_71 hM χ hm h1 h2 hd h3 h4 h5 (fun z hz => (h6 z hz.1 hz.2).1) fun z hz => (h6 z hz.1 hz.2).2
  exact ⟨Ψ, h1, h2, _, a, fun z hz hz' => b z ⟨hz, hz'⟩⟩

section One

variable {i : B} (hi : ∀ j : B, j = i)

include hi in
theorem one_dim (u : B →₀ ℝ) : u = u i • simpleRoot i := by
  ext j; rw [hi j]; simp [simpleRoot]

include hi in
theorem one_act (w : W) : ∃ c : ℝ, c ^ 2 = 1 ∧ ∀ u : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs w u = c • u := by
  refine ⟨F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i) i, ?_, fun u => ?_⟩
  · have h1 := F16.Glue.geometricForm_geometricRepresentation cs w (simpleRoot i) (simpleRoot i)
    rw [one_dim hi (F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i)), F16.Glue.geometricForm_simpleRoot_self] at h1
    simp only [map_smul, LinearMap.smul_apply, F16.Glue.geometricForm_simpleRoot_self, smul_eq_mul, mul_one] at h1
    rw [sq]; exact h1
  · conv_lhs => rw [one_dim hi u, map_smul, one_dim hi (F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i))]
    conv_rhs => rw [one_dim hi u]
    rw [smul_comm]

include hi in
theorem one_gC (w : W) : ∃ c : ℝ, c ^ 2 = 1 ∧ ∀ z : B → ℂ, LINEZ.gC cs w z = (c : ℂ) • z := by
  obtain ⟨c, h1, h2⟩ := one_act (cs := cs) hi w
  refine ⟨c, h1, fun z => ?_⟩
  obtain ⟨v, rfl⟩ := (kap cs).surjective z
  rw [← kap_W]
  have : FUSSRAY.wL cs w v = c • v := Prod.ext (h2 _) (h2 _)
  rw [this, map_smul]; exact (algebraMap_smul ℂ c _).symm

include hM hm hi in
/-- **rank one, every `m ≥ 1`**: the form sentence holds with `Ψ = id` and `f = ± x^(2m+2)`, and `f` is a good form -/
theorem form_one : ∃ f : MvPolynomial B ℂ, IsGood cs (m * χ.order + 2) f ∧ ∀ z : B → ℂ, z ≠ 0 → z ∈ Cone χ m → 0 < (eval z f).re := by
  classical
  have hcard : Fintype.card B = 1 := Fintype.card_eq_one_iff.2 ⟨i, hi⟩
  let ω : B →₀ ℝ := (2 : ℝ)⁻¹ • simpleRoot i
  have hω : 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) ω = 1 := by simp [ω, F16.Glue.geometricForm_simpleRoot_self]
  let e : ℤ := if χ.colour i then (m : ℤ) else 0
  obtain ⟨h2, ⟨-, hf, -⟩, -, -, hb, -⟩ := FANONE.unitProof_FANONE.2.2 B W M cs hM hcard χ m hm i ω hω (fun j => ROTCM.rotL B (Real.pi * (j : ℝ) / (2 * (m : ℝ) + 2)) (ω, 0)) (fun j => rfl) e rfl
  let s : ℂ := if e % 2 = 0 then 1 else -1
  have hs : s ≠ 0 := by simp only [s]; split_ifs <;> norm_num
  have hP : (C s * X i ^ (m * χ.order + 2) : MvPolynomial B ℂ).IsHomogeneous (m * χ.order + 2) := by
    have h := (MvPolynomial.isHomogeneous_C B s).mul ((MvPolynomial.isHomogeneous_X ℂ i).pow (m * χ.order + 2))
    simpa using h
  refine ⟨C s * X i ^ (m * χ.order + 2), ⟨hP, fun w z => ?_, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨c, hc, h⟩ := one_gC (cs := cs) hi w
    rw [h, ev_smul hP, h2, show m * 2 + 2 = 2 * (m + 1) by ring, pow_mul]
    have : (c : ℂ) ^ 2 = 1 := by exact_mod_cast hc
    rw [this, one_pow, one_mul]
  · have h1 := hx i
    rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self] at h1
    simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, map_natCast, map_one, mul_one] at h1
    have h3 : x i ^ (m * χ.order + 2 - 1) = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h hs
      · rcases mul_eq_zero.1 h with h | h
        · exact absurd h (Nat.cast_ne_zero.2 (by omega))
        · exact h
    funext j; rw [hi j]; exact pow_eq_zero_iff (by omega) |>.1 h3
  · rintro z hz ⟨t, ht, l, hl, rfl⟩
    have h1 : t.card = 1 := by
      refine le_antisymm (hf t ht) (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 fun h => hz (by rw [h]; rfl)))
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
    rw [Finset.sum_singleton] at hz ⊢
    have hl0 : 0 < l v := lt_of_le_of_ne (hl v (Finset.mem_singleton_self v)) fun h => hz (by rw [← h, zero_smul])
    obtain ⟨j, -, -, hj, hv⟩ := (hb false).1 (show v ∈ (verts (P1OF.cpfL cs χ m) : Set (FUSS.FussVtx B)) from (F18.JoinApi.mem_verts_iff _ _).2 ht)
    have e1 : rcv χ m ⟨false, v⟩ i = Complex.exp (((Real.pi * (j : ℝ) / (2 * (m : ℝ) + 2) : ℝ) : ℂ) * Complex.I) * ((2 : ℝ)⁻¹ : ℝ) := by
      change kap cs (FUSSRAY.ray χ m false v) i = _
      rw [hv, kap_rot, Pi.smul_apply, smul_eq_mul]
      congr 1
      change ((ω i : ℝ) : ℂ) + (((0 : B →₀ ℝ) i : ℝ) : ℂ) * Complex.I = _
      simp [ω, simpleRoot]
    have e2 : Complex.exp (((Real.pi * (j : ℝ) / (2 * (m : ℝ) + 2) : ℝ) : ℂ) * Complex.I) ^ (m * χ.order + 2) = s := by
      rw [← Complex.exp_nat_mul, h2]
      have h3 : ((m * 2 + 2 : ℕ) : ℂ) * (((Real.pi * (j : ℝ) / (2 * (m : ℝ) + 2) : ℝ) : ℂ) * Complex.I) = (j : ℂ) * (Real.pi * Complex.I) := by
        have : (2 * (m : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 2 ≠ 0)
        push_cast; field_simp
      rw [h3, Complex.exp_int_mul, Complex.exp_pi_mul_I]
      simp only [Bool.false_eq_true, if_false, add_zero] at hj
      simp only [s, ← hj]
      rcases Int.emod_two_eq_zero_or_one j with h | h
      · rw [if_pos h]; exact Even.neg_one_zpow (Int.even_iff.2 h)
      · rw [if_neg (by omega)]; exact Odd.neg_one_zpow (Int.odd_iff.2 h)
    have e3 : eval (l v • rcv χ m ⟨false, v⟩) (C s * X i ^ (m * χ.order + 2)) = (((l v * 2⁻¹) ^ (m * χ.order + 2) : ℝ) : ℂ) := by
      rw [ev_real hP, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X, e1, mul_pow, e2]
      have : s * s = 1 := by simp only [s]; split_ifs <;> norm_num
      push_cast
      rw [mul_pow]
      linear_combination ((l v : ℂ) ^ (m * χ.order + 2) * (2⁻¹ : ℂ) ^ (m * χ.order + 2)) * this
    rw [e3, Complex.ofReal_re]; positivity

end One

end Per

end LEVONE

end

end PartLG

section PartLH

noncomputable section

namespace LEVONE

open F1 F16 F18 F74 CLCHART MILROT Topology

open MvPolynomial (eval pderiv C X)

section Trig

open Real (cos sin pi)

theorem cos_nn {x : ℝ} (h1 : -(pi / 2) ≤ x) (h2 : x ≤ pi / 2) : 0 ≤ cos x := Real.cos_nonneg_of_mem_Icc ⟨h1, h2⟩

/-- the coefficients of the first half -/
theorem coeff_half {h i : ℕ} (hh : 3 ≤ h) (h1 : 1 ≤ i) (h2 : 2 * i ≤ h + 2) :
    0 ≤ cos (i * (pi / (h + 2))) * (((h + 1).choose i : ℝ) * cos (i * (pi / h)) + ((h + 1).choose (i - 1) : ℝ) * cos (((i : ℝ) - 2) * (pi / h))) := by
  have hp := Real.pi_pos
  have h0 : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have i1 : (1 : ℝ) ≤ i := by exact_mod_cast h1
  have i2 : 2 * (i : ℝ) ≤ h + 2 := by exact_mod_cast h2
  have c1 : 0 ≤ cos (i * (pi / (h + 2))) := by
    refine cos_nn (by have : 0 ≤ (i : ℝ) * (pi / (h + 2)) := by positivity
                      linarith) ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  rcases Nat.lt_or_ge h (2 * i) with h3 | h3
  · rcases (by omega : 2 * i = h + 1 ∨ 2 * i = h + 2) with h4 | h4
    · refine mul_nonneg c1 ?_
      have h4' : 2 * (i : ℝ) = h + 1 := by exact_mod_cast h4
      set x : ℝ := pi / (2 * h) with hx
      have e1 : (i : ℝ) * (pi / h) = x + pi / 2 := by rw [hx, show (i : ℝ) = (h + 1) / 2 by linarith]; field_simp; ring
      have e2 : ((i : ℝ) - 2) * (pi / h) = pi / 2 - 3 * x := by rw [hx, show (i : ℝ) = (h + 1) / 2 by linarith]; field_simp; ring
      have x0 : 0 < x := by positivity
      have h3' : (3 : ℝ) ≤ h := by exact_mod_cast hh
      have x1 : x ≤ pi / 6 := by rw [hx]; exact div_le_div_of_nonneg_left hp.le (by norm_num) (by linarith)
      have s1 : sin x ≤ 1 / 2 := by rw [← Real.sin_pi_div_six]; exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) x1
      have s0 : 0 < sin x := Real.sin_pos_of_pos_of_lt_pi x0 (by linarith)
      rw [e1, e2, Real.cos_add_pi_div_two, Real.cos_pi_div_two_sub, Real.sin_three_mul]
      have b1 : (h + 1).choose i * i = (h + 1).choose (i - 1) * (i + 1) := by
        have := Nat.choose_succ_right_eq (h + 1) (i - 1)
        rw [show i - 1 + 1 = i by omega, show h + 1 - (i - 1) = i + 1 by omega] at this
        exact this
      have b2 : ((h + 1).choose i : ℝ) ≤ 2 * ((h + 1).choose (i - 1) : ℝ) := by
        have b1' : ((h + 1).choose i : ℝ) * i = ((h + 1).choose (i - 1) : ℝ) * (i + 1) := by exact_mod_cast b1
        have b3 : (0 : ℝ) ≤ (h + 1).choose (i - 1) := by positivity
        by_contra hc
        push_neg at hc
        nlinarith
      have b3 : (0 : ℝ) ≤ (h + 1).choose (i - 1) := by positivity
      have s2 : 2 * sin x ≤ 3 * sin x - 4 * sin x ^ 3 := by nlinarith [mul_pos s0 s0]
      nlinarith [mul_le_mul_of_nonneg_left s2 b3, mul_le_mul_of_nonneg_right b2 s0.le]
    · have : (i : ℝ) * (pi / (h + 2)) = pi / 2 := by
        have h4' : 2 * (i : ℝ) = h + 2 := by exact_mod_cast h4
        rw [← h4']; field_simp
      rw [this, Real.cos_pi_div_two, zero_mul]
  · have h3' : 2 * (i : ℝ) ≤ h := by exact_mod_cast h3
    have hq : 0 < pi / h := by positivity
    have q : (h : ℝ) * (pi / h) = pi := by field_simp
    have h33 : (3 : ℝ) ≤ h := by exact_mod_cast hh
    refine mul_nonneg c1 (add_nonneg (mul_nonneg (by positivity) (cos_nn ?_ ?_)) (mul_nonneg (by positivity) (cos_nn ?_ ?_))) <;> nlinarith

/-- **all coefficients are nonnegative** -/
theorem coeff_nn {h i : ℕ} (hh : 3 ≤ h) (h1 : 1 ≤ i) (h2 : i ≤ h + 1) :
    0 ≤ cos (i * (pi / (h + 2))) * (((h + 1).choose i : ℝ) * cos (i * (pi / h)) + ((h + 1).choose (i - 1) : ℝ) * cos (((i : ℝ) - 2) * (pi / h))) := by
  rcases Nat.lt_or_ge (h + 2) (2 * i) with h3 | h3
  · have h0 : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    have h0' : (h : ℝ) + 2 ≠ 0 := by positivity
    have := coeff_half (h := h) (i := h + 2 - i) hh (by omega) (by omega)
    rw [Nat.cast_sub (by omega : i ≤ h + 2)] at this
    have a1 : (((h + 2 : ℕ) : ℝ) - i) * (pi / (h + 2)) = pi - i * (pi / (h + 2)) := by push_cast; field_simp
    have a2 : (((h + 2 : ℕ) : ℝ) - i) * (pi / h) = pi - (((i : ℝ) - 2) * (pi / h)) := by push_cast; field_simp; ring
    have a3 : (((h + 2 : ℕ) : ℝ) - i - 2) * (pi / h) = pi - i * (pi / h) := by push_cast; field_simp; ring
    rw [a1, a2, a3, Real.cos_pi_sub, Real.cos_pi_sub, Real.cos_pi_sub, show h + 2 - i = h + 1 - (i - 1) by omega, Nat.choose_symm (by omega : i - 1 ≤ h + 1),
      show h + 1 - (i - 1) - 1 = h + 1 - i by omega, Nat.choose_symm h2] at this
    linarith
  · exact coeff_half hh h1 h3

/-- `exp(iθ)` -/
def ex (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

theorem ex_add (a b : ℝ) : ex (a + b) = ex a * ex b := by unfold ex; rw [← Complex.exp_add]; push_cast; ring_nf

theorem ex_pow (a : ℝ) (n : ℕ) : ex a ^ n = ex (n * a) := by unfold ex; rw [← Complex.exp_nat_mul]; push_cast; ring_nf

theorem ex_re (a : ℝ) : (ex a).re = cos a := by unfold ex; exact Complex.exp_ofReal_mul_I_re a

theorem ex_zero : ex 0 = 1 := by unfold ex; simp

theorem ex_int (n : ℤ) : ex (n * (2 * pi)) = 1 := by unfold ex; rw [show ((n * (2 * pi) : ℝ) : ℂ) * Complex.I = n * (2 * pi * Complex.I) by push_cast; ring]; exact Complex.exp_int_mul_two_pi_mul_I n

theorem two_cos (x y : ℝ) : cos (x + y) + cos (x - y) = 2 * cos x * cos y := by rw [Real.cos_add, Real.cos_sub]; ring

/-- one summand of the real part -/
theorem term_re {h : ℕ} (hh : 3 ≤ h) (a b : ℝ) (j : ℕ) :
    ((((b : ℂ) * ex (pi / (h + 2) + pi / h)) ^ j * (a : ℂ) ^ (h + 1 - j) * ((h + 1).choose j : ℂ)) * (b * ex (pi / (h + 2) - pi / h) + a) +
      (((b : ℂ) * ex (pi / (h + 2) - pi / h)) ^ j * (a : ℂ) ^ (h + 1 - j) * ((h + 1).choose j : ℂ)) * (b * ex (pi / (h + 2) + pi / h) + a)).re =
    (h + 1).choose j * b ^ j * (a ^ (h + 1 - j) * a) * (2 * cos (j * (pi / (h + 2))) * cos (j * (pi / h))) +
      (h + 1).choose j * b ^ (j + 1) * a ^ (h + 1 - j) * (2 * cos ((j + 1) * (pi / (h + 2))) * cos (((j : ℝ) - 1) * (pi / h))) := by
  have e : (((b : ℂ) * ex (pi / (h + 2) + pi / h)) ^ j * (a : ℂ) ^ (h + 1 - j) * ((h + 1).choose j : ℂ)) * (b * ex (pi / (h + 2) - pi / h) + a) +
      (((b : ℂ) * ex (pi / (h + 2) - pi / h)) ^ j * (a : ℂ) ^ (h + 1 - j) * ((h + 1).choose j : ℂ)) * (b * ex (pi / (h + 2) + pi / h) + a) =
      (((h + 1).choose j * b ^ j * (a ^ (h + 1 - j) * a) : ℝ) : ℂ) * (ex (j * (pi / (h + 2)) + j * (pi / h)) + ex (j * (pi / (h + 2)) - j * (pi / h))) +
      (((h + 1).choose j * b ^ (j + 1) * a ^ (h + 1 - j) : ℝ) : ℂ) * (ex ((j + 1) * (pi / (h + 2)) + ((j : ℝ) - 1) * (pi / h)) + ex ((j + 1) * (pi / (h + 2)) - ((j : ℝ) - 1) * (pi / h))) := by
    rw [mul_pow, mul_pow, ex_pow, ex_pow, show (j + 1) * (pi / (h + 2)) + ((j : ℝ) - 1) * (pi / h) = j * (pi / (h + 2) + pi / h) + (pi / (h + 2) - pi / h) by ring,
      show (j + 1) * (pi / (h + 2)) - ((j : ℝ) - 1) * (pi / h) = j * (pi / (h + 2) - pi / h) + (pi / (h + 2) + pi / h) by ring, ex_add (j * (pi / (h + 2) + pi / h)), ex_add (j * (pi / (h + 2) - pi / h)),
      show j * (pi / (h + 2)) + j * (pi / h) = j * (pi / (h + 2) + pi / h) by ring, show j * (pi / (h + 2)) - j * (pi / h) = j * (pi / (h + 2) - pi / h) by ring]
    push_cast; ring
  rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.add_re, Complex.add_re, ex_re, ex_re, ex_re, ex_re, two_cos, two_cos]

/-- **the edge is positive** -/
theorem edge_pos {h : ℕ} (hh : 3 ≤ h) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : a ≠ 0 ∨ b ≠ 0) :
    let u : ℂ := b * ex (pi / (h + 2) + pi / h) + a
    let v : ℂ := b * ex (pi / (h + 2) - pi / h) + a
    0 < (u ^ (h + 1) * v + v ^ (h + 1) * u).re := by
  intro u v
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have hh2 : (h : ℝ) + 2 ≠ 0 := by positivity
  let G : ℕ → ℝ := fun j => (h + 1).choose j * b ^ j * (a ^ (h + 1 - j) * a) * (2 * cos (j * (pi / (h + 2))) * cos (j * (pi / h)))
  let H : ℕ → ℝ := fun j => (h + 1).choose j * b ^ (j + 1) * a ^ (h + 1 - j) * (2 * cos ((j + 1) * (pi / (h + 2))) * cos (((j : ℝ) - 1) * (pi / h)))
  have e1 : (u ^ (h + 1) * v + v ^ (h + 1) * u).re = ∑ j ∈ Finset.range (h + 1 + 1), (G j + H j) := by
    simp only [u, v]
    rw [add_pow, add_pow, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => term_re hh a b j
  have e2 : ∑ j ∈ Finset.range (h + 1 + 1), (G j + H j) = G 0 + H (h + 1) + ∑ j ∈ Finset.range (h + 1), (G (j + 1) + H j) := by
    rw [Finset.sum_add_distrib, Finset.sum_range_succ' G, Finset.sum_range_succ H, Finset.sum_add_distrib]; ring
  have e3 : G 0 = 2 * a ^ (h + 2) := by simp [G]; ring
  have e4 : H (h + 1) = 2 * b ^ (h + 2) := by
    have a1 : (((h + 1 : ℕ) : ℝ) + 1) * (pi / (h + 2)) = pi := by push_cast; field_simp; ring
    have a2 : (((h + 1 : ℕ) : ℝ) - 1) * (pi / h) = pi := by push_cast; field_simp; ring
    simp only [H]; rw [a1, a2, Real.cos_pi]; simp; ring
  have e5 : 0 ≤ ∑ j ∈ Finset.range (h + 1), (G (j + 1) + H j) := by
    refine Finset.sum_nonneg fun j hj => ?_
    have hj' : j < h + 1 := Finset.mem_range.1 hj
    have k := coeff_nn (h := h) (i := j + 1) hh (by omega) (by omega)
    have : G (j + 1) + H j = 2 * b ^ (j + 1) * a ^ (h + 1 - j) * (cos (((j + 1 : ℕ) : ℝ) * (pi / (h + 2))) * (((h + 1).choose (j + 1) : ℝ) * cos (((j + 1 : ℕ) : ℝ) * (pi / h)) + ((h + 1).choose (j + 1 - 1) : ℝ) * cos ((((j + 1 : ℕ) : ℝ) - 2) * (pi / h)))) := by
      simp only [G, H, Nat.add_sub_cancel]
      rw [← pow_succ, show h + 1 - (j + 1) + 1 = h + 1 - j by omega, show (((j + 1 : ℕ) : ℝ) - 2) = (j : ℝ) - 1 by push_cast; ring]
      push_cast; ring
    rw [this]; positivity
  rw [e1, e2, e3, e4]
  have : 0 < a ^ (h + 2) ∨ 0 < b ^ (h + 2) := h0.imp (fun h => pow_pos (lt_of_le_of_ne ha h.symm) _) fun h => pow_pos (lt_of_le_of_ne hb h.symm) _
  have p1 : 0 ≤ a ^ (h + 2) := by positivity
  have p2 : 0 ≤ b ^ (h + 2) := by positivity
  rcases this with h | h <;> linarith

end Trig

end LEVONE

end

end PartLH

section PartLI

noncomputable section

namespace LEVONE

open F1 F16 F18 F74 CLCHART MILROT Topology FUSSI2

open MvPolynomial (eval pderiv C X)

section Dih

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

/-- a real linear map `L : V → ℂ` as a linear form on `V_ℂ` -/
def lf (L : (B →₀ ℝ) →ₗ[ℝ] ℂ) : MvPolynomial B ℂ := ∑ i, C (L (simpleRoot i)) * X i

/-- the complex conjugate map -/
def cjL (L : (B →₀ ℝ) →ₗ[ℝ] ℂ) : (B →₀ ℝ) →ₗ[ℝ] ℂ := Complex.conjAe.toLinearMap ∘ₗ L

theorem lf_hom (L : (B →₀ ℝ) →ₗ[ℝ] ℂ) : (lf L).IsHomogeneous 1 := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  have h := (MvPolynomial.isHomogeneous_C B (L (simpleRoot i))).mul (MvPolynomial.isHomogeneous_X ℂ i)
  simpa using h

theorem lf_ev (L : (B →₀ ℝ) →ₗ[ℝ] ℂ) (v : (B →₀ ℝ) × (B →₀ ℝ)) : eval (kap cs v) (lf L) = L v.1 + Complex.I * L v.2 := by
  have h : ∀ x : B →₀ ℝ, L x = ∑ i, (x i : ℂ) * L (simpleRoot i) := fun x => by
    conv_lhs => rw [← Finsupp.univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : Finsupp.single i (x i) = x i • simpleRoot i := by simp [simpleRoot]
    rw [this, map_smul]; exact (algebraMap_smul ℂ (x i) _).symm
  rw [h v.1, h v.2, lf, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : kap cs v i = (v.1 i : ℂ) + (v.2 i : ℂ) * Complex.I := rfl
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, this]; ring

/-- the dihedral form `z₁ z₂ (z₁^h + z₂^h)` -/
def dF (L : (B →₀ ℝ) →ₗ[ℝ] ℂ) (h : ℕ) : MvPolynomial B ℂ := lf L * lf (cjL L) * (lf L ^ h + lf (cjL L) ^ h)

theorem dF_hom (L : (B →₀ ℝ) →ₗ[ℝ] ℂ) (h : ℕ) : (dF L h).IsHomogeneous (h + 2) := by
  have a := ((lf_hom (B := B) L).mul (lf_hom (cjL L))).mul (((lf_hom L).pow h).add (by simpa using (lf_hom (cjL L)).pow h))
  have : 1 + 1 + 1 * h = h + 2 := by ring
  rwa [this] at a

variable {k j : B} (hkj : k ≠ j) (hall : ∀ i, i = k ∨ i = j) {h : ℕ} (hB : Fintype.card B = 2) (hMh : M k j = h) (hh : 3 ≤ h)

include cs hkj hB hh in
theorem L_ex : ∃ L : (B →₀ ℝ) →ₗ[ℝ] ℂ, ∀ i : ℤ, L (FUSSI2.ev M k j h i) = ex (i * (Real.pi / h)) := by
  obtain ⟨f, hf⟩ := L1_equiv (M := M) cs hkj hh hB
  refine ⟨(LinearMap.fst ℝ ℝ ℝ ∘ₗ f.symm.toLinearMap).smulRight (1 : ℂ) + (LinearMap.snd ℝ ℝ ℝ ∘ₗ f.symm.toLinearMap).smulRight Complex.I, fun i => ?_⟩
  have e : f.symm (FUSSI2.ev M k j h i) = (Real.cos (i * (Real.pi / h)), Real.sin (i * (Real.pi / h))) := by
    rw [LinearEquiv.symm_apply_eq, hf]; rfl
  simp only [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, e, LinearMap.fst_apply, LinearMap.snd_apply, Complex.real_smul, mul_one]
  unfold ex; rw [Complex.exp_mul_I]; push_cast; rfl

include cs hkj hB hh in
theorem span_ev (x : B →₀ ℝ) : ∃ a b : ℝ, x = a • FUSSI2.ev M k j h 0 + b • FUSSI2.ev M k j h 1 := by
  obtain ⟨f, hf⟩ := L1_equiv (M := M) cs hkj hh hB
  obtain ⟨⟨p, q⟩, rfl⟩ := f.surjective x
  have s0 := (sψ (h := h) hh).ne'
  refine ⟨p - q * (Real.sin (Real.pi / h))⁻¹ * Real.cos (Real.pi / h), q * (Real.sin (Real.pi / h))⁻¹, ?_⟩
  rw [hf]; unfold FUSSI2.ev
  simp only [Int.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, Int.cast_one, one_mul, one_smul, zero_smul, add_zero]
  match_scalars <;> field_simp <;> ring

theorem conj_ex (a : ℝ) : (starRingEnd ℂ) (ex a) = ex (-a) := by
  unfold ex; rw [← Complex.exp_conj]; simp

variable {L : (B →₀ ℝ) →ₗ[ℝ] ℂ} (hL : ∀ i : ℤ, L (FUSSI2.ev M k j h i) = ex (i * (Real.pi / h)))

theorem cjL_apply (x : B →₀ ℝ) : cjL L x = (starRingEnd ℂ) (L x) := rfl

include hL hkj hall hB hMh hh in
/-- `w` acts on the pair `(L, L̄)` by `(ω, ω⁻¹)`, with or without a swap, `ω^h = 1` -/
theorem act_L (w : W) : ∃ ω ω' : ℂ, ω * ω' = 1 ∧ ω ^ h = 1 ∧ ω' ^ h = 1 ∧
    ((∀ x, L (F16.CoxeterSystem.geometricRepresentation cs w x) = ω * L x ∧ cjL L (F16.CoxeterSystem.geometricRepresentation cs w x) = ω' * cjL L x) ∨
     (∀ x, L (F16.CoxeterSystem.geometricRepresentation cs w x) = ω * cjL L x ∧ cjL L (F16.CoxeterSystem.geometricRepresentation cs w x) = ω' * L x)) := by
  obtain ⟨s, c, hs, hw⟩ := act_ev cs hkj hall hMh hh w
  have h0 : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have cj : ∀ i : ℤ, cjL L (FUSSI2.ev M k j h i) = ex (-(i * (Real.pi / h))) := fun i => by rw [cjL_apply, hL, conj_ex]
  refine ⟨ex (((2 * c : ℤ) : ℝ) * (Real.pi / h)), ex (-(((2 * c : ℤ) : ℝ) * (Real.pi / h))), ?_, ?_, ?_, ?_⟩
  · rw [← ex_add, add_neg_cancel, ex_zero]
  · rw [ex_pow, ← ex_int c]; congr 1; push_cast; field_simp
  · rw [ex_pow, ← ex_int (-c)]; congr 1; push_cast; field_simp
  · rcases hs with rfl | rfl
    · left; intro x
      obtain ⟨a, b, rfl⟩ := span_ev (cs := cs) hkj hB hh x
      simp only [map_add, map_smul, hw, hL, cj, Complex.real_smul, mul_add]
      constructor
      · rw [mul_left_comm, ← ex_add, mul_left_comm, ← ex_add]; congr 3 <;> push_cast <;> ring
      · rw [mul_left_comm, ← ex_add, mul_left_comm, ← ex_add]; congr 3 <;> push_cast <;> ring
    · right; intro x
      obtain ⟨a, b, rfl⟩ := span_ev (cs := cs) hkj hB hh x
      simp only [map_add, map_smul, hw, hL, cj, Complex.real_smul, mul_add]
      constructor
      · rw [mul_left_comm, ← ex_add, mul_left_comm, ← ex_add]; congr 3 <;> push_cast <;> ring
      · rw [mul_left_comm, ← ex_add, mul_left_comm, ← ex_add]; congr 3 <;> push_cast <;> ring

include hL hkj hall hB hMh hh in
theorem dF_inv : IsInv cs (h + 2) (dF L h) := by
  refine ⟨dF_hom L h, fun w z => ?_⟩
  obtain ⟨v, rfl⟩ := (kap cs).surjective z
  obtain ⟨ω, ω', h1, h2, h3, h4⟩ := act_L (cs := cs) hkj hall hB hMh hh hL w
  rw [← kap_W]
  unfold dF
  simp only [map_mul, map_add, map_pow, lf_ev]
  change (L (F16.CoxeterSystem.geometricRepresentation cs w v.1) + Complex.I * L (F16.CoxeterSystem.geometricRepresentation cs w v.2)) * (cjL L (F16.CoxeterSystem.geometricRepresentation cs w v.1) + Complex.I * cjL L (F16.CoxeterSystem.geometricRepresentation cs w v.2)) *
    ((L (F16.CoxeterSystem.geometricRepresentation cs w v.1) + Complex.I * L (F16.CoxeterSystem.geometricRepresentation cs w v.2)) ^ h + (cjL L (F16.CoxeterSystem.geometricRepresentation cs w v.1) + Complex.I * cjL L (F16.CoxeterSystem.geometricRepresentation cs w v.2)) ^ h) = _
  rcases h4 with h4 | h4
  · rw [(h4 v.1).1, (h4 v.2).1, (h4 v.1).2, (h4 v.2).2]
    rw [show ω * L v.1 + Complex.I * (ω * L v.2) = ω * (L v.1 + Complex.I * L v.2) by ring, show ω' * cjL L v.1 + Complex.I * (ω' * cjL L v.2) = ω' * (cjL L v.1 + Complex.I * cjL L v.2) by ring,
      mul_pow, mul_pow, h2, h3]
    linear_combination ((L v.1 + Complex.I * L v.2) * (cjL L v.1 + Complex.I * cjL L v.2) * ((L v.1 + Complex.I * L v.2) ^ h + (cjL L v.1 + Complex.I * cjL L v.2) ^ h)) * h1
  · rw [(h4 v.1).1, (h4 v.2).1, (h4 v.1).2, (h4 v.2).2]
    rw [show ω * cjL L v.1 + Complex.I * (ω * cjL L v.2) = ω * (cjL L v.1 + Complex.I * cjL L v.2) by ring, show ω' * L v.1 + Complex.I * (ω' * L v.2) = ω' * (L v.1 + Complex.I * L v.2) by ring,
      mul_pow, mul_pow, h2, h3]
    linear_combination ((L v.1 + Complex.I * L v.2) * (cjL L v.1 + Complex.I * cjL L v.2) * ((L v.1 + Complex.I * L v.2) ^ h + (cjL L v.1 + Complex.I * cjL L v.2) ^ h)) * h1

/-- the two factors on an edge -/
theorem prod_form (p q u v : ℂ) (h : ℕ) (h1 : p ^ (h + 1) * q = 1) (h2 : q ^ (h + 1) * p = 1) :
    (p * u) * (q * v) * ((p * u) ^ h + (q * v) ^ h) = u ^ (h + 1) * v + v ^ (h + 1) * u := by
  rw [mul_pow, mul_pow]
  linear_combination (u ^ (h + 1) * v) * h1 + (v ^ (h + 1) * u) * h2

include hL hh in
/-- the value on `a ζ^t e_t + b ζ^(t') e_(t')`, for `t' = t + 1` and for `t' = t + 1 + h` -/
theorem edge_val (t κ : ℤ) (hκ : κ = 0 ∨ κ = 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : a ≠ 0 ∨ b ≠ 0) :
    0 < (eval (a • kap cs (ROTCM.rotL B (t * (Real.pi / (h + 2))) (FUSSI2.ev M k j h t, 0)) + b • kap cs (ROTCM.rotL B (((t + 1 + κ * h : ℤ) : ℝ) * (Real.pi / (h + 2))) (FUSSI2.ev M k j h (t + 1 + κ * h), 0))) (dF L h)).re := by
  have h00 : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have h02 : (h : ℝ) + 2 ≠ 0 := by positivity
  have hl : ∀ (L' : (B →₀ ℝ) →ₗ[ℝ] ℂ) (T : ℝ) (x : B →₀ ℝ), eval (kap cs (ROTCM.rotL B T (x, 0))) (lf L') = ex T * L' x := fun L' T x => by
    rw [kap_rot, ev_smul (lf_hom L'), pow_one, lf_ev, map_zero, mul_zero, add_zero]; rfl
  have hadd : ∀ (L' : (B →₀ ℝ) →ₗ[ℝ] ℂ) (x y : B → ℂ), eval (a • x + b • y) (lf L') = a * eval x (lf L') + b * eval y (lf L') := fun L' x y => by
    unfold lf
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]; ring
  have cj : ∀ i : ℤ, cjL L (FUSSI2.ev M k j h i) = ex (-(i * (Real.pi / h))) := fun i => by rw [cjL_apply, hL, conj_ex]
  unfold dF
  simp only [map_mul, map_add, map_pow, hadd, hl, hL, cj]
  set α := Real.pi / ((h : ℝ) + 2) with hα
  set β := Real.pi / (h : ℝ) with hβ
  have hα' : ((h : ℝ) + 2) * α = Real.pi := by rw [hα]; field_simp
  have hβ' : (h : ℝ) * β = Real.pi := by rw [hβ]; field_simp
  have main := edge_pos hh ha hb h0
  simp only [] at main
  rw [← hα, ← hβ] at main
  have k1 : ex ((t : ℝ) * (α + β)) ^ (h + 1) * ex (t * (α - β)) = 1 := by
    rw [ex_pow, ← ex_add, ← ex_int t]; congr 1; push_cast; linear_combination (t : ℝ) * hα' + (t : ℝ) * hβ'
  have k2 : ex ((t : ℝ) * (α - β)) ^ (h + 1) * ex (t * (α + β)) = 1 := by
    rw [ex_pow, ← ex_add, ← ex_zero]; congr 1; push_cast; linear_combination (t : ℝ) * hα' - (t : ℝ) * hβ'
  have key : ∀ u v : ℂ, ((a : ℂ) * (ex (t * α) * ex (t * β)) + b * (ex (((t + 1 + κ * h : ℤ) : ℝ) * α) * ex (((t + 1 + κ * h : ℤ) : ℝ) * β))) = ex (t * (α + β)) * u →
      ((a : ℂ) * (ex (t * α) * ex (-(t * β))) + b * (ex (((t + 1 + κ * h : ℤ) : ℝ) * α) * ex (-(((t + 1 + κ * h : ℤ) : ℝ) * β)))) = ex (t * (α - β)) * v → 0 < (u ^ (h + 1) * v + v ^ (h + 1) * u).re →
      0 < (((a : ℂ) * (ex (t * α) * ex (t * β)) + b * (ex (((t + 1 + κ * h : ℤ) : ℝ) * α) * ex (((t + 1 + κ * h : ℤ) : ℝ) * β))) *
        ((a : ℂ) * (ex (t * α) * ex (-(t * β))) + b * (ex (((t + 1 + κ * h : ℤ) : ℝ) * α) * ex (-(((t + 1 + κ * h : ℤ) : ℝ) * β)))) *
        (((a : ℂ) * (ex (t * α) * ex (t * β)) + b * (ex (((t + 1 + κ * h : ℤ) : ℝ) * α) * ex (((t + 1 + κ * h : ℤ) : ℝ) * β))) ^ h +
        ((a : ℂ) * (ex (t * α) * ex (-(t * β))) + b * (ex (((t + 1 + κ * h : ℤ) : ℝ) * α) * ex (-(((t + 1 + κ * h : ℤ) : ℝ) * β)))) ^ h)).re := by
    intro u v e1 e2 e3
    rw [e1, e2, prod_form _ _ _ _ _ k1 k2]; exact e3
  rcases hκ with rfl | rfl
  · refine key (b * ex (α + β) + a) (b * ex (α - β) + a) ?_ ?_ main
    · rw [← ex_add, ← ex_add, mul_add, mul_left_comm, ← ex_add, add_comm]; push_cast
      rw [show (t : ℝ) * (α + β) + (α + β) = (t + 1 + 0 * h) * α + (t + 1 + 0 * h) * β by ring, show (t : ℝ) * (α + β) = t * α + t * β by ring]; ring
    · rw [← ex_add, ← ex_add, mul_add, mul_left_comm, ← ex_add, add_comm]; push_cast
      rw [show (t : ℝ) * (α - β) + (α - β) = (t + 1 + 0 * h) * α + -((t + 1 + 0 * h) * β) by ring, show (t : ℝ) * (α - β) = t * α + -(t * β) by ring]; ring
  · have mc : 0 < ((b * ex (-(α - β)) + a : ℂ) ^ (h + 1) * (b * ex (-(α + β)) + a) + (b * ex (-(α + β)) + a) ^ (h + 1) * (b * ex (-(α - β)) + a)).re := by
      have e : ((b * ex (-(α - β)) + a : ℂ) ^ (h + 1) * (b * ex (-(α + β)) + a) + (b * ex (-(α + β)) + a) ^ (h + 1) * (b * ex (-(α - β)) + a)) =
          (starRingEnd ℂ) ((b * ex (α + β) + a) ^ (h + 1) * (b * ex (α - β) + a) + (b * ex (α - β) + a) ^ (h + 1) * (b * ex (α + β) + a)) := by
        simp only [map_add, map_mul, map_pow, conj_ex, Complex.conj_ofReal]; ring
      rw [e, Complex.conj_re]; exact main
    refine key (b * ex (-(α - β)) + a) (b * ex (-(α + β)) + a) ?_ ?_ mc
    · have k3 : ex (((t : ℝ) + 1 + 1 * h) * α + (t + 1 + 1 * h) * β) = ex (t * (α + β) + -(α - β)) := by
        rw [show ((t : ℝ) + 1 + 1 * h) * α + (t + 1 + 1 * h) * β = (t * (α + β) + -(α - β)) + ((1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; linear_combination hα' + hβ', ex_add, ex_int, mul_one]
      rw [← ex_add, ← ex_add, mul_add, mul_left_comm, ← ex_add, add_comm]; push_cast
      rw [k3, show (t : ℝ) * (α + β) = t * α + t * β by ring]; ring
    · have k3 : ex (((t : ℝ) + 1 + 1 * h) * α + -((t + 1 + 1 * h) * β)) = ex (t * (α - β) + -(α + β)) := by
        congr 1; linear_combination hα' - hβ'
      rw [← ex_add, ← ex_add, mul_add, mul_left_comm, ← ex_add, add_comm]; push_cast
      rw [k3, show (t : ℝ) * (α - β) = t * α + -(t * β) by ring]; ring

include hL hkj hall hB hMh hh in
theorem dF_gC (w : W) (z : B → ℂ) : eval (LINEZ.gC cs w z) (dF L h) = eval z (dF L h) := (dF_inv (cs := cs) hkj hall hB hMh hh hL).inv w z

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs)

include hM in
/-- **rank two, level one**: for every dihedral group the form `z₁ z₂ (z₁^h + z₂^h)` has positive real part on the cone over the first copy of `CPF(W)`, without `0` -/
theorem form_two (hB : Fintype.card B = 2) : ∃ f : MvPolynomial B ℂ, IsInv cs (1 * χ.order + 2) f ∧ ∀ z : B → ℂ, z ≠ 0 → z ∈ Cone χ 1 → 0 < (eval z f).re := by
  classical
  obtain ⟨k, j, ck, cj', hkj, hall, hMo, hh, p1, p2⟩ := nodes cs hM hB χ
  obtain ⟨V, hV⟩ := place_model cs hM χ (m := 1) le_rfl ck cj' hkj hall hB hMo.symm hh p1 p2
  obtain ⟨L, hL⟩ := L_ex (cs := cs) hkj hB hh
  have hI := dF_inv (cs := cs) hkj hall hB hMo.symm hh hL
  refine ⟨dF L χ.order, by rw [one_mul]; exact hI, ?_⟩
  have hr : ∀ (t : ℤ) (g : W), rcv χ 1 ⟨false, V t (F16.CoxeterSystem.geometricRepresentation cs g (FUSSI2.ev M k j χ.order t))⟩ =
      LINEZ.gC cs g (kap cs (ROTCM.rotL B (t * (Real.pi / (χ.order + 2))) (FUSSI2.ev M k j χ.order t, 0))) := fun t g => by
    change kap cs (FUSSRAY.ray χ 1 false _) = _
    rw [hV.ray, kap_rot, kap_rot, map_smul, ← kap_W]
    congr 3
    · simp
    · exact (map_zero (F16.CoxeterSystem.geometricRepresentation cs g)).symm
  rintro z hz ⟨s, hs, l, hl, rfl⟩
  have E := fun (t κ : ℤ) hκ {a b : ℝ} ha hb h0 => edge_val (cs := cs) hh hL t κ hκ (a := a) (b := b) ha hb h0
  have lin : ∀ (g : W) (a b : ℝ) (x y : B → ℂ), a • LINEZ.gC cs g x + b • LINEZ.gC cs g y = LINEZ.gC cs g (a • x + b • y) := fun g a b x y => by
    have h1 : ∀ (c : ℝ) (u : B → ℂ), c • u = (c : ℂ) • u := fun c u => (algebraMap_smul ℂ c u).symm
    rw [h1, h1, h1, h1, map_add, map_smul, map_smul]
  rcases hV.face s hs with rfl | ⟨t, g, rfl⟩ | ⟨t, κ, g, κ0, κ1, rfl⟩
  · exact absurd rfl hz
  · rw [Finset.sum_singleton] at hz ⊢
    have l0 : l (V t (F16.CoxeterSystem.geometricRepresentation cs g (FUSSI2.ev M k j χ.order t))) ≠ 0 := fun h => hz (by rw [h, zero_smul])
    have := E t 0 (Or.inl rfl) (hl _ (Finset.mem_singleton_self _)) le_rfl (Or.inl l0)
    rw [← dF_gC (cs := cs) hkj hall hB hMo.symm hh hL g, ← lin, zero_smul, add_zero, ← hr] at this
    exact this
  · have κ' : κ = 0 ∨ κ = 1 := by push_cast at κ1; omega
    set v := V t (F16.CoxeterSystem.geometricRepresentation cs g (FUSSI2.ev M k j χ.order t)) with hv
    set v' := V (t + 1 + κ * χ.order) (F16.CoxeterSystem.geometricRepresentation cs g (FUSSI2.ev M k j χ.order (t + 1 + κ * χ.order))) with hv'
    have hP : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a • rcv χ 1 ⟨false, v⟩ + b • rcv χ 1 ⟨false, v'⟩ ≠ 0 → 0 < (eval (a • rcv χ 1 ⟨false, v⟩ + b • rcv χ 1 ⟨false, v'⟩) (dF L χ.order)).re := by
      intro a b ha hb hab
      have h0 : a ≠ 0 ∨ b ≠ 0 := by
        by_contra h; push Not at h; exact hab (by rw [h.1, h.2, zero_smul, zero_smul, add_zero])
      have := E t κ κ' ha hb h0
      rw [← dF_gC (cs := cs) hkj hall hB hMo.symm hh hL g, ← lin, ← hr, ← hr] at this
      exact this
    by_cases e : v = v'
    · rw [← e] at hz ⊢
      simp only [Finset.pair_eq_singleton, Finset.sum_singleton] at hz ⊢
      have := hP (l v) 0 (hl v (by simp)) le_rfl (by rwa [zero_smul, add_zero])
      rwa [zero_smul, add_zero] at this
    · rw [Finset.sum_pair e] at hz ⊢
      exact hP _ _ (hl _ (by simp)) (hl _ (by simp)) hz

end Dih

end LEVONE

end

end PartLI
