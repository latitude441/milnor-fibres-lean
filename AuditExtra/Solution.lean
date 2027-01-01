/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import AuditExtra.Challenge
public import Library.MilnorTools.ColOmOther
public import MilnorFibres.ShortProofs.MainTheorem
public import MilnorFibres.ShortProofs.EvenLevelsTheorem

@[expose] public section

/-!
# The printed Theorems 1.1 and 1.2 from the theorems of the release

The statements are those of `AuditExtra/Challenge.lean`, which were written from the paper before the release's theorems were read. This
file proves them from `MainTheorem.main` and `EvenLevels.even_levels`. It carries the identity of the two models of the complex: places
and their classes in the Challenge file, coloured roots with a point in the release (`FUSSPL.unitProof_FUSSPL`).
-/

set_option autoImplicit false
noncomputable section
namespace MilnorFibres.AuditSolution
open MvPolynomial (eval pderiv)
open F16 (simpleRoot)
open FUSSPL (Fw IsPl dv lv sgv up shk)

local notation "gr" => F16.CoxeterSystem.geometricRepresentation
local notation "gf" => F16.CoxeterMatrix.geometricForm

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

section base

variable {ι W : Type} [Fintype ι] [DecidableEq ι] [Group W] {M : CoxeterMatrix ι} {cs : CoxeterSystem M W}

theorem sr_coe (i : ι) : Challenge.simpleRoot i = ⇑(simpleRoot i) := by
  funext j; simp [Challenge.simpleRoot, F16.simpleRoot, Finsupp.single_apply, Pi.single_apply, eq_comm]

theorem ip_eq (x y : ι →₀ ℝ) : Challenge.ip M ⇑x ⇑y = 2 * gf M x y := by
  have hx : x = ∑ i, x i • simpleRoot i := by
    conv_lhs => rw [← Finsupp.univ_sum_single x]
    exact Finset.sum_congr rfl fun i _ => by simp [F16.simpleRoot]
  have hy : y = ∑ i, y i • simpleRoot i := by
    conv_lhs => rw [← Finsupp.univ_sum_single y]
    exact Finset.sum_congr rfl fun i _ => by simp [F16.simpleRoot]
  conv_rhs => rw [hx, hy]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, F16.Glue.geometricForm_simpleRoot_simpleRoot]
  unfold Challenge.ip Challenge.gram
  simp only [Matrix.of_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem gr_mul (w w' : W) (y : ι →₀ ℝ) : gr cs (w * w') y = gr cs w (gr cs w' y) := F16.Glue.geometricRepresentation_mul_apply cs w w' y
theorem gr_one (y : ι →₀ ℝ) : gr cs 1 y = y := F16.Glue.geometricRepresentation_one_apply cs y
theorem gr_inv (w : W) (y : ι →₀ ℝ) : gr cs w⁻¹ (gr cs w y) = y := F16.Glue.geometricRepresentation_inv_apply_apply cs w y

variable (S : Challenge.Setting cs)

theorem rho (w : W) : ∀ y : ι →₀ ℝ, (S.ρ w).mulVec ⇑y = ⇑(gr cs w y) := by
  refine cs.simple_induction_left (p := fun w => ∀ y : ι →₀ ℝ, (S.ρ w).mulVec ⇑y = ⇑(gr cs w y)) w (fun y => ?_) fun w i ih y => ?_
  · rw [map_one, Matrix.one_mulVec, gr_one]
  · rw [map_mul, ← Matrix.mulVec_mulVec, ih, S.reflection, gr_mul, F16.Glue.geometricRepresentation_simple_apply, sr_coe, ip_eq]; rfl

/-- the colouring as a map to `Bool` -/
def chi : F16.Bicolouring cs where
  colour i := decide (S.colour i = 1)
  comm i j h := by
    by_cases e : i = j
    · subst e; exact Commute.refl _
    have h0 : S.colour i = S.colour j := by
      have : ∀ a b : ZMod 2, decide (a = 1) = decide (b = 1) → a = b := by decide
      exact this _ _ h
    have h1 : ¬ (Challenge.diagram M).Adj i j := fun hh => S.proper i j hh h0
    have h2 : M i j = 2 := by
      by_contra h2
      exact h1 ((SimpleGraph.fromRel_adj _ _ _).2 ⟨e, Or.inl h2⟩)
    have h3 := cs.simple_mul_simple_pow i j
    rw [h2, pow_two] at h3
    have h4 : cs.simple i * cs.simple j = (cs.simple i * cs.simple j)⁻¹ := eq_inv_of_mul_eq_one_left h3
    rw [mul_inv_rev, cs.inv_simple, cs.inv_simple] at h4
    exact h4

include S in
theorem irr : F16.IsIrreducible M := ⟨S.connected.nonempty, S.connected⟩

theorem col_iff (i : ι) (t : ℤ) : (chi S).colour i = decide (t % 2 = 1) ↔ S.colour i = (t : ZMod 2) := by
  have h : (t : ZMod 2) = ((t % 2 : ℤ) : ZMod 2) := by
    rw [ZMod.intCast_eq_intCast_iff]; exact (Int.mod_modEq t 2).symm
  rw [h]
  have key : ∀ a : ZMod 2, (decide (a = 1) = false ↔ a = 0) ∧ (decide (a = 1) = true ↔ a = 1) := by decide
  rcases Int.emod_two_eq_zero_or_one t with e | e <;> rw [e]
  · exact (key (S.colour i)).1
  · exact (key (S.colour i)).2

theorem pl_iff (x : ℤ × ι) : S.IsPlace x ↔ IsPl (chi S) x := (col_iff S x.2 x.1).symm

theorem c_eq (t : ℤ) : S.c t = (chi S).prod (decide (t % 2 = 1)) := by
  unfold Challenge.Setting.c F16.Bicolouring.prod
  have h : (Finset.univ.filter fun i => S.colour i = (t : ZMod 2)) = Finset.univ.filter fun i => (chi S).colour i = decide (t % 2 = 1) :=
    Finset.filter_congr fun i _ => (col_iff S i t).symm
  rw [h]
  have key : ∀ (T : Finset ι) (hc : (T : Set ι).Pairwise (Function.onFun Commute cs.simple)), (T.toList.map cs.simple).prod = T.noncommProd cs.simple hc := fun T hc => by
    have e : ((T.toList.map cs.simple : List W) : Multiset W) = T.1.map cs.simple := by rw [← Multiset.map_coe, Finset.coe_toList]
    unfold Finset.noncommProd
    simp only [← e]
    exact (Multiset.noncommProd_coe _ _).symm
  exact key _ _

theorem h_eq : S.h = (chi S).order := by
  unfold Challenge.Setting.h F16.Bicolouring.order
  rw [c_eq, c_eq]
  have : ∀ a b : W, orderOf (a * b) = orderOf (b * a) := fun a b => by
    have : b * a = a⁻¹ * (a * b) * (a⁻¹)⁻¹ := by group
    rw [this]; exact (orderOf_injective (MulAut.conj a⁻¹).toMonoidHom (MulAut.conj a⁻¹).injective (a * b)).symm
  exact this _ _

theorem F_eq (t : ℤ) : S.F t = Fw (chi S) t := by
  have s1 : ∀ t : ℤ, Fw (chi S) (t + 1) = Fw (chi S) t * S.c t := fun t => by
    rw [c_eq]; unfold Fw
    rcases Int.emod_two_eq_zero_or_one t with h | h
    · rw [if_neg (show ¬ (t + 1) % 2 = 0 by omega), if_pos h, show (t + 1) / 2 = t / 2 by omega, h]; simp
    · rw [if_pos (show (t + 1) % 2 = 0 by omega), if_neg (show ¬ t % 2 = 0 by omega), show (t + 1) / 2 = t / 2 + 1 by omega, h, zpow_add_one]; simp [mul_assoc]
  have s0 : Fw (chi S) 0 = 1 := by simp [Fw]
  have p : ∀ n : ℕ, ((List.range n).map fun k : ℕ => S.c (k : ℤ)).prod = Fw (chi S) n := fun n => by
    induction n with
    | zero => simp [s0]
    | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih]; push_cast; rw [s1]; simp
  have q : ∀ n : ℕ, ((List.range n).map fun k : ℕ => (S.c (-((k : ℤ) + 1)))⁻¹).prod = Fw (chi S) (-(n : ℤ)) := fun n => by
    induction n with
    | zero => simp [s0]
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih]
      have := s1 (-((n : ℤ) + 1))
      rw [show -((n : ℤ) + 1) + 1 = -(n : ℤ) by ring] at this
      push_cast; rw [this]; simp
  cases t with
  | ofNat n => exact p n
  | negSucc n => exact (q (n + 1)).trans (by rw [Int.negSucc_eq]; push_cast; rfl)

theorem d_eq (x : ℤ × ι) : S.d x = ⇑(dv (chi S) x) := by unfold Challenge.Setting.d dv; rw [sr_coe, rho, F_eq]

end base

section fin
variable {ι W : Type} [Fintype ι] [DecidableEq ι] [Group W] [Finite W] {M : CoxeterMatrix ι} {cs : CoxeterSystem M W}
variable (S : Challenge.Setting cs)

include cs in
theorem gf_ext {x y : ι →₀ ℝ} (h : ∀ j, gf M (simpleRoot j) x = gf M (simpleRoot j) y) : x = y := by
  by_contra hne
  have h1 := F16.Glue.geometricForm_pos cs (x - y) (sub_ne_zero.2 hne)
  have h2 : ∀ z : ι →₀ ℝ, gf M z (x - y) = 0 := fun z => by
    have hz : z = ∑ i, z i • simpleRoot i := by
      conv_lhs => rw [← Finsupp.univ_sum_single z]
      exact Finset.sum_congr rfl fun i _ => by simp [F16.simpleRoot]
    rw [hz]; simp [map_sum, LinearMap.sum_apply, h]
  rw [h2] at h1; exact lt_irrefl _ h1

include S in
theorem weight_eq (i : ι) : Challenge.weight M i = ⇑(TWM.fundW M i) := by
  have hw : ∀ j, 2 * gf M (simpleRoot j) (TWM.fundW M i) = if j = i then 1 else 0 := fun j => LINKM.ip_om (irr S) (chi S) i j
  have h1 : (Challenge.gram M) * (Matrix.of fun i j => TWM.fundW M j i) = 1 := by
    ext j k
    have := LINKM.ip_om (irr S) (chi S) k j
    have h2 : 2 * gf M (simpleRoot j) (TWM.fundW M k) = if j = k then 1 else 0 := this
    rw [← ip_eq, ← sr_coe] at h2
    rw [Matrix.one_apply, ← h2, Matrix.mul_apply]
    simp [Challenge.ip, Challenge.simpleRoot, Pi.single_apply]
  have h3 : (Challenge.gram M)⁻¹ = Matrix.of fun i j => TWM.fundW M j i := Matrix.inv_eq_right_inv h1
  have h4 : (Challenge.gram M).transpose = Challenge.gram M := by
    ext a b; simp [Challenge.gram, M.symmetric a b]
  have h5 : ((Challenge.gram M)⁻¹).transpose = (Challenge.gram M)⁻¹ := by rw [Matrix.transpose_nonsing_inv, h4]
  funext j
  unfold Challenge.weight
  rw [← h5, Matrix.transpose_apply, h3]; rfl

theorem l_eq (x : ℤ × ι) : S.l x = ⇑(lv (chi S) x) := by unfold Challenge.Setting.l lv; rw [weight_eq S, rho, F_eq]

/-- an element that makes no simple root negative is `1` -/
theorem one_of_nonneg (u : W) (h : ∀ i, F16.IsNonneg (gr cs u (simpleRoot i))) : u = 1 := by
  by_contra hne
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hne
  have h1 : cs.length (u * cs.simple i) < cs.length ((u * cs.simple i) * cs.simple i) := by
    rw [mul_assoc, cs.simple_mul_simple_self, mul_one]; exact hi
  have h2 := F16.Glue.nonneg_of_length_lt cs (u * cs.simple i) i h1
  rw [gr_mul, F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_simpleRoot, M.diagonal] at h2
  have h3 : gr cs u (simpleRoot i) = 0 := by
    ext j
    have a := h i j
    have b := h2 j
    have e : simpleRoot i - (2 * -Real.cos (Real.pi / (1 : ℕ))) • simpleRoot i = -(simpleRoot i : ι →₀ ℝ) := by
      rw [Nat.cast_one, div_one, Real.cos_pi]; module
    rw [e, map_neg] at b
    simp only [Finsupp.coe_neg, Pi.neg_apply] at b
    simp only [Finsupp.coe_zero, Pi.zero_apply]; linarith
  have h4 := gr_inv (cs := cs) u (simpleRoot i)
  rw [h3, map_zero] at h4
  have := DFunLike.congr_fun h4 i
  simp [F16.simpleRoot] at this

theorem longest_eq {z : W} {st : ι → ι} (hz : ∀ i, st (st i) = i ∧ gr cs z (simpleRoot i) = -simpleRoot (st i)) : Challenge.longest cs = z := by
  have hl : ∀ u, cs.length u ≤ cs.length (Challenge.longest cs) := by
    refine Classical.epsilon_spec (p := fun w => ∀ u, cs.length u ≤ cs.length w) ?_
    exact Finite.exists_max fun u => cs.length u
  have neg : ∀ i, F16.IsNonneg (-gr cs (Challenge.longest cs) (simpleRoot i)) := fun i => by
    set w := Challenge.longest cs
    have h1 : cs.length (w * cs.simple i) < cs.length ((w * cs.simple i) * cs.simple i) := by
      rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
      exact lt_of_le_of_ne (hl _) (cs.length_mul_simple_ne w i)
    have h2 := F16.Glue.nonneg_of_length_lt cs (w * cs.simple i) i h1
    rw [gr_mul, F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_simpleRoot, M.diagonal] at h2
    have e : simpleRoot i - (2 * -Real.cos (Real.pi / (1 : ℕ))) • simpleRoot i = -(simpleRoot i : ι →₀ ℝ) := by
      rw [Nat.cast_one, div_one, Real.cos_pi]; module
    rwa [e, map_neg] at h2
  have nn : ∀ i : ι, F16.IsNonneg (simpleRoot i) := fun i j => by
    simp only [F16.simpleRoot, Finsupp.single_apply]; split_ifs <;> norm_num
  have zz : z * z = 1 := one_of_nonneg (cs := cs) _ fun i => by
    rw [gr_mul, (hz i).2, map_neg, (hz _).2, neg_neg, (hz i).1]; exact nn i
  have wz : Challenge.longest cs * z = 1 := one_of_nonneg (cs := cs) _ fun i => by
    rw [gr_mul, (hz i).2, map_neg]; exact neg _
  exact mul_right_cancel (wz.trans zz.symm)

theorem star_eq {st : ι → ι} (hst : ∀ i, st (st i) = i ∧ gr cs (Fw (chi S) (chi S).order) (simpleRoot i) = -simpleRoot (st i)) (i : ι) : S.star i = st i := by
  have hw := longest_eq (cs := cs) hst
  have hne : Nonempty ι := ⟨i⟩
  have key : ∀ j, (S.ρ (Challenge.longest cs)).mulVec (Challenge.simpleRoot i) = -Challenge.simpleRoot j ↔ j = st i := fun j => by
    rw [sr_coe, rho, hw, (hst i).2, sr_coe]
    constructor
    · intro h
      have h1 := congrFun h j
      by_contra hj
      simp [F16.simpleRoot, Finsupp.single_apply, Ne.symm hj] at h1
    · rintro rfl; simp
  have := @Classical.epsilon_spec ι (fun j => (S.ρ (Challenge.longest cs)).mulVec (Challenge.simpleRoot i) = -Challenge.simpleRoot j) ⟨st i, (key _).2 rfl⟩
  exact (key _).1 this

end fin

section vertices

/-! ## The vertices -/

section gen

theorem eqv_gen {α : Type} (τ : ℤ → α → α) (h0 : ∀ a, τ 0 a = a) (hadd : ∀ k l a, τ (k + l) a = τ k (τ l a)) (x y : α) :
    Relation.EqvGen (fun a b => b = τ 1 a) x y ↔ ∃ k : ℤ, y = τ k x := by
  constructor
  · intro h
    induction h with
    | rel a b h => exact ⟨1, h⟩
    | refl a => exact ⟨0, (h0 a).symm⟩
    | symm a b _ ih => obtain ⟨k, rfl⟩ := ih; exact ⟨-k, by rw [← hadd, neg_add_cancel, h0]⟩
    | trans a b c _ _ ih ih' => obtain ⟨k, rfl⟩ := ih; obtain ⟨l, rfl⟩ := ih'; exact ⟨l + k, (hadd _ _ _).symm⟩
  · rintro ⟨k, rfl⟩
    induction k using Int.induction_on with
    | zero => rw [h0]; exact .refl _
    | succ k ih => exact ih.trans _ _ _ (.rel _ _ (by rw [← hadd, add_comm]))
    | pred k ih => exact ih.trans _ _ _ (.symm _ _ (.rel _ _ (by rw [← hadd]; congr 1; ring)))

/-- the sign `(-1)^n` on functions -/
def sg {ι : Type} (n : ℤ) (y : ι → ℝ) : ι → ℝ := if Even n then y else -y

theorem sg_coe {ι : Type} (n : ℤ) (y : ι →₀ ℝ) : ⇑(sgv n y) = sg n ⇑y := by unfold sgv sg; split_ifs <;> rfl

theorem sg_add {ι : Type} (a b : ℤ) (y : ι → ℝ) : sg (a + b) y = sg a (sg b y) := by
  unfold sg
  by_cases h1 : Even a <;> by_cases h2 : Even b <;> simp [Int.even_add, h1, h2]

theorem sg_neg {ι : Type} (a : ℤ) (y : ι → ℝ) : sg (-a) y = sg a y := by unfold sg; simp

theorem sg_pow {ι : Type} (m : ℕ) (y : ι → ℝ) : (-1 : ℝ) ^ m • y = sg (m : ℤ) y := by
  unfold sg
  by_cases h : Even m
  · rw [h.neg_one_pow, one_smul, if_pos (by exact_mod_cast h)]
  · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow, neg_one_smul, if_neg (by exact_mod_cast h)]

theorem sg_minus {ι : Type} (a : ℤ) (y : ι → ℝ) : sg a (-y) = -sg a y := by unfold sg; split_ifs <;> simp

end gen

variable {ι W : Type} [Fintype ι] [DecidableEq ι] [Group W] [Finite W] {M : CoxeterMatrix ι} {cs : CoxeterSystem M W}

/-- the facts of the library on places and coloured roots that are used below -/
structure Dat (S : Challenge.Setting cs) (m : ℕ) where
  st : ι → ι
  V : ℤ × ι → (ι →₀ ℝ) → FUSS.FussVtx ι
  star : ∀ i, S.star i = st i
  inv : ∀ i, st (st i) = i
  upl : ∀ x, IsPl (chi S) x → IsPl (chi S) (up (chi S) st x) ∧ lv (chi S) (up (chi S) st x) = -lv (chi S) x
  shl : ∀ x, IsPl (chi S) x → IsPl (chi S) (shk (chi S) st m 1 x) ∧
    dv (chi S) (shk (chi S) st m 1 x) = sgv m (gr cs ((chi S).prod false * (chi S).prod true) (dv (chi S) x)) ∧
    lv (chi S) (shk (chi S) st m 1 x) = sgv m (gr cs ((chi S).prod false * (chi S).prod true) (lv (chi S) x))
  two : ∀ x, IsPl (chi S) x → dv (chi S) (x.1 + 2, x.2) = gr cs ((chi S).prod false * (chi S).prod true) (dv (chi S) x) ∧
    lv (chi S) (x.1 + 2, x.2) = gr cs ((chi S).prod false * (chi S).prod true) (lv (chi S) x)
  anti : ∀ x y : ℤ × ι, IsPl (chi S) x → IsPl (chi S) y → gf M (dv (chi S) y) (gr cs ((chi S).prod false * (chi S).prod true) (lv (chi S) x)) = -gf M (dv (chi S) x) (lv (chi S) y)
  mem : ∀ x, IsPl (chi S) x → ∀ g, V x (gr cs g (lv (chi S) x)) ∈ F11.verts (P1OF.cpfL cs (chi S) m)
  cov : ∀ v ∈ F11.verts (P1OF.cpfL cs (chi S) m), ∃ (x : ℤ × ι) (g : W), IsPl (chi S) x ∧ v = V x (gr cs g (lv (chi S) x))
  eqi : ∀ x x', IsPl (chi S) x → IsPl (chi S) x' → ∀ g g' : W, (V x (gr cs g (lv (chi S) x)) = V x' (gr cs g' (lv (chi S) x')) ↔
    ∃ k : ℤ, x' = shk (chi S) st m k x ∧ gr cs g' (lv (chi S) x') = sgv (m * k) (gr cs g (lv (chi S) x)))
  act : ∀ x, IsPl (chi S) x → ∀ g w : W, R3EVEN.fuAct cs w (V x (gr cs g (lv (chi S) x))) = V x (gr cs w (gr cs g (lv (chi S) x)))
  rot : ∀ x, IsPl (chi S) x → ∀ g : W, R3EVEN.fuR (chi S) m (V x (gr cs g (lv (chi S) x))) = V (up (chi S) st x) (-gr cs g (lv (chi S) x))
  cj : ∀ x, IsPl (chi S) x → ∀ g : W, (R3EVEN.fuR (chi S) m)^[m * (chi S).order + 2 - m] (R3EVEN.fuS (chi S) m (V x (gr cs g (lv (chi S) x)))) = V (-x.1, x.2) (gr cs g (lv (chi S) x))
  fac : ∀ f : Finset (FUSS.FussVtx ι), f ∈ P1OF.cpfL cs (chi S) m ↔
    ∃ (C : Finset (ℤ × ι)) (g : W), FUSSPL.Cmp (chi S) m 0 C ∧ f = C.image fun x => V x (gr cs g (lv (chi S) x))

theorem exists_dat (S : Challenge.Setting cs) {m : ℕ} (hm : 1 ≤ m) : Nonempty (Dat S m) := by
  classical
  obtain ⟨st, V, h1, h2, h3, ⟨h4, h5, h6⟩, -, h7, h8, -⟩ := FUSSPL.unitProof_FUSSPL ι W M cs (irr S) (chi S) m hm
  exact ⟨{ st := st, V := V, star := star_eq S h1, inv := fun i => (h1 i).1
           upl := fun x hx => ⟨(h2 x hx).1.1, (h2 x hx).1.2.2⟩
           shl := fun x hx => (h2 x hx).2.2
           two := fun x hx => ⟨(h2 x hx).2.1.1, (h2 x hx).2.1.2.1⟩
           anti := h3
           mem := fun x hx g => (h4 x hx g).1
           cov := fun v hv => by obtain ⟨x, g, a, -, -, b⟩ := h5 v hv; exact ⟨x, g, a, b⟩
           eqi := h6
           act := fun x hx g w => (h7 x hx g _ rfl).1 w
           rot := fun x hx g => (h7 x hx g _ rfl).2.1
           cj := fun x hx g => (h7 x hx g _ rfl).2.2
           fac := fun f => h8 0 f }⟩

namespace Dat

variable {S : Challenge.Setting cs} {m : ℕ} (d : Dat S m)

local notation "χ" => chi S

theorem shk_zero (x : ℤ × ι) : shk χ d.st m 0 x = x := by unfold shk; simp

include d in
theorem shk_add (k l : ℤ) (x : ℤ × ι) : shk χ d.st m (k + l) x = shk χ d.st m k (shk χ d.st m l x) := by
  unfold shk
  refine Prod.ext (by dsimp only; ring) ?_
  dsimp only
  rw [mul_add]
  by_cases h1 : Even ((m : ℤ) * k) <;> by_cases h2 : Even ((m : ℤ) * l) <;> simp only [Int.even_add, h1, h2, if_true, if_false, iff_true, iff_false, not_true, not_false_iff, d.inv]

theorem shift_eq (x : ℤ × ι) : S.shift m x = shk χ d.st m 1 x := by
  unfold Challenge.Setting.shift Challenge.Setting.turn shk
  refine Prod.ext (by dsimp only; rw [h_eq]; ring) ?_
  dsimp only
  rw [mul_one, d.star]
  by_cases h : Even (m : ℤ)
  · rw [if_pos h, if_neg (Int.not_odd_iff_even.2 h)]
  · rw [if_neg h, if_pos (Int.not_even_iff_odd.1 h)]

theorem label_eq (x : ℤ × ι) : S.label m x = Set.range fun k : ℤ => shk χ d.st m k x := by
  ext y
  unfold Challenge.Setting.label
  simp only [d.shift_eq, Set.mem_setOf_eq, Set.mem_range]
  rw [eqv_gen (fun k => shk χ d.st m k) d.shk_zero d.shk_add]
  exact exists_congr fun k => eq_comm

theorem cls_eq (x : ℤ × ι) (y : ι → ℝ) : S.cls m x y = Set.range fun k : ℤ => (shk χ d.st m k x, sg (m * k) y) := by
  ext p
  unfold Challenge.Setting.cls
  simp only [d.shift_eq, sg_pow, Set.mem_setOf_eq, Set.mem_range]
  have := eqv_gen (fun (k : ℤ) (a : (ℤ × ι) × (ι → ℝ)) => (shk χ d.st m k a.1, sg (m * k) a.2)) (fun a => by simp [d.shk_zero, sg])
    (fun k l a => by simp only [d.shk_add, mul_add, sg_add]) (x, y) p
  simp only [mul_one] at this
  rw [this]
  exact exists_congr fun k => eq_comm

theorem even_time {t : ℤ} (i : ι) {t' : ℤ} (h : Even (t' - t)) : IsPl χ (t, i) → IsPl χ (t', i) := by
  unfold IsPl; dsimp only
  intro h1; rw [h1]; obtain ⟨a, ha⟩ := h
  congr 1; exact propext (by constructor <;> intro h <;> omega)

theorem split (k : ℤ) (x : ℤ × ι) : (Even k ∧ shk χ d.st m k x = (x.1 + k * ((m : ℤ) * (chi S).order + 2), x.2)) ∨
    (¬ Even k ∧ Even (k - 1) ∧ shk χ d.st m k x = shk χ d.st m 1 (x.1 + (k - 1) * ((m : ℤ) * (chi S).order + 2), x.2)) := by
  by_cases h : Even k
  · left; refine ⟨h, ?_⟩; unfold shk; rw [if_pos (h.mul_left _)]
  · right
    have h1 : Even (k - 1) := by obtain ⟨a, ha⟩ := Int.not_even_iff_odd.1 h; exact ⟨a, by omega⟩
    refine ⟨h, h1, ?_⟩
    have := d.shk_add 1 (k - 1) x
    rw [show 1 + (k - 1) = k by ring] at this
    rw [this]; congr 1; unfold shk; rw [if_pos (h1.mul_left _)]

theorem pl_shk {x : ℤ × ι} (hx : IsPl χ x) (k : ℤ) : IsPl χ (shk χ d.st m k x) := by
  rcases d.split k x with ⟨h, e⟩ | ⟨-, h, e⟩ <;> rw [e]
  · exact even_time x.2 (by rw [add_sub_cancel_left]; exact h.mul_right _) hx
  · exact (d.shl _ (even_time x.2 (by rw [add_sub_cancel_left]; exact h.mul_right _) hx)).1

theorem lv_even (x : ℤ × ι) (t : ℤ) : ∃ g : W, lv χ (t, x.2) = gr cs g (lv χ x) :=
  ⟨Fw χ t * (Fw χ x.1)⁻¹, by unfold lv; rw [gr_mul, gr_inv]⟩

theorem lv_shk {x : ℤ × ι} (hx : IsPl χ x) (k : ℤ) : ∃ g : W, lv χ (shk χ d.st m k x) = sgv (m * k) (gr cs g (lv χ x)) := by
  rcases d.split k x with ⟨h, e⟩ | ⟨h0, h, e⟩ <;> rw [e]
  · obtain ⟨g, hg⟩ := lv_even (S := S) x (x.1 + k * ((m : ℤ) * (chi S).order + 2))
    exact ⟨g, by rw [hg]; unfold sgv; rw [if_pos (h.mul_left _)]⟩
  · obtain ⟨g, hg⟩ := lv_even (S := S) x (x.1 + (k - 1) * ((m : ℤ) * (chi S).order + 2))
    refine ⟨((chi S).prod false * (chi S).prod true) * g, ?_⟩
    rw [(d.shl _ (even_time x.2 (by rw [add_sub_cancel_left]; exact h.mul_right _) hx)).2.2, hg, ← gr_mul]
    have : Even (m : ℤ) ↔ Even ((m : ℤ) * k) := by rw [Int.even_mul]; tauto
    unfold sgv; simp only [this]

theorem gr_sgv (w : W) (n : ℤ) (y : ι →₀ ℝ) : gr cs w (sgv n y) = sgv n (gr cs w y) := by unfold sgv; split_ifs <;> simp

theorem sgv_sgv (n : ℤ) (y : ι →₀ ℝ) : sgv n (sgv n y) = y := by unfold sgv; split_ifs <;> simp

/-- the class of pairs that belongs to a vertex of the library -/
def th (v : FUSS.FussVtx ι) : Set ((ℤ × ι) × (ι → ℝ)) :=
  {p | IsPl χ p.1 ∧ ∃ g : W, p.2 = ⇑(gr cs g (lv χ p.1)) ∧ d.V p.1 (gr cs g (lv χ p.1)) = v}

theorem th_V {x : ℤ × ι} (hx : IsPl χ x) (g : W) : d.th (d.V x (gr cs g (lv χ x))) = S.cls m x ⇑(gr cs g (lv χ x)) := by
  rw [d.cls_eq]
  ext ⟨x', y'⟩
  constructor
  · rintro ⟨h1, g', h2, h3⟩
    dsimp only at h1 h2 h3
    obtain ⟨k, e1, e2⟩ := (d.eqi x x' hx h1 g g').1 h3.symm
    exact ⟨k, by rw [h2, e2, sg_coe, e1]⟩
  · rintro ⟨k, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    obtain ⟨g0, h0⟩ := d.lv_shk hx k
    have h1 : gr cs (g * g0⁻¹) (lv χ (shk χ d.st m k x)) = sgv (m * k) (gr cs g (lv χ x)) := by
      rw [h0, gr_sgv, gr_mul, gr_inv]
    refine ⟨d.pl_shk hx k, g * g0⁻¹, ?_, ?_⟩
    · dsimp only; rw [h1, sg_coe]
    · exact ((d.eqi x _ hx (d.pl_shk hx k) g _).2 ⟨k, rfl, h1⟩).symm

theorem th_inj {v v' : FUSS.FussVtx ι} (hv : v ∈ F11.verts (P1OF.cpfL cs χ m)) (h : d.th v = d.th v') : v = v' := by
  obtain ⟨x, g, hx, rfl⟩ := d.cov v hv
  have h1 : (x, ⇑(gr cs g (lv χ x))) ∈ d.th (d.V x (gr cs g (lv χ x))) := ⟨hx, g, rfl, rfl⟩
  rw [h] at h1
  obtain ⟨-, g', h2, h3⟩ := h1
  dsimp only at h2 h3
  rw [← h3, ← DFunLike.coe_injective h2]

theorem isVertex_iff (v : Set ((ℤ × ι) × (ι → ℝ))) : S.IsVertex m v ↔ ∃ u ∈ F11.verts (P1OF.cpfL cs χ m), d.th u = v := by
  constructor
  · rintro ⟨x, w, hx, rfl⟩
    exact ⟨_, d.mem x ((pl_iff S x).1 hx) w, by rw [d.th_V ((pl_iff S x).1 hx), l_eq, rho]⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨x, g, hx, rfl⟩ := d.cov u hu
    exact ⟨x, g, (pl_iff S x).2 hx, by rw [d.th_V hx, l_eq, rho]⟩

/-! the three maps -/

include d in
theorem actV_cls (w : W) (x : ℤ × ι) (y : ι →₀ ℝ) : S.actV w (S.cls m x ⇑y) = S.cls m x ⇑(gr cs w y) := by
  rw [d.cls_eq, d.cls_eq]; unfold Challenge.Setting.actV
  rw [← Set.range_comp]; congr 1; funext k
  simp only [Function.comp]; rw [← sg_coe, rho, gr_sgv, sg_coe]

theorem R_cls (x : ℤ × ι) (y : ι → ℝ) : S.R (S.cls m (up χ d.st x) (-y)) = S.cls m x y := by
  rw [d.cls_eq, d.cls_eq]; unfold Challenge.Setting.R
  rw [← Set.range_comp]; congr 1; funext k
  simp only [Function.comp, sg_minus, neg_neg]
  refine Prod.ext ?_ rfl
  unfold Challenge.Setting.turn shk up
  refine Prod.ext (by dsimp only; rw [h_eq]; ring) ?_
  dsimp only
  rw [if_pos (by decide), d.star]
  split_ifs <;> simp [d.inv]

include d in
theorem S1_cls (x : ℤ × ι) (y : ι → ℝ) : Challenge.S₁ (S.cls m x y) = S.cls m (-x.1, x.2) y := by
  rw [d.cls_eq, d.cls_eq]; unfold Challenge.S₁
  rw [← Set.range_comp, ← (Equiv.neg ℤ).surjective.range_comp fun k : ℤ => (shk χ d.st m k (-x.1, x.2), sg (m * k) y)]
  congr 1; funext k
  simp only [Function.comp, Equiv.neg_apply, mul_neg, sg_neg]
  refine Prod.ext ?_ rfl
  unfold shk
  refine Prod.ext (by dsimp only; ring) ?_
  simp

theorem th_act (w : W) {v : FUSS.FussVtx ι} (hv : v ∈ F11.verts (P1OF.cpfL cs χ m)) : d.th (R3EVEN.fuAct cs w v) = S.actV w (d.th v) := by
  obtain ⟨x, g, hx, rfl⟩ := d.cov v hv
  rw [d.act x hx, ← gr_mul, d.th_V hx, d.th_V hx, d.actV_cls, gr_mul]

theorem th_rot {v : FUSS.FussVtx ι} (hv : v ∈ F11.verts (P1OF.cpfL cs χ m)) : S.R (d.th (R3EVEN.fuR χ m v)) = d.th v := by
  obtain ⟨x, g, hx, rfl⟩ := d.cov v hv
  have h := d.upl x hx
  have e : -gr cs g (lv χ x) = gr cs g (lv χ (up χ d.st x)) := by rw [h.2, map_neg]
  rw [d.rot x hx, e, d.th_V h.1, d.th_V hx, ← e, Finsupp.coe_neg, d.R_cls]

theorem th_cj {v : FUSS.FussVtx ι} (hv : v ∈ F11.verts (P1OF.cpfL cs χ m)) :
    d.th ((R3EVEN.fuR χ m)^[m * (chi S).order + 2 - m] (R3EVEN.fuS χ m v)) = Challenge.S₁ (d.th v) := by
  obtain ⟨x, g, hx, rfl⟩ := d.cov v hv
  obtain ⟨g0, h0⟩ := lv_even (S := S) (-x.1, x.2) x.1
  have hx' : IsPl χ (-x.1, x.2) := even_time (t := x.1) x.2 ⟨-x.1, by ring⟩ hx
  have e : gr cs g (lv χ x) = gr cs (g * g0) (lv χ (-x.1, x.2)) := by rw [gr_mul, ← h0]
  rw [d.cj x hx, d.th_V hx, d.S1_cls, e, d.th_V hx']

end Dat

end vertices

section facets

/-! ## The facets -/

variable {ι W : Type} [Fintype ι] [DecidableEq ι] [Group W] [Finite W] {M : CoxeterMatrix ι} {cs : CoxeterSystem M W}

namespace Dat

variable {S : Challenge.Setting cs} {m : ℕ} (d : Dat S m)

local notation "χ" => chi S

theorem D_cast : ((S.D m : ℕ) : ℤ) = (m : ℤ) * (chi S).order + 2 := by unfold Challenge.Setting.D; rw [h_eq]; push_cast; ring

theorem self_label (x : ℤ × ι) : x ∈ S.label m x := Relation.EqvGen.refl _

include d in
theorem label_shk (x : ℤ × ι) (k : ℤ) : S.label m (shk χ d.st m k x) = S.label m x := by
  rw [d.label_eq, d.label_eq]
  ext y; constructor
  · rintro ⟨l, rfl⟩; exact ⟨l + k, d.shk_add _ _ _⟩
  · rintro ⟨l, rfl⟩; exact ⟨l - k, by dsimp only; rw [← d.shk_add, sub_add_cancel]⟩

include d in
theorem label_of_mem {x y : ℤ × ι} (h : y ∈ S.label m x) : ∃ k : ℤ, y = shk χ d.st m k x := by
  rw [d.label_eq] at h; obtain ⟨k, rfl⟩ := h; exact ⟨k, rfl⟩

theorem compat_iff (a b : Set (ℤ × ι)) : S.Compatible m a b ↔
    ∀ x ∈ a, ∀ y ∈ b, 0 ≤ x.1 - y.1 → x.1 - y.1 ≤ (m : ℤ) * (chi S).order + 1 → gf M (dv χ y) (lv χ x) = 0 := by
  unfold Challenge.Setting.Compatible
  refine forall₂_congr fun x _ => forall₂_congr fun y _ => forall_congr' fun _ => ?_
  rw [D_cast, l_eq, d_eq, ip_eq, show (m : ℤ) * (chi S).order + 2 - 1 = (m : ℤ) * (chi S).order + 1 by ring]
  simp

theorem Dpos : (0 : ℤ) < (m : ℤ) * (chi S).order + 2 := by positivity

include d in
/-- two lifts of one label in one window are equal -/
theorem win_eq {x : ℤ × ι} {k : ℤ} (h0 : -((m : ℤ) * (chi S).order + 2) < k * ((m : ℤ) * (chi S).order + 2)) (h1 : k * ((m : ℤ) * (chi S).order + 2) < (m : ℤ) * (chi S).order + 2) : shk χ d.st m k x = x := by
  have hD := Dpos (S := S) (m := m)
  have a : k < 1 := by by_contra h; nlinarith [not_lt.1 h]
  have b : -1 < k := by by_contra h; nlinarith [not_lt.1 h]
  rw [show k = 0 by omega]; exact d.shk_zero x

theorem shk_fst (k : ℤ) (x : ℤ × ι) : (shk χ d.st m k x).1 = x.1 + k * ((m : ℤ) * (chi S).order + 2) := rfl

theorem face_of_cluster {C : Set (Set (ℤ × ι))} (hC : S.IsCluster m C) (u : W) :
    ∃ f ∈ P1OF.cpfL cs χ m, S.facet m C u = d.th '' (f : Set (FUSS.FussVtx ι)) := by
  classical
  have hfin : ({x : ℤ × ι | IsPl χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ 0 + (m : ℤ) * (chi S).order + 1 ∧ S.label m x ∈ C}).Finite :=
    ((Set.finite_Icc (0 : ℤ) (0 + (m : ℤ) * (chi S).order + 1)).prod (Set.finite_univ (α := ι))).subset fun x hx => ⟨⟨hx.2.1, hx.2.2.1⟩, trivial⟩
  have hT : ∀ x, x ∈ hfin.toFinset ↔ IsPl χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ 0 + (m : ℤ) * (chi S).order + 1 ∧ S.label m x ∈ C := fun x => by simp
  refine ⟨_, (d.fac _).2 ⟨hfin.toFinset, u, ⟨fun x hx => ?_, fun x hx y hy hne hle => ?_⟩, rfl⟩, ?_⟩
  · have := (hT x).1 hx; exact ⟨this.1, this.2.1, this.2.2.1⟩
  · obtain ⟨x1, x2, x3, x4⟩ := (hT x).1 hx
    obtain ⟨y1, y2, y3, y4⟩ := (hT y).1 hy
    have hl : S.label m y ≠ S.label m x := fun h => by
      obtain ⟨k, rfl⟩ := d.label_of_mem (h ▸ self_label (S := S) (m := m) y)
      rw [d.shk_fst] at y2 y3 hle
      exact hne (d.win_eq (by linarith) (by linarith)).symm
    exact (compat_iff _ _).1 (hC.prop.2 y4 x4 hl) y (self_label y) x (self_label x) (by linarith) (by linarith)
  · ext v
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, exists_exists_and_eq_and]
    constructor
    · rintro ⟨a, ha, x, hx, h0, h1, rfl⟩
      obtain ⟨x0, hx0, rfl⟩ := hC.prop.1 a ha
      obtain ⟨k, rfl⟩ := d.label_of_mem hx
      have hp := d.pl_shk ((pl_iff S x0).1 hx0) k
      rw [D_cast] at h1
      exact ⟨_, (hT _).2 ⟨hp, h0, by linarith, by rw [d.label_shk]; exact ha⟩, by rw [d.th_V hp, l_eq, rho]⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨x1, x2, x3, x4⟩ := (hT x).1 hx
      exact ⟨_, x4, x, self_label x, x2, by rw [D_cast]; linarith, by rw [d.th_V x1, l_eq, rho]⟩

theorem gf_sgv (n : ℤ) (x y : ι →₀ ℝ) : gf M (sgv n x) (sgv n y) = gf M x y := by unfold sgv; split_ifs <;> simp

theorem pair_shk {x y : ℤ × ι} (hx : IsPl χ x) (hy : IsPl χ y) (l : ℤ) :
    gf M (dv χ (shk χ d.st m l y)) (lv χ (shk χ d.st m l x)) = gf M (dv χ y) (lv χ x) := by
  have step : ∀ l : ℤ, gf M (dv χ (shk χ d.st m (1 + l) y)) (lv χ (shk χ d.st m (1 + l) x)) = gf M (dv χ (shk χ d.st m l y)) (lv χ (shk χ d.st m l x)) := fun l => by
    rw [d.shk_add, d.shk_add, (d.shl _ (d.pl_shk hy l)).2.1, (d.shl _ (d.pl_shk hx l)).2.2, gf_sgv]
    exact F16.Glue.geometricForm_geometricRepresentation cs _ _ _
  induction l using Int.induction_on with
  | zero => rw [d.shk_zero, d.shk_zero]
  | succ k ih => rw [add_comm, step, ih]
  | pred k ih => rw [← step, show (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) by ring, ih]

include d in
theorem labels_finite : ({a | S.IsLabel m a}).Finite := by
  have hD := Dpos (S := S) (m := m)
  refine (((Set.finite_Icc (0 : ℤ) ((m : ℤ) * (chi S).order + 1)).prod (Set.finite_univ (α := ι))).image (S.label m)).subset ?_
  rintro a ⟨x, hx, rfl⟩
  refine ⟨shk χ d.st m (-(x.1 / ((m : ℤ) * (chi S).order + 2))) x, ⟨⟨?_, ?_⟩, trivial⟩, d.label_shk _ _⟩
  · rw [d.shk_fst]; have := Int.emod_nonneg x.1 hD.ne'; have := Int.mul_ediv_add_emod x.1 ((m : ℤ) * (chi S).order + 2); nlinarith
  · rw [d.shk_fst]; have := Int.emod_lt_of_pos x.1 hD; have := Int.mul_ediv_add_emod x.1 ((m : ℤ) * (chi S).order + 2); nlinarith

theorem cluster_of_face {f : Finset (FUSS.FussVtx ι)} (hf : f ∈ P1OF.cpfL cs χ m) :
    ∃ C u, S.IsCluster m C ∧ d.th '' (f : Set (FUSS.FussVtx ι)) ⊆ S.facet m C u := by
  classical
  have hD := Dpos (S := S) (m := m)
  obtain ⟨T, g, hT, rfl⟩ := (d.fac f).1 hf
  let P : Set (Set (Set (ℤ × ι))) := {C | (∀ a ∈ C, S.IsLabel m a) ∧ C.Pairwise (S.Compatible m)}
  have hP : P.Finite := d.labels_finite.finite_subsets.subset fun C hC a ha => hC.1 a ha
  have h0 : S.label m '' (T : Set (ℤ × ι)) ∈ P := by
    constructor
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨x, (pl_iff S x).2 (hT.1 x hx).1, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      rw [compat_iff]
      intro x' hx' y' hy' g0 g1
      obtain ⟨j, rfl⟩ := d.label_of_mem hx'
      obtain ⟨l, rfl⟩ := d.label_of_mem hy'
      obtain ⟨x1, x2, x3⟩ := hT.1 x hx
      obtain ⟨y1, y2, y3⟩ := hT.1 y hy
      have hxy : x ≠ y := fun h => hne (by rw [h])
      have e : shk χ d.st m j x = shk χ d.st m l (shk χ d.st m (j - l) x) := by rw [← d.shk_add]; congr 1; ring
      rw [e, d.pair_shk (d.pl_shk x1 _) y1]
      rw [d.shk_fst, d.shk_fst] at g0 g1
      have a : j - l < 2 := by by_contra h; nlinarith [not_lt.1 h]
      have b : -1 < j - l := by by_contra h; nlinarith [not_lt.1 h]
      rcases (show j - l = 0 ∨ j - l = 1 by omega) with h | h
      · rw [h, d.shk_zero]
        obtain rfl : j = l := by omega
        exact hT.2 y hy x hx hxy.symm (by linarith)
      · obtain rfl : j = l + 1 := by omega
        rw [h, (d.shl x x1).2.2]
        have := hT.2 x hx y hy hxy (by nlinarith)
        have h2 := d.anti x y x1 y1
        rw [this, neg_zero] at h2
        unfold sgv; split_ifs; exacts [h2, by rw [map_neg, h2, neg_zero]]
  obtain ⟨C, hC, hm⟩ := hP.exists_le_maximal h0
  refine ⟨C, g, hm, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
  obtain ⟨x1, x2, x3⟩ := hT.1 x hx
  exact ⟨_, hC ⟨x, hx, rfl⟩, x, self_label x, x2, by rw [D_cast]; linarith, by rw [d.th_V x1, l_eq, rho]⟩

/-! ## The realization -/

/-- the class of a vertex -/
def tv (u : MILROT.VT χ m) : Set ((ℤ × ι) × (ι → ℝ)) := d.th (MILROT.vv u)

theorem tv_inj : Function.Injective d.tv := fun u u' h => MILROT.vv_inj (d.th_inj (MILROT.vv_mem u) h)

theorem tv_vertex (v : Set ((ℤ × ι) × (ι → ℝ))) : S.IsVertex m v ↔ ∃ u, d.tv u = v := by
  rw [d.isVertex_iff]
  exact ⟨fun ⟨u, hu, h⟩ => ⟨⟨u, hu⟩, h⟩, fun ⟨u, h⟩ => ⟨_, MILROT.vv_mem u, h⟩⟩

/-- a function on the vertices, as a function on all sets of pairs -/
def ex (t : MILROT.VT χ m → ℝ) (v : Set ((ℤ × ι) × (ι → ℝ))) : ℝ := Function.extend d.tv t 0 v

theorem ex_tv (t : MILROT.VT χ m → ℝ) (u) : d.ex t (d.tv u) = t u := d.tv_inj.extend_apply _ _ _

theorem ex_off (t : MILROT.VT χ m → ℝ) (v) (h : ¬ ∃ u, d.tv u = v) : d.ex t v = 0 := Function.extend_apply' _ _ _ h

theorem ex_res {b : Set ((ℤ × ι) × (ι → ℝ)) → ℝ} (h : ∀ v, b v ≠ 0 → ∃ u, d.tv u = v) : d.ex (fun u => b (d.tv u)) = b := by
  funext v
  by_cases hv : ∃ u, d.tv u = v
  · obtain ⟨u, rfl⟩ := hv; exact d.ex_tv _ _
  · rw [d.ex_off _ _ hv]; by_contra h1; exact hv (h v (Ne.symm h1))

theorem ex_sum (t : MILROT.VT χ m → ℝ) : ∑ᶠ v, d.ex t v = ∑ u, t u := by
  classical
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image d.tv) _ fun v hv => ?_, Finset.sum_image fun a _ b _ h => d.tv_inj h]
  · exact Finset.sum_congr rfl fun u _ => d.ex_tv t u
  · by_contra h
    exact hv (d.ex_off t v fun ⟨u, hu⟩ => h (by simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact ⟨u, hu⟩))

include d in
theorem face_verts {f : Finset (FUSS.FussVtx ι)} (hf : f ∈ P1OF.cpfL cs χ m) : ∀ v ∈ f, v ∈ F11.verts (P1OF.cpfL cs χ m) := by
  classical
  obtain ⟨T, g, hT, rfl⟩ := (d.fac f).1 hf
  intro v hv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
  exact d.mem x (hT.1 x hx).1 g

theorem ex_mem {t : MILROT.VT χ m → ℝ} (h : t ∈ HXP3T95HW.Coord (MILROT.Kx χ m)) : d.ex t ∈ S.realization m := by
  classical
  obtain ⟨h0, h1, s, hs, h2⟩ := N3REC.mem_co.1 h
  refine ⟨fun v => ?_, ?_, by rw [d.ex_sum, h1]⟩
  · by_cases hv : ∃ u, d.tv u = v
    · obtain ⟨u, rfl⟩ := hv; rw [d.ex_tv]; exact h0 u
    · rw [d.ex_off _ _ hv]
  · obtain ⟨C, u, hC, hsub⟩ := d.cluster_of_face (MILROT.mem_Kx.1 hs)
    refine ⟨_, ⟨C, u, hC, rfl⟩, fun v hv => hsub ?_⟩
    by_cases hv' : ∃ u, d.tv u = v
    · obtain ⟨w, rfl⟩ := hv'
      rw [d.ex_tv] at hv
      have : w ∈ s := by by_contra hw; exact hv (h2 w hw)
      exact ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _ this), rfl⟩
    · exact absurd (d.ex_off _ _ hv') hv

theorem supp {b : Set ((ℤ × ι) × (ι → ℝ)) → ℝ} (h : b ∈ S.realization m) : ∃ f ∈ P1OF.cpfL cs χ m, ∀ v, b v ≠ 0 → ∃ u : MILROT.VT χ m, MILROT.vv u ∈ f ∧ d.tv u = v := by
  obtain ⟨-, ⟨A, ⟨C, u, hC, rfl⟩, hA⟩, -⟩ := h
  obtain ⟨f, hf, e⟩ := d.face_of_cluster hC u
  refine ⟨f, hf, fun v hv => ?_⟩
  have := hA v hv
  rw [e] at this
  obtain ⟨w, hw, rfl⟩ := this
  exact ⟨⟨w, d.face_verts hf w hw⟩, hw, rfl⟩

theorem res_mem {b : Set ((ℤ × ι) × (ι → ℝ)) → ℝ} (h : b ∈ S.realization m) : (fun u => b (d.tv u)) ∈ HXP3T95HW.Coord (MILROT.Kx χ m) := by
  classical
  obtain ⟨f, hf, hs⟩ := d.supp h
  refine N3REC.mem_co.2 ⟨fun u => h.1 _, ?_, Finset.univ.filter (fun u => MILROT.vv u ∈ f), MILROT.mem_Kx.2 ?_, fun u hu => ?_⟩
  · rw [← d.ex_sum, d.ex_res fun v hv => by obtain ⟨u, -, hu⟩ := hs v hv; exact ⟨u, hu⟩]; exact h.2.2
  · convert hf
    ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨u, hu, rfl⟩; exact hu, fun hv => ⟨⟨v, d.face_verts hf v hv⟩, hv, rfl⟩⟩
  · by_contra h1
    obtain ⟨u', h2, h3⟩ := hs _ h1
    rw [d.tv_inj h3] at h2
    exact hu (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩)

/-- the realization of the library is the one of the Challenge file -/
def hX : HXP3T95HT.R (MILROT.Kx χ m) ≃ₜ S.realization m where
  toFun t := ⟨d.ex t.1, d.ex_mem t.2⟩
  invFun b := ⟨fun u => b.1 (d.tv u), d.res_mem b.2⟩
  left_inv t := Subtype.ext (funext fun u => d.ex_tv t.1 u)
  right_inv b := Subtype.ext (d.ex_res fun v hv => by obtain ⟨f, -, hs⟩ := d.supp b.2; obtain ⟨u, -, hu⟩ := hs v hv; exact ⟨u, hu⟩)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    by_cases hv : ∃ u, d.tv u = v
    · obtain ⟨u, rfl⟩ := hv
      simp only [d.ex_tv]; exact (continuous_apply u).comp continuous_subtype_val
    · simp only [d.ex_off _ _ hv]; exact continuous_const
  continuous_invFun := Continuous.subtype_mk (f := fun b : S.realization m => fun u => b.1 (d.tv u)) (continuous_pi fun u => (continuous_apply (d.tv u)).comp continuous_subtype_val) _

theorem push_ex (φ : Set ((ℤ × ι) × (ι → ℝ)) → Set ((ℤ × ι) × (ι → ℝ))) (σ : Equiv.Perm (MILROT.VT χ m)) (h : ∀ u, φ (d.tv u) = d.tv (σ u)) (t : MILROT.VT χ m → ℝ) :
    Challenge.push φ (d.ex t) = d.ex fun u => t (σ.symm u) := by
  funext v
  have key : ∀ w, d.ex t w ≠ 0 → φ w = v → ∃ u, d.tv u = w ∧ d.tv (σ u) = v := fun w h1 h2 => by
    by_cases hw : ∃ u, d.tv u = w
    · obtain ⟨u, rfl⟩ := hw; exact ⟨u, rfl, by rw [← h, h2]⟩
    · exact absurd (d.ex_off _ _ hw) h1
  unfold Challenge.push
  by_cases hv : ∃ u, d.tv u = v
  · obtain ⟨w, rfl⟩ := hv
    rw [d.ex_tv, finsum_eq_single _ (d.tv (σ.symm w)), finsum_eq_single _ (by rw [h, Equiv.apply_symm_apply]) fun h1 h2 => absurd rfl h2, d.ex_tv]
    intro u hu
    refine (finsum_congr fun h1 => ?_).trans finsum_zero
    by_contra h2
    obtain ⟨u', rfl, h3⟩ := key u h2 h1
    exact hu (by rw [← d.tv_inj h3, Equiv.symm_apply_apply])
  · rw [d.ex_off _ _ hv]
    refine (finsum_congr fun u => (finsum_congr fun h1 => ?_).trans finsum_zero).trans finsum_zero
    by_contra h2
    obtain ⟨u', -, h3⟩ := key u h2 h1
    exact hv ⟨_, h3⟩

end Dat

end facets

section first

/-! ## From equivariant maps of spaces with an action to maps of subsets -/

section transfer
open N3REC (Eqv GHo GEquiv)
open Classical in
/-- a map of `A` to `B`, read on the subsets `X`, `Y` -/
def lift {A B E E' : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace E'] {X : Set E} {Y : Set E'}
    (a : A ≃ₜ X) (b : B ≃ₜ Y) (y0 : E') (F : A → B) (x : E) : E' := if h : x ∈ X then (b (F (a.symm ⟨x, h⟩))).1 else y0

variable {G A B Γ E E' : Type} [Group G] [TopologicalSpace A] [TopologicalSpace B] [MulAction G A] [MulAction G B] [TopologicalSpace E] [TopologicalSpace E']
  {X : Set E} {Y : Set E'} (a : A ≃ₜ X) (b : B ≃ₜ Y) {φ : Γ → E → E} {ψ : Γ → E' → E'} (γ : Γ → G) (y0 : E')

theorem lift_a (F : A → B) (z : A) : lift a b y0 F (a z).1 = (b (F z)).1 := by
  unfold lift; rw [dif_pos (a z).2]; simp

theorem of_mem {x : E} (hx : x ∈ X) : ∃ z, (a z).1 = x := ⟨a.symm ⟨x, hx⟩, by simp⟩

theorem stable (ha : ∀ g x, φ g (a x).1 = (a (γ g • x)).1) : Challenge.Stable φ X := fun g x hx => by
  obtain ⟨z, rfl⟩ := of_mem a hx; rw [ha]; exact (a _).2

theorem lift_map (ha : ∀ g x, φ g (a x).1 = (a (γ g • x)).1) (hb : ∀ g x, ψ g (b x).1 = (b (γ g • x)).1) (F : C(A, B)) (hF : ∀ (g : G) x, F (g • x) = g • F x) :
    Challenge.IsEquivariantMap φ ψ X Y (lift a b y0 F) := by
  refine ⟨?_, fun x hx => ?_, fun g x hx => ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    have : X.domRestrict (lift a b y0 F) = fun x => (b (F (a.symm x))).1 := by
      funext x; obtain ⟨z, rfl⟩ := a.surjective x; rw [Set.domRestrict_apply, lift_a, a.symm_apply_apply]
    rw [this]; exact continuous_subtype_val.comp (b.continuous.comp (F.continuous.comp a.symm.continuous))
  · obtain ⟨z, rfl⟩ := of_mem a hx; rw [lift_a]; exact (b _).2
  · obtain ⟨z, rfl⟩ := of_mem a hx; rw [ha, lift_a, lift_a, hF, hb]

/-- the homotopy on the subsets -/
def liftH (H : C(unitInterval × A, B)) (t : ℝ) : E → E' := lift a b y0 fun z => H (Set.projIcc 0 1 zero_le_one t, z)

theorem liftH_cont (H : C(unitInterval × A, B)) : ContinuousOn (fun p : ℝ × E => liftH a b y0 H p.1 p.2) (Set.Icc 0 1 ×ˢ X) := by
  rw [continuousOn_iff_continuous_restrict]
  have : (Set.Icc (0 : ℝ) 1 ×ˢ X).domRestrict (fun p : ℝ × E => liftH a b y0 H p.1 p.2) =
      fun p => (b (H (Set.projIcc 0 1 zero_le_one p.1.1, a.symm ⟨p.1.2, p.2.2⟩))).1 := by
    funext p; change (liftH a b y0 H p.1.1 p.1.2) = _; unfold liftH lift; exact dif_pos p.2.2
  rw [this]
  refine continuous_subtype_val.comp (b.continuous.comp (H.continuous.comp (Continuous.prodMk ?_ (a.symm.continuous.comp ?_))))
  · exact continuous_projIcc.comp (continuous_fst.comp continuous_subtype_val)
  · exact Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _

theorem liftH_map (ha : ∀ g x, φ g (a x).1 = (a (γ g • x)).1) (hb : ∀ g x, ψ g (b x).1 = (b (γ g • x)).1) (H : C(unitInterval × A, B))
    (hH : ∀ (g : G) t x, H (t, g • x) = g • H (t, x)) (t : ℝ) : Challenge.IsEquivariantMap φ ψ X Y (liftH a b y0 H t) :=
  lift_map a b γ y0 ha hb ⟨fun z => H (Set.projIcc 0 1 zero_le_one t, z), H.continuous.comp (continuous_const.prodMk continuous_id)⟩ fun g x => hH g _ x

include y0 in
theorem homot (ha : ∀ g x, φ g (a x).1 = (a (γ g • x)).1) (hb : ∀ g x, ψ g (b x).1 = (b (γ g • x)).1) {f f' : C(A, B)} (h : GHo G f f')
    {f₀ f₁ : E → E'} (h0 : ∀ z, f₀ (a z).1 = (b (f z)).1) (h1 : ∀ z, f₁ (a z).1 = (b (f' z)).1) : Challenge.EquivariantlyHomotopic φ ψ X Y f₀ f₁ := by
  obtain ⟨H, hH⟩ := h
  refine ⟨liftH a b y0 H.toContinuousMap, liftH_cont a b y0 _, fun t _ => liftH_map a b γ y0 ha hb _ hH t, fun x hx => ?_⟩
  obtain ⟨z, rfl⟩ := of_mem a hx
  unfold liftH
  rw [lift_a, lift_a, h0, h1, Set.projIcc_left, Set.projIcc_right]
  exact ⟨congrArg (fun y => (b y).1) (H.apply_zero z), congrArg (fun y => (b y).1) (H.apply_one z)⟩

include y0 in
theorem transfer (x0 : E) (ha : ∀ g x, φ g (a x).1 = (a (γ g • x)).1) (hb : ∀ g x, ψ g (b x).1 = (b (γ g • x)).1) (h : GEquiv G A B) :
    Challenge.EquivariantlyHomotopyEquivalent φ ψ X Y := by
  obtain ⟨f, f', h1, h2, h3, h4⟩ := h
  refine ⟨stable a γ ha, stable b γ hb, lift a b y0 f, lift b a x0 f', lift_map a b γ y0 ha hb f h1, lift_map b a γ x0 hb ha f' h2,
    homot a a γ x0 ha ha h3 (fun z => ?_) (fun z => rfl), homot b b γ y0 hb hb h4 (fun z => ?_) (fun z => rfl)⟩
  · rw [Function.comp_apply, lift_a, lift_a]; rfl
  · rw [Function.comp_apply, lift_a, lift_a]; rfl

include y0 in
theorem homeo (x0 : E) {Z : Set E'} (c : A ≃ₜ Z) (ha : ∀ g x, φ g (a x).1 = (a (γ g • x)).1) (hc : ∀ g x, ψ g (c x).1 = (c (γ g • x)).1) :
    Challenge.EquivariantlyHomeomorphic ψ φ Z X := by
  refine ⟨stable c γ hc, stable a γ ha, lift c a x0 id, lift a c y0 id, lift_map c a γ x0 hc ha (ContinuousMap.id A) fun _ _ => rfl,
    lift_map a c γ y0 ha hc (ContinuousMap.id A) fun _ _ => rfl, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨z, rfl⟩ := of_mem c hx; rw [lift_a, id, lift_a, id]
  · obtain ⟨z, rfl⟩ := of_mem a hy; rw [lift_a, id, lift_a, id]

end transfer

/-! ## The two actions and the theorems -/

variable {ι W : Type} [Fintype ι] [DecidableEq ι] [Group W] [Finite W] {M : CoxeterMatrix ι} {cs : CoxeterSystem M W}

theorem act_eq (S : Challenge.Setting cs) (w : W) (x : ι → ℂ) : S.act w x = LINEZ.gC cs w x := by
  have h : ∀ i j, S.ρ w j i = gr cs w (simpleRoot i) j := fun i j => by
    rw [← rho S, ← sr_coe]; simp [Challenge.simpleRoot]
  funext j
  unfold LINEZ.gC Challenge.Setting.act
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, h, ContinuousLinearMap.sum_apply, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem DD_eq (S : Challenge.Setting cs) (m : ℕ) : S.D m = m * (chi S).order + 2 := by unfold Challenge.Setting.D; rw [h_eq]

theorem good_iff (S : Challenge.Setting cs) (m : ℕ) (P : MvPolynomial ι ℂ) : S.IsGoodForm m P ↔ MILROT.IsGood cs (m * (chi S).order + 2) P := by
  constructor
  · intro h
    exact ⟨DD_eq S m ▸ h.homogeneous, fun w z => by rw [← act_eq S]; exact h.invariant w z, fun x hx => (h.critical x).1 hx⟩
  · intro h
    refine ⟨DD_eq S m ▸ h.hom, fun w x => by rw [act_eq S]; exact h.inv w x, fun x => ⟨h.crit x, ?_⟩⟩
    rintro rfl i
    have h1 : (pderiv i P).IsHomogeneous (m * (chi S).order + 2 - 1) := h.hom.pderiv
    have h2 := h1.coeff_eq_zero (d := 0) (by simp)
    have h3 : MvPolynomial.constantCoeff (pderiv i P) = 0 := h2
    simpa using h3

theorem rootD_eq (S : Challenge.Setting cs) (m : ℕ) : S.rootD m = Complex.exp (2 * Real.pi * Complex.I / ((m * (chi S).order + 2 : ℕ) : ℂ)) := by
  unfold Challenge.Setting.rootD; rw [DD_eq]

section rotation

variable {S : Challenge.Setting cs} {m : ℕ} (d : Dat S m)


theorem Nne (S : Challenge.Setting cs) (m : ℕ) : m * (chi S).order + 2 ≠ 0 := Nat.succ_ne_zero _

/-- `e^(2πi/D)` (`s = false`) or its inverse -/
def zeta (s : Bool) : rootsOfUnity (m * (chi S).order + 2) ℂ := if s then (PLDIH.z0 (m * (chi S).order + 2) (Nne S m))⁻¹ else PLDIH.z0 (m * (chi S).order + 2) (Nne S m)

theorem zeta_val (s : Bool) : (((zeta (S := S) (m := m) s : rootsOfUnity (m * (chi S).order + 2) ℂ) : ℂˣ) : ℂ) = if s then (S.rootD m)⁻¹ else S.rootD m := by
  unfold zeta; rw [rootD_eq]
  cases s <;> simp [PLDIH.z0_val]

/-- the element of `W × μ_D` that belongs to `(w, k)` -/
def gam (s : Bool) (g : W × ℕ) : MILROT.GG cs (m * (chi S).order + 2) := ((g.1, zeta s ^ g.2) : W × rootsOfUnity (m * (chi S).order + 2) ℂ)

variable {s : Bool} {a : MulAction (MILROT.GG cs (m * (chi S).order + 2)) (MILROT.VT (chi S) m)} (h : MILROT.IsRot (chi S) m s a)

include h in
theorem tv_R (u : MILROT.VT (chi S) m) : S.R (d.tv u) = d.tv (a.smul (gam s (1, 1)) u) := by
  let g0 : MILROT.GG cs (m * (chi S).order + 2) := ((1, PLDIH.z0 (m * (chi S).order + 2) (Nne S m)) : W × rootsOfUnity (m * (chi S).order + 2) ℂ)
  have hR := fun v => h.R g0 v rfl (PLDIH.z0_val (Nne S m))
  cases s
  · have e : gam (S := S) (m := m) false (1, 1) = g0 := by
      unfold gam zeta; simp only [pow_one, Bool.false_eq_true, if_false]; rfl
    rw [e]
    have h1 : R3EVEN.fuR (chi S) m (MILROT.vv (a.smul g0 u)) = MILROT.vv u := hR u
    have := d.th_rot (MILROT.vv_mem (a.smul g0 u))
    rw [h1] at this; exact this
  · have e : gam (S := S) (m := m) true (1, 1) = g0⁻¹ := by
      unfold gam zeta; simp only [if_true, pow_one]; exact Prod.ext (inv_one).symm rfl
    rw [e]
    have h1 : MILROT.vv (a.smul g0 (a.smul g0⁻¹ u)) = R3EVEN.fuR (chi S) m (MILROT.vv (a.smul g0⁻¹ u)) := hR _
    have h2 : a.smul g0 (a.smul g0⁻¹ u) = u := by letI := a; exact smul_inv_smul g0 u
    rw [h2] at h1
    have := d.th_rot (MILROT.vv_mem (a.smul g0⁻¹ u))
    rw [← h1] at this; exact this

include h in
theorem tv_W (w : W) (u : MILROT.VT (chi S) m) : S.actV w (d.tv u) = d.tv (a.smul (gam s (w, 0)) u) := by
  unfold Dat.tv; rw [h.W _ _ (by unfold gam; exact pow_zero _), d.th_act _ (MILROT.vv_mem u)]; rfl

include h in
theorem tv_gam (g : W × ℕ) (u : MILROT.VT (chi S) m) : S.R^[g.2] (S.actV g.1 (d.tv u)) = d.tv (a.smul (gam s g) u) := by
  obtain ⟨w, k⟩ := g
  dsimp only
  induction k with
  | zero => exact tv_W d h w u
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, tv_R d h]
    have : gam (S := S) (m := m) s (w, k + 1) = gam s (1, 1) * gam s (w, k) := by
      unfold gam; exact Prod.ext (one_mul w).symm (by change _ = zeta s ^ 1 * zeta s ^ k; rw [pow_one, pow_succ'])
    rw [this]; congr 1; letI := a; exact (mul_smul _ _ u).symm

include d h in
theorem rotationActs : S.RotationActs m := by
  intro v hv
  obtain ⟨u, rfl⟩ := (d.tv_vertex v).1 hv
  constructor
  · have h1 := tv_gam d h (1, S.D m) u
    have h2 : gam (S := S) (m := m) s (1, S.D m) = 1 := by
      unfold gam; refine Prod.ext rfl ?_
      change zeta s ^ S.D m = 1
      rw [DD_eq]; exact Subtype.ext (zeta s).2
    rw [h2] at h1
    have h3 := tv_W d h 1 u
    have h4 : gam (S := S) (m := m) s (1, 0) = 1 := by unfold gam; rfl
    have h5 : a.smul 1 u = u := by letI := a; exact one_smul _ u
    rw [h4, h5] at h3
    rw [h5] at h1; dsimp only at h1; rw [h3] at h1; exact h1
  · intro w
    have h1 := tv_gam d h (w, 1) u
    rw [tv_R d h u, tv_W d h w (a.smul (gam s (1, 1)) u)]
    refine h1.trans (congrArg d.tv ?_)
    have : gam (S := S) (m := m) s (w, 1) = gam s (w, 0) * gam s (1, 1) := by
      unfold gam; exact Prod.ext (mul_one w).symm (by change _ = zeta s ^ 0 * zeta s ^ 1; rw [pow_zero, one_mul])
    rw [this]; letI := a; exact mul_smul _ _ u

end rotation

theorem theorem_1_1 : Challenge.Theorem_1_1 := by
  intro ι W _ _ _ _ M cs S m hm
  obtain ⟨d⟩ := exists_dat S (show 1 ≤ m by omega)
  obtain ⟨h1, h2, h3⟩ := MilnorFibres.MainTheorem.main cs (irr S) (chi S) m hm
  refine ⟨?_, ?_, fun Q hQ z hz => ?_⟩
  · obtain ⟨Q, hQ⟩ := h1; exact ⟨Q, (good_iff S m Q).2 hQ⟩
  · obtain ⟨a, h⟩ := h2 false; exact rotationActs d h
  · obtain ⟨s, hs⟩ : ∃ s : Bool, z = if s then (S.rootD m)⁻¹ else S.rootD m := by
      rcases hz with h | h
      exacts [⟨false, h⟩, ⟨true, h⟩]
    obtain ⟨a, h⟩ := h2 s
    have hQ' := (good_iff S m Q).1 hQ
    have key := h3 Q hQ' s a h
    letI := a
    haveI : N3REC.GInv (MILROT.GG cs (m * (chi S).order + 2)) (MILROT.Kx (chi S) m) := ⟨h.inv⟩
    let b : hQ'.Lev ≃ₜ Challenge.Setting.fibre Q :=
      { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val.subtype_mk _, continuous_invFun := continuous_subtype_val.subtype_mk _ }
    refine transfer d.hX b (gam s) 0 0 (fun g t => ?_) (fun g x => ?_) key
    · unfold Challenge.Setting.onComplex
      exact d.push_ex _ (MulAction.toPerm (gam s g)) (fun u => tv_gam d h g u) t.1
    · change z ^ g.2 • S.act g.1 x.1 = (((zeta s ^ g.2 : rootsOfUnity _ ℂ) : ℂˣ) : ℂ) • LINEZ.gC cs g.1 x.1
      rw [act_eq]; congr 1
      push_cast; rw [zeta_val, ← hs]

theorem theorem_1_1_colouring : Challenge.Theorem_1_1_colouring := by
  intro ι W _ _ _ _ M cs hc
  obtain ⟨c, hc⟩ := F16.Glue.exists_bipartition cs
  refine ⟨fun i => if c i then 1 else 0, fun i j hij h => ?_⟩
  obtain ⟨h1, h2⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hij
  have h3 : c i = c j := by
    dsimp only at h; cases hi : c i <;> cases hj : c j <;> simp [hi, hj] at h ⊢
  have h4 := hc i j h1 h3
  rcases h2 with h2 | h2
  · exact h2 h4
  · exact h2 (by rw [M.symmetric]; exact h4)

end first

section second

/-! ## Theorem 1.2 -/

variable {ι W : Type} [Fintype ι] [DecidableEq ι] [Group W] [Finite W] {M : CoxeterMatrix ι} {cs : CoxeterSystem M W}

section dihedral

variable {S : Challenge.Setting cs} {m : ℕ} (d : Dat S m)

/-- the element of `W × Dih` that belongs to `(w, k, b)` -/
def gamD (S : Challenge.Setting cs) (m : ℕ) (g : W × ℕ × Bool) : PLDIH.DG cs (m * (chi S).order + 2) :=
  (if g.2.2 then (1, .sr 0) else 1) * ((1, .r 1) ^ g.2.1 * (g.1, 1))

variable {a : MulAction (PLDIH.DG cs (m * (chi S).order + 2)) (MILROT.VT (chi S) m)} (h : PLDIH.IsDih (chi S) m false a)

include h in
theorem tvD_R (u : MILROT.VT (chi S) m) : S.R (d.tv u) = d.tv (a.smul (1, .r 1) u) := by
  have h1 : R3EVEN.fuR (chi S) m (MILROT.vv (a.smul (1, .r 1) u)) = MILROT.vv u := h.R u
  have := d.th_rot (MILROT.vv_mem (a.smul (1, .r 1) u))
  rw [h1] at this; exact this

include h in
theorem tvD_S (u : MILROT.VT (chi S) m) : Challenge.S₁ (d.tv u) = d.tv (a.smul (1, .sr 0) u) := by
  unfold Dat.tv; rw [h.S u, d.th_cj (MILROT.vv_mem u)]

include h in
theorem tvD_W (w : W) (u : MILROT.VT (chi S) m) : S.actV w (d.tv u) = d.tv (a.smul (w, 1) u) := by
  unfold Dat.tv; rw [h.W w u, d.th_act _ (MILROT.vv_mem u)]

include h in
theorem tvD_k (w : W) (k : ℕ) (u : MILROT.VT (chi S) m) : S.R^[k] (S.actV w (d.tv u)) = d.tv (a.smul ((1, .r 1) ^ k * (w, 1)) u) := by
  induction k with
  | zero => rw [pow_zero, one_mul]; exact tvD_W d h w u
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, tvD_R d h, pow_succ', mul_assoc]
    congr 1; letI := a; exact (mul_smul _ _ u).symm

include h in
theorem tvD_gam (g : W × ℕ × Bool) (u : MILROT.VT (chi S) m) :
    (if g.2.2 then Challenge.S₁ (S.R^[g.2.1] (S.actV g.1 (d.tv u))) else S.R^[g.2.1] (S.actV g.1 (d.tv u))) = d.tv (a.smul (gamD S m g) u) := by
  obtain ⟨w, k, b⟩ := g
  unfold gamD
  cases b
  · simp only [Bool.false_eq_true, if_false, one_mul]; exact tvD_k d h w k u
  · simp only [if_true]; rw [tvD_k d h, tvD_S d h]
    congr 1; letI := a; exact (mul_smul _ _ u).symm

include d h in
theorem dihedralActs : S.DihedralActs m := by
  letI := a
  have R := fun u => tvD_R d h u
  have T := fun u => tvD_S d h u
  have K := fun w u => tvD_W d h w u
  have one : ∀ u : MILROT.VT (chi S) m, a.smul 1 u = u := fun u => one_smul _ u
  have mul : ∀ (g g' : PLDIH.DG cs (m * (chi S).order + 2)) (u : MILROT.VT (chi S) m), a.smul g (a.smul g' u) = a.smul (g * g') u := fun g g' u => (mul_smul g g' u).symm
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨u, rfl⟩ := (d.tv_vertex v).1 hv
    refine ⟨?_, fun w => ?_⟩
    · have h1 := tvD_k d h 1 (S.D m) u
      rw [K, show ((1 : W), (1 : DihedralGroup (m * (chi S).order + 2))) = 1 from rfl, one, mul_one] at h1
      rw [h1, show ((1 : W), DihedralGroup.r (1 : ZMod (m * (chi S).order + 2))) ^ S.D m = 1 from ?_, one]
      refine Prod.ext (one_pow _) ?_
      change DihedralGroup.r (1 : ZMod (m * (chi S).order + 2)) ^ S.D m = 1
      rw [DD_eq]; exact DihedralGroup.r_one_pow_n
    · rw [K, R, R, K, mul, mul]; congr 2
      exact Prod.ext (by simp) (by simp)
  · obtain ⟨u, rfl⟩ := (d.tv_vertex v).1 hv
    refine ⟨?_, ?_, fun w => ?_⟩
    · rw [T, T, mul, show ((1 : W), DihedralGroup.sr (0 : ZMod (m * (chi S).order + 2))) * (1, .sr 0) = 1 from Prod.ext (by simp) (by simp), one]
    · rw [R, T, R, T, mul, mul, mul, show ((1 : W), DihedralGroup.sr (0 : ZMod (m * (chi S).order + 2))) * (1, .r 1) * (1, .sr 0) * (1, .r 1) = 1 from Prod.ext (by simp) (by simp), one]
    · rw [K, T, T, K, mul, mul]; congr 2
      exact Prod.ext (by simp) (by simp)

theorem spD {AC : MulAction (PLDIH.DG cs (m * (chi S).order + 2)) (ι → ℂ)} (hC : PLDIH.IsCj cs (m * (chi S).order + 2) AC) (g : W × ℕ × Bool) (x : ι → ℂ) :
    S.onSpaceDih m g x = AC.smul (gamD S m g) x := by
  letI := AC
  have mul : ∀ (g g' : PLDIH.DG cs (m * (chi S).order + 2)) (u : ι → ℂ), AC.smul (g * g') u = AC.smul g (AC.smul g' u) := fun g g' u => mul_smul g g' u
  have k1 : ∀ (w : W) (k : ℕ), S.rootD m ^ k • S.act w x = AC.smul ((1, .r 1) ^ k * (w, 1)) x := fun w k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, one_mul, one_smul, hC.W, act_eq]
    | succ k ih => rw [pow_succ', mul_smul, ih, pow_succ' (_ : PLDIH.DG cs _), mul_assoc, mul (1, .r 1), hC.R, rootD_eq]
  obtain ⟨w, k, b⟩ := g
  unfold Challenge.Setting.onSpaceDih gamD
  cases b
  · simp only [Bool.false_eq_true, if_false, one_mul]; exact k1 w k
  · simp only [if_true]; rw [k1, mul (1, .sr 0) _ x]; funext i; exact (hC.S _ i).symm

end dihedral

/-- the scale between roots of length one and roots of length `√2` -/
def sc : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)

theorem sc_sq : sc * sc = 1 / 2 := by
  unfold sc; rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem sc_ne : sc ≠ 0 := fun h => by have := sc_sq; rw [h] at this; norm_num at this

theorem square_eq (S : Challenge.Setting cs) (q : ι → MvPolynomial ι ℂ) : S.square (fun i => MvPolynomial.C sc * q i) = EVMIL.sqQ M q := by
  unfold Challenge.Setting.square EVMIL.sqQ
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : ((Challenge.gram M i j : ℝ) : ℂ) = 2 * ((gf M (simpleRoot i) (simpleRoot j) : ℝ) : ℂ) := by
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]; unfold Challenge.gram; simp
  rw [h, show ∀ A : ℂ, MvPolynomial.C (2 * A) * (MvPolynomial.C sc * q i) * (MvPolynomial.C sc * q j) = MvPolynomial.C (2 * A * (sc * sc)) * q i * q j from fun A => by
    simp only [map_mul]; ring, sc_sq]
  congr 3; ring

theorem real_iff (q : ι → MvPolynomial ι ℂ) (x : ι → ℂ) : Challenge.IsReal (Challenge.value (fun i => MvPolynomial.C sc * q i) x) ↔ MilnorFibres.EvenLevels.RealAt q x := by
  have e : ∀ i, (Challenge.value (fun i => MvPolynomial.C sc * q i) x i).im = (1 / Real.sqrt 2) * (eval x (q i)).im := fun i => by
    unfold Challenge.value sc; rw [map_mul, MvPolynomial.eval_C, Complex.im_ofReal_mul]
  have hs : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨y, hy⟩ i
    have := e i
    rw [hy, Complex.ofReal_im] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hs
  · intro h
    exact ⟨fun i => (Challenge.value (fun i => MvPolynomial.C sc * q i) x i).re, funext fun i => Complex.ext (by simp) (by rw [e, h i]; simp)⟩

theorem theorem_1_2 : Challenge.Theorem_1_2 := by
  intro ι W _ _ _ _ M cs S m hm he
  obtain ⟨d⟩ := exists_dat S (show 1 ≤ m by omega)
  obtain ⟨q, q1, q2, q3, q4, hP, AC, hC, AY, hAY, z1, ⟨H, H0, H1, H2, H3⟩, x1, x2⟩ := MilnorFibres.EvenLevels.even_levels cs (irr S) (chi S) m he hm
  obtain ⟨a, h⟩ := x1 false
  obtain ⟨⟨e, he1⟩, key⟩ := x2 false a h
  letI := a
  haveI : N3REC.GInv (PLDIH.DG cs (m * (chi S).order + 2)) (MILROT.Kx (chi S) m) := ⟨h.inv⟩
  letI := AY
  refine ⟨fun i => MvPolynomial.C sc * q i, fun w x => ?_, ⟨(m * (chi S).order + 2) / 2, ?_, fun i => ?_⟩, fun x hx => ?_, fun x => ?_, ?_, dihedralActs d h, ?_, ?_, ?_⟩
  · have h1 := q2 w x
    have h2 : ∀ x, Challenge.value (fun i => MvPolynomial.C sc * q i) x = sc • fun i => eval x (q i) := fun x => by
      funext i; simp [Challenge.value]
    rw [h2, h2, act_eq, act_eq, h1, map_smul]
  · rw [DD_eq]; obtain ⟨k, rfl⟩ := he
    have : (k + k) * (chi S).order + 2 = 2 * (k * (chi S).order + 1) := by ring
    omega
  · have := (MvPolynomial.isHomogeneous_C ι sc).mul (q1 i); rwa [zero_add] at this
  · obtain ⟨v, rfl⟩ := hx; exact (real_iff q _).2 fun i => q3 v i
  · rw [← q4 x]
    constructor
    · intro h1 i
      have h2 := congrFun h1 i
      simp only [Challenge.value, map_mul, MvPolynomial.eval_C, Pi.zero_apply] at h2
      exact (mul_eq_zero.1 h2).resolve_left sc_ne
    · intro h1; funext i; simp [Challenge.value, h1 i]
  · rw [square_eq]; exact (good_iff S m _).2 hP
  all_goals
    rw [square_eq]
    let b : hP.Lev ≃ₜ Challenge.Setting.fibre (EVMIL.sqQ M q) :=
      { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val.subtype_mk _, continuous_invFun := continuous_subtype_val.subtype_mk _ }
    have hb : ∀ (g : W × ℕ × Bool) (x : hP.Lev), S.onSpaceDih m g (b x).1 = (b (gamD S m g • x)).1 := fun g x => (spD hC g x.1).trans (hAY _ x).symm
    have ha : ∀ (g : W × ℕ × Bool) (t : HXP3T95HT.R (MILROT.Kx (chi S) m)), S.onComplexDih g (d.hX t).1 = (d.hX (gamD S m g • t)).1 := fun g t => by
      unfold Challenge.Setting.onComplexDih
      exact d.push_ex _ (MulAction.toPerm (gamD S m g)) (fun u => tvD_gam d h g u) t.1
    have Zm : ∀ x : ι → ℂ, x ∈ {x | Challenge.IsReal (Challenge.value (fun i => MvPolynomial.C sc * q i) x) ∧ eval x (EVMIL.sqQ M q) = 1} ↔
        ∃ y : hP.Lev, MilnorFibres.EvenLevels.RealAt q y.1 ∧ (b y).1 = x := fun x =>
      ⟨fun hx => ⟨⟨x, hx.2⟩, (real_iff q x).1 hx.1, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact ⟨(real_iff q _).2 hy, y.2⟩⟩
  · refine ⟨fun x hx => hx.2, fun g x hx => ?_, stable b (gamD S m) hb, liftH b b 0 H, liftH_cont b b 0 H, fun t _ => liftH_map b b (gamD S m) 0 hb hb H H3 t, fun y hy => ?_, fun t _ z hz => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := (Zm x).1 hx
      rw [hb]; exact (Zm _).2 ⟨_, z1 _ y hy, rfl⟩
    · obtain ⟨y, rfl⟩ := of_mem b hy
      unfold liftH; rw [lift_a, lift_a, Set.projIcc_left, Set.projIcc_right]
      exact ⟨congrArg (fun y => (b y).1) (H0 y), (Zm _).2 ⟨_, H1 y, rfl⟩⟩
    · obtain ⟨y, hy, rfl⟩ := (Zm z).1 hz
      unfold liftH; rw [lift_a]; exact congrArg (fun y => (b y).1) (H2 _ y hy)
  · let c0 : {x : hP.Lev // MilnorFibres.EvenLevels.RealAt q x.1} ≃ₜ {x | Challenge.IsReal (Challenge.value (fun i => MvPolynomial.C sc * q i) x) ∧ eval x (EVMIL.sqQ M q) = 1} :=
      { toFun := fun x => ⟨x.1.1, (real_iff q _).2 x.2, x.1.2⟩, invFun := fun x => ⟨⟨x.1, x.2.2⟩, (real_iff q _).1 x.2.1⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    refine homeo d.hX (gamD S m) 0 0 (e.trans c0) ha fun g t => ?_
    have h1 : (e (gamD S m g • t)).1 = AY.smul (gamD S m g) (e t).1 := he1 _ t
    exact (hb g (e t).1).trans (congrArg (fun y : hP.Lev => y.1) h1.symm)
  · exact transfer d.hX b (gamD S m) 0 0 ha hb key

end second

/-- The Coxeter diagram of a finite irreducible real reflection group is a tree: the reason that the paper gives in brackets. -/
theorem diagram_tree : ∀ (ι W : Type) [Fintype ι] [DecidableEq ι] [Group W] [Finite W] (M : CoxeterMatrix ι) (_ : CoxeterSystem M W),
    (Challenge.diagram M).Connected → (Challenge.diagram M).IsTree := by
  intro ι W _ _ _ _ M cs hc
  exact ⟨hc, F16.Glue.coxeterGraph_isAcyclic cs⟩

/-- Theorem 1.1 with the sentence in brackets: the whole printed statement in one theorem, for a reader. The second and the third part are the
bodies of `Challenge.Theorem_1_1_colouring` and `Challenge.Theorem_1_1`, written out. -/
theorem printed_1_1 :
    (∀ (ι W : Type) [Fintype ι] [DecidableEq ι] [Group W] [Finite W] (M : CoxeterMatrix ι) (_ : CoxeterSystem M W),
      (Challenge.diagram M).Connected → (Challenge.diagram M).IsTree) ∧
    (∀ (ι W : Type) [Fintype ι] [DecidableEq ι] [Group W] [Finite W] (M : CoxeterMatrix ι) (_ : CoxeterSystem M W),
    (Challenge.diagram M).Connected → ∃ colour : ι → ZMod 2, ∀ i j, (Challenge.diagram M).Adj i j → colour i ≠ colour j) ∧
    (∀ (ι W : Type) [Fintype ι] [DecidableEq ι] [Group W] [Finite W] (M : CoxeterMatrix ι) (cs : CoxeterSystem M W) (S : Challenge.Setting cs)
    (m : ℕ), 2 ≤ m →
    (∃ P, S.IsGoodForm m P) ∧
    S.RotationActs m ∧
    ∀ Q, S.IsGoodForm m Q → ∀ z, z = S.rootD m ∨ z = (S.rootD m)⁻¹ →
      Challenge.EquivariantlyHomotopyEquivalent S.onComplex (S.onSpace z) (S.realization m) (Challenge.Setting.fibre Q)) :=
  ⟨diagram_tree, theorem_1_1_colouring, theorem_1_1⟩

end MilnorFibres.AuditSolution
