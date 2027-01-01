/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.InnerSmulSmul
public import Library.MilnorTools.NotAllZero

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Stable cancellation of free summands over `ℤ[N]`

HAND PROOF. `N` is a finite group. (1) Finite rings. Let `a x + b = 1` in a finite ring. For each
set `S`, among the elements that annihilate `S`, the number of `f` with `a f ∈ a + bR` equals the
number of `y ∈ a + bR`, by the explicit bijection `(f, g) ↦ (g + a (f - x g), f - x g)`
(`fp_count_zero`). Inclusion and exclusion over `S` gives the same count for the elements that
annihilate no member of a set `T` (`fp_count`). With `T` all elements other than 0, the element `f =
1` is counted on the left. So the coset `a + bR` contains an element that annihilates nothing, and
in a finite ring this is a unit (`fp_unit`). So for a unimodular row `(a, b, c, d)` some `a + bu +
cv + dw` is right invertible (`finite_pivot`). (2) The group ring (`short_integral`). Let `(a, b, c,
d)` be unimodular over `ℤ[N]`. By (1) modulo 2 there is `A = a + bu + cv + dw` with `1 - A r`
divisible by 2. Then the quotient by `A ℤ[N]` is finite, so some integer `n ≥ 1` is a multiple `A k`
(`scalar_multiple`). Use (1) modulo `n` for the row that starts with `b`: some `b + cs + dl`, up to
a multiple of `A`, is a unit modulo `n`. So `A` and `b + cs + dl` generate the ring. (3) Shears
(`straighten`). Let `M` be a module with two free summands. A unimodular vector of `M × R` is moved
to `(0, 1)` by shears: the two pivots of (2) use the directions of the two free summands
(`first_moves`), and one more shear makes the last coordinate 1 (`last_move`). All shears extend
along the given injection `j : K → F`. (4) Descent (`destab`). Let `Φ : K × R^b ≅ Y × R^b`. By (3)
one free summand can be removed at a time (`peel`). At the end there is `δ : F → Y` such that `x ↦
Φ(x, 0)_1 + δ(j x)` is bijective. (5) The form used (`top_alg_2`). `F` is free over `ℤ[N]` and `j`
is injective with torsion-free cokernel, so linear maps on `K` extend along `j`
(`extends_primitive`). A count of ranks shows that the numbers of free summands on both sides are
equal (`match_rank`). Then (4) applies.

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`. It uses no cited theorem.
-/

set_option autoImplicit false

set_option maxHeartbeats 3000000

set_option maxRecDepth 4000

noncomputable section

namespace NoJac

open Function N3LAT

open scoped MonoidAlgebra

section FinitePivot

open Classical

variable {R : Type} [Ring R]

private theorem fp_shift {a b x : R} (h : a*x + b = 1) (f g : R) :
    g + a*(f - x*g) = a*f + b*g := by
  have hb : b = 1 - a*x := by rw [eq_sub_iff_add_eq, add_comm]; exact h
  rw [hb, sub_mul, one_mul, mul_assoc, mul_sub]
  abel

section Count

variable [Fintype R]

private abbrev fpAnn (S : Finset R) : Finset R :=
  Finset.univ.filter (fun f => ∀ s ∈ S, f*s = 0)

private theorem mem_fpAnn {S : Finset R} {f : R} :
    f ∈ fpAnn S ↔ ∀ s ∈ S, f*s = 0 := by simp [fpAnn]

private theorem fp_sub {S : Finset R} {f g : R} (hf : f ∈ fpAnn S) (hg : g ∈ fpAnn S)
    (u : R) : f - u*g ∈ fpAnn S := by
  refine mem_fpAnn.2 fun z hz => ?_
  rw [sub_mul, mul_assoc, mem_fpAnn.1 hf z hz, mem_fpAnn.1 hg z hz, mul_zero, sub_zero]

private theorem fp_add {S : Finset R} {f g : R} (hf : f ∈ fpAnn S) (hg : g ∈ fpAnn S)
    (u : R) : f + u*g ∈ fpAnn S := by
  simpa only [neg_mul, sub_neg_eq_add] using fp_sub hf hg (-u)

private abbrev fpKeep (S : Finset R) (P : R → Prop) : Finset R :=
  (fpAnn S).filter P

private theorem mem_fpKeep {S : Finset R} {P : R → Prop} {f : R} :
    f ∈ fpKeep S P ↔ f ∈ fpAnn S ∧ P f := by
  simp only [fpKeep, Finset.mem_filter]

private theorem fp_count_zero {a b x : R} (h : a*x + b = 1) (S : Finset R) :
    (fpKeep S (fun f => ∃ k : R, a*f = a + b*k)).card =
    (fpKeep S (fun y => ∃ k : R, y = a + b*k)).card := by
  let A := fpAnn S
  let L := fpKeep S (fun f => ∃ k : R, a*f = a + b*k)
  let U := fpKeep S (fun y => ∃ k : R, y = a + b*k)
  let F : R × R → R × R := fun p => (p.2 + a*(p.1 - x*p.2), p.1 - x*p.2)
  let G : R × R → R × R := fun p => (p.2 + x*(p.1 - a*p.2), p.1 - a*p.2)
  have gf : ∀ p, G (F p) = p := by rintro ⟨f,g⟩; simp [F, G]
  have fg : ∀ p, F (G p) = p := by rintro ⟨y,t⟩; simp [F, G]
  have cnt : (L.product A).card = (U.product A).card := by
    refine Finset.card_bij (fun p _ => F p) ?_ ?_ ?_
    · rintro ⟨f,g⟩ hp
      obtain ⟨hl, hg⟩ := Finset.mem_product.1 hp
      change f ∈ fpKeep S (fun z => ∃ k : R, a*z = a + b*k) at hl
      obtain ⟨hf, k, hk⟩ := mem_fpKeep.1 hl
      have ht := fp_sub hf hg x
      change (g + a*(f - x*g), f - x*g) ∈ U.product A
      refine Finset.mem_product.2 ⟨mem_fpKeep.2 ⟨fp_add hg ht a, k + g, ?_⟩, ht⟩
      change g + a*(f - x*g) = a + b*(k + g)
      rw [fp_shift h, hk, mul_add, add_assoc]
    · intro p _ q _ hpq
      exact (gf p).symm.trans ((congrArg G hpq).trans (gf q))
    · rintro ⟨y,t⟩ hp
      obtain ⟨hu, ht⟩ := Finset.mem_product.1 hp
      change y ∈ fpKeep S (fun z => ∃ k : R, z = a + b*k) at hu
      obtain ⟨hy, k, hk⟩ := mem_fpKeep.1 hu
      let g := y - a*t
      let f := t + x*g
      have hg : g ∈ fpAnn S := fp_sub hy ht a
      have hf : f ∈ fpAnn S := fp_add ht hg x
      have he : a*f + b*g = y :=
        (fp_shift h f g).symm.trans (congrArg Prod.fst (fg (y,t)))
      refine ⟨(f,g), Finset.mem_product.2 ⟨mem_fpKeep.2 ⟨hf, k - g, ?_⟩, hg⟩,
        fg (y,t)⟩
      change a*f = a + b*(k - g)
      rw [mul_sub, ← add_sub_assoc, eq_sub_iff_add_eq]
      exact he.trans hk
  have hpos : 0 < A.card := Finset.card_pos.2 ⟨0, by simp [A, fpAnn]⟩
  simp only [Finset.product_eq_sprod, Finset.card_product] at cnt
  exact Nat.eq_of_mul_eq_mul_right hpos cnt

private abbrev fpFilter (S T : Finset R) (P : R → Prop) : Finset R :=
  (fpAnn S).filter (fun f => P f ∧ ∀ t ∈ T, f*t ≠ 0)

private theorem mem_fpFilter {S T : Finset R} {P : R → Prop} {f : R} :
    f ∈ fpFilter S T P ↔ f ∈ fpAnn S ∧ P f ∧ ∀ t ∈ T, f*t ≠ 0 := by
  simp only [fpFilter, Finset.mem_filter]

private theorem fp_split (S T : Finset R) (z : R) (P : R → Prop) :
    (fpFilter S (insert z T) P).card + (fpFilter (insert z S) T P).card =
      (fpFilter S T P).card := by
  have h₁ : fpFilter S (insert z T) P = (fpFilter S T P).filter (fun f => f*z ≠ 0) := by
    ext f
    simp only [fpFilter, Finset.mem_filter, Finset.forall_mem_insert]
    tauto
  have h₂ : fpFilter (insert z S) T P = (fpFilter S T P).filter (fun f => ¬ f*z ≠ 0) := by
    ext f
    simp only [fpFilter, fpAnn, Finset.mem_filter, Finset.forall_mem_insert, ne_eq, not_not]
    tauto
  rw [h₁, h₂]
  exact Finset.card_filter_add_card_filter_not (fun f => f*z ≠ 0)

private theorem fp_count {a b x : R} (h : a*x + b = 1) (T : Finset R) :
    ∀ S : Finset R, (fpFilter S T (fun f => ∃ k : R, a*f = a + b*k)).card =
      (fpFilter S T (fun y => ∃ k : R, y = a + b*k)).card := by
  induction T using Finset.induction_on with
  | empty =>
    intro S
    have ha : ∀ P : R → Prop, fpFilter S ∅ P = fpKeep S P := by
      intro P
      ext f
      simp [fpFilter, fpKeep]
    rw [ha, ha]
    exact fp_count_zero h S
  | @insert z T _ ih =>
    intro S
    have hl := fp_split S T z (fun f => ∃ k : R, a*f = a + b*k)
    have hu := fp_split S T z (fun y => ∃ k : R, y = a + b*k)
    rw [ih S, ih (insert z S)] at hl
    exact Nat.add_right_cancel (hl.trans hu.symm)

end Count

private theorem fp_unit [Finite R] {a b x : R} (h : a*x + b = 1) :
    ∃ u r : R, (a + b*u)*r = 1 := by
  letI := Fintype.ofFinite R
  let T := (Finset.univ : Finset R).erase 0
  have hpos : 0 < (fpFilter ∅ T (fun f => ∃ k : R, a*f = a + b*k)).card := by
    refine Finset.card_pos.2 ⟨1, mem_fpFilter.2 ⟨by simp [fpAnn], ⟨0, by simp⟩, ?_⟩⟩
    intro t ht
    rw [one_mul]
    exact (Finset.mem_erase.1 ht).1
  rw [fp_count h T ∅] at hpos
  obtain ⟨y, hy⟩ := Finset.card_pos.1 hpos
  obtain ⟨_, ⟨u, hu⟩, hn⟩ := mem_fpFilter.1 hy
  have hi : Function.Injective (fun t : R => y*t) := by
    intro s t he
    by_contra hne
    have hm : s - t ∈ T := Finset.mem_erase.2 ⟨sub_ne_zero.2 hne, Finset.mem_univ _⟩
    exact hn (s-t) hm (by rw [mul_sub, show y*s = y*t from he, sub_self])
  obtain ⟨r, hr⟩ := Finite.surjective_of_injective hi 1
  refine ⟨u, r, ?_⟩
  rw [← hu]
  exact hr

theorem finite_pivot {R : Type} [Ring R] [Finite R] (a b c d : R)
    (h : ∃ x y z t : R, a*x + b*y + c*z + d*t = 1) :
    ∃ u v w r : R, (a + b*u + c*v + d*w) * r = 1 := by
  obtain ⟨x, y, z, t, h⟩ := h
  have hx : a*x + (b*y + c*z + d*t) = 1 := by simpa only [add_assoc] using h
  obtain ⟨u, r, hr⟩ := fp_unit hx
  have he : a + (b*y + c*z + d*t)*u = a + b*(y*u) + c*(z*u) + d*(t*u) := by
    simp only [add_mul, mul_assoc, add_assoc]
  exact ⟨y*u, z*u, t*u, r, by rw [← he]; exact hr⟩

end FinitePivot

/-- Two pivots, with the first chosen before the second. -/
def Short (R : Type) [Ring R] : Prop :=
  ∀ a b c d : R, (∃ x y z t : R, a*x + b*y + c*z + d*t = 1) →
    ∃ u v w s t X Y : R, (a + b*u + c*v + d*w)*X + (b + c*s + d*t)*Y = 1

section Integral

variable {N : Type} [Group N] [Fintype N]

private def red (N : Type) [Group N] (n : ℕ) : ℤ[N] →+* MonoidAlgebra (ZMod n) N :=
  MonoidAlgebra.mapRingHom N (Int.castRingHom (ZMod n))

private theorem red_onto (n : ℕ) [NeZero n] : Surjective (red N n) := by
  classical
  intro x
  choose c hc using fun g : N => ZMod.intCast_surjective (x.coeff g)
  refine ⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm c), ?_⟩
  ext g
  unfold red
  rw [MonoidAlgebra.coeff_mapRingHom]
  exact hc g

private theorem red_kernel (n : ℕ) [NeZero n] (x : ℤ[N]) (h : red N n x = 0) :
    ∃ q : ℤ[N], x = (n : ℤ[N])*q := by
  classical
  have hd : ∀ g : N, (n : ℤ) ∣ x.coeff g := by
    intro g
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold red at h
    have he := congrArg (fun z => MonoidAlgebra.coeff z g) h
    rw [MonoidAlgebra.coeff_mapRingHom] at he
    exact he
  choose c hc using hd
  let q : ℤ[N] := MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm c)
  have hx : x = (n : ℤ) • q := by
    ext g
    rw [hc g, MonoidAlgebra.coeff_smul_apply] <;> rfl
  rw [zsmul_eq_mul, Int.cast_natCast] at hx
  exact ⟨q, hx⟩

private theorem finite_red (N : Type) [Group N] [Fintype N] (n : ℕ) (hn : n ≠ 0) :
    Finite (MonoidAlgebra (ZMod n) N) := by
  letI : NeZero n := ⟨hn⟩
  refine Finite.of_injective (fun x : MonoidAlgebra (ZMod n) N => fun g : N => x.coeff g) ?_
  intro x y h
  exact MonoidAlgebra.ext (Finsupp.ext fun g => congrFun h g)

private theorem mod_pivot (n : ℕ) (hn : n ≠ 0) (a b c d : ℤ[N])
    (h : ∃ x y z t : ℤ[N], a*x + b*y + c*z + d*t = 1) :
    ∃ u v w r q : ℤ[N], 1 - (a + b*u + c*v + d*w)*r = (n : ℤ[N])*q := by
  letI : NeZero n := ⟨hn⟩
  letI := finite_red N n hn
  obtain ⟨x, y, z, t, h⟩ := h
  obtain ⟨U,V,W,T,he⟩ := finite_pivot (red N n a) (red N n b) (red N n c) (red N n d)
    ⟨red N n x, red N n y, red N n z, red N n t, by
      simpa only [map_add, map_mul, map_one] using congrArg (red N n) h⟩
  obtain ⟨u, rfl⟩ := red_onto (N := N) n U
  obtain ⟨v, rfl⟩ := red_onto (N := N) n V
  obtain ⟨w, rfl⟩ := red_onto (N := N) n W
  obtain ⟨r, rfl⟩ := red_onto (N := N) n T
  refine ⟨u, v, w, r, red_kernel n _ ?_⟩
  simp only [map_sub, map_one, map_mul, map_add, he, sub_self]

/-- The determinant trick applied to multiplication by two. -/
private theorem annihilate_two {Q : Type} [AddCommGroup Q] [Module.Finite ℤ Q]
    (h : ∀ x : Q, ∃ y : Q, x = (2 : ℤ) • y) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ x : Q, (n : ℤ) • x = 0 := by
  have h2 : (⊤ : Submodule ℤ Q) ≤ (Ideal.span {(2 : ℤ)}) • ⊤ := fun x _ => by
    obtain ⟨y, rfl⟩ := h x
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
  obtain ⟨r, hr, h0⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ _ Module.Finite.fg_top h2
  have hr0 : r.natAbs ≠ 0 := by
    intro hh
    rw [Int.natAbs_eq_zero] at hh
    subst hh
    rw [Ideal.mem_span_singleton] at hr
    omega
  refine ⟨r.natAbs, hr0, fun x => ?_⟩
  have hx := h0 x trivial
  rcases Int.natAbs_eq r with e | e <;> rw [e] at hx
  · exact hx
  · simpa only [neg_smul, neg_eq_zero] using hx

private theorem scalar_multiple (a r q : ℤ[N]) (h : 1 - a*r = 2*q) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ k : ℤ[N], a*k = (n : ℤ[N]) := by
  let L := LinearMap.range (LinearMap.mulLeft ℤ a)
  let Q := ℤ[N] ⧸ L
  have : Module.Finite ℤ Q := Module.Finite.of_surjective L.mkQ (Submodule.mkQ_surjective _)
  have hd : ∀ x : Q, ∃ y : Q, x = (2 : ℤ) • y := by
    intro x
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective L x
    refine ⟨L.mkQ (q*z), ?_⟩
    rw [← map_zsmul, ← sub_eq_zero, ← map_sub]
    apply (Submodule.Quotient.mk_eq_zero L).2
    refine ⟨r*z, ?_⟩
    change a*(r*z) = z - (2 : ℤ) • (q*z)
    rw [zsmul_eq_mul, Int.cast_ofNat, ← mul_assoc, ← mul_assoc, ← h, sub_mul, one_mul]
    abel
  obtain ⟨n, hn, he⟩ := annihilate_two hd
  have hz := he (L.mkQ 1)
  rw [← map_zsmul] at hz
  have hm := (Submodule.Quotient.mk_eq_zero L).1 hz
  rw [zsmul_eq_mul, mul_one, Int.cast_natCast] at hm
  exact ⟨n, hn, hm⟩

theorem short_integral (N : Type) [Group N] [Fintype N] : Short ℤ[N] := by
  intro a b c d h
  obtain ⟨u,v,w,r,q,hp⟩ := mod_pivot 2 (by decide) a b c d h
  let A := a + b*u + c*v + d*w
  obtain ⟨n, hn, k, hk⟩ := scalar_multiple A r q (by simpa only [Nat.cast_ofNat] using hp)
  obtain ⟨x,y,z,t,h⟩ := h
  have hb : ∃ X Y Z T : ℤ[N], b*X + A*Y + c*Z + d*T = 1 := by
    refine ⟨y-u*x, x, z-v*x, t-w*x, ?_⟩
    calc
      _ = a*x + b*y + c*z + d*t := by dsimp [A]; noncomm_ring
      _ = 1 := h
  obtain ⟨i,s,l,R,Q,hb'⟩ := mod_pivot n hn b A c d hb
  rw [← hk] at hb'
  refine ⟨u,v,w,s,l,k*Q + i*R,R,?_⟩
  change A*(k*Q + i*R) + (b + c*s + d*l)*R = 1
  calc
    _ = A*k*Q + (b + A*i + c*s + d*l)*R := by noncomm_ring
    _ = 1 := by rw [← hb', sub_add_cancel]

end Integral

def Two (R A : Type) [Ring R] [AddCommGroup A] [Module R A] : Prop :=
  ∃ (a b : A) (p q : A →ₗ[R] R), p a = 1 ∧ p b = 0 ∧ q a = 0 ∧ q b = 1

def Extends {R K F : Type} [Ring R] [AddCommGroup K] [Module R K]
    [AddCommGroup F] [Module R F] (j : K →ₗ[R] F) : Prop :=
  ∀ f : K →ₗ[R] R, ∃ g : F →ₗ[R] R, ∀ x, g (j x) = f x

section GroupRing

variable {N : Type} [Group N] [Fintype N] {K : Type} [AddCommGroup K] [Module ℤ[N] K]

private theorem lift_coord (l : K →+ ℤ) :
    ∃ f : K →ₗ[ℤ[N]] ℤ[N], ∀ x,
      f x = ∑ n : N, MonoidAlgebra.single n (l ((MonoidAlgebra.single n⁻¹ 1 : ℤ[N]) • x)) := by
  classical
  let φ : K →+ ℤ[N] := ∑ n : N, (MonoidAlgebra.singleAddHom n).comp (l.comp (DistribSMul.toAddMonoidHom K (MonoidAlgebra.single n⁻¹ 1 : ℤ[N])))
  have hφ : ∀ x, φ x = ∑ n : N, MonoidAlgebra.single n (l ((MonoidAlgebra.single n⁻¹ 1 : ℤ[N]) • x)) := fun x => by
    change (∑ n : N, (MonoidAlgebra.singleAddHom n).comp (l.comp (DistribSMul.toAddMonoidHom K (MonoidAlgebra.single n⁻¹ 1 : ℤ[N])))) x = _
    rw [AddMonoidHom.finsetSum_apply]; rfl
  let Φ : K →ₗ[ℤ[N]] ℤ[N] := N3LAT.toLin φ fun g x => by
    rw [hφ, hφ, smul_eq_mul, Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun n => ?_).symm
    rw [MonoidAlgebra.single_mul_single, one_mul, Equiv.coe_mulLeft]
    congr 2
    rw [smul_smul, MonoidAlgebra.single_mul_single, one_mul]; congr 3; group
  exact ⟨Φ, hφ⟩

theorem two_of_reg2 (h : Fr1Eich.Reg2 N K) : Two ℤ[N] K := by
  classical
  obtain ⟨w, l, hl⟩ := h
  choose f hf using fun i => lift_coord (N := N) (l i)
  have hv : ∀ i j : Fin 2, f i (w j) = if i = j then 1 else 0 := by
    intro i j
    rw [hf, Finset.sum_eq_single 1]
    · rw [inv_one, hl]
      by_cases e : i = j
      · have hh : i = j ∧ (1 : N) = 1 := ⟨e, rfl⟩
        rw [if_pos hh, if_pos e] <;> rfl
      · have hh : ¬ (i = j ∧ (1 : N) = 1) := fun h => e h.1
        rw [if_neg hh, if_neg e, MonoidAlgebra.single_zero]
    · intro n _ hn
      have hh : ¬ (i = j ∧ n⁻¹ = 1) := fun h => hn (inv_eq_one.1 h.2)
      rw [hl, if_neg hh, MonoidAlgebra.single_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  exact ⟨w 0, w 1, f 0, f 1, by simp [hv], by simp [hv], by simp [hv], by simp [hv]⟩

variable {F : Type} [AddCommGroup F] [Module ℤ[N] F]

theorem extends_primitive [Module.Finite ℤ F] (j : K →ₗ[ℤ[N]] F) (hj : Injective j)
    (hp : ∀ n : ℤ, n ≠ 0 → ∀ z, (∃ x, j x = n • z) → ∃ x, j x = z) :
    Extends j := by
  let L := F ⧸ LinearMap.range j
  have : Module.Finite ℤ L := Module.Finite.of_surjective
    (LinearMap.range j).mkQ.toAddMonoidHom.toIntLinearMap (Submodule.mkQ_surjective _)
  have hL : TF L := by
    intro n z hn hz
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
    rw [← map_zsmul] at hz
    exact (Submodule.Quotient.mk_eq_zero _).2 (hp n hn z ((Submodule.Quotient.mk_eq_zero _).1 hz))
  have := hL.free
  let e := LinearEquiv.ofInjective j hj
  intro f
  obtain ⟨g, hg⟩ := N3CANC.hext_ZN (LinearMap.range j).mkQ (Submodule.mkQ_surjective _)
    (f ∘ₗ e.symm.toLinearMap ∘ₗ (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ _)).toLinearMap)
  refine ⟨g, fun x => ?_⟩
  have hx : j x ∈ LinearMap.ker (LinearMap.range j).mkQ := by
    rw [Submodule.ker_mkQ]
    exact ⟨x, rfl⟩
  refine (hg ⟨j x, hx⟩).trans ?_
  have he : (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ (LinearMap.range j))) ⟨j x, hx⟩ =
      e x := Subtype.ext rfl
  exact congrArg f ((congrArg e.symm he).trans (e.symm_apply_apply x))

end GroupRing

section Shears

variable {R K F D : Type} [Ring R] [AddCommGroup K] [Module R K]
  [AddCommGroup F] [Module R F] [AddCommGroup D] [Module R D]

/-- The equivalence goes from the new vector back to the old one. -/
def Reach (j : K →ₗ[R] F) (v w : D) : Prop :=
  ∃ T : D ≃ₗ[R] D, T w = v ∧ ∀ i : K →ₗ[R] D,
    ∃ δ : F →ₗ[R] D, ∀ x, T (i x) = i x + δ (j x)

variable {j : K →ₗ[R] F}

theorem Reach.trans {v w z : D} (h : Reach j v w) (k : Reach j w z) : Reach j v z := by
  obtain ⟨T, ht, H⟩ := h
  obtain ⟨S, hs, G⟩ := k
  refine ⟨S.trans T, ?_, fun i => ?_⟩
  · change T (S z) = v
    rw [hs, ht]
  · obtain ⟨d, hd⟩ := G i
    obtain ⟨e, he⟩ := H (S.toLinearMap ∘ₗ i)
    refine ⟨d + e, fun x => ?_⟩
    change T (S (i x)) = i x + (d (j x) + e (j x))
    have hx : T (S (i x)) = S (i x) + e (j x) := he x
    rw [hx, hd, add_assoc]

private def along (R : Type) [Ring R] {A : Type} [AddCommGroup A] [Module R A]
    (y : A) : R →ₗ[R] A where
  toFun r := r • y
  map_add' r s := add_smul r s y
  map_smul' r s := mul_smul r s y

private def shear (l : D →ₗ[R] R) (y : D) (h : l y = 0) : D ≃ₗ[R] D where
  toFun x := x - l x • y
  map_add' x z := by
    change x + z - l (x + z) • y = (x - l x • y) + (z - l z • y)
    rw [map_add, add_smul]
    abel
  map_smul' r x := by
    change r • x - l (r • x) • y = r • (x - l x • y)
    rw [map_smul, smul_eq_mul, mul_smul, smul_sub]
  invFun x := x + l x • y
  left_inv x := by
    change x - l x • y + l (x - l x • y) • y = x
    rw [map_sub, map_smul, h, smul_zero, sub_zero, sub_add_cancel]
  right_inv x := by
    change x + l x • y - l (x + l x • y) • y = x
    rw [map_add, map_smul, h, smul_zero, add_zero, add_sub_cancel_right]

private theorem move (hj : Extends j) (v : D) (l : D →ₗ[R] R) (y : D)
    (hy : l y = 0) (t : R) (ht : l v = t) : Reach j v (v + t • y) := by
  refine ⟨shear l y hy, ?_, fun i => ?_⟩
  · change v + t • y - l (v + t • y) • y = v
    rw [map_add, map_smul, hy, smul_zero, add_zero, ht, add_sub_cancel_right]
  · obtain ⟨g, hg⟩ := hj (l ∘ₗ i)
    refine ⟨-(along R y ∘ₗ g), fun x => ?_⟩
    change i x - l (i x) • y = i x + -(g (j x) • y)
    rw [hg, sub_eq_add_neg] <;> rfl

private def rmul (l : D →ₗ[R] R) (u : R) : D →ₗ[R] R := along R u ∘ₗ l

private theorem rmul_apply (l : D →ₗ[R] R) (u : R) (v : D) :
    rmul l u v = l v * u := rfl

end Shears

section Straighten

variable {R K F D : Type} [Ring R] [AddCommGroup K] [Module R K]
  [AddCommGroup F] [Module R F] [AddCommGroup D] [Module R D]
  {j : K →ₗ[R] F}

/-- With the last coordinate equal to one, one more shear suffices. -/
private theorem finish_move (hj : Extends j) (C : D →ₗ[R] R) (z e : D)
    (hz : C z = 1) (he : C e = 1) : Reach j z e := by
  have h := move hj z C (e - z) (by rw [map_sub, he, hz, sub_self]) 1 hz
  rw [one_smul, add_comm z, sub_add_cancel] at h
  exact h

/-- Use a unimodular pair to make the last coordinate one. -/
private theorem last_move (hj : Extends j) (p q C : D →ₗ[R] R) (z e : D)
    (pe : p e = 0) (qe : q e = 0) (ce : C e = 1)
    (X Y : R) (h : p z * X + q z * Y = 1) : Reach j z e := by
  let l := rmul (rmul p X + rmul q Y) (1 - C z)
  have hl : l e = 0 := by simp [l, rmul_apply, pe, qe]
  have hz : l z = 1 - C z := by
    simp only [l, rmul_apply, LinearMap.add_apply, h, one_mul]
  refine (move hj z l e hl _ hz).trans (finish_move hj C _ e ?_ ce)
  rw [map_add, map_smul, ce, smul_eq_mul, mul_one, add_comm, sub_add_cancel]

/-- Subtract the three coordinate components of a splitting functional. -/
private theorem residual (a b e z : D) (p q C f : D →ₗ[R] R)
    (pa : p a = 1) (pb : p b = 0) (pe : p e = 0)
    (qa : q a = 0) (qb : q b = 1) (qe : q e = 0)
    (ca : C a = 0) (cb : C b = 0) (ce : C e = 1) (hf : f z = 1) :
    ∃ d : D →ₗ[R] R, d a = 0 ∧ d b = 0 ∧
      ∃ x y u t : R, p z*x + q z*y + C z*u + d z*t = 1 := by
  let d := f - rmul p (f a) - rmul q (f b) - rmul C (f e)
  refine ⟨d, ?_, ?_, f a, f b, f e, 1, ?_⟩
  · simp [d, rmul_apply, pa, qa, ca]
  · simp [d, rmul_apply, pb, qb, cb]
  · simp only [d, LinearMap.sub_apply, rmul_apply, mul_one, hf]
    abel

/-- Implement the two pivots using directions a and b. -/
private theorem first_moves (hs : Short R) (hj : Extends j)
    (a b z : D) (p q C d : D →ₗ[R] R)
    (pa : p a = 1) (pb : p b = 0) (qa : q a = 0) (qb : q b = 1)
    (ca : C a = 0) (cb : C b = 0) (da : d a = 0) (db : d b = 0)
    (h : ∃ x y u t : R, p z*x + q z*y + C z*u + d z*t = 1) :
    ∃ z' : D, Reach j z z' ∧ ∃ X Y : R, p z'*X + q z'*Y = 1 := by
  obtain ⟨u,v,w,s,t,X,Y,hxy⟩ := hs _ _ _ _ h
  let l := rmul q u + rmul C v + rmul d w
  let m := rmul C s + rmul d t
  have la : l a = 0 := by simp [l, rmul_apply, qa, ca, da]
  have ma : m a = 0 := by simp [m, rmul_apply, ca, da]
  have mb : m b = 0 := by simp [m, rmul_apply, cb, db]
  let z₁ := z + l z • a
  have mz : m z₁ = m z := by
    dsimp only [z₁]
    rw [map_add, map_smul, ma, smul_zero, add_zero]
  have h₁ : Reach j z z₁ := move hj z l a la _ rfl
  have h₂ := move hj z₁ m b mb _ mz
  refine ⟨z₁ + m z • b, h₁.trans h₂, X, Y, ?_⟩
  have hp : p (z₁ + m z • b) = p z + q z*u + C z*v + d z*w := by
    simp only [z₁, map_add, map_smul, pb, pa, smul_zero, add_zero, smul_eq_mul,
      mul_one, mul_zero, l, LinearMap.add_apply, rmul_apply, add_assoc]
  have hq : q (z₁ + m z • b) = q z + C z*s + d z*t := by
    simp only [z₁, map_add, map_smul, qa, qb, smul_zero, add_zero, smul_eq_mul,
      mul_one, mul_zero, m, LinearMap.add_apply, rmul_apply, add_assoc, zero_add]
  rw [hp, hq]
  exact hxy

variable {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

theorem Two.prod (h : Two R A) (B : Type) [AddCommGroup B] [Module R B] :
    Two R (A × B) := by
  obtain ⟨a,b,p,q,pa,pb,qa,qb⟩ := h
  exact ⟨(a,0), (b,0), p ∘ₗ LinearMap.fst R A B, q ∘ₗ LinearMap.fst R A B,
    pa, pb, qa, qb⟩

theorem straighten (hs : Short R) (hj : Extends j) (h : Two R A)
    (z : A × R) (f : (A × R) →ₗ[R] R) (hf : f z = 1) :
    Reach j z (0, 1) := by
  obtain ⟨a,b,p,q,pa,pb,qa,qb⟩ := h
  let P := p ∘ₗ LinearMap.fst R A R
  let Q := q ∘ₗ LinearMap.fst R A R
  let C := LinearMap.snd R A R
  have pe : P (0, 1) = 0 := map_zero p
  have qe : Q (0, 1) = 0 := map_zero q
  obtain ⟨d, da, db, hd⟩ := residual (a,0) (b,0) (0,1) z P Q C f
    pa pb pe qa qb qe rfl rfl rfl hf
  obtain ⟨z', h', X, Y, he⟩ := first_moves hs hj (a,0) (b,0) z P Q C d
    pa pb qa qb rfl rfl da db hd
  exact h'.trans (last_move hj P Q C z' (0,1) pe qe rfl X Y he)

end Straighten

section Projection

variable {R A B : Type} [Ring R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]

private def corner (H : (A × R) ≃ₗ[R] (B × R)) : A →ₗ[R] B :=
  LinearMap.fst R B R ∘ₗ H.toLinearMap ∘ₗ LinearMap.inl R A R

private theorem corner_eval (H : (A × R) ≃ₗ[R] (B × R)) (h : H (0,1) = (0,1))
    (x : A × R) : corner H x.1 = (H x).1 := by
  obtain ⟨a,r⟩ := x
  have hr : H (0,r) = (0,r) := by
    have hx : (0,r) = r • ((0,1) : A × R) := Prod.ext (smul_zero r).symm (mul_one r).symm
    rw [hx, map_smul, h]
    exact Prod.ext (smul_zero r) (mul_one r)
  have e : (a,r) = (a,0) + ((0,r) : A × R) :=
    Prod.ext (add_zero a).symm (zero_add r).symm
  change (H (a,0)).1 = (H (a,r)).1
  rw [e, map_add, hr]
  exact (add_zero _).symm

private theorem corner_equiv (H : (A × R) ≃ₗ[R] (B × R)) (h : H (0,1) = (0,1)) :
    ∃ E : A ≃ₗ[R] B, ∀ a, E a = (H (a,0)).1 := by
  have hs : H.symm (0,1) = (0,1) := by
    rw [← h, H.symm_apply_apply]
  have hl : LeftInverse (corner H.symm) (corner H) := by
    intro a
    change corner H.symm (H (a,0)).1 = a
    rw [corner_eval H.symm hs, H.symm_apply_apply]
  have hr : RightInverse (corner H.symm) (corner H) := by
    intro b
    change corner H (H.symm (b,0)).1 = b
    rw [corner_eval H h, H.apply_symm_apply]
  exact ⟨LinearEquiv.ofBijective (corner H) ⟨hl.injective, hr.surjective⟩, fun _ => rfl⟩

end Projection

section Stabilization

variable {R K F Y : Type} [Ring R] [AddCommGroup K] [Module R K]
  [AddCommGroup F] [Module R F] [AddCommGroup Y] [Module R Y]
  {j : K →ₗ[R] F}

private def splitLast (R : Type) [Ring R] (b : ℕ) :
    (Fin (b+1) → R) ≃ₗ[R] ((Fin b → R) × R) :=
  (N3LAT.finAdd R b 1).symm.trans
    ((LinearEquiv.refl R (Fin b → R)).prodCongr (LinearEquiv.funUnique (Fin 1) R R))

private def unpack (R A : Type) [Ring R] [AddCommGroup A] [Module R A] (b : ℕ) :
    (A × (Fin (b+1) → R)) ≃ₗ[R] ((A × (Fin b → R)) × R) :=
  ((LinearEquiv.refl R A).prodCongr (splitLast R b)).trans
    (LinearEquiv.prodAssoc R A (Fin b → R) R).symm

private theorem unpack_zero (b : ℕ) (x : K) : unpack R K b (x,0) = ((x,0),0) := by
  change ((x,(splitLast R b 0).1),(splitLast R b 0).2) = ((x,0),0)
  rw [map_zero] <;> rfl

private theorem unpack_fst (b : ℕ) (z : Y × (Fin (b+1) → R)) :
    (unpack R Y b z).1.1 = z.1 := rfl

private theorem peel (b : ℕ) (hs : Short R) (hj : Extends j) (h : Two R K)
    (Φ : (K × (Fin (b+1) → R)) ≃ₗ[R] (Y × (Fin (b+1) → R))) :
    ∃ (E : (K × (Fin b → R)) ≃ₗ[R] (Y × (Fin b → R))) (d : F →ₗ[R] Y),
      ∀ x : K, (E (x,0)).1 = (Φ (x,0)).1 + d (j x) := by
  let A := K × (Fin b → R)
  let B := Y × (Fin b → R)
  let Ψ : (A × R) ≃ₗ[R] (B × R) :=
    (unpack R K b).symm.trans (Φ.trans (unpack R Y b))
  let L : (B × R) →ₗ[R] Y := LinearMap.fst R Y (Fin b → R) ∘ₗ LinearMap.fst R B R
  let i : K →ₗ[R] (A × R) := LinearMap.inl R A R ∘ₗ LinearMap.inl R K (Fin b → R)
  have hi : ∀ x, L (Ψ (i x)) = (Φ (x,0)).1 := by
    intro x
    change (unpack R Y b (Φ ((unpack R K b).symm ((x,0),0)))).1.1 = (Φ (x,0)).1
    rw [unpack_fst, ← unpack_zero (R := R) b x, LinearEquiv.symm_apply_apply]
  let f := LinearMap.snd R B R ∘ₗ Ψ.toLinearMap
  have hf : f (Ψ.symm (0,1)) = 1 := by
    change (Ψ (Ψ.symm (0,1))).2 = 1
    rw [LinearEquiv.apply_symm_apply]
  obtain ⟨T, ht, hc⟩ := straighten hs hj (h.prod (Fin b → R)) (Ψ.symm (0,1)) f hf
  have hfix : (T.trans Ψ) (0,1) = (0,1) := by
    change Ψ (T (0,1)) = (0,1)
    rw [ht, LinearEquiv.apply_symm_apply]
  obtain ⟨E,he⟩ := corner_equiv _ hfix
  obtain ⟨d,hd⟩ := hc i
  refine ⟨E, L ∘ₗ Ψ.toLinearMap ∘ₗ d, fun x => ?_⟩
  rw [he]
  change L (Ψ (T (i x))) = (Φ (x,0)).1 + L (Ψ (d (j x)))
  rw [hd, map_add, map_add, hi]

private theorem empty_equiv (Φ : (K × (Fin 0 → R)) ≃ₗ[R] (Y × (Fin 0 → R))) :
    Bijective fun x : K => (Φ (x,0)).1 := by
  constructor
  · intro x y h
    have e : Φ (x,0) = Φ (y,0) := Prod.ext h (funext fun i => Fin.elim0 i)
    exact congrArg Prod.fst (Φ.injective e)
  · intro y
    obtain ⟨⟨x,r⟩, he⟩ := Φ.surjective (y,0)
    have hr : r = 0 := funext fun i => Fin.elim0 i
    subst r
    exact ⟨x, congrArg Prod.fst he⟩

theorem destab (hs : Short R) (hj : Extends j) (h : Two R K) (b : ℕ)
    (Φ : (K × (Fin b → R)) ≃ₗ[R] (Y × (Fin b → R))) :
    ∃ δ : F →ₗ[R] Y, Bijective fun x : K => (Φ (x,0)).1 + δ (j x) := by
  induction b with
  | zero =>
    refine ⟨0, ?_⟩
    simpa only [LinearMap.zero_apply, add_zero] using empty_equiv Φ
  | succ b ih =>
    obtain ⟨E, d, he⟩ := peel b hs hj h Φ
    obtain ⟨δ, hδ⟩ := ih E
    refine ⟨d + δ, ?_⟩
    have eq : (fun x : K => (Φ (x,0)).1 + (d + δ) (j x)) =
        (fun x : K => (E (x,0)).1 + δ (j x)) := by
      funext x
      rw [he, LinearMap.add_apply, add_assoc]
    rw [eq]
    exact hδ

end Stabilization

section Top

variable {N : Type} [Group N] [Fintype N]

private theorem match_rank {F KX KY : Type} [AddCommGroup F] [Module ℤ[N] F]
    [Module.Finite ℤ F] [Module.Free ℤ F]
    [AddCommGroup KX] [Module ℤ[N] KX] [AddCommGroup KY] [Module ℤ[N] KY]
    (jX : KX →ₗ[ℤ[N]] F) (hj : Injective jX) (hKY : TF KY) [Module.Finite ℤ KY]
    {b c : ℕ} (Φ : (KX × (Fin b → ℤ[N])) ≃ₗ[ℤ[N]] (KY × (Fin c → ℤ[N])))
    (hrank : Module.finrank ℤ KX = Module.finrank ℤ KY) : b = c := by
  classical
  have hKXf : Module.Finite ℤ KX := Module.Finite.of_injective jX.toAddMonoidHom.toIntLinearMap hj
  have hKXt : TF KX := by
    intro n z hn hz
    refine hj ?_
    rw [map_zero]
    have h1 : n • jX z = 0 := by rw [← map_zsmul, hz, map_zero]
    exact (smul_eq_zero.1 h1).resolve_left hn
  have := hKXt.free
  have := hKY.free
  have hbc : b = c := by
    have e1 := Φ.toAddEquiv.toIntLinearEquiv.finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod, hrank, Module.finrank_pi_fintype, Module.finrank_pi_fintype] at e1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at e1
    exact Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := ℤ) (M := ℤ[N])) (Nat.add_left_cancel e1)
  exact hbc

/-- Algebraic correction with two regular summands on the source side. -/
theorem top_alg_2 {F KX KY : Type} [AddCommGroup F] [Module ℤ[N] F] [AddCommGroup KX] [Module ℤ[N] KX] [AddCommGroup KY]
    [Module ℤ[N] KY] (t : ℕ) (eF : F ≃ₗ[ℤ[N]] (Fin t → ℤ[N])) (jX : KX →ₗ[ℤ[N]] F) (hj : Injective jX)
    (hprim : ∀ n : ℤ, n ≠ 0 → ∀ z, (∃ x, jX x = n • z) → ∃ x, jX x = z) (hKY : TF KY) [Module.Finite ℤ KY] (fK : KX →ₗ[ℤ[N]] KY) {b c : ℕ}
    (Φ : (KX × (Fin b → ℤ[N])) ≃ₗ[ℤ[N]] (KY × (Fin c → ℤ[N]))) (hΦ : ∀ x, (Φ (x, 0)).1 = fK x) (hrank : Module.finrank ℤ KX = Module.finrank ℤ KY)
    (h2 : Fr1Eich.Reg2 N KX) : ∃ δ : F →ₗ[ℤ[N]] KY, Bijective fun x => fK x + δ (jX x) := by
  classical
  have : Module.Finite ℤ F := Module.Finite.equiv eF.symm.toAddEquiv.toIntLinearEquiv
  have : Module.Free ℤ F := Module.Free.of_equiv eF.symm.toAddEquiv.toIntLinearEquiv
  have hbc : b = c := match_rank jX hj hKY Φ hrank
  subst hbc
  obtain ⟨δ, hd⟩ := destab (short_integral N) (extends_primitive jX hj hprim)
    (two_of_reg2 h2) b Φ
  exact ⟨δ, by simpa only [hΦ] using hd⟩

end Top

end NoJac

end
