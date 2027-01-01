/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.ComplexReflection.Groups
public import Mathlib
public import Library.MilnorBase.Noncrossing.InvariantTheory
public import Library.MilnorBase.Noncrossing.RotationNumbers
public import Library.MilnorTools.MapMemFacesPush
public import Library.ParkingComplex.Step2.Basic
public import Library.ParkingComplex.Step2.Defs
public import Library.MilnorBase.CoxeterGroups.ParabolicMembership
public import Library.ParkingComplex.Step2.CoxGeom
public import Library.MilnorBase.CoxeterGroups.ParabolicCosets
public import Library.MilnorBase.CoxeterGroups.GeometricRepresentation
public import Library.ParkingComplex.Step20.Glue
public import Library.MilnorBase.RootSystem.Fixer
public import Library.MilnorBase.RootSystem.Main
public import Library.MilnorBase.Noncrossing.ReflectionLength

@[expose] public section

/-!
# Factorizations, the duality and the interval below a regular element

HAND PROOF. The parts (1) to (10) of the comment of `Library/MilnorBase/ComplexReflection/Groups.lean` give the objects.
(1) `factorization_count`: the number of the factorizations of `c` into `n` reflections, times `|W|`, is `n! h^n`; this is
`red_count` for the reversed tuples.
(2) Moves of Hurwitz connect all these factorizations. To a point with `n` different roots and a direction belongs a
factorization; its class does not depend on the direction and is locally constant in the point. On the complex line through two
such points all but finitely many points have `n` different roots, so these are a connected set and the class is constant.
Each factorization occurs at some point (`web_tup`).
(3) `theoremA`: the duality follows if `c` is a product of `n` reflections and has a regular eigenvector for a primitive `h`-th root
of unity, and the degrees are at most `h`. Glue a section over a line of the orbit space with these reflections as monodromies.
At each mark it gives a lower bound for the order of a power of `det J` and of `det T`, seen as polynomials on the line. The degrees
of these polynomials are known (`count_le`), so the bounds and the pairing of the eigenvalues of `c` leave only
`d_i + d*_i = h`. Conversely, under the duality some point has `n` different roots, and it gives a factorization of `c`
(`coxeter_length`).
(4) The interval below `c`: if the codimensions of `p` and `p⁻¹ q` add up to that of `q`, the fixed space of `q` is in that of `p`.
Conversely let `p` and `q` be below `c` with this inclusion; the images of `p - 1`, `q - 1`, `p - c` and `q - c` and a count of
dimensions give the additivity. So the order is the reversed inclusion of the fixed spaces, and the parking functions are
the chains of cosets.
(5) `mirror_of_stab`: a vector with a non-trivial stabilizer is on a mirror. The zero set of `det J` is the union of the fixed
spaces of the elements `≠ 1`, and each of its irreducible components is a hyperplane.
(6) `exists_regular`: under the duality take `v` at which only the basic invariant of degree `h` is not `0`. Then `ρ v` is in the
orbit of `v`, and an average of an equivariant field over the points `ρ^k v` shows that the stabilizer of `v` is trivial.
`regular_conj`: two such eigenvectors have, up to a scalar, the same invariants, so the elements are conjugate.
(7) `subgroup_eq`: a subgroup with basic invariants that contains `c` is `W`. Its invariants are compared with those of `W` along
`t v`: the degrees agree, so the orbits agree. So the reflections of a factorization of `c` generate `W`.
(8) Let `p` be below `c`. The reflections of a shortest factorization of `p` generate the pointwise stabilizer of the fixed space
of `p`. Take the section of (3) for the two monodromies `p` and `p⁻¹ c`; the exact order of `det J` at its limit point shows that
the invariants of the subgroup and those of `W` differ there by an invertible change of coordinates.
(9) `reflection_A`, `reflection_main` and `reflection_lattice` collect (3), then (1), (2), (7) with the parking theorem, and then
(4), (8), for irreducible groups that their reflections generate.

FIDELITY. `reflection_main` and `reflection_lattice` contain Theorem 3.1, and `reflection_A` the equivalence of the duality with the
existence of such a `c`, for the paper "The exact range of the Strong Parking Conjecture for real reflection groups". `k = m + 1`,
`h` is a parameter, and the subgroups in the count of fixed points are given by sets of pairs of an element of `W` and a power of
the root of unity.
-/

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace ComplexParking

open NCL NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {n : ℕ}

variable {W : Subgroup (GL (Fin n) ℂ)}

/-- **the count of Corollary 12**: the number of factorizations of `c` in `n` reflections is `n! h^n / |W|` -/
theorem factorization_count (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h))) :
    Set.ncard {t : Fin n → W | (∀ i, IsRefl (t i)) ∧ (List.ofFn t).prod = c} * Nat.card W = n.factorial * h ^ n := by
  classical
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  obtain ⟨D, hDh, hDc, hR⟩ := exists_datum hW hD hc
  have h1 := CDat.red_count (D := D) bgSplit
  rw [Fintype.card_fin, hDh] at h1
  rw [Nat.card_eq_fintype_card, ← h1]
  congr 1
  rw [cT, ← Finset.card_filter]
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun t _ => fun i => t (Fin.rev i)) ?_ ?_ ?_
  · rintro t ⟨h2, h3⟩
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => Or.inr ?_, ?_, ?_⟩)
    · rw [cod_rank hR]; exact h2 _
    · rw [sz]
      have : ∀ i : Fin n, (if t (Fin.rev i) = 1 then 0 else 1) = 1 := fun i => if_neg fun h4 => by
        have h5 := h2 (Fin.rev i)
        rw [h4, IsRefl] at h5
        have : (1 - mat (1 : W)) = 0 := sub_self _
        rw [this, Matrix.rank_zero] at h5; omega
      simp [this]
    · rw [Rp.rp, rev_ofFn, hDc, ← h3]; congr 2; funext i; rw [Fin.rev_rev]
  · intro t t' _ _ h2
    funext i; have := congrFun h2 (Fin.rev i); simpa using this
  · intro y hy
    obtain ⟨h2, h3, h4⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    refine ⟨fun i => y (Fin.rev i), ⟨fun i => ?_, ?_⟩, by funext i; simp⟩
    · rw [IsRefl, ← cod_rank hR]
      refine (h2 _).resolve_left fun h5 => ?_
      have h6 : sz y < n := by
        rw [sz]
        calc ∑ i, (if y i = 1 then 0 else 1) < ∑ _i : Fin n, 1 := Finset.sum_lt_sum (fun i _ => by split_ifs <;> omega) ⟨Fin.rev i, Finset.mem_univ _, by rw [if_pos h5]; omega⟩
          _ = n := by simp
      omega
    · rw [← rev_ofFn, ← hDc, ← h4]; rfl

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder Classical

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

theorem heights : ∀ (n : ℕ) (f : Fin n → ℝ), StrictAnti f → ∀ B : ℝ, (∀ i, f i < B) → ∃ t : Fin (n + 1) → ℝ, StrictAnti t ∧ t 0 < B ∧ ∀ i : Fin n, t i.succ < f i ∧ f i < t i.castSucc := by
  intro n
  induction n with
  | zero => intro f _ B _; exact ⟨fun _ => B - 1, fun i j h => absurd h (by omega), by linarith, fun i => i.elim0⟩
  | succ n ih =>
    intro f hf B hB
    obtain ⟨t, ht, h0, h1⟩ := ih (fun i => f i.succ) (fun i j h => hf (Fin.succ_lt_succ_iff.mpr h)) (f 0) (fun i => hf (Fin.succ_pos i))
    obtain ⟨m, m1, m2⟩ := exists_between (hB 0)
    refine ⟨Fin.cons m t, ?_, by simpa using m2, fun i => ?_⟩
    · have hle : ∀ j, t j < m := fun j => (ht.antitone (Fin.zero_le j)).trans_lt (h0.trans m1)
      intro i j hij
      induction i using Fin.cases with
      | zero => induction j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j => simpa using hle j
      | succ i => induction j using Fin.cases with
        | zero => exact absurd hij (by simp)
        | succ j => simpa using ht (Fin.succ_lt_succ_iff.mp hij)
    · induction i using Fin.cases with
      | zero => simpa using ⟨h0, m1⟩
      | succ i => have := h1 i; rw [← Fin.succ_castSucc]; simpa using this

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] {D : CDat σ W}

/-- the tuple is locally constant -/
theorem tup_near {z0 : σ → ℂ} {θ : ℝ} {L : List ℂ} (h : D.Srt z0 θ L) (hn : L.length = Fintype.card σ) :
    ∀ᶠ z in 𝓝 z0, ∃ L', D.Srt z θ L' ∧ L'.length = Fintype.card σ ∧ L'.map (D.rho z θ) = L.map (D.rho z0 θ) := by
  obtain ⟨r, hr⟩ : ∃ r : Fin L.length → ℂ, L = List.ofFn r := ⟨L.get, (List.ofFn_get L).symm⟩
  generalize L.length = n at hn r hr
  subst hr
  have hanti : StrictAnti fun i => Yc θ (r i) := fun i j hij => (List.pairwise_ofFn.mp h.1) hij
  have hroot : ∀ s, D.ql z0 s ∉ D.Q ↔ ∃ i, r i = s := fun s => by rw [← h.2 s, List.mem_ofFn]
  obtain ⟨B, hB⟩ : ∃ B, ∀ i, Yc θ (r i) < B := by
    obtain ⟨B, hB⟩ := (Set.finite_range fun i => Yc θ (r i)).bddAbove
    exact ⟨B + 1, fun i => by have := hB ⟨i, rfl⟩; linarith⟩
  obtain ⟨t, ht, -, hti⟩ := heights n _ hanti B hB
  have hF : ∀ i, D.Free z0 θ (t i) := by
    intro i s hs
    by_contra hcon
    obtain ⟨j, rfl⟩ := (hroot s).mp hcon
    have hs : Yc θ (r j) = t i := hs
    have h1 := hti j
    rw [hs] at h1
    have h2 := ht.lt_iff_gt.mp h1.1
    have h3 := ht.lt_iff_gt.mp h1.2
    rw [Fin.lt_def] at h2 h3; simp at h2 h3; omega
  choose w hw using fun i => Om_near (hF i)
  have hw0 : ∀ i, D.Om z0 θ (t i) (w i) := fun i => (hw i).self_of_nhds.2
  have h1 : ∀ i : Fin n, D.rho z0 θ (r i) = w i.castSucc * (w i.succ)⁻¹ := by
    intro i
    rw [rho, ← wa_eq (hti i).2 (fun s hs h3 => ?_) (hw0 i.castSucc), ← wb_eq (hti i).1 (fun s hs h3 => ?_) (hw0 i.succ)]
    · obtain ⟨j, rfl⟩ := (hroot s).mp hs
      exact (hti j).2.trans_le (ht.antitone (Fin.succ_le_castSucc_iff.mpr (hanti.lt_iff_gt.mp h3)))
    · obtain ⟨j, rfl⟩ := (hroot s).mp hs
      exact (ht.antitone (Fin.succ_le_castSucc_iff.mpr (hanti.lt_iff_gt.mp h3))).trans_lt (hti j).1
  have hne : ∀ i : Fin n, w i.castSucc ≠ w i.succ := fun i he => by
    have h2 := rho_refl h (by simpa using hn) (r i) (by simp)
    rw [h1 i, he, mul_inv_cancel, cod_one] at h2; exact absurd h2 (by norm_num)
  filter_upwards [eventually_all.mpr hw] with z hz
  obtain ⟨L', a1, a2, a3⟩ := recog hn ht (fun i => (hz i).1) (fun i => (hz i).2) hne
  refine ⟨L', a1, a2.trans hn, ?_⟩
  rw [a3, List.map_ofFn]
  congr 1; funext i; exact (h1 i).symm

end CDat

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder Classical

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] {D : CDat σ W}

variable (D)

variable {D}

variable (D)

variable {D}

/-- any two directions in the open half turn give the same class -/
theorem cmp' {z : σ → ℂ} {θ θ' : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (h0' : 0 < θ') (h1' : θ' < Real.pi) {L L' : List ℂ} (hL : D.Srt z θ L) (hL' : D.Srt z θ' L') :
    HE (L.map (D.rho z θ)) (L'.map (D.rho z θ')) := by
  obtain ⟨θ2, L2, a1, a2, a3⟩ := Srt_ex' (D := D) z (a := max θ θ') (b := Real.pi) (max_lt h1 h1') (by linarith [le_max_left θ θ'])
  have b1 := (le_max_left θ θ').trans_lt a1
  have b2 := (le_max_right θ θ').trans_lt a1
  exact (cmp b1 (by linarith) hL a3).trans (cmp b2 (by linarith) hL' a3).symm

theorem Cl_near {z0 : σ → ℂ} (h : D.Good z0) : ∀ᶠ z in 𝓝 z0, ∀ l, D.Cl z0 l ↔ D.Cl z l := by
  obtain ⟨θ, L, h1, h2, h3⟩ := Srt_ex' (D := D) z0 Real.pi_pos (by linarith)
  filter_upwards [tup_near h3 (h.len h3)] with z hz
  obtain ⟨L', a1, -, a3⟩ := hz
  intro l
  constructor
  · rintro ⟨θ', L2, b1, b2, b3, b4⟩
    exact ⟨θ, L', h1, h2, a1, by rw [a3]; exact b4.trans (cmp' b1 b2 h1 h2 b3 h3)⟩
  · rintro ⟨θ', L2, b1, b2, b3, b4⟩
    exact ⟨θ, L, h1, h2, h3, by rw [← a3]; exact b4.trans (cmp' b1 b2 h1 h2 b3 a1)⟩

/-- the class is the same at all good points -/
theorem Cl_const {z1 z2 : σ → ℂ} (h1 : D.Good z1) (h2 : D.Good z2) (l : List W) : D.Cl z1 l ↔ D.Cl z2 l := by
  let S : Set ℂ := {t | ¬ D.Good (z1 + t • (z2 - z1))}ᶜ
  have hS : IsPreconnected S := by
    refine (Set.Countable.isPathConnected_compl_of_one_lt_rank ?_ (bad_finite h1).countable).isConnected.isPreconnected
    rw [Complex.rank_real_complex]; norm_num
  have hc : Continuous fun t : ℂ => z1 + t • (z2 - z1) := by fun_prop
  have key := hS.induction₂ (fun x y => ∀ l, D.Cl (z1 + x • (z2 - z1)) l ↔ D.Cl (z1 + y • (z2 - z1)) l)
    (fun x hx => ((hc.tendsto x).eventually (Cl_near (D := D) (by simpa [S] using hx))).filter_mono nhdsWithin_le_nhds)
    (fun x y w _ _ _ a b l => (a l).trans (b l)) (fun x y _ _ a l => (a l).symm)
    (x := 0) (y := 1) (by simpa [S] using h1) (by simpa [S] using h2) l
  simpa using key

end CDat

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder Classical

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] {D : CDat σ W}

/-- **Hurwitz transitivity** on the factorizations of `c` into `n` elements of rank 1 -/
theorem hurwitz (hBG : BGSplit) {n : ℕ} (hn : n = Fintype.card σ) (r r' : Fin n → W) (hr : ∀ i, D.cod (r i) = 1) (hc : (List.ofFn r).prod = D.c)
    (hr' : ∀ i, D.cod (r' i) = 1) (hc' : (List.ofFn r').prod = D.c) : HE (List.ofFn r) (List.ofFn r') := by
  obtain ⟨p, h1, h2⟩ := web_tup hBG hn r hr hc
  obtain ⟨p', h1', h2'⟩ := web_tup hBG hn r' hr' hc'
  obtain ⟨θ, L, a1, a2, a3, a4⟩ := h2
  obtain ⟨θ', L', b1, b2, b3, b4⟩ := (Cl_const h1 h1' _).mpr h2'
  exact (a4.trans (cmp' a1 a2 b1 b2 a3 b3)).trans b4.symm

end CDat

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace ComplexParking

open NCL NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- **the orbit of Corollary 12**: the braid group acts transitively on the factorizations of `c` in `n` reflections -/
theorem single_orbit (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h)))
    {t t' : Fin n → W} (ht : ∀ i, IsRefl (t i)) (htc : (List.ofFn t).prod = c) (ht' : ∀ i, IsRefl (t' i)) (htc' : (List.ofFn t').prod = c) :
    BraidEq (List.ofFn t) (List.ofFn t') := by
  classical
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  obtain ⟨D, hDh, hDc, hR⟩ := exists_datum hW hD hc
  exact CDat.hurwitz (D := D) bgSplit (by simp) t t' (fun i => (cod_rank hR _).trans (ht i)) (htc.trans hDc.symm) (fun i => (cod_rank hR _).trans (ht' i)) (htc'.trans hDc.symm)

/-- `c` is a product of `n` reflections and of no fewer: duality and a regular element give the hypothesis (C) -/
theorem coxeter_length (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h))) :
    (∃ t : Fin n → W, (∀ i, IsRefl (t i)) ∧ (List.ofFn t).prod = c) ∧ ∀ l : List W, (∀ x ∈ l, IsRefl x) → l.prod = c → n ≤ l.length := by
  classical
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  obtain ⟨D, hDh, hDc, hR⟩ := exists_datum hW hD hc
  constructor
  · obtain ⟨r, h1, h2⟩ := CDat.c_fact (D := D) bgSplit
    have e : Fintype.card (Fin n) = n := Fintype.card_fin n
    refine ⟨fun i => r (Fin.cast e.symm i), fun i => (cod_rank hR _).symm.trans (h1 _), ?_⟩
    rw [← hDc, ← h2]; congr 1
    refine List.ext_getElem (by simp) fun i a1 a2 => ?_
    rw [List.getElem_ofFn, List.getElem_ofFn]; rfl
  · intro l h1 h2
    have h3 := CDat.cod_list (D := D) l
    rw [h2, ← hDc, D.cod_c, Fintype.card_fin, List.map_congr_left (g := fun _ => 1) (fun x hx => (cod_rank hR x).trans (h1 x hx))] at h3
    simpa using h3

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace PDat

open Rp

variable {W : Type} [Group W] [Fintype W] (D : PDat σ W)

theorem orbit {x x' : σ → ℂ} (h : D.P x = D.P x') : ∃ w, D.act w x = x' := by
  classical
  by_contra hne
  push Not at hne
  let Z := (Finset.univ.image fun w => D.act w x) ∪ (Finset.univ.image fun w => D.act w x')
  obtain ⟨f, hf⟩ := NCBez.interp' Z (fun z => if z ∈ Finset.univ.image (fun w => D.act w x) then (1 : ℂ) else 0)
  let F := ∏ w : W, sub (D.R w) f
  obtain ⟨φ, hφ⟩ := D.gen F (by
    intro u z
    simp only [F, map_prod, eval_sub]
    refine Fintype.prod_equiv (Equiv.mulRight u) _ _ fun w => ?_
    simp only [Equiv.coe_mulRight, Rp.R_mul, mulVec_mulVec]; rfl)
  have h1 : eval x F = 1 := by
    simp only [F, map_prod, eval_sub]
    refine Finset.prod_eq_one fun w _ => ?_
    have hm : D.act w x ∈ Finset.univ.image (fun w => D.act w x) := Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
    rw [← act_apply, hf _ (Finset.mem_union_left _ hm)]; simp only [hm, if_true]
  have h2 : eval x' F = 0 := by
    simp only [F, map_prod, eval_sub]
    refine Finset.prod_eq_zero (Finset.mem_univ 1) ?_
    rw [← act_apply]
    have hm : D.act 1 x' ∉ Finset.univ.image (fun w => D.act w x) := by
      rw [D.act_one]; intro hm
      obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hm
      exact hne w hw
    rw [hf _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩))]; simp only [hm, if_false]
  rw [hφ, eval_aeval] at h1 h2
  have h3 : (fun j => eval x (D.p j)) = fun j => eval x' (D.p j) := h
  rw [h3, h2] at h1
  exact zero_ne_one h1

/-- averaged fields: for a polynomial `g` and a vector `u` the field `x ↦ Σ_w g(w⁻¹ x) w u` is a combination of the basic fields -/
theorem field_avg (g : MvPolynomial σ ℂ) (u : σ → ℂ) : ∃ a : σ → MvPolynomial σ ℂ, ∀ x,
    D.Tm x *ᵥ (fun j => eval (D.P x) (a j)) = ∑ w, eval (D.act w⁻¹ x) g • D.act w u := by
  classical
  let f : σ → MvPolynomial σ ℂ := fun s => ∑ w : W, C (D.act w u s) * sub (D.R w⁻¹) g
  have hf : ∀ x s, eval x (f s) = ∑ w, D.act w u s * eval (D.act w⁻¹ x) g := by
    intro x s; simp [f, eval_sub, act_apply]
  obtain ⟨a, ha⟩ := D.qgen f (by
    intro h x; funext s
    change eval (D.act h x) (f s) = D.act h (fun s => eval x (f s)) s
    have e : (fun s => eval x (f s)) = ∑ w, eval (D.act w⁻¹ x) g • D.act w u := by
      funext s; rw [hf]; simp [Finset.sum_apply, mul_comm]
    rw [e, hf, map_sum, Finset.sum_apply]
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun w => ?_
    rw [Equiv.coe_mulLeft, map_smul, ← act_mul, ← act_mul, mul_inv_cancel_left, _root_.mul_inv_rev, inv_inv, Pi.smul_apply, smul_eq_mul, mul_comm])
  refine ⟨a, fun x => ?_⟩
  funext s
  have h3 := hf x s
  rw [ha s, map_sum] at h3
  rw [mulVec, dotProduct]
  have h4 : ∑ j, D.Tm x s j * eval (D.P x) (a j) = ∑ w, D.act w u s * eval (D.act w⁻¹ x) g := by
    rw [← h3]; exact Finset.sum_congr rfl fun j _ => by rw [map_mul, eval_aeval, mul_comm]; rfl
  rw [h4]; simp [Finset.sum_apply, mul_comm]

end PDat

namespace QDat

open Rp

variable {W : Type} [Group W] [Fintype W] (D : QDat σ W)

theorem P_act (w : W) (x : σ → ℂ) : D.P (D.act w x) = D.P x := funext fun j => D.inv w x j

theorem inv_p (j : σ) : ∀ w x, eval (D.act w x) (D.p j) = eval x (D.p j) := fun w x => congrFun (D.P_act w x) j

theorem Tm_act (w : W) (x : σ → ℂ) : D.Tm (D.act w x) = D.R w * D.Tm x := by
  ext s j; exact congrFun (D.qinv w x j) s

theorem J_act (w : W) (x : σ → ℂ) : D.J (D.act w x) * D.R w = D.J x := by
  ext i s
  have := congrFun (D.grad_inv (D.p i) w (fun x => D.inv w x i) x) s
  rw [Matrix.mul_apply]
  refine Eq.trans ?_ this
  simp only [mulVec, dotProduct, transpose_apply]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

theorem P_smul (t : ℂ) (x : σ → ℂ) (j : σ) : D.P (t • x) j = t ^ D.d j * D.P x j := hom_eval (D.hom j) t x

theorem J_smul (t : ℂ) (x : σ → ℂ) (j s : σ) : D.J (t • x) j s = t ^ (D.d j - 1) * D.J x j s :=
  hom_eval ((D.hom j).pderiv) t x

theorem Tm_smul (t : ℂ) (x : σ → ℂ) (s j : σ) : D.Tm (t • x) s j = t ^ (D.m j) * D.Tm x s j := hom_eval (D.qhom j s) t x

theorem act_eq_all {w : W} (h : ∀ x, D.act w x = x) : w = 1 := D.v_reg w (h D.v)

/-- a non-trivial stabilizer makes the Jacobian singular -/
theorem stab_of_J {y : σ → ℂ} (h : (D.J y).det ≠ 0) : ∀ w, D.act w y = y → w = 1 := by
  intro w hw
  refine D.act_eq_all fun x => sub_eq_zero.mp ?_
  by_contra hne
  refine h (exists_mulVec_eq_zero_iff.mp ⟨_, hne, ?_⟩)
  have h1 := D.J_act w y
  rw [hw] at h1
  rw [mulVec_sub, act_apply, mulVec_mulVec, h1, sub_self]

theorem fiber_finite (z : σ → ℂ) : (D.P ⁻¹' {z}).Finite := by
  obtain ⟨x, rfl⟩ := D.P_surj z
  refine (Set.finite_range fun w => D.act w x).subset fun y hy => ?_
  obtain ⟨w, hw⟩ := D.orbit (Set.mem_singleton_iff.mp hy).symm
  exact ⟨w, hw⟩

/-- the powers of the two determinants are polynomials in the invariants -/
theorem exists_phiJ : ∃ φ : MvPolynomial σ ℂ, ∀ x, eval (D.P x) φ = (D.J x).det ^ Fintype.card W := by
  let f : MvPolynomial σ ℂ := (Matrix.of fun j s => pderiv s (D.p j) : Matrix σ σ (MvPolynomial σ ℂ)).det ^ Fintype.card W
  have hf : ∀ x, eval x f = (D.J x).det ^ Fintype.card W := fun x => by
    simp only [f]; rw [map_pow, RingHom.map_det]; rfl
  obtain ⟨φ, hφ⟩ := D.gen f (fun w x => by
    rw [show D.ρ w *ᵥ x = D.act w x from rfl, hf, hf, ← D.J_act w x, det_mul, mul_pow, D.R_det_pow, mul_one])
  exact ⟨φ, fun x => by rw [← hf, hφ, eval_aeval]; rfl⟩

theorem exists_phiT : ∃ φ : MvPolynomial σ ℂ, ∀ x, eval (D.P x) φ = (D.Tm x).det ^ Fintype.card W := by
  let f : MvPolynomial σ ℂ := (Matrix.of fun s j => D.q j s : Matrix σ σ (MvPolynomial σ ℂ)).det ^ Fintype.card W
  have hf : ∀ x, eval x f = (D.Tm x).det ^ Fintype.card W := fun x => by
    simp only [f]; rw [map_pow, RingHom.map_det]; rfl
  obtain ⟨φ, hφ⟩ := D.gen f (fun w x => by
    rw [show D.ρ w *ᵥ x = D.act w x from rfl, hf, hf, D.Tm_act w x, det_mul, mul_pow, D.R_det_pow, one_mul])
  exact ⟨φ, fun x => by rw [← hf, hφ, eval_aeval]; rfl⟩

theorem det_J_smul (t : ℂ) (x : σ → ℂ) : (D.J (t • x)).det = t ^ (∑ j, (D.d j - 1)) * (D.J x).det := by
  have : D.J (t • x) = diagonal (fun j => t ^ (D.d j - 1)) * D.J x := by
    ext j s; rw [J_smul, diagonal_mul]
  rw [this, det_mul, det_diagonal, Finset.prod_pow_eq_pow_sum]

theorem det_Tm_smul (t : ℂ) (x : σ → ℂ) : (D.Tm (t • x)).det = t ^ (∑ j, D.m j) * (D.Tm x).det := by
  have : D.Tm (t • x) = D.Tm x * diagonal (fun j => t ^ D.m j) := by
    ext j s; rw [Tm_smul, mul_diagonal, mul_comm]
  rw [this, det_mul, det_diagonal, Finset.prod_pow_eq_pow_sum, mul_comm]

/-- a value of `P` at an eigenvector is supported on the degrees that `h` divides -/
theorem P_v (j : σ) (hj : D.d j ≠ D.h) : D.P D.v j = 0 := by
  have h1 := congrFun (D.P_act D.c D.v) j
  have h2 : D.act D.c D.v = Complex.exp (2 * Real.pi * Complex.I / D.h) • D.v := D.cv
  rw [h2, P_smul] at h1
  have h3 := D.h_ge
  have h4 : Complex.exp (2 * Real.pi * Complex.I / D.h) ^ D.d j ≠ 1 :=
    (Complex.isPrimitiveRoot_exp D.h (by omega)).pow_ne_one_of_pos_of_lt (by have := D.d_ge j; omega) (lt_of_le_of_ne (D.d_le j) hj)
  have h5 : (Complex.exp (2 * Real.pi * Complex.I / D.h) ^ D.d j - 1) * D.P D.v j = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h5).resolve_left (sub_ne_zero.mpr h4)

end QDat

/-- a polynomial on a line -/
noncomputable def onLine (φ : MvPolynomial σ ℂ) (b w : σ → ℂ) : Polynomial ℂ :=
  aeval (fun j => Polynomial.C (b j) + Polynomial.X * Polynomial.C (w j)) φ

theorem onLine_eval (φ : MvPolynomial σ ℂ) (b w : σ → ℂ) (t : ℂ) : (onLine φ b w).eval t = eval (b + t • w) φ := by
  have : (Polynomial.evalRingHom t).comp (aeval (fun j => Polynomial.C (b j) + Polynomial.X * Polynomial.C (w j)) : MvPolynomial σ ℂ →ₐ[ℂ] Polynomial ℂ).toRingHom
      = eval (b + t • w) := by
    ext s
    · simp
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, eval_X, Polynomial.coe_evalRingHom, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact congrArg (fun f : MvPolynomial σ ℂ →+* ℂ => f φ) this

/-- the degree of a weighted homogeneous polynomial on a line in the direction of a vector of weight `h` where it is not zero -/
theorem onLine_deg (φ : MvPolynomial σ ℂ) (b w : σ → ℂ) {d : σ → ℕ} {h N : ℕ} (hh : 0 < h) (hd : ∀ j, d j ≠ 0) (hw : ∀ j, d j ≠ h → w j = 0) (h0 : eval w φ ≠ 0)
    (hφ : ∀ (s : ℂ) z, eval (fun j => s ^ d j * z j) φ = s ^ N * eval z φ) :
    onLine φ b w ≠ 0 ∧ h * (onLine φ b w).natDegree = N := by
  set Φ := onLine φ b w with hΦ
  let G : Polynomial ℂ := aeval (fun j => Polynomial.C (b j) * Polynomial.X ^ d j + Polynomial.C (w j)) φ
  have hG : ∀ s, G.eval s = eval (fun j => s ^ d j * b j + w j) φ := by
    intro s
    have : (Polynomial.evalRingHom s).comp (aeval (fun j => Polynomial.C (b j) * Polynomial.X ^ d j + Polynomial.C (w j)) : MvPolynomial σ ℂ →ₐ[ℂ] Polynomial ℂ).toRingHom
        = eval (fun j => s ^ d j * b j + w j) := by
      ext t
      · simp
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, eval_X, Polynomial.coe_evalRingHom, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring
    exact congrArg (fun f : MvPolynomial σ ℂ →+* ℂ => f φ) this
  have hG1 : ∀ s : ℂ, s ≠ 0 → G.eval s = s ^ N * Φ.eval ((s ^ h)⁻¹) := by
    intro s hs
    rw [hG, hΦ, onLine_eval, ← hφ]
    congr 2; funext j
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : d j = h
    · rw [hj]; have : s ^ h ≠ 0 := pow_ne_zero _ hs
      field_simp
    · rw [hw j hj]; ring
  have hG0 : G.eval 0 ≠ 0 := by
    rw [hG]; convert h0 using 2; congr 1; funext j; rw [zero_pow (hd j), zero_mul, zero_add]
  have hinf : ({0}ᶜ : Set ℂ).Infinite := (Set.finite_singleton 0).infinite_compl
  have hΦ0 : Φ ≠ 0 := by
    intro h1
    apply hG0
    have : G = 0 := Polynomial.eq_of_infinite_eval_eq _ _ (hinf.mono fun s hs => by
      rw [Set.mem_setOf_eq, hG1 s hs, h1, Polynomial.eval_zero, Polynomial.eval_zero, mul_zero])
    rw [this, Polynomial.eval_zero]
  refine ⟨hΦ0, ?_⟩
  set k := Φ.natDegree with hk
  have hAB : G * Polynomial.X ^ (h * k) = (Φ.reverse.comp (Polynomial.X ^ h)) * Polynomial.X ^ N := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (hinf.mono fun s hs => ?_)
    have hs : s ≠ 0 := hs
    have hsh : s ^ h ≠ 0 := pow_ne_zero _ hs
    letI : Invertible ((s ^ h)⁻¹) := invertibleOfNonzero (inv_ne_zero hsh)
    have h2 := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) ((s ^ h)⁻¹) Φ
    rw [invOf_eq_inv, inv_inv, Polynomial.eval₂_id, Polynomial.eval₂_id, ← hk] at h2
    simp only [Set.mem_setOf_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_comp]
    rw [hG1 s hs, ← h2, pow_mul, inv_pow]
    have : (s ^ h) ^ k ≠ 0 := pow_ne_zero _ hsh
    field_simp
  have hz : ∀ (F : Polynomial ℂ) (l : ℕ), F.eval 0 ≠ 0 → (F * Polynomial.X ^ l).natTrailingDegree = l := by
    intro F l hF
    have hF0 : F ≠ 0 := by rintro rfl; simp at hF
    rw [Polynomial.natTrailingDegree_mul_X_pow hF0, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by rwa [Polynomial.coeff_zero_eq_eval_zero])), zero_add]
  have h3 := congrArg Polynomial.natTrailingDegree hAB
  rw [hz _ _ hG0, hz _ _ ?_] at h3
  · exact h3
  · rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega), ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse]
    exact Polynomial.leadingCoeff_ne_zero.mpr hΦ0

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter Asymptotics

open scoped ComplexOrder

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- order of a determinant from the orders of the columns -/
theorem det_bigO {ι : Type} {l : Filter ι} {M : ι → Matrix σ σ ℂ} {g : σ → ι → ℝ} (h : ∀ i j, (fun u => M u i j) =O[l] g j) :
    (fun u => (M u).det) =O[l] fun u => ∏ j, g j u := by
  simp only [det_apply']
  refine IsBigO.fun_sum fun π _ => ?_
  refine IsBigO.const_mul_left ?_ _
  exact IsBigO.finsetProd fun j _ => h (π j) j

theorem det_bigO1 {ι : Type} {l : Filter ι} {M : ι → Matrix σ σ ℂ} {k1 : σ} {g : ι → ℝ} (h : ∀ i j, (fun u => M u i j) =O[l] fun _ => (1 : ℝ))
    (h1 : ∀ i, (fun u => M u i k1) =O[l] g) : (fun u => (M u).det) =O[l] g := by
  have h2 := det_bigO (M := M) (l := l) (g := fun j => if j = k1 then g else fun _ => 1) (fun i j => by
    split_ifs with hj
    · subst hj; exact h1 i
    · exact h i j)
  refine h2.congr_right fun u => ?_
  rw [Finset.prod_eq_single k1 (fun j _ hj => by rw [if_neg hj]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]

theorem det_bigO2 {ι : Type} {l : Filter ι} {M : ι → Matrix σ σ ℂ} {k1 k2 : σ} (hk : k2 ≠ k1) {g g' : ι → ℝ} (h : ∀ i j, (fun u => M u i j) =O[l] fun _ => (1 : ℝ))
    (h1 : ∀ i, (fun u => M u i k1) =O[l] g) (h2 : ∀ i, (fun u => M u i k2) =O[l] g') : (fun u => (M u).det) =O[l] fun u => g u * g' u := by
  have h3 := det_bigO (M := M) (l := l) (g := fun j => if j = k1 then g else if j = k2 then g' else fun _ => 1) (fun i j => by
    split_ifs with hj hj'
    · subst hj; exact h1 i
    · subst hj'; exact h2 i
    · exact h i j)
  refine h3.congr_right fun u => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k1), if_pos rfl,
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k2⟩), if_neg hk, if_pos rfl, Finset.prod_eq_one, mul_one]
  intro j hj
  have h4 := Finset.mem_erase.mp hj
  rw [if_neg (Finset.mem_erase.mp h4.2).1, if_neg h4.1]

/-- the exponents of a semi-invariant polynomial -/
theorem expo {f : MvPolynomial σ ℂ} {k1 : σ} {A : ℝ} (hA : 0 < A)
    (hf : ∀ ξ : σ → ℂ, Complex.exp (2 * Real.pi * Complex.I * A) * eval (fun k => if k = k1 then Complex.exp (2 * Real.pi * Complex.I * A) * ξ k else ξ k) f = eval ξ f) :
    ∀ m ∈ f.support, 1 ≤ A * (m k1 + 1) := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I * A) with hζ
  let g : MvPolynomial σ ℂ := ∑ m ∈ f.support, monomial m (f.coeff m * ζ ^ (m k1 + 1))
  have hg : g = f := by
    refine pext fun ξ => ?_
    rw [← hf ξ, eval_eq' _ f, Finset.mul_sum]
    simp only [g, map_sum, eval_monomial, Finsupp.prod_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : ∀ k, (if k = k1 then ζ * ξ k else ξ k) ^ m k = (if k = k1 then ζ ^ m k else 1) * ξ k ^ m k := by
      intro k; split_ifs
      · rw [mul_pow]
      · rw [one_mul]
    simp only [this, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    ring
  intro m hm
  have h1 : g.coeff m = f.coeff m * ζ ^ (m k1 + 1) := by
    simp only [g, AddMonoidAlgebra.coeff_sum, coeff_monomial, Finsupp.coe_finsetSum, Finset.sum_apply]
    rw [Finset.sum_ite_eq', if_pos hm]
  rw [hg] at h1
  have h2 : f.coeff m ≠ 0 := mem_support_iff.mp hm
  have h3 : ζ ^ (m k1 + 1) = 1 := mul_left_cancel₀ h2 (by rw [← h1, mul_one])
  rw [hζ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h3
  obtain ⟨n, hn⟩ := h3
  have h4 : (A * (m k1 + 1) : ℝ) = n := by
    have h5 : ((m k1 + 1 : ℕ) * A : ℂ) * (2 * Real.pi * Complex.I) = n * (2 * Real.pi * Complex.I) := by rw [← hn]; ring
    have h6 := mul_right_cancel₀ Complex.two_pi_I_ne_zero h5
    have h7 : ((m k1 + 1 : ℕ) * A : ℝ) = n := by exact_mod_cast h6
    rw [← h7]; push_cast; ring
  rw [h4]
  have h8 : (0 : ℝ) < n := by rw [← h4]; positivity
  exact_mod_cast h8

section

variable {ι : Type} {l : Filter ι} {ρ : ι → ℝ} {A : ℝ} {k1 : σ} {ξ : ι → σ → ℂ}

theorem rpow_mono (hρ : Tendsto ρ l (𝓝[>] 0)) {a b : ℝ} (h : a ≤ b) : (fun u => ρ u ^ b) =O[l] fun u => ρ u ^ a := by
  refine IsBigO.of_bound 1 ?_
  have h1 : ∀ᶠ u in l, ρ u ∈ Set.Ioc (0 : ℝ) 1 := hρ.eventually (Ioc_mem_nhdsGT one_pos)
  filter_upwards [h1] with u hu
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _), Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_ge hu.1 hu.2 h

theorem rpow_not (hρ : Tendsto ρ l (𝓝[>] 0)) [l.NeBot] {a b : ℝ} (h : a < b) : ¬ (fun u => ρ u ^ a) =O[l] fun u => ρ u ^ b := by
  intro h1
  obtain ⟨K, hK⟩ := h1.bound
  have h2 : Tendsto (fun u => K * ρ u ^ (b - a)) l (𝓝 (K * 0)) := by
    refine Tendsto.const_mul K ?_
    have h3 : Tendsto (fun x : ℝ => x ^ (b - a)) (𝓝 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (b - a) (Or.inr (by linarith))).tendsto
      rwa [Real.zero_rpow (by linarith)] at this
    exact h3.comp (hρ.mono_right nhdsWithin_le_nhds)
  rw [mul_zero] at h2
  have h1 : ∀ᶠ u in l, ρ u ∈ Set.Ioi (0 : ℝ) := hρ.eventually self_mem_nhdsWithin
  obtain ⟨u, hu1, hu2, hu3⟩ := (h1.and (hK.and (h2.eventually (gt_mem_nhds one_pos)))).exists
  have hu1 : 0 < ρ u := hu1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hu1.le _), Real.norm_of_nonneg (Real.rpow_nonneg hu1.le _)] at hu2
  have h5 : 0 < ρ u ^ a := Real.rpow_pos_of_pos hu1 _
  rw [Real.rpow_sub hu1, ← mul_div_assoc, div_lt_one h5] at hu3
  linarith

/-- the order of a semi-invariant polynomial along the section -/
theorem poly_bigO {f : MvPolynomial σ ℂ} (hf : ∀ m ∈ f.support, 1 ≤ A * (m k1 + 1)) (hρ : Tendsto ρ l (𝓝[>] 0))
    (hb : ∀ k, (fun u => ξ u k) =O[l] fun _ => (1 : ℝ)) (h1 : (fun u => ξ u k1) =O[l] fun u => ρ u ^ A) :
    (fun u => eval (ξ u) f) =O[l] fun u => ρ u ^ (1 - A) := by
  simp only [eval_eq']
  refine IsBigO.fun_sum fun m hm => ?_
  refine IsBigO.const_mul_left ?_ _
  have h2 : (fun u => ∏ k, ξ u k ^ m k) =O[l] fun u => ∏ k, (if k = k1 then ρ u ^ A else 1) ^ m k := by
    refine IsBigO.finsetProd fun k _ => IsBigO.pow ?_ _
    split_ifs with hk
    · subst hk; exact h1
    · exact hb k
  refine h2.trans ?_
  have h3 : (fun u => ∏ k, (if k = k1 then ρ u ^ A else 1) ^ m k) =ᶠ[l] fun u => ρ u ^ (A * m k1) := by
    have h1 : ∀ᶠ u in l, ρ u ∈ Set.Ioi (0 : ℝ) := hρ.eventually self_mem_nhdsWithin
    filter_upwards [h1] with u hu
    rw [Finset.prod_eq_single k1 (fun j _ hj => by rw [if_neg hj, one_pow]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl,
      Real.rpow_mul (le_of_lt hu), Real.rpow_natCast]
  refine h3.trans_isBigO (rpow_mono hρ ?_)
  have := hf m hm; linarith

/-- the same polynomial is divisible by the coordinate `k1` when `A < 1` -/
theorem poly_bigO' {f : MvPolynomial σ ℂ} (hA : A < 1) (hA0 : 0 < A) (hf : ∀ m ∈ f.support, 1 ≤ A * (m k1 + 1)) {g : ι → ℝ}
    (hb : ∀ k, (fun u => ξ u k) =O[l] fun _ => (1 : ℝ)) (h1 : (fun u => ξ u k1) =O[l] g) :
    (fun u => eval (ξ u) f) =O[l] g := by
  simp only [eval_eq']
  refine IsBigO.fun_sum fun m hm => ?_
  refine IsBigO.const_mul_left ?_ _
  have h0 : m k1 ≠ 0 := by
    intro h; have := hf m hm; rw [h] at this; push_cast at this; linarith
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have h2 : (fun u => ∏ k, ξ u k ^ m k) = fun u => ξ u k1 * (ξ u k1 ^ r * ∏ k ∈ Finset.univ.erase k1, ξ u k ^ m k) := by
    funext u
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k1), hr, _root_.pow_succ]; ring
  rw [h2]
  have h3 : (fun u => ξ u k1 ^ r * ∏ k ∈ Finset.univ.erase k1, ξ u k ^ m k) =O[l] fun _ => (1 : ℝ) := by
    have h4 : (fun u => ∏ k ∈ Finset.univ.erase k1, ξ u k ^ m k) =O[l] fun _ => ∏ k ∈ Finset.univ.erase k1, (1 : ℝ) ^ m k :=
      IsBigO.finsetProd fun k _ => (hb k).pow _
    simpa using ((hb k1).pow r).mul h4
  simpa using h1.mul h3

end

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter Asymptotics

open scoped ComplexOrder

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace QDat

open Rp

variable {W : Type} [Group W] [Fintype W] (D : QDat σ W)

variable {D} {ι : Type} {l : Filter ι} {ρ : ι → ℝ} {A : ℝ} {k1 : σ} {r : W} {C : Matrix σ σ ℂ} {ξ : ι → σ → ℂ} {ξ0 : σ → ℂ}

namespace Loc

variable (L : D.Loc l ρ A k1 r C ξ ξ0)

include L

theorem zeta_ne : Complex.exp (2 * Real.pi * Complex.I * A) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have h1 : ((A : ℂ)) * (2 * Real.pi * Complex.I) = n * (2 * Real.pi * Complex.I) := by rw [← hn]; ring
  have h2 : A = n := by exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero h1
  have h3 := L.A0; have h4 := L.A1
  rw [h2] at h3 h4
  have h5 : (0 : ℤ) < n := by exact_mod_cast h3
  have h6 : n < (1 : ℤ) := by exact_mod_cast h4
  omega

theorem act_col (x : σ → ℂ) : D.act r (C *ᵥ x) = C *ᵥ fun k => if k = k1 then Complex.exp (2 * Real.pi * Complex.I * A) * x k else x k := by
  rw [act_apply, mulVec_mulVec, L.hr, ← mulVec_mulVec]
  congr 1; funext k; rw [mulVec_diagonal]; split_ifs <;> simp

theorem act_a : D.act r (C *ᵥ Pi.single k1 1) = Complex.exp (2 * Real.pi * Complex.I * A) • (C *ᵥ Pi.single k1 1) := by
  rw [L.act_col, ← mulVec_smul]; congr 1; funext k
  by_cases h : k = k1
  · subst h; simp
  · simp [h]

theorem rA : Tendsto (fun u => ρ u ^ A) l (𝓝 0) := by
  have := (Real.continuousAt_rpow_const 0 A (Or.inr L.A0.le)).tendsto
  rw [Real.zero_rpow L.A0.ne'] at this
  exact this.comp (L.hρ.mono_right nhdsWithin_le_nhds)

theorem tends (k : σ) : Tendsto (fun u => ξ u k) l (𝓝 (ξ0 k)) := by
  have h1 := (L.lim k).trans_tendsto L.rA
  simpa using h1.add_const (ξ0 k)

theorem tends' : Tendsto (fun u => C *ᵥ ξ u) l (𝓝 (C *ᵥ ξ0)) := by
  have hcts : Continuous fun x : σ → ℂ => C *ᵥ x := by fun_prop
  exact (hcts.tendsto ξ0).comp (tendsto_pi_nhds.mpr L.tends)

theorem bd (k : σ) : (fun u => ξ u k) =O[l] fun _ => (1 : ℝ) := (L.tends k).isBigO_one ℝ

theorem k1_bigO : (fun u => ξ u k1) =O[l] fun u => ρ u ^ A := by
  have := L.lim k1; simpa [L.z0] using this

/-- a polynomial is constant up to `ρ^A` -/
theorem poly_lip (f : MvPolynomial σ ℂ) : (fun u => eval (C *ᵥ ξ u) f - eval (C *ᵥ ξ0) f) =O[l] fun u => ρ u ^ A := by
  have h1 := (hasStrictFDerivAt_eval f (C *ᵥ ξ0)).hasFDerivAt.isBigO_sub.comp_tendsto L.tends'
  refine h1.trans ?_
  simp only [Function.comp_def]
  have h2 : (fun u => C *ᵥ ξ u - C *ᵥ ξ0) = fun u => ∑ k, (ξ u k - ξ0 k) • fun i => C i k := by
    funext u i
    rw [← mulVec_sub, Finset.sum_apply, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  rw [h2]
  refine IsBigO.fun_sum fun k _ => ?_
  simpa using (L.lim k).smul (isBigO_refl (fun _ : ι => (fun i => C i k : σ → ℂ)) l |>.trans (isBigO_const_const _ (one_ne_zero (α := ℝ)) l))

/-- the derivative of the invariants in the direction of the root as a semi-invariant polynomial -/
theorem root_poly (j : σ) : ∃ f : MvPolynomial σ ℂ, (∀ x, eval x f = (D.J (C *ᵥ x) *ᵥ (C *ᵥ Pi.single k1 1)) j) ∧ ∀ m ∈ f.support, 1 ≤ A * (m k1 + 1) := by
  set a := C *ᵥ Pi.single k1 1 with ha
  let f : MvPolynomial σ ℂ := ∑ s, sub C (pderiv s (D.p j)) * MvPolynomial.C (a s)
  have hf : ∀ x, eval x f = (D.J (C *ᵥ x) *ᵥ a) j := by
    intro x
    simp only [f, map_sum, map_mul, eval_sub, eval_C]; rfl
  refine ⟨f, hf, expo L.A0 fun x => ?_⟩
  rw [hf, hf, ← L.act_col]
  have h1 := D.J_act r (C *ᵥ x)
  rw [← h1, ← mulVec_mulVec, ← act_apply, L.act_a, mulVec_smul]; rfl

theorem Ja (j : σ) : (fun u => (D.J (C *ᵥ ξ u) *ᵥ (C *ᵥ Pi.single k1 1)) j) =O[l] fun u => ρ u ^ (1 - A) := by
  obtain ⟨f, hf, h1⟩ := L.root_poly j
  simp only [← hf]
  exact poly_bigO h1 L.hρ L.bd L.k1_bigO

theorem Ja' {g : ι → ℝ} (hg : (fun u => ξ u k1) =O[l] g) (j : σ) : (fun u => (D.J (C *ᵥ ξ u) *ᵥ (C *ᵥ Pi.single k1 1)) j) =O[l] g := by
  obtain ⟨f, hf, h1⟩ := L.root_poly j
  simp only [← hf]
  exact poly_bigO' L.A1 L.A0 h1 L.bd hg

theorem J_ent (i j : σ) : (fun u => D.J (C *ᵥ ξ u) i j) =O[l] fun _ => (1 : ℝ) := by
  have h1 : Tendsto (fun u => D.J (C *ᵥ ξ u) i j) l (𝓝 (D.J (C *ᵥ ξ0) i j)) :=
    ((MvPolynomial.continuous_eval (pderiv j (D.p i))).tendsto _).comp L.tends'
  exact h1.isBigO_one ℝ

theorem JE_ent (E : Matrix σ σ ℂ) (i j : σ) : (fun u => (D.J (C *ᵥ ξ u) * E) i j) =O[l] fun _ => (1 : ℝ) := by
  simp only [Matrix.mul_apply]
  refine IsBigO.fun_sum fun s _ => ?_
  simpa using (L.J_ent i s).mul (isBigO_const_const (E s j) (one_ne_zero (α := ℝ)) l)

theorem single_col (k : σ) : (fun s => C s k) = C *ᵥ Pi.single k 1 := by funext s; simp

theorem detE {g : ι → ℝ} {E : Matrix σ σ ℂ} (hE : E.det ≠ 0) (h : (fun u => (D.J (C *ᵥ ξ u) * E).det) =O[l] g) : (fun u => (D.J (C *ᵥ ξ u)).det) =O[l] g := by
  refine (h.const_mul_left E.det⁻¹).congr_left fun u => ?_
  rw [det_mul]; field_simp

/-- **the order of `det J` is at least `1 - A`** -/
theorem J_order : (fun u => (D.J (C *ᵥ ξ u)).det) =O[l] fun u => ρ u ^ (1 - A) := by
  refine L.detE L.hC.ne_zero (det_bigO1 (k1 := k1) (L.JE_ent C) fun i => ?_)
  simp only [L.col_eq, L.single_col]
  exact L.Ja i

variable [l.NeBot] (hJ : (fun u => ρ u ^ (1 - A)) =O[l] fun u => (D.J (C *ᵥ ξ u)).det)

include hJ

theorem k1_lower : (fun u => ρ u ^ A) =O[l] fun u => ξ u k1 := by
  refine L.alt.resolve_right fun h => ?_
  have h1 : (fun u => (D.J (C *ᵥ ξ u)).det) =O[l] fun u => ρ u ^ (1 + A) := by
    refine L.detE L.hC.ne_zero (det_bigO1 (k1 := k1) (L.JE_ent C) fun i => ?_)
    simp only [L.col_eq, L.single_col]
    exact L.Ja' h i
  exact rpow_not L.hρ (by have := L.A0; linarith) (hJ.trans h1)

/-- the kernel of `J` at the limit point is the root line -/
theorem ker_J {b : σ → ℂ} (hb : D.J (C *ᵥ ξ0) *ᵥ b = 0) : ∃ t : ℂ, b = t • (C *ᵥ Pi.single k1 1) := by
  have hCu := L.hC
  set β := C⁻¹ *ᵥ b with hβ
  have hbC : b = C *ᵥ β := by rw [hβ, mulVec_mulVec, mul_nonsing_inv _ hCu, one_mulVec]
  by_cases h0 : ∀ k, k ≠ k1 → β k = 0
  · refine ⟨β k1, ?_⟩
    rw [hbC, ← mulVec_smul]; congr 1; funext k
    by_cases hk : k = k1
    · subst hk; simp
    · simp [hk, h0 k hk]
  · exfalso
    push Not at h0
    obtain ⟨k2, hk2, hne⟩ := h0
    let E : Matrix σ σ ℂ := C.updateCol k2 b
    have hE : E.det ≠ 0 := by
      have h1 : E.det = β k2 * C.det := by
        have h2 := congrFun (Matrix.cramer_eq_adjugate_mulVec C b) k2
        rw [Matrix.cramer_apply] at h2
        change (C.updateCol k2 b).det = _
        rw [h2, hβ, Matrix.inv_def, smul_mulVec, Pi.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
        have := hCu.ne_zero
        field_simp
      rw [h1]; exact mul_ne_zero hne hCu.ne_zero
    have h1 : (fun u => (D.J (C *ᵥ ξ u)).det) =O[l] fun u => ρ u ^ (1 - A) * ρ u ^ A := by
      refine L.detE hE (det_bigO2 hk2 (L.JE_ent E) (fun i => ?_) fun i => ?_)
      · simp only [L.col_eq]
        have : (fun s => E s k1) = C *ᵥ Pi.single k1 1 := by
          rw [← L.single_col]; funext s; exact updateCol_ne hk2.symm
        rw [this]; exact L.Ja i
      · simp only [L.col_eq]
        have : (fun s => E s k2) = b := by funext s; exact updateCol_self
        rw [this]
        have h2 : (fun u => (D.J (C *ᵥ ξ u) *ᵥ b) i) = fun u => ∑ s, (D.J (C *ᵥ ξ u) i s - D.J (C *ᵥ ξ0) i s) * b s := by
          funext u
          have h3 := congrFun hb i
          simp only [sub_mul, Finset.sum_sub_distrib]
          rw [show ∑ s, D.J (C *ᵥ ξ0) i s * b s = 0 from h3, sub_zero]; rfl
        rw [h2]
        refine IsBigO.fun_sum fun s _ => ?_
        have h4 := (L.poly_lip (pderiv s (D.p i))).mul (isBigO_const_const (b s) (one_ne_zero (α := ℝ)) l)
        simp only [mul_one] at h4
        exact h4
    have h2 : (fun u => ρ u ^ (1 - A) * ρ u ^ A) =ᶠ[l] fun u => ρ u ^ (1 : ℝ) := by
      have h3 : ∀ᶠ u in l, ρ u ∈ Set.Ioi (0 : ℝ) := L.hρ.eventually self_mem_nhdsWithin
      filter_upwards [h3] with u hu
      rw [← Real.rpow_add hu]; congr 1; ring
    exact rpow_not L.hρ (by have := L.A0; linarith) (hJ.trans (h1.trans h2.isBigO))

/-- an element that fixes the limit point moves each vector along the root line -/
theorem stab_move {g : W} (hg : D.act g (C *ᵥ ξ0) = C *ᵥ ξ0) (x : σ → ℂ) : ∃ t : ℂ, D.act g x = x + t • (C *ᵥ Pi.single k1 1) := by
  obtain ⟨t, ht⟩ := L.ker_J hJ (b := D.act g x - x) (by
    have h1 := D.J_act g (C *ᵥ ξ0)
    rw [hg] at h1
    rw [mulVec_sub, act_apply, mulVec_mulVec, h1, sub_self])
  exact ⟨t, by rw [← ht]; abel⟩

theorem r_fix : D.act r (C *ᵥ ξ0) = C *ᵥ ξ0 := by
  rw [L.act_col]; congr 1; funext k; split_ifs with h
  · rw [h, L.z0, mul_zero]
  · rfl

/-- the vectors that `r` fixes are fixed by the whole stabilizer of the limit point -/
theorem fix_Fx {x : σ → ℂ} (hx : D.act r x = x) : x ∈ D.Fx (C *ᵥ ξ0) := by
  classical
  set a := C *ᵥ Pi.single k1 1 with ha
  have ha0 : a ≠ 0 := by
    intro h
    have h1 := congrArg (fun y => (C⁻¹ *ᵥ y) k1) h
    simp only [ha, mulVec_mulVec, nonsing_inv_mul _ L.hC, one_mulVec, mulVec_zero, Pi.single_eq_same, Pi.zero_apply] at h1
    exact one_ne_zero h1
  let S := Finset.univ.filter fun w : W => D.act w (C *ᵥ ξ0) = C *ᵥ ξ0
  have hS : (S.card : ℂ) ≠ 0 := by
    have : 0 < S.card := Finset.card_pos.mpr ⟨1, by simp [S, D.act_one]⟩
    exact_mod_cast this.ne'
  have hmem : ∀ {g}, g ∈ S ↔ D.act g (C *ᵥ ξ0) = C *ᵥ ξ0 := by simp [S]
  let E := ∑ g ∈ S, D.act g x
  have hE : ∀ g ∈ S, D.act g E = E := by
    intro g hg
    simp only [E, map_sum]
    refine Finset.sum_bij (fun w _ => g * w) (fun w hw => hmem.mpr ?_) (fun _ _ _ _ h => mul_left_cancel h) (fun w hw => ⟨g⁻¹ * w, hmem.mpr ?_, by group⟩) fun w _ => ?_
    · rw [act_mul, hmem.mp hw, hmem.mp hg]
    · rw [act_mul, hmem.mp hw]
      conv_lhs => rw [← hmem.mp hg]
      exact D.act_inv_act _ _
    · rw [act_mul]
  have hEx : ∃ t : ℂ, E = (S.card : ℂ) • x + t • a := by
    have h1 : ∀ g ∈ S, ∃ t : ℂ, D.act g x = x + t • a := fun g hg => L.stab_move hJ (hmem.mp hg) x
    choose! t ht using h1
    refine ⟨∑ g ∈ S, t g, ?_⟩
    simp only [E]
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_smul, Nat.cast_smul_eq_nsmul]
  obtain ⟨t, ht⟩ := hEx
  have h1 := hE r (hmem.mpr (L.r_fix hJ))
  rw [ht, map_add, map_smul, map_smul, hx, L.act_a, add_right_inj, smul_smul] at h1
  have h2 : t * (Complex.exp (2 * Real.pi * Complex.I * A) - 1) = 0 := by
    have h3 : (t * Complex.exp (2 * Real.pi * Complex.I * A) - t) • a = 0 := by rw [sub_smul, h1, sub_self]
    have := (smul_eq_zero.mp h3).resolve_right ha0
    rw [mul_sub, mul_one]; exact this
  have h3 : t = 0 := (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr L.zeta_ne)
  rw [h3, zero_smul, add_zero] at ht
  intro g hg
  have h4 := hE g (hmem.mpr hg)
  rw [ht, map_smul] at h4
  exact smul_right_injective _ hS h4

/-- **the order of the determinant of the basic fields is at most `A`** -/
theorem T_order : (fun u => ρ u ^ A) =O[l] fun u => (D.Tm (C *ᵥ ξ u)).det := by
  classical
  have hlow := L.k1_lower hJ
  set a := C *ᵥ Pi.single k1 1 with ha
  set y0 := C *ᵥ ξ0 with hy0
  have hCu := L.hC
  have hcol : ∀ k, ∃ b : σ → ℂ, k ≠ k1 → D.Tm y0 *ᵥ b = C *ᵥ Pi.single k 1 := by
    intro k
    by_cases hk : k = k1
    · exact ⟨0, fun h => absurd hk h⟩
    · obtain ⟨b, hb⟩ := D.field_span y0 (C *ᵥ Pi.single k 1) (L.fix_Fx hJ (by
        rw [L.act_col]; congr 1; funext i
        split_ifs with hi
        · subst hi; rw [Pi.single_eq_of_ne (Ne.symm hk), mul_zero]
        · rfl))
      exact ⟨b, fun _ => hb⟩
  choose b hb using hcol
  obtain ⟨κ, hκ1, hκ0⟩ := NCBez.interp (Finset.univ.image fun w => D.act w y0) y0 (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, D.act_one y0⟩)
  let ℓ : MvPolynomial σ ℂ := ∑ s, MvPolynomial.C (C⁻¹ k1 s) * X s
  have hℓ : ∀ x, eval x ℓ = (C⁻¹ *ᵥ x) k1 := fun x => by simp [ℓ, mulVec, dotProduct]
  have hℓC : ∀ x, eval (C *ᵥ x) ℓ = x k1 := fun x => by rw [hℓ, mulVec_mulVec, nonsing_inv_mul _ hCu, one_mulVec]
  obtain ⟨φ, hφ⟩ := D.field_avg (κ ^ 2 * ℓ) a
  let S := Finset.univ.filter fun w : W => D.act w y0 = y0
  have hS : (S.card : ℂ) ≠ 0 := by
    have : 0 < S.card := Finset.card_pos.mpr ⟨1, by simp [S, D.act_one]⟩
    exact_mod_cast this.ne'
  have hℓa : eval a ℓ = 1 := by rw [ha, hℓC, Pi.single_eq_same]
  have hℓadd : ∀ x (t : ℂ), eval (x + t • a) ℓ = eval x ℓ + t := fun x t => by
    rw [hℓ, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, ← hℓ, ← hℓ, hℓa, smul_eq_mul, mul_one]
  have hchar : ∀ g, D.act g y0 = y0 → ∀ x, eval (D.act g⁻¹ x) ℓ • D.act g a = eval x ℓ • a := by
    intro g hg x
    obtain ⟨t, ht⟩ := L.stab_move hJ hg a
    set z := D.act g⁻¹ x with hz
    have hx : x = D.act g z := (D.act_act_inv g x).symm
    have h1 : D.act g (z - eval z ℓ • a) = z - eval z ℓ • a := by
      refine L.fix_Fx hJ ?_ g hg
      have h2 : z - eval z ℓ • a = C *ᵥ (fun k => if k = k1 then 0 else (C⁻¹ *ᵥ z) k) := by
        have h3 : z = C *ᵥ (C⁻¹ *ᵥ z) := by rw [mulVec_mulVec, mul_nonsing_inv _ hCu, one_mulVec]
        conv_lhs => rw [h3]
        rw [hℓC, ha, ← mulVec_smul, ← mulVec_sub]; congr 1; funext k
        by_cases hk : k = k1
        · subst hk; simp
        · simp [hk]
      rw [h2, L.act_col]; congr 1; funext k; split_ifs <;> simp
    have h4 : x = (z - eval z ℓ • a) + eval z ℓ • D.act g a := by
      rw [hx]; conv_lhs => rw [show z = (z - eval z ℓ • a) + eval z ℓ • a by abel]
      rw [map_add, h1, map_smul]
    have h5 : x = z + (eval z ℓ * t) • a := by
      rw [h4, ht, smul_add, smul_smul]; abel
    have h6 : eval x ℓ = eval z ℓ + eval z ℓ * t := by rw [h5, hℓadd]
    rw [h6, ht, smul_add, smul_smul, add_smul]
  have hev : ∀ f : MvPolynomial σ ℂ, Tendsto (fun u => eval (C *ᵥ ξ u) f) l (𝓝 (eval y0 f)) := fun f =>
    ((MvPolynomial.continuous_eval f).tendsto _).comp L.tends'
  have hwe : ∀ (w : W) (f : MvPolynomial σ ℂ) x, eval (D.act w x) f = eval x (sub (D.R w) f) := fun w f x => by rw [eval_sub]; rfl
  have hξ0 : ∀ᶠ u in l, ξ u k1 ≠ 0 := by
    have h3 : ∀ᶠ u in l, ρ u ∈ Set.Ioi (0 : ℝ) := L.hρ.eventually self_mem_nhdsWithin
    obtain ⟨K, hK⟩ := hlow.bound
    filter_upwards [h3, hK] with u hu h4 h5
    rw [h5, norm_zero, mul_zero, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hu) _)] at h4
    exact absurd (Real.rpow_pos_of_pos hu A) (not_lt.mpr h4)
  have hF : Tendsto (fun u => (ξ u k1)⁻¹ • (D.Tm (C *ᵥ ξ u) *ᵥ fun j => eval (D.P (C *ᵥ ξ u)) (φ j))) l (𝓝 ((S.card : ℂ) • a)) := by
    have h1 : ∀ w : W, Tendsto (fun u => (ξ u k1)⁻¹ • eval (D.act w⁻¹ (C *ᵥ ξ u)) (κ ^ 2 * ℓ) • D.act w a) l (𝓝 (if D.act w y0 = y0 then a else 0)) := by
      intro w
      split_ifs with hw
      · have hwi : D.act w⁻¹ y0 = y0 := by conv_lhs => rw [← hw]
                                           exact D.act_inv_act _ _
        have h2 : Tendsto (fun u => eval (D.act w⁻¹ (C *ᵥ ξ u)) κ ^ 2 • a) l (𝓝 ((1 : ℂ) ^ 2 • a)) := by
          refine Tendsto.smul_const (Tendsto.pow ?_ 2) a
          have := hev (sub (D.R w⁻¹) κ)
          rw [← hwe, hwi, hκ1] at this
          exact this.congr fun u => (hwe _ _ _).symm
        rw [one_pow, one_smul] at h2
        refine h2.congr' ?_
        filter_upwards [hξ0] with u hu
        rw [map_mul, map_pow, mul_smul, hchar w hw, hℓC, smul_smul, smul_smul]
        congr 1; field_simp
      · have hwi : D.act w⁻¹ y0 ≠ y0 := fun h => hw (by conv_lhs => rw [← h]
                                                        exact D.act_act_inv _ _)
        have hk0 : eval (D.act w⁻¹ y0) κ = 0 := hκ0 _ (Finset.mem_image.mpr ⟨w⁻¹, Finset.mem_univ _, rfl⟩) hwi
        have h2 : (fun u => eval (D.act w⁻¹ (C *ᵥ ξ u)) κ) =O[l] fun u => ρ u ^ A := by
          have := L.poly_lip (sub (D.R w⁻¹) κ)
          refine this.congr_left fun u => ?_
          rw [← hwe, ← hwe, hk0, sub_zero]
        have h3 : (fun u => eval (D.act w⁻¹ (C *ᵥ ξ u)) ℓ) =O[l] fun _ => (1 : ℝ) := by
          have := (hev (sub (D.R w⁻¹) ℓ)).isBigO_one ℝ
          exact this.congr_left fun u => (hwe _ _ _).symm
        have h4 : (fun u => (ξ u k1)⁻¹ * eval (D.act w⁻¹ (C *ᵥ ξ u)) (κ ^ 2 * ℓ)) =O[l] fun u => ρ u ^ A := by
          have h5 : (fun u => eval (D.act w⁻¹ (C *ᵥ ξ u)) (κ ^ 2 * ℓ)) =O[l] fun u => ξ u k1 * ((ρ u ^ A : ℝ) : ℂ) := by
            have h6 := (h2.mul h2).mul h3
            have h7 : (fun u => ρ u ^ A * ρ u ^ A * 1) =O[l] fun u => ξ u k1 * ((ρ u ^ A : ℝ) : ℂ) := by
              have h9 : (fun u => ρ u ^ A) =O[l] fun u => ((ρ u ^ A : ℝ) : ℂ) := IsBigO.of_bound 1 (Eventually.of_forall fun u => by simp)
              exact (hlow.mul h9).congr_left fun u => (mul_one _).symm
            exact (h6.congr_left fun u => by rw [map_mul, map_pow, pow_two]).trans h7
          obtain ⟨K, hK⟩ := h5.bound
          refine IsBigO.of_bound K ?_
          filter_upwards [hK, hξ0] with u hu1 hu2
          rw [norm_mul, norm_inv]
          rw [norm_mul, Complex.norm_real] at hu1
          have : 0 < ‖ξ u k1‖ := norm_pos_iff.mpr hu2
          rw [inv_mul_le_iff₀ this]; linarith
        have h5 := (h4.trans_tendsto L.rA).smul_const (D.act w a)
        rw [zero_smul] at h5
        exact h5.congr fun u => mul_smul _ _ _
    have h2 := tendsto_finsetSum Finset.univ fun w _ => h1 w
    have h3 : ∑ w : W, (if D.act w y0 = y0 then a else 0) = (S.card : ℂ) • a := by
      rw [← Finset.sum_filter, Finset.sum_const, Nat.cast_smul_eq_nsmul]
    rw [h3] at h2
    refine h2.congr fun u => ?_
    rw [hφ, Finset.smul_sum]
  let Z : ι → Matrix σ σ ℂ := fun u => Matrix.of fun i k => if k = k1 then ((ξ u k1)⁻¹ • (D.Tm (C *ᵥ ξ u) *ᵥ fun j => eval (D.P (C *ᵥ ξ u)) (φ j))) i else (D.Tm (C *ᵥ ξ u) *ᵥ b k) i
  let A' : ι → Matrix σ σ ℂ := fun u => Matrix.of fun j k => if k = k1 then eval (D.P (C *ᵥ ξ u)) (φ j) else b k j
  have hTlim : ∀ i j, Tendsto (fun u => D.Tm (C *ᵥ ξ u) i j) l (𝓝 (D.Tm y0 i j)) := fun i j => hev (D.q j i)
  have hZ : Tendsto (fun u => (Z u).det) l (𝓝 ((C * diagonal (fun k => if k = k1 then (S.card : ℂ) else 1)).det)) := by
    refine (continuous_id.matrix_det.tendsto _).comp (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => ?_)
    rw [mul_diagonal]
    by_cases hk : k = k1
    · subst hk
      have h1 := (tendsto_pi_nhds.mp hF) i
      simp only [Z, Matrix.of_apply, if_true, id]
      have h2 : ((S.card : ℂ) • a) i = C i k * (S.card : ℂ) := by simp [ha, mul_comm]
      rwa [h2] at h1
    · have h1 : Tendsto (fun u => (D.Tm (C *ᵥ ξ u) *ᵥ b k) i) l (𝓝 ((D.Tm y0 *ᵥ b k) i)) :=
        tendsto_finsetSum _ fun j _ => (hTlim i j).mul_const _
      rw [hb k hk] at h1
      simp only [Z, Matrix.of_apply, if_neg hk, id, mul_one]
      simpa using h1
  have hZ0 : (C * diagonal (fun k => if k = k1 then (S.card : ℂ) else 1)).det ≠ 0 := by
    rw [det_mul, det_diagonal]
    refine mul_ne_zero hCu.ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => ?_)
    split_ifs
    · exact hS
    · exact one_ne_zero
  have hZA : ∀ u, (Z u).det = (ξ u k1)⁻¹ * ((D.Tm (C *ᵥ ξ u)).det * (A' u).det) := by
    intro u
    rw [← det_mul]
    have h1 : Z u = (D.Tm (C *ᵥ ξ u) * A' u) * diagonal (fun k => if k = k1 then (ξ u k1)⁻¹ else 1) := by
      ext i k
      rw [mul_diagonal]
      by_cases hk : k = k1
      · simp only [Z, A', Matrix.of_apply, hk, if_true, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, mulVec, dotProduct]; ring
      · simp only [Z, A', Matrix.of_apply, if_neg hk, Matrix.mul_apply, mulVec, dotProduct, mul_one]
    rw [h1, det_mul _ (diagonal _), det_diagonal, Finset.prod_ite_eq' Finset.univ k1, if_pos (Finset.mem_univ _), mul_comm]
  have hA' : (fun u => (A' u).det) =O[l] fun _ => (1 : ℝ) := by
    have h1 := det_bigO (M := A') (l := l) (g := fun _ _ => 1) (fun j k => by
      by_cases hk : k = k1
      · simp only [A', Matrix.of_apply, hk, if_true]
        have h2 : Tendsto (fun u => eval (D.P (C *ᵥ ξ u)) (φ j)) l (𝓝 (eval (D.P y0) (φ j))) :=
          ((MvPolynomial.continuous_eval (φ j)).tendsto _).comp (tendsto_pi_nhds.mpr fun i => hev (D.p i))
        exact h2.isBigO_one ℝ
      · simp only [A', Matrix.of_apply, if_neg hk]
        exact isBigO_const_const _ one_ne_zero _)
    simpa using h1
  have hone : (fun _ => (1 : ℝ)) =O[l] fun u => (Z u).det := by
    have := hZ.isBigO_one ℝ
    exact (hZ.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hZ0)))).mono (fun u hu => hu) |> fun h => by
      refine IsBigO.of_bound (2 / ‖(C * diagonal (fun k => if k = k1 then (S.card : ℂ) else 1)).det‖) ?_
      filter_upwards [h] with u hu
      have h0 : 0 < ‖(C * diagonal (fun k => if k = k1 then (S.card : ℂ) else 1)).det‖ := norm_pos_iff.mpr hZ0
      rw [norm_one, div_mul_eq_mul_div, le_div_iff₀ h0]; linarith
  have hξ1 : (fun u => ξ u k1) =O[l] fun u => (D.Tm (C *ᵥ ξ u)).det := by
    have honeC : (fun _ : ι => (1 : ℂ)) =O[l] fun u => (Z u).det := (isBigO_const_const (1 : ℂ) (one_ne_zero (α := ℝ)) l).trans hone
    have hAC : (fun u => (A' u).det) =O[l] fun _ => (1 : ℂ) := hA'.trans (isBigO_const_const (1 : ℝ) (one_ne_zero (α := ℂ)) l)
    have h1 := (isBigO_refl (fun u => ξ u k1) l).mul honeC
    have h2 : (fun u => ξ u k1 * (Z u).det) =ᶠ[l] fun u => (D.Tm (C *ᵥ ξ u)).det * (A' u).det := by
      filter_upwards [hξ0] with u hu
      rw [hZA]; field_simp
    have h3 := (isBigO_refl (fun u => (D.Tm (C *ᵥ ξ u)).det) l).mul hAC
    simp only [mul_one] at h1 h3
    exact h1.trans (h2.isBigO.trans h3)
  exact hlow.trans hξ1

end Loc

end QDat

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace QDat

open Rp

variable {W : Type} [Group W] [Fintype W] (D : QDat σ W)

theorem P_zero : D.P 0 = 0 := by
  funext j
  have := D.P_smul 0 0 j
  rw [smul_zero, zero_pow (by have := D.d_ge j; omega), zero_mul] at this
  exact this

/-- the angles of `c` -/
noncomputable def tc (j : σ) : ℝ := (D.h + 1 - D.d j) / D.h

theorem hpos : (0 : ℝ) < D.h := by have := D.h_ge; exact_mod_cast (by omega : 0 < D.h)

theorem tc_pos (j : σ) : 0 < D.tc j := by
  have h1 : (D.d j : ℝ) ≤ D.h := by exact_mod_cast D.d_le j
  exact div_pos (by linarith) D.hpos

theorem htc (j : σ) : 0 ≤ D.tc j ∧ D.tc j < 1 := by
  refine ⟨(D.tc_pos j).le, ?_⟩
  have h1 : (2 : ℝ) ≤ D.d j := by exact_mod_cast D.d_ge j
  rw [tc, div_lt_one D.hpos]; linarith

theorem hCJ : IsUnit ((D.J D.v)⁻¹).det := by
  rw [det_nonsing_inv]; exact ((isUnit_iff_ne_zero.mpr (D.det_J_ne_zero D.v D.v_reg))).ringInverse

theorem hJu : IsUnit (D.J D.v).det := isUnit_iff_ne_zero.mpr (D.det_J_ne_zero D.v D.v_reg)

theorem zeta_tc (j : σ) : Complex.exp (2 * Real.pi * Complex.I / D.h) ^ (D.d j - 1) * Complex.exp (2 * Real.pi * Complex.I * D.tc j) = 1 := by
  have h0 : (D.h : ℂ) ≠ 0 := by have := D.h_ge; exact_mod_cast (by omega : D.h ≠ 0)
  have h2 := D.d_ge j
  rw [← Complex.exp_nat_mul, ← Complex.exp_add, tc, Nat.cast_sub (by omega)]
  rw [show ((D.d j : ℂ) - (1 : ℕ)) * (2 * Real.pi * Complex.I / D.h) + 2 * Real.pi * Complex.I * (((D.h + 1 - D.d j : ℝ) / D.h : ℝ) : ℂ) = 2 * Real.pi * Complex.I by
    push_cast; field_simp; ring]
  exact Complex.exp_two_pi_mul_I

/-- the eigenvectors of `c` from the Jacobian at `v` -/
theorem hsJ : D.R D.c * (D.J D.v)⁻¹ = (D.J D.v)⁻¹ * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * D.tc k)) := by
  set Z : Matrix σ σ ℂ := diagonal fun k => Complex.exp (2 * Real.pi * Complex.I / D.h) ^ (D.d k - 1) with hZ
  set T : Matrix σ σ ℂ := diagonal fun k => Complex.exp (2 * Real.pi * Complex.I * D.tc k)
  have h1 : Z * D.J D.v * D.R D.c = D.J D.v := by
    have h2 := D.J_act D.c D.v
    have h3 : D.act D.c D.v = Complex.exp (2 * Real.pi * Complex.I / D.h) • D.v := D.cv
    rw [h3] at h2
    have h4 : D.J (Complex.exp (2 * Real.pi * Complex.I / D.h) • D.v) = Z * D.J D.v := by
      ext j s; rw [J_smul, diagonal_mul]
    rw [← h4, h2]
  have hZT : T * Z = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext k; rw [mul_comm]; exact D.zeta_tc k
  have h2 : D.J D.v * D.R D.c = T * D.J D.v := by
    conv_rhs => rw [← h1]
    rw [Matrix.mul_assoc Z, ← Matrix.mul_assoc T, hZT, Matrix.one_mul]
  calc D.R D.c * (D.J D.v)⁻¹ = (D.J D.v)⁻¹ * (D.J D.v * D.R D.c) * (D.J D.v)⁻¹ := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ D.hJu, Matrix.one_mul]
    _ = _ := by rw [h2, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ D.hJu, Matrix.mul_one]

theorem c_fix (x : σ → ℂ) (hx : D.act D.c x = x) : x = 0 := by
  have h0 : x = (D.J D.v)⁻¹ *ᵥ (D.J D.v *ᵥ x) := by rw [mulVec_mulVec, nonsing_inv_mul _ D.hJu, one_mulVec]
  set y := D.J D.v *ᵥ x with hy
  have h1 : (D.J D.v)⁻¹ *ᵥ (fun k => Complex.exp (2 * Real.pi * Complex.I * D.tc k) * y k) = (D.J D.v)⁻¹ *ᵥ y := by
    rw [← h0]; conv_rhs => rw [← hx, h0]
    rw [act_apply, mulVec_mulVec, D.hsJ, ← mulVec_mulVec]; congr 1; funext k; rw [mulVec_diagonal]
  have h2 := congrArg (fun z => D.J D.v *ᵥ z) h1
  simp only [mulVec_mulVec, mul_nonsing_inv _ D.hJu, one_mulVec] at h2
  rw [h0]
  have h3 : y = 0 := by
    funext k
    have h4 := congrFun h2 k
    have h5 : Complex.exp (2 * Real.pi * Complex.I * D.tc k) ≠ 1 := by
      intro h
      rw [Complex.exp_eq_one_iff] at h
      obtain ⟨n, hn⟩ := h
      have h6 : ((D.tc k : ℂ)) * (2 * Real.pi * Complex.I) = n * (2 * Real.pi * Complex.I) := by rw [← hn]; ring
      have h7 : D.tc k = n := by exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero h6
      have h8 := D.tc_pos k; have h9 := (D.htc k).2
      rw [h7] at h8 h9
      have h8 : (0 : ℤ) < n := by exact_mod_cast h8
      have h9 : n < (1 : ℤ) := by exact_mod_cast h9
      omega
    have h6 : (Complex.exp (2 * Real.pi * Complex.I * D.tc k) - 1) * y k = 0 := by linear_combination h4
    exact (mul_eq_zero.mp h6).resolve_left (sub_ne_zero.mpr h5)
  rw [h3, mulVec_zero]

theorem cod_c : D.cod D.c = Fintype.card σ := by
  have : D.fixS D.c = ⊥ := by rw [eq_bot_iff]; intro x hx; exact D.c_fix x (D.mem_fixS.mp hx)
  rw [cod, this, finrank_bot, Nat.sub_zero]

theorem hccJ : (D.cod D.c : ℝ) = ∑ k, if D.tc k = 0 then 0 else 1 := by
  rw [cod_c]
  have : ∀ k, (if D.tc k = 0 then (0 : ℝ) else 1) = 1 := fun k => if_neg (D.tc_pos k).ne'
  simp [this]

/-- the exponents at infinity, with the regular eigenvector as the only growing column -/
theorem specInf [Nonempty σ] : ∃ (C : Matrix σ σ ℂ) (b : σ → ℝ) (k0 : σ), IsUnit C.det ∧
    D.R D.c * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * b k)) ∧ ∑ k, b k = ∑ k, D.tc k - (Fintype.card σ - 1) ∧
    b k0 = 1 / D.h ∧ (∀ k, k ≠ k0 → b k < 0) ∧ (fun i => C i k0) = D.v := by
  classical
  have hv0 : ∃ k, (D.J D.v *ᵥ D.v) k ≠ 0 := by
    by_contra h; push Not at h
    have h1 : D.v = 0 := D.c_fix D.v (by
      have h2 : D.v = (D.J D.v)⁻¹ *ᵥ (D.J D.v *ᵥ D.v) := by rw [mulVec_mulVec, nonsing_inv_mul _ D.hJu, one_mulVec]
      rw [show D.J D.v *ᵥ D.v = 0 from funext h, mulVec_zero] at h2
      rw [h2, map_zero])
    have h2 : D.c = 1 := D.v_reg D.c (by rw [h1, mulVec_zero])
    have h3 := D.cod_c
    rw [h2, cod_one] at h3
    exact Fintype.card_ne_zero h3.symm
  obtain ⟨k0, hk0⟩ := hv0
  have hd0 : D.d k0 = D.h := by
    by_contra hne
    apply hk0
    have h1 := NCL.Dat.euler_eval (D.hom k0) D.v
    have h2 : (D.J D.v *ᵥ D.v) k0 = D.d k0 * D.P D.v k0 := by
      rw [show D.P D.v k0 = eval D.v (D.p k0) from rfl, ← h1, dotProduct_comm]; rfl
    rw [h2, D.P_v k0 hne, mul_zero]
  set C := ((D.J D.v)⁻¹).updateCol k0 D.v with hC
  have ht0 : D.tc k0 = 1 / D.h := by rw [tc, hd0]; congr 1; ring
  refine ⟨C, fun k => if k = k0 then D.tc k else D.tc k - 1, k0, ?_, ?_, ?_, by simp [ht0], fun k hk => ?_, funext fun i => updateCol_self⟩
  · have h1 : C.det = (D.J D.v *ᵥ D.v) k0 * ((D.J D.v)⁻¹).det := by
      have h2 := congrFun (Matrix.cramer_eq_adjugate_mulVec (D.J D.v)⁻¹ D.v) k0
      rw [Matrix.cramer_apply] at h2
      rw [hC, h2]
      have h3 : D.J D.v = ((D.J D.v)⁻¹.det)⁻¹ • (D.J D.v)⁻¹.adjugate := by
        conv_lhs => rw [← nonsing_inv_nonsing_inv _ D.hJu, Matrix.inv_def (D.J D.v)⁻¹, Ring.inverse_eq_inv']
      have h4 : (D.J D.v *ᵥ D.v) k0 = ((D.J D.v)⁻¹.det)⁻¹ * ((D.J D.v)⁻¹.adjugate *ᵥ D.v) k0 := by
        rw [← smul_eq_mul, ← Pi.smul_apply, ← smul_mulVec, ← h3]
      have := D.hCJ.ne_zero
      rw [h4]; field_simp
    rw [h1]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero hk0 D.hCJ.ne_zero)
  · have h1 : (fun k => Complex.exp (2 * Real.pi * Complex.I * ((if k = k0 then D.tc k else D.tc k - 1 : ℝ) : ℂ))) = fun k => Complex.exp (2 * Real.pi * Complex.I * D.tc k) := by
      funext k
      split_ifs
      · rfl
      · push_cast; rw [mul_sub, Complex.exp_sub, mul_one, Complex.exp_two_pi_mul_I, div_one]
    rw [h1]
    ext i k
    rw [mul_diagonal]
    by_cases hk : k = k0
    · subst hk
      have h2 : (D.R D.c * C) i k = (D.act D.c D.v) i := by
        rw [Matrix.mul_apply, act_apply]; exact Finset.sum_congr rfl fun j _ => by rw [hC, updateCol_self]
      have h3 : D.act D.c D.v = Complex.exp (2 * Real.pi * Complex.I / D.h) • D.v := D.cv
      rw [h2, h3, hC, updateCol_self, ht0, Pi.smul_apply, smul_eq_mul, mul_comm]
      congr 2; push_cast; ring
    · have h2 : (D.R D.c * C) i k = (D.R D.c * (D.J D.v)⁻¹) i k := by
        rw [Matrix.mul_apply, Matrix.mul_apply]; exact Finset.sum_congr rfl fun j _ => by rw [hC, updateCol_ne hk]
      rw [h2, D.hsJ, mul_diagonal, hC, updateCol_ne hk]
  · have h3 : ∀ k, (if k = k0 then D.tc k else D.tc k - 1) = D.tc k - 1 + if k = k0 then 1 else 0 := fun k => by split_ifs <;> ring
    simp only [h3]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ k0]
    simp; linarith
  · simp only [if_neg hk]; linarith [(D.htc k).2]

variable {D} {M : ℕ} {a : ℤ → W}

/-- the section for a label with additive codimensions and without a puncture at 0 -/
theorem sec [Nonempty σ] (hBG : BGSplit) (hM : 1 ≤ M) (ha : ∀ j, a (j + M) = D.c * a j * D.c⁻¹) (h1a : pr a M * D.c = 1)
    (hlen : ∑ i ∈ Finset.range M, D.cod (a (i + 1)) = Fintype.card σ) :
    ∃ (f0 : ℂ → σ → ℂ) (q : σ → ℂ) (α : ℂ) (Ce : ℕ → Matrix σ σ ℂ) (te : ℕ → σ → ℝ), α ≠ 0 ∧
      (∀ w, Complex.exp w ^ M ≠ 1 → D.P (f0 w) = q + Complex.exp w • D.P (α • D.v)) ∧
      (∀ j, IsUnit (Ce j).det) ∧ (∀ j k, 0 ≤ te j k ∧ te j k < 1) ∧
      (∀ j : ℕ, D.R (a j)⁻¹ * Ce j = Ce j * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * te j k))) ∧
      (∀ j : ℕ, (D.cod (a j)⁻¹ : ℝ) = ∑ k, if te j k = 0 then 0 else 1) ∧
      ∑ k, D.tc k = ∑ j ∈ Finset.range M, ∑ k, te j k ∧
      ∀ i < M, ∃ φ : σ → ℂ → ℂ, (∀ k, AnalyticAt ℂ (φ k) (Complex.exp ⟨0, st M i⟩)) ∧
        ∀ u ∈ hs' M i, f0 u = Ce i *ᵥ fun k => Complex.exp (te i k * Complex.log (u - ⟨0, st M i⟩)) * φ k (Complex.exp u) := by
  classical
  obtain ⟨C0, t0, hC0, ht0, hs0, hc0⟩ := D.spec (pr a M * D.c)
  choose Ce te hCe hte hse hce using fun j : ℕ => D.spec (a j)⁻¹
  obtain ⟨Cc, b, k0, hCc, hsc, hb, hb0, hbn, hβ⟩ := D.specInf
  have hang := ang_eq hBG hM ha hC0 ht0 hs0 hc0 hCe hte hse hce D.hCJ D.htc D.hsJ D.hccJ D.cod_c (by rw [h1a, cod_one, zero_add]; exact hlen)
  have ht00 : ∀ k, t0 k = 0 := by
    intro k
    rw [h1a, cod_one, Nat.cast_zero] at hc0
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by split_ifs <;> norm_num)).mp hc0.symm k (Finset.mem_univ _)
    by_contra h; rw [if_neg h] at h1; exact one_ne_zero h1
  obtain ⟨e, φ0, φe, H, Y, y1, y2, y3, y4, y5, y6, y7, y8⟩ := glue hBG hM ha hC0 hs0 hCe hse hCc hsc
  have hh : (2 : ℝ) ≤ D.h := by exact_mod_cast D.h_ge
  have hh0 : (D.h : ℂ) ≠ 0 := by exact_mod_cast (by have := D.h_ge; omega : D.h ≠ 0)
  obtain ⟨l0, hl0⟩ := ang_nat hC0 (fun k => (ht0 k).1) hs0
  choose l hl using fun j => ang_nat (hCe j) (fun k => (hte j k).1) (hse j)
  have hdeg0 := deg hM (fun g => D.R_det_pow g) hC0 hCe hCc hl0 hl y1 y2 y3 y4 y5 y6 y7 y8
  have hmW : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  rw [← hl0, Finset.sum_congr rfl fun j _ => (hl j).symm, ← Finset.mul_sum, ← mul_add] at hdeg0
  have hdeg1 := le_of_mul_le_mul_left hdeg0 hmW
  have hdeg : ∑ k, e k ≤ Fintype.card σ - 1 := by
    have : (∑ k, (e k : ℝ)) ≤ Fintype.card σ - 1 := by linarith
    exact_mod_cast this
  obtain ⟨m, hm⟩ : ∃ m, e m ≤ 0 := by
    by_contra h; push Not at h
    have : (Fintype.card σ : ℤ) ≤ ∑ k, e k := by
      calc (Fintype.card σ : ℤ) = ∑ _k : σ, (1 : ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun k _ => h k
    omega
  let f0 : ℂ → σ → ℂ := fun w i => Y w i m
  have hf0 : D.Web M a f0 := Web.of hM y1 y3 m
  have hne0 : ∀ w, f0 w ≠ 0 := fun w h => (y2 w).ne_zero (Matrix.det_eq_zero_of_column_eq_zero m fun i => congrFun h i)
  let gI : ℂ → σ → ℂ := fun w k => Complex.exp (b k * w) * (H (Complex.exp (-w)) k m * Complex.exp (e m * w))
  have hfI : ∀ w : ℂ, 0 < w.re → f0 w = Cc *ᵥ gI w := by
    intro w hw
    simp only [f0]
    rw [y8 w hw, PhI, Matrix.mul_assoc, colmul]
    simp only [mul_diagonal]; rfl
  let xI : σ → ℂ := fun k => if k = k0 ∧ e m = 0 then H 0 k m else 0
  have hH : ∀ k, Tendsto (fun w : ℂ => H (Complex.exp (-w)) k m) (comap Complex.re atTop) (𝓝 (H 0 k m)) := fun k =>
    ((y6 k m).continuousAt.tendsto).comp eln
  have hem : (e m : ℝ) ≤ 0 := by exact_mod_cast hm
  have hlimI : Tendsto (fun w => Complex.exp (-(w / D.h)) • f0 w) (comap Complex.re atTop) (𝓝 (Cc *ᵥ xI)) := by
    have h1 : Tendsto (fun w => fun k => Complex.exp (((b k - 1 / D.h + e m : ℝ) : ℂ) * w) * H (Complex.exp (-w)) k m) (comap Complex.re atTop) (𝓝 xI) := by
      rw [tendsto_pi_nhds]; intro k
      by_cases h : k = k0 ∧ e m = 0
      · simp only [xI, if_pos h]
        refine (hH k).congr fun w => ?_
        rw [h.1, hb0, h.2]; simp
      · simp only [xI, if_neg h]
        have hneg : b k - 1 / D.h + e m < 0 := by
          have hp : (0 : ℝ) < 1 / D.h := by positivity
          by_cases hk : k = k0
          · have : e m ≠ 0 := fun h' => h ⟨hk, h'⟩
            have h2 : (e m : ℝ) < 0 := lt_of_le_of_ne hem (by exact_mod_cast this)
            rw [hk, hb0]; linarith
          · linarith [hbn k hk]
        simpa using (el hneg).mul (hH k)
    have hcts : Continuous fun x : σ → ℂ => Cc *ᵥ x := by fun_prop
    refine ((hcts.tendsto xI).comp h1).congr' ?_
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with w hw
    rw [hfI w hw, ← mulVec_smul]
    simp only [Function.comp]
    congr 1; funext k
    simp only [gI, Pi.smul_apply, smul_eq_mul]
    rw [show ((b k - 1 / D.h + e m : ℝ) : ℂ) * w = -(w / D.h) + b k * w + e m * w by push_cast; ring, Complex.exp_add, Complex.exp_add]; ring
  let γ : σ → ℂ := fun j => if D.d j = D.h then D.P (Cc *ᵥ xI) j else 0
  have key : ∀ j, ∃ q : ℂ, ∀ w, Complex.exp w ^ M ≠ 1 → eval (f0 w) (D.p j) = q + γ j * Complex.exp w := by
    intro j
    have hper : ∀ w, eval (f0 (w + 2 * Real.pi * Complex.I)) (D.p j) = eval (f0 w) (D.p j) := fun w => by rw [hf0.per]; exact D.inv_p j _ _
    obtain ⟨Φ, h1, h2⟩ := desc hM (G := fun w => eval (f0 w) (D.p j)) (hf0.inv_diff hM (D.p j) (D.inv_p j)) hper (by
      intro z0 hz0
      rcases hz0 with rfl | hz0
      · obtain ⟨B, hB⟩ := colbd y4.1 m
        obtain ⟨K, hK⟩ := pbd (D.p j) C0 B
        refine ⟨K, ?_⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds hB, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with z hz1 hz2 w hw
        have hz3 : ‖Complex.exp w‖ < 1 := by rw [hw]; simpa using hz2
        have h3 : f0 w = D.act (lam a (fl M w.im))⁻¹ (C0 *ᵥ fun k => Complex.exp (t0 k * w) * φ0 z k m) := by
          rw [← colmul, ← hw]
          simp only [f0]; rw [y4.2.2 w hz3, Ph0, Matrix.mul_assoc]; rfl
        rw [h3, D.inv_p]
        refine hK _ (hz1 _ fun k => ?_)
        rw [Complex.norm_exp] at hz3 ⊢
        have h5 : w.re < 0 := Real.exp_lt_one_iff.mp hz3
        have h6 : (t0 k * w : ℂ).re = t0 k * w.re := by simp
        rw [h6]; exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (ht0 k).1 h5.le)
      · obtain ⟨i, hi, rfl⟩ := root_cases hM hz0
        set w1 : ℂ := ⟨0, st M i⟩ with hw1
        obtain ⟨B, hB⟩ := colbd (y5 i hi).1 m
        obtain ⟨K, hK⟩ := pbd (D.p j) (Ce i) B
        refine bd_root hper w1 (C := K) ?_
        have h4 : hs' M i ∈ 𝓝 w1 := (strip_open _ _).mem_nhds ⟨by change _ < st M i; linarith [(piM hM).1], by change st M i < _; linarith [(piM hM).1]⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Complex.continuous_exp.continuousAt.eventually hB), mem_nhdsWithin_of_mem_nhds h4,
          mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds w1 one_pos)] with u hu1 hu2 hu3
        have h3 : f0 u = Ce i *ᵥ fun k => Complex.exp (te i k * Complex.log (u - w1)) * φe i (Complex.exp u) k m := by
          rw [← colmul]
          simp only [f0]; rw [(y5 i hi).2.2 u hu2, PhE]
        rw [h3]
        refine hK _ (hu1 _ fun k => ?_)
        rw [Complex.norm_exp]
        have h6 : (te i k * Complex.log (u - w1) : ℂ).re = te i k * Real.log ‖u - w1‖ := by simp [Complex.log_re]
        rw [h6]
        refine Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (hte i k).1 (Real.log_nonpos (norm_nonneg _) ?_))
        rw [Metric.mem_ball, dist_eq_norm] at hu3; exact hu3.le)
    have h3 : Tendsto (fun w => (Complex.exp w)⁻¹ * eval (f0 w) (D.p j)) (comap Complex.re atTop) (𝓝 (γ j)) := by
      have h4 : Tendsto (fun w => eval (Complex.exp (-(w / D.h)) • f0 w) (D.p j)) (comap Complex.re atTop) (𝓝 (D.P (Cc *ᵥ xI) j)) :=
        ((MvPolynomial.continuous_eval (D.p j)).tendsto _).comp hlimI
      have h5 : ∀ w, (Complex.exp w)⁻¹ * eval (f0 w) (D.p j) = Complex.exp ((((D.d j : ℝ) / D.h - 1 : ℝ) : ℂ) * w) * eval (Complex.exp (-(w / D.h)) • f0 w) (D.p j) := by
        intro w
        rw [hom_eval (D.hom j), ← mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_neg]
        congr 2; push_cast; ring
      simp only [h5]
      by_cases hj : D.d j = D.h
      · simp only [γ, if_pos hj]
        have : ((D.d j : ℝ) / D.h - 1) = 0 := by rw [hj, div_self (by linarith), sub_self]
        simpa [this] using h4
      · simp only [γ, if_neg hj]
        have hneg : (D.d j : ℝ) / D.h - 1 < 0 := by
          have : (D.d j : ℝ) < D.h := by exact_mod_cast lt_of_le_of_ne (D.d_le j) hj
          rw [sub_neg, div_lt_one (by linarith)]; exact this
        simpa using (el hneg).mul h4
    refine ⟨Φ 0, fun w hw => ?_⟩
    have h4 := entire_affine h1 (desc_lim hM (G := fun w => (Complex.exp w)⁻¹ * eval (f0 w) (D.p j)) (Φ := fun z => z⁻¹ * Φ z) (fun w hw => by rw [h2 w hw]) h3) (Complex.exp w)
    rw [← h2 w hw]; exact h4
  choose q hq using key
  have hPf : ∀ w, Complex.exp w ^ M ≠ 1 → D.P (f0 w) = q + Complex.exp w • γ := by
    intro w hw; funext j
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    exact hq j w hw
  have hγ0 : γ ≠ 0 := by
    intro h0
    have h1 : ∀ w ∈ {u : ℂ | 0 < u.re}, f0 w ∈ D.P ⁻¹' {q} := fun w hw => by
      rw [Set.mem_preimage, hPf w ((ns_iff hM w).mp (Or.inl (ne_of_gt hw))), h0, smul_zero, add_zero]; rfl
    have h2 : ContinuousOn f0 {u : ℂ | 0 < u.re} := fun w hw => (hf0.an2 w hw).continuousAt.continuousWithinAt
    have h3 : (f0 '' {u : ℂ | 0 < u.re}).Subsingleton :=
      Set.Countable.isTotallyDisconnected ((D.fiber_finite q).subset (Set.image_subset_iff.mpr h1)).countable _ subset_rfl ((right_convex 0).isPreconnected.image _ h2)
    have h4 : (1 : ℂ) ∈ {u : ℂ | 0 < u.re} := by simp
    have h5 := h3 ⟨_, sh_pos h4, rfl⟩ ⟨_, h4, rfl⟩
    rw [hf0.per] at h5
    exact hne0 1 (D.c_fix _ h5)
  have hxI : xI ≠ 0 := by
    intro h; apply hγ0; funext j; simp only [γ, h, mulVec_zero, D.P_zero]; split_ifs <;> rfl
  have hem0 : e m = 0 := by
    by_contra h; exact hxI (funext fun k => if_neg fun h' => h h'.2)
  have hxv : Cc *ᵥ xI = H 0 k0 m • D.v := by
    have h1 : xI = Pi.single k0 (H 0 k0 m) := by
      funext k; simp only [xI, hem0, and_true]
      by_cases h : k = k0
      · subst h; simp
      · simp [h]
    rw [h1, mulVec_single, ← hβ]; funext i; simp [mul_comm]
  set α : ℂ := H 0 k0 m with hα
  have hαn : α ≠ 0 := by
    intro h; apply hxI
    funext k; simp only [xI]; split_ifs with h1
    · rw [h1.1]; exact h
    · rfl
  have hγP : γ = D.P (α • D.v) := by
    funext j; simp only [γ, hxv]
    split_ifs with hj
    · rfl
    · rw [D.P_smul, D.P_v j hj, mul_zero]
  refine ⟨f0, q, α, Ce, te, hαn, fun w hw => by rw [hPf w hw, hγP], hCe, hte, hse, hce, ?_, fun i hi => ⟨fun k z => φe i z k m, fun k => (y5 i hi).1 k m, fun u hu => ?_⟩⟩
  · rw [hang]; simp [ht00]
  · rw [← colmul]
    simp only [f0]; rw [(y5 i hi).2.2 u hu, PhE]

end QDat

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter Asymptotics

open scoped ComplexOrder

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- a polynomial in `exp u` has the order of its root multiplicity -/
theorem root_order {Φ : Polynomial ℂ} (h0 : Φ ≠ 0) (w1 : ℂ) :
    ((fun u => Φ.eval (Complex.exp u)) =O[𝓝[≠] w1] fun u => ‖u - w1‖ ^ ((Φ.rootMultiplicity (Complex.exp w1) : ℕ) : ℝ)) ∧
    ((fun u => ‖u - w1‖ ^ ((Φ.rootMultiplicity (Complex.exp w1) : ℕ) : ℝ)) =O[𝓝[≠] w1] fun u => Φ.eval (Complex.exp u)) := by
  set x := Complex.exp w1 with hx
  set r := Φ.rootMultiplicity x with hr
  obtain ⟨Q, hQ, hQ0⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Φ h0 x
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def] at hQ0
  have h1 : Tendsto (slope Complex.exp w1) (𝓝[≠] w1) (𝓝 x) := hasDerivAt_iff_tendsto_slope.mp (Complex.hasDerivAt_exp w1)
  have h2 : Tendsto (fun u => slope Complex.exp w1 u ^ r * Q.eval (Complex.exp u)) (𝓝[≠] w1) (𝓝 (x ^ r * Q.eval x)) := by
    refine (h1.pow r).mul ?_
    have : Continuous fun u => Q.eval (Complex.exp u) := Q.continuous.comp Complex.continuous_exp
    exact (this.tendsto w1).mono_left nhdsWithin_le_nhds
  have hκ : x ^ r * Q.eval x ≠ 0 := mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _)) hQ0
  have h3 : (fun u => Φ.eval (Complex.exp u)) =ᶠ[𝓝[≠] w1] fun u => (u - w1) ^ r * (slope Complex.exp w1 u ^ r * Q.eval (Complex.exp u)) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu : u - w1 ≠ 0 := sub_ne_zero.mpr hu
    conv_lhs => rw [hQ]
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ← mul_assoc, ← mul_pow, slope_def_field, ← hr]
    congr 2; field_simp; rfl
  have h4 : ∀ u : ℂ, ‖u - w1‖ ^ ((r : ℕ) : ℝ) = ‖(u - w1) ^ r‖ := fun u => by rw [Real.rpow_natCast, norm_pow]
  constructor
  · refine h3.trans_isBigO ?_
    have h5 := (isBigO_refl (fun u => (u - w1) ^ r) (𝓝[≠] w1)).mul (h2.isBigO_one ℂ)
    simp only [mul_one] at h5
    exact h5.norm_right.congr_right fun u => (h4 u).symm
  · refine IsBigO.trans ?_ h3.symm.isBigO
    have h5 : (fun _ : ℂ => (1 : ℂ)) =O[𝓝[≠] w1] fun u => slope Complex.exp w1 u ^ r * Q.eval (Complex.exp u) := by
      refine IsBigO.of_bound (2 / ‖x ^ r * Q.eval x‖) ?_
      have h0' : 0 < ‖x ^ r * Q.eval x‖ := norm_pos_iff.mpr hκ
      filter_upwards [h2.norm.eventually (lt_mem_nhds (half_lt_self h0'))] with u hu
      rw [norm_one, div_mul_eq_mul_div, le_div_iff₀ h0']; linarith
    have h6 := (isBigO_refl (fun u => (u - w1) ^ r) (𝓝[≠] w1)).mul h5
    simp only [mul_one] at h6
    exact h6.norm_left.congr_left fun u => (h4 u).symm

theorem rho_lim (w1 : ℂ) : Tendsto (fun u : ℂ => ‖u - w1‖) (𝓝[≠] w1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have : Continuous fun u : ℂ => ‖u - w1‖ := by fun_prop
    have h := this.tendsto w1
    rw [sub_self, norm_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hu)

theorem pow_order {w1 : ℂ} {f : ℂ → ℂ} {B : ℝ} {N r : ℕ} (hN : N ≠ 0) {Φ : Polynomial ℂ} (h0 : Φ ≠ 0) (hr : r = Φ.rootMultiplicity (Complex.exp w1))
    (hf : (fun u => Φ.eval (Complex.exp u)) =ᶠ[𝓝[≠] w1] fun u => f u ^ N) :
    ((f =O[𝓝[≠] w1] fun u => ‖u - w1‖ ^ B) → N * B ≤ r) ∧ (((fun u => ‖u - w1‖ ^ B) =O[𝓝[≠] w1] f) → (r : ℝ) ≤ N * B) ∧
    ((r : ℝ) = N * B → (fun u => ‖u - w1‖ ^ B) =O[𝓝[≠] w1] f) := by
  obtain ⟨h1, h2⟩ := root_order h0 w1
  rw [← hr] at h1 h2
  have hp : (fun u => ‖u - w1‖ ^ B) ^ N =ᶠ[𝓝[≠] w1] fun u => ‖u - w1‖ ^ (N * B) := by
    filter_upwards with u
    rw [Pi.pow_apply, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_comm]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_contra hlt; push Not at hlt
    exact rpow_not (rho_lim w1) hlt (h2.trans (hf.trans_isBigO ((h.pow N).trans hp.isBigO)))
  · by_contra hlt; push Not at hlt
    exact rpow_not (rho_lim w1) hlt (hp.symm.trans_isBigO ((h.pow N).trans (hf.symm.trans_isBigO h1)))
  · refine IsBigO.of_pow hN ?_
    have h3 := h2.trans hf.isBigO
    rw [h] at h3
    exact IsBigO.trans hp.isBigO h3

namespace QDat

open Rp

variable {W : Type} [Group W] [Fintype W] (D : QDat σ W)

theorem v_smul_reg {α : ℂ} (h : α ≠ 0) : ∀ w, D.act w (α • D.v) = α • D.v → w = 1 := fun w hw => by
  rw [map_smul] at hw
  exact D.v_reg w (smul_right_injective _ h hw)

/-- the local picture at one puncture -/
theorem mk_loc {M : ℕ} {r : W} {f0 : ℂ → σ → ℂ} {w1 : ℂ} {C : Matrix σ σ ℂ} {te : σ → ℝ} {φ : σ → ℂ → ℂ} {S : Set ℂ} (hS : S ∈ 𝓝 w1)
    (hC : IsUnit C.det) (ht : ∀ k, 0 ≤ te k ∧ te k < 1) (hs : D.R r * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * te k)))
    (hcod : (D.cod r : ℝ) = ∑ k, if te k = 0 then 0 else 1) (h1 : D.cod r = 1)
    (hφ : ∀ k, AnalyticAt ℂ (φ k) (Complex.exp w1)) (hf : ∀ u ∈ S, f0 u = C *ᵥ fun k => Complex.exp (te k * Complex.log (u - w1)) * φ k (Complex.exp u)) :
    ∃ (k1 : σ) (ξ : ℂ → σ → ℂ) (ξ0 : σ → ℂ), D.Loc (𝓝[≠] w1) (fun u => ‖u - w1‖) (∑ k, te k) k1 r C ξ ξ0 ∧ f0 =ᶠ[𝓝[≠] w1] fun u => C *ᵥ ξ u := by
  classical
  have hcard : (Finset.univ.filter fun k => te k ≠ 0).card = 1 := by
    rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => te k = 0)] at hcod
    rw [Finset.sum_congr rfl (fun k hk => if_pos (Finset.mem_filter.mp hk).2), Finset.sum_const_zero, zero_add,
      Finset.sum_congr rfl (fun k hk => if_neg (Finset.mem_filter.mp hk).2), Finset.sum_const, nsmul_eq_mul, mul_one] at hcod
    exact_mod_cast hcod.symm
  obtain ⟨k1, hk1⟩ := Finset.card_eq_one.mp hcard
  have hk1n : te k1 ≠ 0 := (Finset.mem_filter.mp (hk1 ▸ Finset.mem_singleton_self k1 : k1 ∈ Finset.univ.filter fun k => te k ≠ 0)).2
  have hk0 : ∀ k, k ≠ k1 → te k = 0 := by
    intro k hk; by_contra h
    exact hk (Finset.mem_singleton.mp (hk1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hsum : ∑ k, te k = te k1 := Finset.sum_eq_single k1 (fun k _ hk => hk0 k hk) (fun h => absurd (Finset.mem_univ _) h)
  rw [hsum]
  set A := te k1 with hA
  have hA0 : 0 < A := lt_of_le_of_ne (ht k1).1 (Ne.symm hk1n)
  have hA1 : A < 1 := (ht k1).2
  have hρ := rho_lim w1
  let ψ : σ → ℂ → ℂ := fun k u => φ k (Complex.exp u)
  have hψ : ∀ k, (fun u => ψ k u - ψ k w1) =O[𝓝[≠] w1] fun u => ‖u - w1‖ ^ (1 : ℝ) := by
    intro k
    have h2 : DifferentiableAt ℂ (ψ k) w1 := (hφ k).differentiableAt.comp w1 Complex.differentiableAt_exp
    have h3 := h2.hasFDerivAt.isBigO_sub.mono (nhdsWithin_le_nhds (s := {w1}ᶜ))
    refine h3.norm_right.congr_right fun u => ?_
    rw [Real.rpow_one]
  have hψ1 : ∀ k, (fun u => ψ k u) =O[𝓝[≠] w1] fun _ => (1 : ℝ) := by
    intro k
    have h2 : ContinuousAt (ψ k) w1 := (hφ k).continuousAt.comp Complex.continuous_exp.continuousAt
    exact (h2.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have hσ : ∀ u : ℂ, u ≠ w1 → ‖Complex.exp (A * Complex.log (u - w1))‖ = ‖u - w1‖ ^ A := by
    intro u hu
    have : 0 < ‖u - w1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu)
    rw [Complex.norm_exp, Real.rpow_def_of_pos this]; congr 1; simp [Complex.log_re, mul_comm]
  have hσO : (fun u => Complex.exp (A * Complex.log (u - w1))) =O[𝓝[≠] w1] fun u => ‖u - w1‖ ^ A := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [hσ u hu, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hσO' : (fun u => ‖u - w1‖ ^ A) =O[𝓝[≠] w1] fun u => Complex.exp (A * Complex.log (u - w1)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [hσ u hu, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine ⟨k1, fun u k => Complex.exp (te k * Complex.log (u - w1)) * φ k (Complex.exp u), fun k => if k = k1 then 0 else ψ k w1,
    { A0 := hA0, A1 := hA1, hC := hC, hr := ?_, hρ := hρ, z0 := by simp, lim := ?_, alt := ?_ }, ?_⟩
  · rw [hs]; congr 2; funext k
    split_ifs with h
    · rw [h]
    · rw [hk0 k h]; simp
  · intro k
    beta_reduce
    split_ifs with h
    · subst h
      simp only [sub_zero]
      simpa using hσO.mul (hψ1 k)
    · simp only [hk0 k h, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
      exact (hψ k).trans (rpow_mono hρ hA1.le)
  · by_cases h : ψ k1 w1 = 0
    · right
      have h2 := hψ k1
      simp only [h, sub_zero] at h2
      refine (hσO.mul h2).trans (EventuallyEq.isBigO ?_)
      filter_upwards [self_mem_nhdsWithin] with u hu
      have : 0 < ‖u - w1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu)
      rw [← Real.rpow_add this, add_comm]
    · left
      have h2 : ContinuousAt (ψ k1) w1 := (hφ k1).continuousAt.comp Complex.continuous_exp.continuousAt
      have h3 : (fun _ : ℂ => (1 : ℂ)) =O[𝓝[≠] w1] ψ k1 := by
        refine IsBigO.of_bound (2 / ‖ψ k1 w1‖) ?_
        have h0' : 0 < ‖ψ k1 w1‖ := norm_pos_iff.mpr h
        filter_upwards [(h2.tendsto.mono_left nhdsWithin_le_nhds).norm.eventually (lt_mem_nhds (half_lt_self h0'))] with u hu
        rw [norm_one, div_mul_eq_mul_div, le_div_iff₀ h0']; linarith
      have h4 := hσO'.trans ((isBigO_refl (fun u => Complex.exp (A * Complex.log (u - w1))) _).mul h3 |>.congr_left fun u => mul_one _)
      exact h4
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hS] with u hu using hf u hu

/-- **the count**: with a label of `n` reflections the sum of the degrees and the codegrees is at most `n h` -/
theorem count_le [Nonempty σ] (hBG : BGSplit) (hM : 1 ≤ Fintype.card σ) {a : ℤ → W} (ha : ∀ j, a (j + (Fintype.card σ : ℕ)) = D.c * a j * D.c⁻¹)
    (h1a : pr a (Fintype.card σ) * D.c = 1) (hcod : ∀ j, D.cod (a j) = 1) : ∑ j, (D.d j + D.m j) ≤ Fintype.card σ * (D.h + 1) := by
  classical
  set M := Fintype.card σ with hMdef
  obtain ⟨f0, q, α, Ce, te, hα, hPf, hCe, hte, hse, hce, hsum, hloc⟩ := sec (D := D) hBG hM ha h1a (by simp [hcod, ← hMdef])
  obtain ⟨φJ, hφJ⟩ := D.exists_phiJ
  obtain ⟨φT, hφT⟩ := D.exists_phiT
  set v' := α • D.v with hv'
  have hreg := D.v_smul_reg hα
  have hNpos : 0 < Fintype.card W := Fintype.card_pos
  set N := Fintype.card W with hN
  have hh := D.h_ge
  have hdir : ∀ j, D.d j ≠ D.h → D.P v' j = 0 := fun j hj => by rw [hv', D.P_smul, D.P_v j hj, mul_zero]
  have hPs : ∀ (s : ℂ) z, (fun j => s ^ D.d j * D.P z j) = D.P (s • z) := fun s z => funext fun j => (D.P_smul s z j).symm
  obtain ⟨hJ0, hJd⟩ := onLine_deg φJ q (D.P v') (d := D.d) (h := D.h) (N := N * ∑ j, (D.d j - 1)) (by omega) (fun j => by have := D.d_ge j; omega) hdir
    (by rw [hφJ]; exact pow_ne_zero _ (D.det_J_ne_zero v' hreg)) (fun s z => by
      obtain ⟨x, rfl⟩ := D.P_surj z
      rw [hPs, hφJ, hφJ, D.det_J_smul, mul_pow, ← pow_mul, mul_comm (∑ j, (D.d j - 1))])
  obtain ⟨hT0, hTd⟩ := onLine_deg φT q (D.P v') (d := D.d) (h := D.h) (N := N * ∑ j, D.m j) (by omega) (fun j => by have := D.d_ge j; omega) hdir
    (by rw [hφT]; exact pow_ne_zero _ (D.det_Tm_ne v' hreg)) (fun s z => by
      obtain ⟨x, rfl⟩ := D.P_surj z
      rw [hPs, hφT, hφT, D.det_Tm_smul, mul_pow, ← pow_mul, mul_comm (∑ j, D.m j)])
  set ΦJ := onLine φJ q (D.P v') with hΦJ
  set ΦT := onLine φT q (D.P v') with hΦT
  let w : ℕ → ℂ := fun i => ⟨0, st M i⟩
  let A : ℕ → ℝ := fun i => ∑ k, te i k
  have hns : ∀ i < M, ∀ᶠ u in 𝓝[≠] (w i), Complex.exp u ^ M ≠ 1 := by
    intro i hi
    have h2 : (Polynomial.X ^ M - 1 : Polynomial ℂ) ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by omega) (1 : ℂ)
    obtain ⟨h3, h4⟩ := root_order h2 (w i)
    obtain ⟨K, hK⟩ := h4.bound
    filter_upwards [hK, self_mem_nhdsWithin] with u hu hu' h5
    have h6 : (Polynomial.X ^ M - 1 : Polynomial ℂ).eval (Complex.exp u) = 0 := by simp [h5]
    rw [h6, norm_zero, mul_zero] at hu
    have h7 : 0 < ‖u - w i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu')
    have h8 := Real.rpow_pos_of_pos h7 ((((Polynomial.X ^ M - 1 : Polynomial ℂ).rootMultiplicity (Complex.exp (w i)) : ℕ) : ℝ))
    rw [Real.norm_of_nonneg h8.le] at hu
    linarith
  have hevJ : ∀ i < M, (fun u => ΦJ.eval (Complex.exp u)) =ᶠ[𝓝[≠] (w i)] fun u => (D.J (f0 u)).det ^ N := fun i hi => by
    filter_upwards [hns i hi] with u hu
    rw [hΦJ, onLine_eval, ← hPf u hu, hφJ]
  have hevT : ∀ i < M, (fun u => ΦT.eval (Complex.exp u)) =ᶠ[𝓝[≠] (w i)] fun u => (D.Tm (f0 u)).det ^ N := fun i hi => by
    filter_upwards [hns i hi] with u hu
    rw [hΦT, onLine_eval, ← hPf u hu, hφT]
  have hL : ∀ i < M, ∃ (k1 : σ) (ξ : ℂ → σ → ℂ) (ξ0 : σ → ℂ), D.Loc (𝓝[≠] (w i)) (fun u => ‖u - w i‖) (A i) k1 (a i)⁻¹ (Ce i) ξ ξ0 ∧ f0 =ᶠ[𝓝[≠] (w i)] fun u => Ce i *ᵥ ξ u := by
    intro i hi
    obtain ⟨φ, hφ, hf⟩ := hloc i hi
    refine D.mk_loc (M := M) (S := hs' M i) ((strip_open _ _).mem_nhds ⟨?_, ?_⟩) (hCe i) (hte i) (hse i) (hce i) (by rw [cod_inv, hcod]) hφ hf
    · change _ < st M i; linarith [(piM hM).1]
    · change st M i < _; linarith [(piM hM).1]
  have hJr : ∀ i < M, (N : ℝ) * (1 - A i) ≤ ΦJ.rootMultiplicity (Complex.exp (w i)) := by
    intro i hi
    obtain ⟨k1, ξ, ξ0, L, hfξ⟩ := hL i hi
    refine (pow_order hNpos.ne' hJ0 rfl (hevJ i hi)).1 ?_
    exact (hfξ.mono fun u hu => by beta_reduce at hu ⊢; rw [hu]).trans_isBigO L.J_order
  have hinj : Set.InjOn (fun i => Complex.exp (w i)) (Finset.range M : Set ℕ) := by
    have h1 : ∀ i : ℕ, Complex.exp (w i) = Complex.exp (2 * Real.pi * Complex.I / M) ^ i := by
      intro i
      rw [← Complex.exp_nat_mul]; congr 1
      apply Complex.ext <;> simp [w, st]
      ring
    intro i hi j hj hij
    have h2 : Complex.exp (w i) = Complex.exp (w j) := hij
    rw [h1, h1] at h2
    exact (Complex.isPrimitiveRoot_exp M (by omega)).pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h2
  set T : Finset ℂ := (Finset.range M).image fun i => Complex.exp (w i) with hT
  have hsumT : ∀ g : ℂ → ℕ, ∑ x ∈ T, g x = ∑ i ∈ Finset.range M, g (Complex.exp (w i)) := fun g => Finset.sum_image hinj
  have hmult : ∀ (Φ : Polynomial ℂ) (T' : Finset ℂ), ∑ x ∈ T', Φ.rootMultiplicity x ≤ Φ.natDegree := by
    intro Φ T'
    have h1 : ∑ x ∈ T', Φ.rootMultiplicity x ≤ ∑ x ∈ T' ∪ Φ.roots.toFinset, Φ.roots.count x := by
      refine (Finset.sum_congr rfl fun x _ => (Polynomial.count_roots Φ).symm).le.trans (Finset.sum_le_sum_of_subset Finset.subset_union_left)
    rw [Multiset.sum_count_eq_card (fun x hx => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hx))] at h1
    exact h1.trans (Polynomial.card_roots' Φ)
  have hhR : (0 : ℝ) < D.h := D.hpos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hAsum : ∑ i ∈ Finset.range M, A i = ∑ j, (D.h + 1 - D.d j : ℝ) / D.h := hsum.symm
  have hdegJ : (ΦJ.natDegree : ℝ) = ∑ i ∈ Finset.range M, (N : ℝ) * (1 - A i) := by
    have h1 : (D.h : ℝ) * ΦJ.natDegree = N * ∑ j, ((D.d j : ℝ) - 1) := by
      have h2 : ((D.h * ΦJ.natDegree : ℕ) : ℝ) = ((N * ∑ j, (D.d j - 1) : ℕ) : ℝ) := by rw [hJd]
      push_cast at h2
      rw [h2]; congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_sub (by have := D.d_ge j; omega), Nat.cast_one]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hAsum, ← Finset.sum_div]
    refine mul_left_cancel₀ hhR.ne' (h1.trans ?_)
    have h3 : ∑ j, (D.h + 1 - D.d j : ℝ) = M * D.h - ∑ j, ((D.d j : ℝ) - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; simp [← hMdef]; ring
    rw [h3]; simp; field_simp; ring
  have hle : ∑ i ∈ Finset.range M, (ΦJ.rootMultiplicity (Complex.exp (w i)) : ℝ) ≤ ∑ i ∈ Finset.range M, (N : ℝ) * (1 - A i) := by
    rw [← hdegJ]; have := hmult ΦJ T; rw [hsumT] at this; exact_mod_cast this
  have hJeq : ∀ i ∈ Finset.range M, (N : ℝ) * (1 - A i) = ΦJ.rootMultiplicity (Complex.exp (w i)) :=
    (Finset.sum_eq_sum_iff_of_le fun i hi => hJr i (Finset.mem_range.mp hi)).mp (le_antisymm (Finset.sum_le_sum fun i hi => hJr i (Finset.mem_range.mp hi)) hle)
  have hJT : ∀ x, ΦJ.eval x = 0 → x ∈ T := by
    intro x hx; by_contra hxT
    have h1 := hmult ΦJ (insert x T)
    rw [Finset.sum_insert hxT, hsumT] at h1
    have h2 : 0 < ΦJ.rootMultiplicity x := (Polynomial.rootMultiplicity_pos hJ0).mpr hx
    have h3 : (ΦJ.rootMultiplicity x : ℝ) + ∑ i ∈ Finset.range M, (ΦJ.rootMultiplicity (Complex.exp (w i)) : ℝ) ≤ ΦJ.natDegree := by exact_mod_cast h1
    rw [hdegJ, Finset.sum_congr rfl hJeq] at h3
    have h4 : (0 : ℝ) < ΦJ.rootMultiplicity x := by exact_mod_cast h2
    linarith
  have hTr : ∀ i ∈ Finset.range M, (ΦT.rootMultiplicity (Complex.exp (w i)) : ℝ) ≤ N * A i := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    obtain ⟨k1, ξ, ξ0, L, hfξ⟩ := hL i hi'
    have h1 := (pow_order hNpos.ne' hJ0 rfl (hevJ i hi')).2.2 (hJeq i hi).symm
    have h2 : (fun u => (D.J (f0 u)).det) =ᶠ[𝓝[≠] (w i)] fun u => (D.J (Ce i *ᵥ ξ u)).det := hfξ.mono fun u hu => by beta_reduce at hu ⊢; rw [hu]
    have h3 := L.T_order (h1.trans h2.isBigO)
    have h4 : (fun u => (D.Tm (f0 u)).det) =ᶠ[𝓝[≠] (w i)] fun u => (D.Tm (Ce i *ᵥ ξ u)).det := hfξ.mono fun u hu => by beta_reduce at hu ⊢; rw [hu]
    exact (pow_order hNpos.ne' hT0 rfl (hevT i hi')).2.1 (h3.trans h4.symm.isBigO)
  have hTT : ∀ x, ΦT.eval x = 0 → x ∈ T := by
    intro x hx
    refine hJT x ?_
    obtain ⟨y, hy⟩ := D.P_surj (q + x • D.P v')
    rw [hΦT, onLine_eval, ← hy, hφT] at hx
    rw [hΦJ, onLine_eval, ← hy, hφJ]
    have h1 : (D.Tm y).det = 0 := by by_contra h; exact pow_ne_zero _ h hx
    have h2 : (D.J y).det = 0 := by
      by_contra h; exact D.det_Tm_ne y (D.stab_of_J h) h1
    rw [h2, zero_pow hNpos.ne']
  have hdegT : (ΦT.natDegree : ℝ) ≤ ∑ i ∈ Finset.range M, (N : ℝ) * A i := by
    have h1 : ΦT.natDegree = Multiset.card ΦT.roots := (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits ΦT)).symm
    have h2 : Multiset.card ΦT.roots = ∑ x ∈ T, ΦT.rootMultiplicity x := by
      rw [← Multiset.sum_count_eq_card (s := T) (fun x hx => hTT x (Polynomial.isRoot_of_mem_roots hx))]
      exact Finset.sum_congr rfl fun x _ => Polynomial.count_roots ΦT
    rw [h1, h2, hsumT]; push_cast
    exact Finset.sum_le_sum hTr
  have h1 : (D.h : ℝ) * ΦT.natDegree = N * ∑ j, (D.m j : ℝ) := by exact_mod_cast hTd
  rw [← Finset.mul_sum, hAsum, ← Finset.sum_div] at hdegT
  have h2 : N * ∑ j, (D.m j : ℝ) ≤ N * ∑ j, (D.h + 1 - D.d j : ℝ) := by
    rw [← h1]
    calc (D.h : ℝ) * ΦT.natDegree ≤ D.h * (N * ((∑ j, (D.h + 1 - D.d j : ℝ)) / D.h)) := mul_le_mul_of_nonneg_left hdegT hhR.le
      _ = _ := by field_simp
  have h3 := le_of_mul_le_mul_left h2 hNR
  have h4 : ∑ j, ((D.d j : ℝ) + D.m j) ≤ M * (D.h + 1) := by
    rw [Finset.sum_add_distrib]
    have h5 : ∑ j, (D.h + 1 - D.d j : ℝ) = M * (D.h + 1) - ∑ j, (D.d j : ℝ) := by
      rw [Finset.sum_sub_distrib]; simp [← hMdef]; ring
    linarith
  exact_mod_cast h4

/-- the pairing of the eigenvalues of `c` on the two frames at `v` -/
theorem pairing : ∃ s : Equiv.Perm σ, ∀ j, D.h ∣ D.d j + D.m (s j) - 1 := by
  classical
  set ζ := Complex.exp (2 * Real.pi * Complex.I / D.h) with hζ
  have hprim : IsPrimitiveRoot ζ D.h := Complex.isPrimitiveRoot_exp D.h (by have := D.h_ge; omega)
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  let e1 : σ → ℂ := fun j => Complex.exp (2 * Real.pi * Complex.I * D.tc j)
  let e2 : σ → ℂ := fun j => ζ ^ D.m j
  have hT2 : D.R D.c * D.Tm D.v = D.Tm D.v * diagonal e2 := by
    rw [← D.Tm_act]
    have h3 : D.act D.c D.v = ζ • D.v := D.cv
    ext i j
    rw [h3, D.Tm_smul, mul_diagonal, mul_comm]
  have hTu : IsUnit (D.Tm D.v).det := isUnit_iff_ne_zero.mpr (D.det_Tm_ne D.v D.v_reg)
  have hdet : ∀ (E : Matrix σ σ ℂ) (e : σ → ℂ), IsUnit E.det → D.R D.c * E = E * diagonal e → ∀ t : ℂ, (t • (1 : Matrix σ σ ℂ) - D.R D.c).det = ∏ j, (t - e j) := by
    intro E e hE h t
    have h1 : (t • (1 : Matrix σ σ ℂ) - D.R D.c) * E = E * diagonal (fun j => t - e j) := by
      rw [Matrix.sub_mul, h, smul_mul_assoc, Matrix.one_mul]
      ext i j; simp [mul_diagonal]; ring
    have h2 := congrArg Matrix.det h1
    rw [det_mul, det_mul, det_diagonal, mul_comm] at h2
    exact mul_left_cancel₀ hE.ne_zero h2
  have hpoly : (∏ j, (Polynomial.X - Polynomial.C (e1 j))) = ∏ j, (Polynomial.X - Polynomial.C (e2 j)) := by
    refine Polynomial.funext fun t => ?_
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [← hdet _ e1 D.hCJ D.hsJ, ← hdet _ e2 hTu hT2]
  have hms : Multiset.map e1 Finset.univ.val = Multiset.map e2 Finset.univ.val := by
    have h1 := congrArg Polynomial.roots hpoly
    have h2 : ∀ e : σ → ℂ, (∏ j, (Polynomial.X - Polynomial.C (e j))).roots = Multiset.map e Finset.univ.val := fun e => by
      have := Polynomial.roots_multiset_prod_X_sub_C (Multiset.map e Finset.univ.val)
      rw [Multiset.map_map] at this
      exact this
    rwa [h2, h2] at h1
  have hfib : ∀ z, Nonempty ({j // e1 j = z} ≃ {j // e2 j = z}) := by
    intro z
    refine ⟨Fintype.equivOfCardEq ?_⟩
    have h1 := congrArg (Multiset.count z) hms
    rw [Multiset.count_map, Multiset.count_map] at h1
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card, Finset.filter_val, eq_comm] using h1
  let s : Equiv.Perm σ := Equiv.ofFiberEquiv fun z => (hfib z).some
  have hs : ∀ j, e2 (s j) = e1 j := fun j => Equiv.ofFiberEquiv_map _ j
  refine ⟨s, fun j => ?_⟩
  have h1 := D.zeta_tc j
  have h2 : ζ ^ (D.d j - 1) * ζ ^ D.m (s j) = 1 := by
    have h3 : ζ ^ D.m (s j) = Complex.exp (2 * Real.pi * Complex.I * D.tc j) := hs j
    rw [h3]; exact h1
  rw [← pow_add, hprim.pow_eq_one_iff_dvd] at h2
  have := D.d_ge j
  rwa [show D.d j + D.m (s j) - 1 = D.d j - 1 + D.m (s j) by omega]

/-- **the duality from a factorization in `n` reflections** -/
theorem duality [Nonempty σ] (hBG : BGSplit) {a : ℤ → W} (ha : ∀ j, a (j + (Fintype.card σ : ℕ)) = D.c * a j * D.c⁻¹)
    (h1a : pr a (Fintype.card σ) * D.c = 1) (hcod : ∀ j, D.cod (a j) = 1) : ∃ s : Equiv.Perm σ, ∀ j, D.d j + D.m (s j) = D.h + 1 := by
  obtain ⟨s, hs⟩ := D.pairing
  have h1 := D.count_le hBG Fintype.card_pos ha h1a hcod
  have h2 : ∀ j ∈ Finset.univ, D.h + 1 ≤ D.d j + D.m (s j) := by
    intro j _
    have h3 := D.d_ge j
    have := Nat.le_of_dvd (by omega) (hs j)
    omega
  have h3 : ∑ j, (D.d j + D.m (s j)) = ∑ j, (D.d j + D.m j) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp s D.m]
  have h4 : ∑ _j : σ, (D.h + 1) = Fintype.card σ * (D.h + 1) := by simp
  have h5 := (Finset.sum_eq_sum_iff_of_le h2).mp (le_antisymm (Finset.sum_le_sum h2) (by rw [h3, h4]; exact h1))
  exact ⟨s, fun j => (h5 j (Finset.mem_univ _)).symm⟩

end QDat

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

open NCL.CRG NCL.CRG.Rp

open NCL.Dat (grad euler_eval)

namespace ComplexParking

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- the degrees of basic invariants of an irreducible group that is not trivial are at least two -/
theorem degree_ge_two (hW : IsFinIrr W) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ}
    (hf : BasicInv W f d) (hθ : BasicFields W f θ ds) {v : Fin n → ℂ}
    (hv : ∀ w : W, mat w *ᵥ v = v → w = 1) : ∀ i, 2 ≤ d i := by
  classical
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  let D0 : PDat (Fin n) W := { ρ := (Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp W.subtype, c := 1, p := f, q := θ, gen := fun p hp => hf.gen p hp, qgen := fun F hF => hθ.gen F hF }
  have hJ : (D0.J v).det ≠ 0 := D0.det_J_ne_zero v hv
  obtain ⟨w1, hw1⟩ := hW.nontriv
  have hrow : ∀ i, ∃ s, eval v (pderiv s (f i)) ≠ 0 := by
    intro i; by_contra hcon; push Not at hcon
    exact hJ (det_eq_zero_of_row_eq_zero i hcon)
  have hd2 : ∀ i, 2 ≤ d i := by
    intro i
    obtain ⟨s, hs⟩ := hrow i
    by_contra hlt
    rcases (by omega : d i = 0 ∨ d i = 1) with h0 | h1
    · have h2 := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp ((hf.hom i).totalDegree_le.trans h0.le))
      apply hs; rw [h2, pderiv_C, map_zero]
    · let ℓ : Fin n → ℂ := grad (f i) v
      have hconst : ∀ x t, eval x (pderiv t (f i)) = ℓ t := by
        intro x t
        have h2 : (pderiv t (f i)).IsHomogeneous 0 := by have := (hf.hom i).pderiv (i := t); rwa [h1] at this
        have h3 := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp h2.totalDegree_le)
        change _ = eval v (pderiv t (f i))
        rw [h3, eval_C, eval_C]
      have hfx : ∀ x, eval x (f i) = x ⬝ᵥ ℓ := by
        intro x
        have h2 := euler_eval (hf.hom i) x
        rw [h1, Nat.cast_one, one_mul] at h2
        rw [← h2]; congr 1; funext t; exact hconst x t
      let U : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (dotProductBilin ℂ ℂ ℓ)
      have hU : ∀ x, x ∈ U ↔ eval x (f i) = 0 := fun x => by rw [hfx, dotProduct_comm]; exact LinearMap.mem_ker
      rcases hW.irr U (fun w x hx => (hU _).mpr (by rw [hf.inv]; exact (hU x).mp hx)) with h2 | h2
      · refine hw1 (mat_ext fun x => sub_eq_zero.mp ?_)
        have h3 : mat w1 *ᵥ x - x ∈ U := by
          rw [hU, hfx, sub_dotProduct, ← hfx, ← hfx, hf.inv, sub_self]
        rwa [h2, Submodule.mem_bot] at h3
      · have h3 : (Pi.single s 1 : Fin n → ℂ) ∈ U := by rw [h2]; trivial
        rw [hU, hfx, single_dotProduct, one_mul] at h3
        exact hs h3
  exact hd2

theorem cod_rank' [Fintype W] {D : Rp (Fin n) W} (hR : ∀ w, D.R w = mat w) (w : W) : D.cod w = (1 - mat w).rank := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (1 - mat w).mulVecLin
  have h2 : LinearMap.ker (1 - mat w).mulVecLin = D.fixS w := by
    ext x; rw [Rp.mem_fixS, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero, Rp.act_apply, hR]; exact eq_comm
  rw [h2, finrank_fintype_fun_eq_card] at h1
  rw [Matrix.rank, Rp.cod]; omega

/-- **Theorem A, (C) ⇒ (D)**: let `W` be finite irreducible with basic invariants of degrees `d i ≤ h` and basic fields of codegrees `ds i`.  If `c` has an
eigenvector with trivial stabilizer for the eigenvalue `exp(2 pi i/h)` and is a product of `n` reflections, then `d i + ds (s i) = h` for a permutation `s`. -/
theorem duality_of_length (hW : IsFinIrr W) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ}
    (hf : BasicInv W f d) (hθ : BasicFields W f θ ds) {h : ℕ} (hd : ∀ i, d i ≤ h) {c : W}
    (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h))) (ht : ∃ t : Fin n → W, (∀ i, IsRefl (t i)) ∧ (List.ofFn t).prod = c) :
    ∃ s : Equiv.Perm (Fin n), ∀ i, d i + ds (s i) = h := by
  classical
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  obtain ⟨v, hv, hcv⟩ := hc
  obtain ⟨t, ht1, ht2⟩ := ht
  have hd2 := degree_ge_two hW hf hθ hv
  obtain ⟨w1, hw1⟩ := hW.nontriv
  have hv0 : v ≠ 0 := fun h0 => hw1 (hv w1 (by rw [h0, mulVec_zero]))
  haveI hne : Nonempty (Fin n) := by
    by_contra h; rw [not_nonempty_iff] at h
    exact hv0 (Subsingleton.elim _ _)
  have hn : 1 ≤ n := by obtain ⟨i⟩ := hne; exact Nat.one_le_iff_ne_zero.mpr fun h => by subst h; exact i.elim0
  let D : QDat (Fin n) W :=
    { ρ := (Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp W.subtype, c := c, p := f, q := θ, gen := fun p hp => hf.gen p hp, qgen := fun F hF => hθ.gen F hF,
      d := d, m := fun j => ds j + 1, h := h, hom := hf.hom, inv := fun w x j => hf.inv j w x, qhom := hθ.hom, qinv := fun w x j => hθ.equiv j w x,
      d_ge := hd2, d_le := hd, h_ge := (hd2 hne.some).trans (hd _), v := v, cv := hcv, v_reg := hv }
  have hR : ∀ w, D.R w = mat w := fun _ => rfl
  have hD : D.cod = fun w => (1 - mat w).rank := funext fun w => cod_rank' hR w
  let y : Fin (Fintype.card (Fin n)) → W := fun i => t (Fin.rev (Fin.cast (Fintype.card_fin n) i))
  have hM : 1 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn
  have hrp : rp y = c := by
    rw [← ht2, rp]
    have : ∀ (m : ℕ) (h : m = n), (List.ofFn fun i : Fin m => t (Fin.rev (Fin.cast h i))).reverse = List.ofFn t := by
      intro m h; subst h
      rw [rev_ofFn]; congr 1; funext i; simp
    rw [this _ (Fintype.card_fin n)]
  obtain ⟨s, hs⟩ := D.duality NCL.bgSplit (a := D.lab hM y) (D.lab_per hM y) (by rw [pr_lab, hrp]; exact inv_mul_cancel c) (fun j => by
    rw [lab, cod_inv, xt, cod_conj, hD]; exact ht1 _)
  exact ⟨s, fun i => by have h1 : d i + (ds (s i) + 1) = h + 1 := hs i; omega⟩

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace ComplexParking

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

section

variable (τ : ℂ ≃+* ℂ)

theorem t_basic {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ}
    (hf : BasicInv W f d) (hθ : BasicFields W f θ ds) :
    BasicInv (tW τ W) (fun i => tp τ (f i)) d ∧ BasicFields (tW τ W) (fun i => tp τ (f i)) (fun j s => tp τ (θ j s)) ds := by
  refine ⟨⟨fun i => (hf.hom i).map _, fun i w x => ?_, fun p hp => ?_⟩, ⟨fun j s => (hθ.hom j s).map _, fun j => t_equiv τ (hθ.equiv j), fun F hF => ?_⟩⟩
  · rw [tp_eval', tp_eval', ti_act', symm_tv, hf.inv]
  · obtain ⟨q, hq⟩ := hf.gen (tp τ.symm p) (fun w x => by
      rw [tp_eval', tp_eval']; congr 1
      change eval (tv τ (mat w *ᵥ x)) p = eval (tv τ x) p
      rw [← ti_act]; exact hp _ _)
    exact ⟨tp τ q, by rw [← tp_aeval, ← hq, tp_symm]⟩
  · obtain ⟨a, ha⟩ := hθ.gen (fun s => tp τ.symm (F s)) (t_equiv_symm τ hF)
    refine ⟨fun j => tp τ (a j), fun s => ?_⟩
    have h1 := congrArg (tp τ) (ha s)
    rw [tp_symm] at h1
    rw [h1, tp, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    exact congrArg (· * _) (tp_aeval τ f (a j))

theorem t_prod {k : ℕ} (t : Fin k → W) : (List.ofFn fun i => ti τ W (t i)).prod = ti τ W (List.ofFn t).prod := by
  rw [map_list_prod, List.map_ofFn]; rfl

end

/-- a field automorphism that carries `ρ` to `exp(2 pi i/h)` -/
theorem exists_tau {h : ℕ} (hh : 0 < h) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ h) : ∃ τ : ℂ ≃+* ℂ, τ ρ = Complex.exp (2 * Real.pi * Complex.I / h) :=
  NCAut.exists_aut hh hρ (Complex.isPrimitiveRoot_exp h hh.ne')

namespace CoxC

variable {h : ℕ} {ρ : ℂ} {c : W}

/-- **Theorem A, (C) ⇒ (D)** -/
theorem dual (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) : IsDuality W h := by
  obtain ⟨τ, hτ⟩ := exists_tau hh H.prim
  obtain ⟨f, d, θ, ds, hf, hθ, hd⟩ := H.basic
  obtain ⟨hf', hθ'⟩ := t_basic τ hf hθ
  obtain ⟨t, ht1, ht2⟩ := H.len
  have h1 := t_reg τ H.reg
  rw [hτ] at h1
  obtain ⟨s, hs⟩ := duality_of_length (t_fin τ hW) hf' hθ' hd h1 ⟨fun i => ti τ W (t i), fun i => (ti_refl' τ _).mpr (ht1 i), by rw [t_prod, ht2]⟩
  refine ⟨f, d, fun j => θ (s j), fun j => ds (s j), hf, ⟨fun j => hθ.hom (s j), fun j => hθ.equiv (s j), fun F hF => ?_⟩, hs⟩
  obtain ⟨a, ha⟩ := hθ.gen F hF
  exact ⟨fun j => a (s j), fun i => by rw [ha]; exact (Equiv.sum_comp s fun j => aeval f (a j) * θ j i).symm⟩

/-- **Corollary 12, the count**: `n! h^n / |W|` factorizations of `c` in `n` reflections -/
theorem count (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) :
    Set.ncard {t : Fin n → W | (∀ i, IsRefl (t i)) ∧ (List.ofFn t).prod = c} * Nat.card W = n.factorial * h ^ n := by
  obtain ⟨τ, hτ⟩ := exists_tau hh H.prim
  have h1 := t_reg τ H.reg
  rw [hτ] at h1
  have h2 := factorization_count (t_fin τ hW) (t_dual τ (H.dual hW hh)) h1
  rw [← h2, Nat.card_congr (ti τ W).toEquiv]
  congr 1
  refine Set.ncard_congr (fun t _ => fun i => ti τ W (t i)) ?_ ?_ ?_
  · rintro t ⟨h3, h4⟩
    exact ⟨fun i => (ti_refl' τ _).mpr (h3 i), by rw [t_prod, h4]⟩
  · intro t t' _ _ h3
    funext i; exact (ti τ W).injective (congrFun h3 i)
  · rintro t ⟨h3, h4⟩
    refine ⟨fun i => (ti τ W).symm (t i), ⟨fun i => (ti_refl' τ _).mp (by rw [MulEquiv.apply_symm_apply]; exact h3 i), (ti τ W).injective ?_⟩, funext fun i => MulEquiv.apply_symm_apply _ _⟩
    rw [← t_prod, ← h4]; congr 2; funext i; exact MulEquiv.apply_symm_apply _ _

theorem t_braid (τ : ℂ ≃+* ℂ) {l l' : List (tW τ W)} (h : BraidEq l l') : BraidEq (l.map (ti τ W).symm) (l'.map (ti τ W).symm) := by
  induction h with
  | rel x y h1 =>
    obtain ⟨l1, a, b, l2, rfl, rfl⟩ := h1
    exact Relation.EqvGen.rel _ _ ⟨l1.map (ti τ W).symm, (ti τ W).symm a, (ti τ W).symm b, l2.map (ti τ W).symm, by simp, by simp⟩
  | refl x => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- **Corollary 12, transitivity**: two factorizations of `c` in `n` reflections are related by braid moves -/
theorem orbit (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) {t t' : Fin n → W} (ht : ∀ i, IsRefl (t i)) (htc : (List.ofFn t).prod = c)
    (ht' : ∀ i, IsRefl (t' i)) (htc' : (List.ofFn t').prod = c) : BraidEq (List.ofFn t) (List.ofFn t') := by
  obtain ⟨τ, hτ⟩ := exists_tau hh H.prim
  have h1 := t_reg τ H.reg
  rw [hτ] at h1
  have h2 := t_braid τ (single_orbit (t_fin τ hW) (t_dual τ (H.dual hW hh)) h1 (t := fun i => ti τ W (t i)) (t' := fun i => ti τ W (t' i))
    (fun i => (ti_refl' τ _).mpr (ht i)) (by rw [t_prod, htc]) (fun i => (ti_refl' τ _).mpr (ht' i)) (by rw [t_prod, htc']))
  have h3 : ∀ t : Fin n → W, (List.ofFn fun i => ti τ W (t i)).map (ti τ W).symm = List.ofFn t := fun t => by
    rw [List.map_ofFn]; congr 1; funext i; exact MulEquiv.symm_apply_apply _ _
  rwa [h3, h3] at h2

/-- `c` is not a product of fewer than `n` reflections -/
theorem rlen_c (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) : rlen c = n := by
  obtain ⟨τ, hτ⟩ := exists_tau hh H.prim
  have h1 := t_reg τ H.reg
  rw [hτ] at h1
  have h2 := (coxeter_length (t_fin τ hW) (t_dual τ (H.dual hW hh)) h1).2
  obtain ⟨t, ht1, ht2⟩ := H.len
  refine le_antisymm ?_ ?_
  · have := rlen_le (w := c) (l := List.ofFn t) (fun x hx => by obtain ⟨i, rfl⟩ := (List.mem_ofFn' t x).mp hx; exact ht1 i) ht2
    simpa using this
  · rw [← ti_rlen τ]
    refine le_iInf fun l => ?_
    exact_mod_cast h2 l.1 l.2.1 l.2.2

/-- in a factorization of `c` the reflection lengths add up to `n` iff the ranks do -/
theorem add_iff (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) {k : ℕ} {v : Fin k → W} (hv : (List.ofFn v).prod = c) :
    ∑ i, rlen (v i) = n ↔ ∑ i, (1 - mat (v i)).rank = n := by
  obtain ⟨τ, hτ⟩ := exists_tau hh H.prim
  have h1 := t_reg τ H.reg
  rw [hτ] at h1
  have h2 := rlen_add (t_fin τ hW) (t_dual τ (H.dual hW hh)) h1 (v := fun i => ti τ W (v i)) (by rw [t_prod, hv])
  simpa only [ti_rlen, ti_refl] using h2

/-- **Theorem B**: `ω` any primitive root of unity of order `k h`, `k = m + 1`; `c` satisfies (C) for `ω^(-k)`.
(1) a good map of degree `k h + 1` exists; (2) for each good map the fixed points are `Park` with the actions of `W` and of the generator; (3) the number of fixed points of each set of pairs. -/
theorem park {m : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) (H : CoxC W h (ω ^ (m + 1))⁻¹ c) (hW : IsFinIrr W) (hh : 0 < h) :
    (∃ θ, IsGoodMap W ((m + 1) * h + 1) θ) ∧
    (∀ θ, IsGoodMap W ((m + 1) * h + 1) θ → ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (VT θ) (LPark c (m + 1)) ∧
      (∀ w : W, ∀ x ∈ VT θ, mat w *ᵥ x ∈ VT θ ∧ Φ (mat w *ᵥ x) = Ract w (Φ x)) ∧
      (∀ x ∈ VT θ, ω • x ∈ VT θ ∧ Φ (ω • x) = Rgen c (Φ x))) ∧
    ∀ S : Set (W × ℕ), Set.ncard {a | a ∈ LPark c (m + 1) ∧ ∀ g ∈ S, Ract g.1 ((Rgen c)^[g.2] a) = a} =
      ((m + 1) * h + 1) ^ finrank ℂ (Efix ((fun g : W × ℕ => (g.1, (g.2 : ℤ))) '' S) ω) :=
  ⟨good_exists hW hh (H.dual hW hh) m hω H.reg, fun _ hθ => parking_prim hW hh (H.dual hW hh) m hω H.reg hθ, parking_fixed_prim hW hh (H.dual hW hh) m hω H.reg⟩

end CoxC

/-- **Theorem A**: for a regular element `c` of the eigenvalue `ρ` (a primitive root of unity of order `h`), and basic invariants of degrees at most `h` and basic fields,
the duality `d_i + d*_i = h` holds iff `c` is a product of `n` reflections -/
theorem theoremA (hW : IsFinIrr W) {h : ℕ} (hh : 0 < h) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ h) (hb : ∃ f d θ ds, BasicInv W f d ∧ BasicFields W f θ ds ∧ ∀ i, d i ≤ h)
    {c : W} (hc : IsRegFor W c ρ) : IsDuality W h ↔ ∃ t : Fin n → W, (∀ i, IsRefl (t i)) ∧ (List.ofFn t).prod = c := by
  refine ⟨fun hD => ?_, fun ht => CoxC.dual ⟨hρ, hb, hc, ht⟩ hW hh⟩
  obtain ⟨τ, hτ⟩ := exists_tau hh hρ
  have h1 := t_reg τ hc
  rw [hτ] at h1
  obtain ⟨t, h2, h3⟩ := (coxeter_length (t_fin τ hW) (t_dual τ hD) h1).1
  refine ⟨fun i => (ti τ W).symm (t i), fun i => (ti_refl' τ _).mp (by rw [MulEquiv.apply_symm_apply]; exact h2 i), (ti τ W).injective ?_⟩
  rw [← t_prod, ← h3]; congr 2; funext i; exact MulEquiv.apply_symm_apply _ _

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open Module Matrix

namespace NCL.CRG

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace Rp

variable {W : Type} [Group W] [Fintype W] (D : Rp σ W)

theorem cod_add_fin (w : W) : D.cod w + finrank ℂ (D.fixS w) = Fintype.card σ := by
  have := D.fix_le w; rw [cod]; omega

theorem range_cod (w : W) : finrank ℂ (LinearMap.range (D.act w - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ))) = D.cod w := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (D.act w - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ))
  rw [finrank_fintype_fun_eq_card] at h1
  have h2 := D.cod_add_fin w
  rw [fixS] at h2; omega

/-- when the codimensions add up, the fixed space of the product is contained in the fixed spaces of the factors -/
theorem fix_of_add {p q : W} (h : D.cod p + D.cod (p⁻¹ * q) = D.cod q) : D.fixS q ≤ D.fixS p := by
  have h1 : D.fixS p ⊓ D.fixS (p⁻¹ * q) ≤ D.fixS q := by
    rintro x ⟨hx, hy⟩
    have hx := D.mem_fixS.mp hx; have hy := D.mem_fixS.mp hy
    rw [act_mul] at hy
    refine D.mem_fixS.mpr ?_
    have h2 := congrArg (D.act p) hy
    rwa [act_act_inv, hx] at h2
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (D.fixS p) (D.fixS (p⁻¹ * q))
  have h3 : finrank ℂ ↥(D.fixS p ⊔ D.fixS (p⁻¹ * q)) ≤ Fintype.card σ := by
    have := Submodule.finrank_le (D.fixS p ⊔ D.fixS (p⁻¹ * q)); rwa [finrank_fintype_fun_eq_card] at this
  have a1 := D.cod_add_fin p; have a2 := D.cod_add_fin (p⁻¹ * q); have a3 := D.cod_add_fin q
  have h4 : D.fixS p ⊓ D.fixS (p⁻¹ * q) = D.fixS q := Submodule.eq_of_le_of_finrank_le h1 (by omega)
  rw [← h4]; exact inf_le_left

/-- smaller fixed space, larger image -/
theorem im_le {p q : W} (h : D.fixS q ≤ D.fixS p) : LinearMap.range (D.act p - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) ≤ LinearMap.range (D.act q - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) := by
  classical
  let K := Finset.univ.filter fun g : W => ∀ x ∈ D.fixS q, D.act g x = x
  have hmem : ∀ {g}, g ∈ K ↔ ∀ x ∈ D.fixS q, D.act g x = x := by simp [K]
  have hq : q ∈ K := hmem.mpr fun x hx => D.mem_fixS.mp hx
  have hp : p ∈ K := hmem.mpr fun x hx => D.mem_fixS.mp (h hx)
  have hmul : ∀ {g g'}, g ∈ K → g' ∈ K → g * g' ∈ K := fun hg hg' => hmem.mpr fun x hx => by rw [act_mul, hmem.mp hg' x hx, hmem.mp hg x hx]
  have hinv : ∀ {g}, g ∈ K → g⁻¹ ∈ K := fun {g} hg => hmem.mpr fun x hx => by
    conv_lhs => rw [← hmem.mp hg x hx]
    exact D.act_inv_act _ _
  let E : (σ → ℂ) →ₗ[ℂ] (σ → ℂ) := ∑ g ∈ K, D.act g
  have hE : ∀ x, E x = ∑ g ∈ K, D.act g x := fun x => by simp [E]
  have hEr : ∀ g ∈ K, ∀ x, E (D.act g x) = E x := by
    intro g hg x
    rw [hE, hE]
    refine Finset.sum_bij (fun w _ => w * g) (fun w hw => hmul hw hg) (fun _ _ _ _ h => mul_right_cancel h) (fun w hw => ⟨w * g⁻¹, hmul hw (hinv hg), by group⟩) fun w _ => by rw [act_mul]
  have hEl : ∀ g ∈ K, ∀ x, D.act g (E x) = E x := by
    intro g hg x
    rw [hE, map_sum]
    refine Finset.sum_bij (fun w _ => g * w) (fun w hw => hmul hg hw) (fun _ _ _ _ h => mul_left_cancel h) (fun w hw => ⟨g⁻¹ * w, hmul (hinv hg) hw, by group⟩) fun w _ => by rw [act_mul]
  have hKc : (K.card : ℂ) ≠ 0 := by
    have : 0 < K.card := Finset.card_pos.mpr ⟨q, hq⟩
    exact_mod_cast this.ne'
  have hr : LinearMap.range E = D.fixS q := by
    refine le_antisymm ?_ fun x hx => ⟨(K.card : ℂ)⁻¹ • x, ?_⟩
    · rintro _ ⟨x, rfl⟩; exact D.mem_fixS.mpr (hEl q hq x)
    · rw [map_smul, hE, Finset.sum_congr rfl fun g hg => hmem.mp hg x hx, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hKc, one_smul]
  have hk : ∀ g ∈ K, LinearMap.range (D.act g - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) ≤ LinearMap.ker E := by
    rintro g hg _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, hEr g hg, LinearMap.id_apply, sub_self]
  have hd := LinearMap.finrank_range_add_finrank_ker E
  rw [hr, finrank_fintype_fun_eq_card] at hd
  have h1 : LinearMap.range (D.act q - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) = LinearMap.ker E := by
    refine Submodule.eq_of_le_of_finrank_le (hk q hq) ?_
    rw [range_cod]; have := D.cod_add_fin q; omega
  rw [h1]; exact hk p hp

theorem inj_of_cod {c : W} (hc : D.cod c = Fintype.card σ) : Function.Injective (D.act c - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) := by
  have h1 := D.cod_add_fin c
  have h2 : D.fixS c = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact LinearMap.ker_eq_bot.mp h2

/-- `im (1 - q⁻¹ c)`-form: `q (x) - c (x)` runs through `(1 - c) Fix(q)` -/
theorem range_qc {q c : W} (hc : D.cod c = Fintype.card σ) (hq : D.cod q + D.cod (q⁻¹ * c) = Fintype.card σ) :
    LinearMap.range (D.act q - D.act c) = (D.fixS q).map (D.act c - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) := by
  have hinj := D.inj_of_cod hc
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨-u, ?_⟩
    have h1 := D.mem_fixS.mp hu
    simp only [LinearMap.sub_apply, map_neg, h1, LinearMap.id_apply]; abel
  · have h2 := (Submodule.equivMapOfInjective _ hinj (D.fixS q)).finrank_eq
    rw [← h2]
    have h3 : LinearMap.range (D.act q - D.act c) = (LinearMap.range (D.act (q⁻¹ * c) - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ))).map (D.act q) := by
      ext y; constructor
      · rintro ⟨x, rfl⟩
        refine ⟨_, ⟨-x, rfl⟩, ?_⟩
        simp only [LinearMap.sub_apply, LinearMap.id_apply, map_neg, map_sub, act_mul, act_act_inv]; abel
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        refine ⟨-x, ?_⟩
        simp only [LinearMap.sub_apply, LinearMap.id_apply, map_neg, map_sub, act_mul, act_act_inv]; abel
    have h4 := (Submodule.equivMapOfInjective _ (D.act_injective q) (LinearMap.range (D.act (q⁻¹ * c) - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)))).finrank_eq
    rw [h3, ← h4, range_cod]
    have := D.cod_add_fin q; omega

/-- **the order of the interval is the order of the fixed spaces** -/
theorem cod_between {p q c : W} (hc : D.cod c = Fintype.card σ) (hp : D.cod p + D.cod (p⁻¹ * c) = Fintype.card σ) (hq : D.cod q + D.cod (q⁻¹ * c) = Fintype.card σ)
    (h : D.fixS q ≤ D.fixS p) : D.cod p + D.cod (p⁻¹ * q) = D.cod q := by
  have him := D.im_le h
  have hS : LinearMap.range (D.act q - D.act c) ≤ LinearMap.range (D.act p - D.act c) := by
    rw [D.range_qc hc hq, D.range_qc hc hp]; exact Submodule.map_mono h
  have hpq : finrank ℂ (LinearMap.range (D.act p - D.act q)) = D.cod (p⁻¹ * q) := by
    have h3 : LinearMap.range (D.act p - D.act q) = (LinearMap.range (D.act (p⁻¹ * q) - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ))).map (D.act p) := by
      ext y; constructor
      · rintro ⟨x, rfl⟩
        refine ⟨_, ⟨-x, rfl⟩, ?_⟩
        simp only [LinearMap.sub_apply, LinearMap.id_apply, map_neg, map_sub, act_mul, act_act_inv]; abel
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        refine ⟨-x, ?_⟩
        simp only [LinearMap.sub_apply, LinearMap.id_apply, map_neg, map_sub, act_mul, act_act_inv]; abel
    have h4 := (Submodule.equivMapOfInjective _ (D.act_injective p) (LinearMap.range (D.act (p⁻¹ * q) - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)))).finrank_eq
    rw [h3, ← h4, range_cod]
  have hpc : finrank ℂ (LinearMap.range (D.act p - D.act c)) = Fintype.card σ - D.cod p := by
    have hinj := D.inj_of_cod hc
    rw [D.range_qc hc hp, ← (Submodule.equivMapOfInjective _ hinj (D.fixS p)).finrank_eq]
    have := D.cod_add_fin p; omega
  have hI : LinearMap.range (D.act p - D.act q) ≤ LinearMap.range (D.act q - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) ⊓ LinearMap.range (D.act p - D.act c) := by
    rintro _ ⟨u, rfl⟩
    refine ⟨?_, ?_⟩
    · have : (D.act p - D.act q) u = (D.act p - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) u - (D.act q - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) u := by simp
      rw [this]; exact Submodule.sub_mem _ (him ⟨u, rfl⟩) ⟨u, rfl⟩
    · have : (D.act p - D.act q) u = (D.act p - D.act c) u - (D.act q - D.act c) u := by simp
      rw [this]; exact Submodule.sub_mem _ ⟨u, rfl⟩ (hS ⟨u, rfl⟩)
  have htop : LinearMap.range (D.act q - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) ⊔ LinearMap.range (D.act p - D.act c) = ⊤ := by
    have h1 : LinearMap.range (D.act c - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [range_cod, hc, finrank_fintype_fun_eq_card])
    rw [eq_top_iff, ← h1]
    rintro _ ⟨u, rfl⟩
    have : (D.act c - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) u = (D.act p - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) u - (D.act p - D.act c) u := by simp
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (him ⟨u, rfl⟩)) (Submodule.mem_sup_right ⟨u, rfl⟩)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (D.act q - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ))) (LinearMap.range (D.act p - D.act c))
  rw [htop, finrank_top, finrank_fintype_fun_eq_card, range_cod, hpc] at hdim
  have hle := Submodule.finrank_mono hI
  rw [hpq] at hle
  have h5 := D.cod_mul p (p⁻¹ * q)
  rw [mul_inv_cancel_left] at h5
  have h6 : D.cod p ≤ Fintype.card σ := Nat.sub_le _ _
  omega

theorem eq_one_of_cod (hf : ∀ w : W, (∀ x, D.act w x = x) → w = 1) {w : W} (h : D.cod w = 0) : w = 1 := by
  refine hf w fun x => D.mem_fixS.mp ?_
  have h1 := D.cod_add_fin w
  have : D.fixS w = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_fintype_fun_eq_card]; omega)
  rw [this]; trivial

/-- **the fixed space determines the element of the interval** -/
theorem fix_inj (hf : ∀ w : W, (∀ x, D.act w x = x) → w = 1) {p q c : W} (hc : D.cod c = Fintype.card σ) (hp : D.cod p + D.cod (p⁻¹ * c) = Fintype.card σ)
    (hq : D.cod q + D.cod (q⁻¹ * c) = Fintype.card σ) (h : D.fixS q = D.fixS p) : p = q := by
  have h1 := D.cod_between hc hp hq h.le
  have h2 : D.cod p = D.cod q := by rw [cod, cod, h]
  exact inv_mul_eq_one.mp (D.eq_one_of_cod hf (by omega))

/-- partial products of an additive factorization -/
theorem partial_add {c : W} (hc : D.cod c = Fintype.card σ) {k : ℕ} {G : ℕ → W} (h0 : G 0 = 1) (h1 : G k = c)
    (h : ∑ i ∈ Finset.range k, D.cod ((G i)⁻¹ * G (i + 1)) = Fintype.card σ) :
    ∀ i j, i ≤ j → j ≤ k → D.cod (G i) + D.cod ((G i)⁻¹ * G j) = D.cod (G j) ∧ D.cod (G j) + D.cod ((G j)⁻¹ * c) = Fintype.card σ := by
  let S : ℕ → ℕ := fun j => ∑ i ∈ Finset.range j, D.cod ((G i)⁻¹ * G (i + 1))
  have hS : ∀ i l, D.cod ((G i)⁻¹ * G (i + l)) + S i ≤ S (i + l) := by
    intro i l
    induction l with
    | zero => rw [add_zero, inv_mul_cancel, cod_one, zero_add]
    | succ l ih =>
      have h2 := D.cod_mul ((G i)⁻¹ * G (i + l)) ((G (i + l))⁻¹ * G (i + l + 1))
      rw [show (G i)⁻¹ * G (i + l) * ((G (i + l))⁻¹ * G (i + l + 1)) = (G i)⁻¹ * G (i + l + 1) by group] at h2
      have h3 : S (i + (l + 1)) = S (i + l) + D.cod ((G (i + l))⁻¹ * G (i + l + 1)) := Finset.sum_range_succ _ _
      rw [show i + (l + 1) = i + l + 1 by ring] at h3 ⊢
      omega
  have hS' : ∀ i j, i ≤ j → D.cod ((G i)⁻¹ * G j) + S i ≤ S j := fun i j hij => by
    have := hS i (j - i); rwa [Nat.add_sub_cancel' hij] at this
  have hS0 : S 0 = 0 := rfl
  have hSk : S k = Fintype.card σ := h
  have key : ∀ j, j ≤ k → D.cod (G j) = S j ∧ D.cod ((G j)⁻¹ * c) + S j = Fintype.card σ := by
    intro j hj
    have h2 := hS' 0 j (Nat.zero_le _)
    have h3 := hS' j k hj
    rw [h0, inv_one, one_mul, hS0] at h2
    rw [h1, hSk] at h3
    have h4 := D.cod_mul (G j) ((G j)⁻¹ * c)
    rw [mul_inv_cancel_left, hc] at h4
    omega
  intro i j hij hj
  obtain ⟨a1, -⟩ := key i (hij.trans hj)
  obtain ⟨b1, b2⟩ := key j hj
  have h2 := hS' i j hij
  have h3 := D.cod_mul (G i) ((G i)⁻¹ * G j)
  rw [mul_inv_cancel_left] at h3
  omega

end Rp

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open Module Matrix

open NCL.CRG NCL.CRG.Rp

namespace ComplexParking

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- the noncrossing partitions: the interval `[1, c]` of the absolute order -/
def NCpart (c : W) : Set W := {p | rlen p + rlen (p⁻¹ * c) = n}

/-- the absolute order -/
def absLe (p q : W) : Prop := rlen p + rlen (p⁻¹ * q) = rlen q

/-- the chains `u W_(X_1) ⊆ ... ⊆ u W_(X_k)`, `X_i = Fix(π_i)`, `π_i` noncrossing partitions; `W_X` is the pointwise stabilizer of `X` -/
def ChainPark (c : W) (k : ℕ) : Set (Fin k → Set W) :=
  {C | (∃ u : W, ∃ π : Fin k → W, (∀ i, π i ∈ NCpart c) ∧ ∀ i, C i = cosetFix u (π i)) ∧ ∀ i j, i ≤ j → C i ⊆ C j}

/-- the partial product `v_0 v_1 ... v_(j-1)` -/
def pprod {k : ℕ} (v : Fin k → W) (j : ℕ) : W := ((List.ofFn v).take j).prod

/-- the chain of a parking function in the tuple form: `C_i = C W_(Fix(v_0 ... v_i))` -/
def toChain {k : ℕ} (a : Set W × (Fin (k + 1) → W)) (i : Fin k) : Set W :=
  {g | ∃ t ∈ a.1, ∃ s : W, (∀ y : Fin n → ℂ, mat (pprod a.2 (i + 1)) *ᵥ y = y → mat s *ᵥ y = y) ∧ g = t * s}

theorem pprod_zero {k : ℕ} (v : Fin k → W) : pprod v 0 = 1 := by simp [pprod]

theorem pprod_succ {k : ℕ} (v : Fin k → W) (i : Fin k) : pprod v ((i : ℕ) + 1) = pprod v i * v i := by
  rw [pprod, List.prod_take_succ _ _ (by simp), pprod]; simp

theorem pprod_all {k : ℕ} (v : Fin k → W) : pprod v k = (List.ofFn v).prod := by
  rw [pprod, List.take_of_length_le (by simp)]

theorem pprod_inv {k : ℕ} (v : Fin k → W) (i : Fin k) : (pprod v i)⁻¹ * pprod v ((i : ℕ) + 1) = v i := by
  rw [pprod_succ]; group

theorem mem_cosetFix_self (u p : W) : u ∈ cosetFix u p := ⟨1, fun y _ => by
  change (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ y = y; exact one_mulVec y, by rw [mul_one]⟩

theorem mat_inv_mulVec {p : W} {y : Fin n → ℂ} (h : mat p *ᵥ y = y) : mat p⁻¹ *ᵥ y = y := by
  conv_lhs => rw [← h]
  rw [← mat_mulVec, inv_mul_cancel]; change (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ y = y; exact one_mulVec y

theorem coset_fix_le {u u' p p' : W} (h : cosetFix u p ⊆ cosetFix u' p') : ∀ y : Fin n → ℂ, mat p' *ᵥ y = y → mat p *ᵥ y = y := by
  intro y hy
  obtain ⟨t0, h0, h1⟩ := h (mem_cosetFix_self u p)
  obtain ⟨t1, h2, h3⟩ := h ⟨p, fun _ h => h, rfl⟩
  have h4 : p = t0⁻¹ * t1 := by
    have : u * p = u' * t1 := h3
    rw [h1] at this
    have h5 : t0 * p = t1 := mul_left_cancel (a := u') (by rw [← mul_assoc]; exact this)
    rw [← h5]; group
  rw [h4, mat_mulVec, h2 y hy, mat_inv_mulVec (h0 y hy)]

theorem coset_mono {u p p' : W} (h : ∀ y : Fin n → ℂ, mat p' *ᵥ y = y → mat p *ᵥ y = y) : cosetFix u p ⊆ cosetFix u p' := by
  rintro _ ⟨t, ht, rfl⟩; exact ⟨t, fun y hy => ht y (h y hy), rfl⟩

namespace CoxC

variable {h : ℕ} {ρ : ℂ} {c : W}

section

variable [Fintype W]

theorem Rep_cod (c w : W) : (Rep c).cod w = (1 - mat w).rank := cod_rank' (fun _ => rfl) w

theorem Rep_fix (c w : W) (y : Fin n → ℂ) : y ∈ (Rep c).fixS w ↔ mat w *ᵥ y = y := (Rep c).mem_fixS

theorem Rep_one {c : W} : ∀ w : W, (∀ x, (Rep c).act w x = x) → w = 1 := fun _ hw => mat_ext hw

theorem cod_c' (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) : (Rep c).cod c = Fintype.card (Fin n) := by
  have h1 := H.add_iff hW hh (v := fun _ : Fin 1 => c) (by simp)
  simp only [Finset.univ_unique, Finset.sum_singleton] at h1
  rw [Rep_cod, h1.mp (H.rlen_c hW hh), Fintype.card_fin]

theorem mem_NC (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) (p : W) :
    p ∈ NCpart c ↔ (Rep c).cod p + (Rep c).cod (p⁻¹ * c) = Fintype.card (Fin n) := by
  have h1 := H.add_iff hW hh (v := ![p, p⁻¹ * c]) (by simp)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  rw [Rep_cod, Rep_cod, Fintype.card_fin, ← h1]; rfl

theorem mem_LPark (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) {k : ℕ} (a : Set W × (Fin (k + 1) → W)) :
    a ∈ LPark c k ↔ (∃ u, a.1 = cosetFix u (a.2 0)) ∧ (List.ofFn a.2).prod = c ∧ ∑ i, (Rep c).cod (a.2 i) = Fintype.card (Fin n) := by
  refine and_congr_right fun _ => and_congr_right fun h1 => ?_
  rw [H.add_iff hW hh h1, Fintype.card_fin]; simp only [Rep_cod]

end

/-- **the absolute order on the noncrossing partitions is the inclusion of the fixed spaces, and the fixed space determines the element** -/
theorem order (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) {p q : W} (hp : p ∈ NCpart c) (hq : q ∈ NCpart c) :
    (absLe p q ↔ ∀ y : Fin n → ℂ, mat q *ᵥ y = y → mat p *ᵥ y = y) ∧
    ((∀ y : Fin n → ℂ, mat q *ᵥ y = y ↔ mat p *ᵥ y = y) → p = q) := by
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  have hc := H.cod_c' hW hh
  have hp' := (H.mem_NC hW hh p).mp hp
  have hq' := (H.mem_NC hW hh q).mp hq
  have h3 := H.add_iff hW hh (v := ![p, p⁻¹ * q, q⁻¹ * c]) (by simp [mul_assoc])
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val, ← Rep_cod c] at h3
  have hq1 : rlen q + rlen (q⁻¹ * c) = n := hq
  rw [Fintype.card_fin] at hp' hq'
  refine ⟨⟨fun h1 y hy => ?_, fun h1 => ?_⟩, fun h1 => ?_⟩
  · have h1 : rlen p + rlen (p⁻¹ * q) = rlen q := h1
    rw [h1] at h3
    have h4 := h3.mp hq1
    exact (Rep_fix c p y).mp ((Rep c).fix_of_add (p := p) (q := q) (by omega) ((Rep_fix c q y).mpr hy))
  · have h4 := (Rep c).cod_between hc (by rw [Fintype.card_fin]; exact hp') (by rw [Fintype.card_fin]; exact hq') (fun y hy => (Rep_fix c p y).mpr (h1 y ((Rep_fix c q y).mp hy)))
    have h5 := h3.mpr (by omega)
    rw [← hq1] at h5
    have hfin : rlen (q⁻¹ * c) ≠ ⊤ := fun h6 => by rw [h6, add_top] at hq1; exact ENat.top_ne_coe n hq1
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
    have hfin' : rlen q ≠ ⊤ := fun h6 => by rw [h6, top_add] at hq1; exact ENat.top_ne_coe n hq1
    have hfin2 : rlen p + rlen (p⁻¹ * q) ≠ ⊤ := fun h6 => by rw [h6, top_add, hq1] at h5; exact ENat.top_ne_coe n h5
    obtain ⟨m1, hm1⟩ := ENat.ne_top_iff_exists.mp hfin'
    obtain ⟨m2, hm2⟩ := ENat.ne_top_iff_exists.mp hfin2
    change rlen p + rlen (p⁻¹ * q) = rlen q
    rw [← hm, ← hm1, ← hm2] at h5
    rw [← hm1, ← hm2]
    have : m2 + m = m1 + m := by exact_mod_cast h5
    exact_mod_cast (by omega : m2 = m1)
  · exact (Rep c).fix_inj Rep_one hc (by rw [Fintype.card_fin]; exact hp') (by rw [Fintype.card_fin]; exact hq')
      (Submodule.ext fun y => (Rep_fix c q y).trans ((h1 y).trans (Rep_fix c p y).symm))

section

variable [Fintype W]

/-- the partial products of a parking function -/
theorem pp_add (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) {k : ℕ} {v : Fin (k + 1) → W} (h1 : (List.ofFn v).prod = c)
    (h2 : ∑ i, (Rep c).cod (v i) = Fintype.card (Fin n)) : ∀ i j, i ≤ j → j ≤ k + 1 →
    (∀ y : Fin n → ℂ, mat (pprod v j) *ᵥ y = y → mat (pprod v i) *ᵥ y = y) ∧ pprod v j ∈ NCpart c := by
  intro i j hij hj
  obtain ⟨h3, h4⟩ := (Rep c).partial_add (H.cod_c' hW hh) (G := pprod v) (pprod_zero v) (by rw [pprod_all, h1]) (by
    rw [Finset.sum_range, ← h2]
    exact Finset.sum_congr rfl fun i _ => by rw [pprod_inv]) i j hij hj
  exact ⟨fun y hy => (Rep_fix c _ y).mp ((Rep c).fix_of_add h3 ((Rep_fix c _ y).mpr hy)), (H.mem_NC hW hh _).mpr h4⟩

end

theorem toChain_eq {k : ℕ} {a : Set W × (Fin (k + 1) → W)} {u : W} (h1 : a.1 = cosetFix u (a.2 0)) (i : Fin k)
    (h2 : ∀ y : Fin n → ℂ, mat (pprod a.2 (i + 1)) *ᵥ y = y → mat (a.2 0) *ᵥ y = y) : toChain a i = cosetFix u (pprod a.2 (i + 1)) := by
  ext g; constructor
  · rintro ⟨t, ht, s, hs, rfl⟩
    rw [h1] at ht
    obtain ⟨t', ht', rfl⟩ := ht
    exact ⟨t' * s, fun y hy => by rw [mat_mulVec, hs y hy, ht' y (h2 y hy)], by rw [mul_assoc]⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨u, by rw [h1]; exact mem_cosetFix_self _ _, s, hs, rfl⟩

theorem pprod_one {k : ℕ} (v : Fin (k + 1) → W) : pprod v 1 = v 0 := by
  have := pprod_succ v 0
  rw [Fin.val_zero, zero_add, pprod_zero, one_mul] at this; exact this

/-- **Lemma 11**: for `k ≥ 1` the parking functions in the tuple form are the chains of cosets, and the action of `W` is the left multiplication -/
theorem chains (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) {k : ℕ} (hk : 0 < k) :
    Set.BijOn (toChain (k := k)) (LPark c k) (ChainPark c k) ∧
    ∀ (w : W) (a : Set W × (Fin (k + 1) → W)) i, toChain (Ract w a) i = {g | ∃ t ∈ toChain a i, g = w * t} := by
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  have hc := H.cod_c' hW hh
  have key : ∀ a ∈ LPark c k, ∀ u, a.1 = cosetFix u (a.2 0) → ∀ i : Fin k, toChain a i = cosetFix u (pprod a.2 (i + 1)) := by
    intro a ha u hu i
    obtain ⟨-, h1, h2⟩ := (H.mem_LPark hW hh a).mp ha
    refine toChain_eq hu i fun y hy => ?_
    have := (H.pp_add hW hh h1 h2 1 (i + 1) (by omega) (by omega)).1 y hy
    rwa [pprod_one] at this
  refine ⟨⟨fun a ha => ?_, fun a ha a' ha' he => ?_, fun C hC => ?_⟩, fun w a i => ?_⟩
  · obtain ⟨⟨u, hu⟩, h1, h2⟩ := (H.mem_LPark hW hh a).mp ha
    refine ⟨⟨u, fun i => pprod a.2 (i + 1), fun i => (H.pp_add hW hh h1 h2 (i + 1) (i + 1) le_rfl (by omega)).2, key a ha u hu⟩, fun i j hij => ?_⟩
    rw [key a ha u hu, key a ha u hu]
    exact coset_mono (H.pp_add hW hh h1 h2 (i + 1) (j + 1) (by have : (i : ℕ) ≤ j := hij; omega) (by omega)).1
  · obtain ⟨⟨u, hu⟩, h1, h2⟩ := (H.mem_LPark hW hh a).mp ha
    obtain ⟨⟨u', hu'⟩, h1', h2'⟩ := (H.mem_LPark hW hh a').mp ha'
    have h3 : ∀ i : Fin k, cosetFix u (pprod a.2 (i + 1)) = cosetFix u' (pprod a'.2 (i + 1)) := fun i => by
      rw [← key a ha u hu, ← key a' ha' u' hu', he]
    have h4 : ∀ j, j ≤ k + 1 → pprod a.2 j = pprod a'.2 j := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · rw [pprod_zero, pprod_zero]
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        rcases Nat.lt_or_ge i k with h5 | h5
        · have h6 := h3 ⟨i, h5⟩
          exact (H.order hW hh (H.pp_add hW hh h1 h2 (i + 1) (i + 1) le_rfl hj).2 (H.pp_add hW hh h1' h2' (i + 1) (i + 1) le_rfl hj).2).2
            fun y => ⟨fun hy => coset_fix_le h6.le y hy, fun hy => coset_fix_le h6.ge y hy⟩
        · have : i + 1 = k + 1 := by omega
          rw [Nat.succ_eq_add_one, this, pprod_all, pprod_all, h1, h1']
    have h5 : a.2 = a'.2 := funext fun i => by
      rw [← pprod_inv a.2 i, ← pprod_inv a'.2 i, h4 _ (by omega), h4 _ (by omega)]
    refine Prod.ext ?_ h5
    have h6 := h3 ⟨0, hk⟩
    simp only [zero_add, pprod_one] at h6
    rw [hu, hu', h6]
  · obtain ⟨⟨u, π, hπ, hC⟩, hm⟩ := hC
    let g : ℕ → W := fun j => if j = 0 then 1 else if h : j - 1 < k then π ⟨j - 1, h⟩ else c
    have g0 : g 0 = 1 := if_pos rfl
    have g1 : ∀ i : Fin k, g (i + 1) = π i := fun i => by simp [g]
    have g2 : g (k + 1) = c := by simp [g]
    let v : Fin (k + 1) → W := fun i => (g i)⁻¹ * g (i + 1)
    have hG : ∀ j, j ≤ k + 1 → pprod v j = g j := by
      intro j
      induction j with
      | zero => intro _; rw [pprod_zero, g0]
      | succ j ih =>
        intro hj
        have := pprod_succ v ⟨j, by omega⟩
        rw [this, ih (by omega)]; exact mul_inv_cancel_left _ _
    have hprod : (List.ofFn v).prod = c := by rw [← pprod_all, hG _ le_rfl, g2]
    have hNg : ∀ j, j ≤ k + 1 → (Rep c).cod (g j) + (Rep c).cod ((g j)⁻¹ * c) = Fintype.card (Fin n) := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · rw [g0, inv_one, one_mul, cod_one, zero_add, hc]
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        rcases Nat.lt_or_ge i k with h5 | h5
        · have := g1 ⟨i, h5⟩
          rw [Nat.succ_eq_add_one, show g (i + 1) = π ⟨i, h5⟩ from this]; exact (H.mem_NC hW hh _).mp (hπ _)
        · have : i + 1 = k + 1 := by omega
          rw [Nat.succ_eq_add_one, this, g2, inv_mul_cancel, cod_one, add_zero, hc]
    have hstep : ∀ j, j < k + 1 → (Rep c).cod (g j) + (Rep c).cod ((g j)⁻¹ * g (j + 1)) = (Rep c).cod (g (j + 1)) := by
      intro j hj
      refine (Rep c).cod_between hc (hNg j (by omega)) (hNg (j + 1) (by omega)) fun y hy => ?_
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · rw [g0]; exact (Rep_fix c _ y).mpr (by change (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ y = y; exact one_mulVec y)
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        have h5 : i < k := by omega
        rcases Nat.lt_or_ge (i + 1) k with h6 | h6
        · have h7 := hm ⟨i, h5⟩ ⟨i + 1, h6⟩ (Fin.mk_le_mk.mpr (by omega))
          rw [hC, hC] at h7
          have e1 := g1 ⟨i, h5⟩; have e2 := g1 ⟨i + 1, h6⟩
          have e1 : g (i + 1) = π ⟨i, h5⟩ := e1
          have e2 : g (i + 1 + 1) = π ⟨i + 1, h6⟩ := e2
          rw [Nat.succ_eq_add_one] at hy ⊢
          rw [e2] at hy; rw [e1]
          exact (Rep_fix c _ y).mpr (coset_fix_le h7 y ((Rep_fix c _ y).mp hy))
        · have : i + 1 + 1 = k + 1 := by omega
          rw [Nat.succ_eq_add_one, this, g2] at hy
          have h8 : (Rep c).fixS c = ⊥ := by
            have := (Rep c).cod_add_fin c
            exact Submodule.finrank_eq_zero.mp (by omega)
          rw [h8, Submodule.mem_bot] at hy
          rw [hy]; exact Submodule.zero_mem _
    have hsum : ∀ j, j ≤ k + 1 → ∑ i ∈ Finset.range j, (Rep c).cod ((g i)⁻¹ * g (i + 1)) = (Rep c).cod (g j) := by
      intro j
      induction j with
      | zero => intro _; rw [Finset.sum_range_zero, g0, cod_one]
      | succ j ih => intro hj; rw [Finset.sum_range_succ, ih (by omega), hstep j (by omega)]
    have hv0 : v 0 = π ⟨0, hk⟩ := by
      have := g1 ⟨0, hk⟩
      change (g 0)⁻¹ * g (0 + 1) = _
      rw [g0, inv_one, one_mul]; exact this
    have hmem : (cosetFix u (v 0), v) ∈ LPark c k := (H.mem_LPark hW hh _).mpr ⟨⟨u, rfl⟩, hprod, by
      have := hsum (k + 1) le_rfl
      rw [g2, hc, Finset.sum_range] at this; exact this⟩
    refine ⟨_, hmem, funext fun i => ?_⟩
    rw [key _ hmem u rfl i, hC i, hG _ (by omega), g1]
  · ext g; constructor
    · rintro ⟨t, ⟨t', ht', rfl⟩, s, hs, rfl⟩
      exact ⟨t' * s, ⟨t', ht', s, hs, rfl⟩, by rw [mul_assoc]⟩
    · rintro ⟨_, ⟨t', ht', s, hs, rfl⟩, rfl⟩
      exact ⟨w * t', ⟨t', ht', rfl⟩, s, hs, by rw [mul_assoc]⟩

end CoxC

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open NCL.CRG NCL.CRG.Rp

namespace ComplexParking

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

theorem lf1_deg (u : Fin n → ℂ) : (lf1 u).totalDegree ≤ 1 := by
  refine (totalDegree_finsetSum_le fun s _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, totalDegree_X]

/-- **"regular" = "on no mirror"**: under the existence of basic invariants and fields and of one vector with trivial stabilizer, a vector with a non-trivial stabilizer is on a mirror -/
theorem mirror_of_stab (hfin : Finite W) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ}
    (hf : BasicInv W f d) (hθ : BasicFields W f θ ds) {v0 : Fin n → ℂ} (hv0 : ∀ w : W, mat w *ᵥ v0 = v0 → w = 1) {v : Fin n → ℂ} {w1 : W} (hw1 : w1 ≠ 1) (hv : mat w1 *ᵥ v = v) :
    ∃ r : W, IsRefl r ∧ mat r *ᵥ v = v := by
  classical
  haveI := hfin
  haveI := Fintype.ofFinite W
  let D : PDat (Fin n) W := { ρ := (Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp W.subtype, c := 1, p := f, q := θ, gen := fun p hp => hf.gen p hp, qgen := fun F hF => hθ.gen F hF }
  let F : MvPolynomial (Fin n) ℂ := (Matrix.of fun j s => pderiv s (f j) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)).det
  have hF : ∀ x, eval x F = (D.J x).det := fun x => by simp only [F]; rw [RingHom.map_det]; rfl
  have hF0 : F ≠ 0 := fun h => D.det_J_ne_zero v0 hv0 (by rw [← hF, h, map_zero])
  have hJs : ∀ x, (D.J x).det = 0 → ∃ w : W, w ≠ 1 ∧ mat w *ᵥ x = x := by
    intro x hx; by_contra h; push Not at h
    exact D.det_J_ne_zero x (fun w hw => by by_contra h1; exact h w h1 hw) hx
  have hsJ : ∀ (w : W) x, w ≠ 1 → mat w *ᵥ x = x → (D.J x).det = 0 := by
    intro w x hw hx
    have h1 : ∃ y, mat w *ᵥ y - y ≠ 0 := by
      by_contra h; push Not at h; exact hw (mat_ext fun y => sub_eq_zero.mp (h y))
    obtain ⟨y, hy⟩ := h1
    refine exists_mulVec_eq_zero_iff.mp ⟨_, hy, ?_⟩
    have h2 : D.J x * mat w = D.J x := by
      have h3 : D.J (mat w *ᵥ x) * mat w = D.J x := by
        ext i s
        have := congrFun (D.grad_inv (f i) w (fun x => hf.inv i w x) x) s
        rw [Matrix.mul_apply]
        refine Eq.trans ?_ this
        simp only [mulVec, dotProduct, transpose_apply]
        exact Finset.sum_congr rfl fun t _ => mul_comm _ _
      rwa [hx] at h3
    rw [mulVec_sub, mulVec_mulVec, h2, sub_self]
  obtain ⟨p, hp, hpv, hpF⟩ : ∃ p : MvPolynomial (Fin n) ℂ, Prime p ∧ eval v p = 0 ∧ p ∣ F := by
    have h1 : eval v F = 0 := by rw [hF]; exact hsJ w1 v hw1 hv
    have h2 := UniqueFactorizationMonoid.factors_prod hF0
    have h3 : eval v (UniqueFactorizationMonoid.factors F).prod = 0 := by
      obtain ⟨u, hu⟩ := h2
      have h4 := congrArg (eval v) hu
      rw [map_mul, h1] at h4
      exact (mul_eq_zero.mp h4).resolve_right ((u.isUnit.map (eval v)).ne_zero)
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at h3
    obtain ⟨p, hp, hp0⟩ := Multiset.mem_map.mp h3
    exact ⟨p, UniqueFactorizationMonoid.prime_of_factor p hp, hp0, (Multiset.dvd_prod hp).trans h2.dvd⟩
  have hrow : ∀ w : W, ∃ u : Fin n → ℂ, w ≠ 1 → u ≠ 0 ∧ ∀ x, mat w *ᵥ x = x → u ⬝ᵥ x = 0 := by
    intro w
    by_cases hw : w = 1
    · exact ⟨0, fun h => absurd hw h⟩
    · have h1 : mat w - 1 ≠ 0 := fun h => hw (mat_ext fun x => by rw [sub_eq_zero.mp h, one_mulVec])
      obtain ⟨i, hi⟩ : ∃ i, (mat w - 1) i ≠ 0 := Function.ne_iff.mp h1
      refine ⟨(mat w - 1) i, fun _ => ⟨hi, fun x hx => ?_⟩⟩
      have h2 : (mat w - 1) *ᵥ x = 0 := by rw [sub_mulVec, one_mulVec, hx, sub_self]
      exact congrFun h2 i
  choose u hu using hrow
  have hdvd : p ∣ ∏ w ∈ Finset.univ.filter (fun w : W => w ≠ 1), lf1 (u w) := by
    have h1 : (∏ w ∈ Finset.univ.filter (fun w : W => w ≠ 1), lf1 (u w)) ∈ vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span {p})) := by
      rw [mem_vanishingIdeal_iff]
      intro x hx
      have h2 : eval x p = 0 := by
        have := (mem_zeroLocus_iff.mp hx) p (Ideal.mem_span_singleton_self p)
        simpa using this
      obtain ⟨q, hq⟩ := hpF
      have h3 : (D.J x).det = 0 := by rw [← hF, hq, map_mul, h2, zero_mul]
      obtain ⟨w, hw, hwx⟩ := hJs x h3
      have h4 : eval x (∏ w ∈ Finset.univ.filter (fun w : W => w ≠ 1), lf1 (u w)) = 0 := by
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩) (by rw [lf1_eval]; exact (hu w hw).2 x hwx)
      simpa using h4
    rw [vanishingIdeal_zeroLocus_eq_radical, ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isRadical.radical] at h1
    exact Ideal.mem_span_singleton.mp h1
  obtain ⟨w, hw, hpw⟩ := (hp.dvd_finsetProd_iff _).mp hdvd
  have hw := (Finset.mem_filter.mp hw).2
  obtain ⟨hu0, -⟩ := hu w hw
  have hz : ∀ x, u w ⬝ᵥ x = 0 → eval x p = 0 := by
    obtain ⟨q, hq⟩ := hpw
    have hq0 : q ≠ 0 := by rintro rfl; exact lf1_ne hu0 (by rw [hq, mul_zero])
    have h1 := lf1_deg (u w)
    rw [hq, totalDegree_mul_of_isDomain hp.ne_zero hq0] at h1
    have h2 : p.totalDegree ≠ 0 := by
      intro h
      have h3 := totalDegree_eq_zero_iff_eq_C.mp h
      apply hp.not_unit
      rw [h3]
      refine (isUnit_iff_ne_zero.mpr fun h4 => hp.ne_zero ?_).map C
      rw [h3, h4, C_0]
    have h3 := totalDegree_eq_zero_iff_eq_C.mp (by omega : q.totalDegree = 0)
    intro x hx
    have h4 := congrArg (eval x) hq
    rw [lf1_eval, hx, map_mul] at h4
    refine (mul_eq_zero.mp h4.symm).resolve_right fun h5 => hq0 ?_
    rw [h3, eval_C] at h5
    rw [h3, h5, C_0]
  have hz' : ∀ x, eval x p = 0 → u w ⬝ᵥ x = 0 := fun x hx => by
    obtain ⟨q, hq⟩ := hpw
    rw [← lf1_eval, hq, map_mul, hx, zero_mul]
  let H : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (dotProductBilin ℂ ℂ (u w))
  have hH : ∀ x, x ∈ H ↔ u w ⬝ᵥ x = 0 := fun x => LinearMap.mem_ker
  let R : Rp (Fin n) W := CoxC.Rep 1
  have hcov : ∃ r : W, r ≠ 1 ∧ H ≤ R.fixS r := by
    let s : Finset (Subspace ℂ H) := (Finset.univ.filter fun r : W => r ≠ 1).image fun r => (R.fixS r).comap H.subtype
    have h1 : ⊤ ∈ s := by
      refine Subspace.top_mem_of_biUnion_eq_univ (s := s) (Set.eq_univ_of_forall fun x => ?_)
      obtain ⟨r, hr, hrx⟩ := hJs x.1 (by
        obtain ⟨q, hq⟩ := hpF
        rw [← hF, hq, map_mul, hz x.1 ((hH _).mp x.2), zero_mul])
      exact Set.mem_biUnion (x := (R.fixS r).comap H.subtype) (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩) (R.mem_fixS.mpr hrx)
    obtain ⟨r, hr, hrt⟩ := Finset.mem_image.mp h1
    refine ⟨r, (Finset.mem_filter.mp hr).2, fun x hx => ?_⟩
    have h2 : (⟨x, hx⟩ : H) ∈ (R.fixS r).comap H.subtype := by rw [hrt]; trivial
    exact h2
  obtain ⟨r, hr, hHr⟩ := hcov
  refine ⟨r, ?_, R.mem_fixS.mp (hHr ((hH v).mpr (hz' v hpv)))⟩
  have h1 : (1 - mat r).rank = R.cod r := (cod_rank' (fun _ => rfl) r).symm
  rw [IsRefl, h1]
  have h2 := R.cod_add_fin r
  have h3 := LinearMap.finrank_range_add_finrank_ker (dotProductBilin ℂ ℂ (u w))
  have h4 := Submodule.finrank_le (LinearMap.range (dotProductBilin ℂ ℂ (u w)))
  rw [finrank_self] at h4
  rw [finrank_fintype_fun_eq_card] at h3
  have h5 := Submodule.finrank_mono hHr
  have h6 : R.cod r ≠ 0 := fun h => hr (R.eq_one_of_cod CoxC.Rep_one h)
  change finrank ℂ (LinearMap.ker (dotProductBilin ℂ ℂ (u w))) ≤ _ at h5
  omega

/-- **regular vectors**: the stabilizer is trivial iff the vector is on no mirror -/
theorem reg_iff_mirror (hfin : Finite W) (hb : ∃ f d θ ds, BasicInv W f d ∧ BasicFields W f θ ds) (v : Fin n → ℂ) :
    (∀ w : W, mat w *ᵥ v = v → w = 1) ↔ ∀ r : W, IsRefl r → mat r *ᵥ v ≠ v := by
  obtain ⟨f, d, θ, ds, hf, hθ⟩ := hb
  obtain ⟨v0, hv0⟩ := exists_reg hfin
  refine ⟨fun h r hr hrv => ?_, fun h w hw => ?_⟩
  · have h1 := h r hrv
    rw [IsRefl, h1] at hr
    have h2 : 1 - mat (1 : W) = 0 := sub_self _
    rw [h2, Matrix.rank_zero] at hr; omega
  · by_contra h1
    obtain ⟨r, hr, hrv⟩ := mirror_of_stab hfin hf hθ hv0 h1 hw
    exact h r hr hrv

theorem regFor_iff_mirror (hfin : Finite W) (hb : ∃ f d θ ds, BasicInv W f d ∧ BasicFields W f θ ds) (c : W) (ζ : ℂ) :
    IsRegFor W c ζ ↔ ∃ v : Fin n → ℂ, (∀ r : W, IsRefl r → mat r *ᵥ v ≠ v) ∧ mat c *ᵥ v = ζ • v :=
  exists_congr fun v => and_congr_left fun _ => reg_iff_mirror hfin hb v

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

namespace ComplexParking

open NCL NCL.CRG NCL.CRG.Rp

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- some codegree is 0 -/
theorem exists_codeg_zero (hW : IsFinIrr W) {f : Fin n → MvPolynomial (Fin n) ℂ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ}
    (hθ : BasicFields W f θ ds) {v : Fin n → ℂ} (hv0 : v ≠ 0) : ∃ j, ds j = 0 := by
  obtain ⟨a, ha⟩ := hθ.gen (fun s => X s) (fun w x => by funext s; simp [mulVec, dotProduct])
  by_contra hcon; push Not at hcon
  have h1 : (fun t : ℂ => ∑ j, (eval (fun i => eval (t • v) (f i)) (a j) * t ^ ds j) • (fun s => eval v (θ j s))) = fun _ => v := by
    refine Continuous.ext_on (dense_compl_singleton (0 : ℂ)) ?_ continuous_const ?_
    · refine continuous_finsetSum _ fun j _ => ?_
      have e1 : Continuous fun t : ℂ => eval (fun i => eval (t • v) (f i)) (a j) :=
        (MvPolynomial.continuous_eval (a j)).comp (continuous_pi fun i => (MvPolynomial.continuous_eval (f i)).comp (continuous_id.smul continuous_const))
      exact (e1.mul (continuous_id.pow (ds j))).smul continuous_const
    · intro t ht
      have ht : t ≠ 0 := ht
      funext s
      have h2 := congrArg (eval (t • v)) (ha s)
      rw [eval_X, map_sum] at h2
      beta_reduce
      rw [Finset.sum_apply]
      refine mul_left_cancel₀ ht (Eq.trans ?_ h2.symm)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, eval_aeval, hom_eval (hθ.hom j s), Pi.smul_apply, smul_eq_mul, pow_succ]; ring
  have h3 := congrFun h1 0
  apply hv0; beta_reduce at h3
  rw [← h3]
  exact Finset.sum_eq_zero fun j _ => by rw [zero_pow (hcon j), mul_zero, zero_smul]

/-- **Existence of regular elements from the duality**: if `d_i + d*_i = h`, then for each primitive `h`-th root of unity `ρ` some element of `W` has an eigenvector of eigenvalue `ρ` with trivial stabilizer -/
theorem exists_regular (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ h) : ∃ c : W, IsRegFor W c ρ := by
  classical
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  obtain ⟨f, d, θ, ds, hf, hθ, hds⟩ := hD
  let D : PDat (Fin n) W := { ρ := (Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp W.subtype, c := 1, p := f, q := θ, gen := fun p hp => hf.gen p hp, qgen := fun F hF => hθ.gen F hF }
  obtain ⟨w0, hw0⟩ := hW.nontriv
  have hnt : ∃ x : Fin n → ℂ, x ≠ 0 := by
    by_contra h0; push Not at h0
    exact hw0 (mat_ext fun x => by rw [h0 x, mulVec_zero])
  obtain ⟨x0, hx0⟩ := hnt
  haveI : Nontrivial (Fin n → ℂ) := ⟨x0, 0, hx0⟩
  obtain ⟨last, hlast⟩ := exists_codeg_zero hW hθ hx0
  have hd0 := deg_pos hW.finite hf hθ
  have hdl : d last = h := by have := hds last; omega
  have hh : 0 < h := hdl ▸ hd0 last
  obtain ⟨v, hv⟩ := D.P_surj (Pi.single last 1)
  have hPv : ∀ i, eval v (f i) = (Pi.single last 1 : Fin n → ℂ) i := fun i => congrFun hv i
  have hv0 : v ≠ 0 := by
    rintro rfl
    have h1 := hom_eval (hf.hom last) 0 (0 : Fin n → ℂ)
    rw [smul_zero, hPv, Pi.single_eq_same, zero_pow (hd0 last).ne', zero_mul] at h1
    exact one_ne_zero h1
  have hPk : ∀ k : ℕ, D.P (ρ ^ k • v) = D.P v := fun k => funext fun i => by
    change eval (ρ ^ k • v) (f i) = eval v (f i)
    rw [hom_eval (hf.hom i), hPv]
    by_cases hi : i = last
    · rw [hi, hdl, ← pow_mul, mul_comm k h, pow_mul, hρ.pow_eq_one, one_pow, one_mul]
    · rw [Pi.single_eq_of_ne hi, mul_zero]
  have horb : ∀ k : ℕ, ∃ w : W, D.act w v = ρ ^ k • v := fun k => D.orbit (hPk k).symm
  obtain ⟨c, hc⟩ := horb 1
  rw [pow_one] at hc
  refine ⟨c, v, fun w1 hw1 => mat_ext fun x => sub_eq_zero.mp ?_, hc⟩
  let y : Fin n → ℂ := mat w1 *ᵥ x - x
  change y = 0
  have hJy : ∀ i, grad (f i) v ⬝ᵥ y = 0 := by
    intro i
    have h1 := D.grad_inv (f i) w1 (fun x => hf.inv i w1 x) v
    rw [show D.act w1 v = v from hw1] at h1
    change grad (f i) v ⬝ᵥ (mat w1 *ᵥ x - x) = 0
    rw [dotProduct_sub, dotProduct_mulVec, ← mulVec_transpose, show (mat w1)ᵀ *ᵥ grad (f i) v = grad (f i) v from h1, sub_self]
  obtain ⟨κ, hκ1, hκ0⟩ := NCBez.interp (Finset.univ.image fun w => D.act w v) v
    (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, D.act_one v⟩)
  let g : MvPolynomial (Fin n) ℂ := C 3 * (κ * κ) - C 2 * (κ * (κ * κ))
  have hg : ∀ z, eval z g = 3 * eval z κ ^ 2 - 2 * eval z κ ^ 3 := fun z => by simp [g]; ring
  have hgg : ∀ z, (eval z κ = 0 ∨ eval z κ = 1) → grad g z = 0 := by
    intro z hz
    simp only [g, grad_sub', grad_mul, grad_C, smul_zero, add_zero, map_mul, eval_C]
    rcases hz with hz | hz <;> rw [hz] <;> module
  let F : Fin n → MvPolynomial (Fin n) ℂ := fun s => ∑ w : W, C (D.act w v s) * sub (D.R w⁻¹) g
  have hF : ∀ x s, eval x (F s) = ∑ w, D.act w v s * eval (D.act w⁻¹ x) g := by
    intro x s; simp [F, NCL.eval_sub, act_apply]
  obtain ⟨a, ha⟩ := D.qgen F (by
    intro h x; funext s
    change eval (D.act h x) (F s) = D.act h (fun s => eval x (F s)) s
    have e : (fun s => eval x (F s)) = ∑ w, eval (D.act w⁻¹ x) g • D.act w v := by
      funext s; rw [hF]; simp [Finset.sum_apply, mul_comm]
    rw [e, hF, map_sum, Finset.sum_apply]
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun w => ?_
    rw [Equiv.coe_mulLeft, map_smul, ← act_mul, ← act_mul, mul_inv_cancel_left, _root_.mul_inv_rev, inv_inv, Pi.smul_apply, smul_eq_mul, mul_comm])
  have hval : ∀ (k : ℕ) (w : W), D.act w v = ρ ^ k • v ∧ D.act w⁻¹ (ρ ^ k • v) = v ∨ D.act w v ≠ ρ ^ k • v ∧ eval (D.act w⁻¹ (ρ ^ k • v)) κ = 0 := by
    intro k w
    by_cases hw : D.act w v = ρ ^ k • v
    · exact Or.inl ⟨hw, by rw [← hw, act_inv_act]⟩
    · refine Or.inr ⟨hw, hκ0 _ ?_ fun h1 => hw ?_⟩
      · obtain ⟨u, hu⟩ := horb k
        exact Finset.mem_image.mpr ⟨w⁻¹ * u, Finset.mem_univ _, by rw [act_mul, hu]⟩
      · have h2 := D.act_act_inv w (ρ ^ k • v)
        rwa [h1] at h2
  let N : ℕ → ℕ := fun k => (Finset.univ.filter fun w : W => D.act w v = ρ ^ k • v).card
  have hFv : ∀ k s, eval (ρ ^ k • v) (F s) = N k * (ρ ^ k * v s) := by
    intro k s
    rw [hF]
    have h2 : ∀ w, D.act w v s * eval (D.act w⁻¹ (ρ ^ k • v)) g = if D.act w v = ρ ^ k • v then ρ ^ k * v s else 0 := by
      intro w
      rcases hval k w with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [if_pos h3, h4, h3, hg, hκ1, Pi.smul_apply, smul_eq_mul]; ring
      · rw [if_neg h3, hg, h4]; ring
    simp only [h2]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hgsum : ∀ (ι : Type) (S : Finset ι) (p : ι → MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ), grad (∑ i ∈ S, p i) z = ∑ i ∈ S, grad (p i) z := by
    intro ι S p z; funext s; simp [grad, Finset.sum_apply]
  have hFg : ∀ k s, grad (F s) (ρ ^ k • v) = 0 := by
    intro k s
    rw [hgsum]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [grad_mul, grad_C, smul_zero, add_zero, grad_sub]
    have : grad g (D.R w⁻¹ *ᵥ (ρ ^ k • v)) = 0 := by
      refine hgg _ ?_
      rcases hval k w with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · right; rw [← act_apply, h4, hκ1]
      · left; rw [← act_apply, h4]
    rw [this, mulVec_zero, smul_zero]
  have hgr : ∀ {p : MvPolynomial (Fin n) ℂ} {m : ℕ}, p.IsHomogeneous (m + 1) → ∀ t : ℂ, grad p (t • v) = t ^ m • grad p v := by
    intro p m hp t; funext s
    have h1 := hom_eval (hp.pderiv (i := s)) t v
    rw [Nat.add_sub_cancel] at h1; exact h1
  let A : Fin n → ℂ := fun j => eval (D.P v) (a j)
  have e1 : ∀ k s, ∑ j, A j * (ρ ^ k) ^ ds j * eval v (θ j s) * ρ ^ k = N k * (ρ ^ k * v s) := by
    intro k s
    rw [← hFv, ha, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, eval_aeval, hom_eval (hθ.hom j s), pow_succ]
    change eval (D.P v) (a j) * _ * _ * _ = eval (D.P (ρ ^ k • v)) (a j) * _
    rw [hPk]; ring
  have e2 : ∀ k s, ∑ j, A j * (ρ ^ k) ^ ds j * (grad (θ j s) v ⬝ᵥ y) = 0 := by
    intro k s
    have h1 : grad (F s) (ρ ^ k • v) ⬝ᵥ y = 0 := by rw [hFg, zero_dotProduct]
    rw [ha, hgsum, sum_dotProduct] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [grad_mul, add_dotProduct, smul_dotProduct, smul_dotProduct, hgr (hθ.hom j s), smul_dotProduct]
    have h2 : grad (aeval D.p (a j)) (ρ ^ k • v) ⬝ᵥ y = 0 := by
      rw [D.grad_comp, mulVec_transpose, ← dotProduct_mulVec]
      have : D.J (ρ ^ k • v) *ᵥ y = 0 := by
        funext i
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (hd0 i).ne'
        have h3 := hgr (p := f i) (m := m) (by have := hf.hom i; rwa [hm] at this) (ρ ^ k)
        change grad (f i) (ρ ^ k • v) ⬝ᵥ y = 0
        rw [h3, smul_dotProduct, hJy, smul_zero]
      rw [this, dotProduct_zero]
    rw [h2, smul_zero, add_zero, eval_aeval]
    change eval (D.P v) (a j) * _ * _ = eval (D.P (ρ ^ k • v)) (a j) • _
    rw [hPk, smul_eq_mul, smul_eq_mul]; ring
  have hρ0 : ρ ≠ 0 := hρ.ne_zero hh.ne'
  have hchar : ∀ j, ∑ k ∈ Finset.range h, (ρ ^ k) ^ ds j = if ds j = 0 then (h : ℂ) else 0 := by
    intro j
    split_ifs with hj
    · simp [hj]
    · have h1 : ∀ k, (ρ ^ k) ^ ds j = (ρ ^ ds j) ^ k := fun k => by rw [← pow_mul, ← pow_mul, mul_comm]
      simp only [h1]
      have h2 : ρ ^ ds j ≠ 1 := fun h3 => by
        have h4 := Nat.le_of_dvd (Nat.pos_of_ne_zero hj) ((hρ.pow_eq_one_iff_dvd _).mp h3)
        have := hds j; have := hd0 j; omega
      rw [geom_sum_eq h2, ← pow_mul, mul_comm, pow_mul, hρ.pow_eq_one, one_pow, sub_self, zero_div]
  choose! l hl using fun j hj => schur_field hW hθ j hj
  let Λ : ℂ := ∑ j, if ds j = 0 then A j * h * l j else 0
  let M : ℕ := ∑ k ∈ Finset.range h, N k
  have hM : (M : ℂ) ≠ 0 := by
    have h1 : 0 < N 0 := Finset.card_pos.mpr ⟨1, by simp [D.act_one]⟩
    have h2 : N 0 ≤ M := Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hh)
    exact_mod_cast (by omega : M ≠ 0)
  have E1 : ∀ s, Λ * v s = M * v s := by
    intro s
    have h1 : ∀ k, ∑ j, A j * (ρ ^ k) ^ ds j * eval v (θ j s) = N k * v s := fun k => by
      have h2 := e1 k s
      rw [← Finset.sum_mul] at h2
      exact mul_right_cancel₀ (pow_ne_zero k hρ0) (h2.trans (by ring))
    have h3 : ∑ k ∈ Finset.range h, ∑ j, A j * (ρ ^ k) ^ ds j * eval v (θ j s) = M * v s := by
      simp only [h1]; rw [← Finset.sum_mul, ← Nat.cast_sum]
    rw [← h3, Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hchar]
    split_ifs with hj
    · rw [hl j hj, map_mul, eval_C, eval_X]; ring
    · ring
  have E2 : ∀ s, Λ * y s = 0 := by
    intro s
    have h3 : ∑ k ∈ Finset.range h, ∑ j, A j * (ρ ^ k) ^ ds j * (grad (θ j s) v ⬝ᵥ y) = 0 :=
      Finset.sum_eq_zero fun k _ => e2 k s
    rw [← h3, Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hchar]
    split_ifs with hj
    · have h4 : grad (θ j s) v ⬝ᵥ y = l j * y s := by
        rw [hl j hj, grad_mul, grad_C, smul_zero, add_zero, eval_C, smul_dotProduct, smul_eq_mul]
        congr 1
        rw [show grad (X s : MvPolynomial (Fin n) ℂ) v = Pi.single s 1 from by
          funext t; simp only [grad, pderiv_X]
          by_cases h5 : t = s
          · subst h5; simp
          · simp [Pi.single_apply, h5, Ne.symm h5]]
        rw [single_dotProduct, one_mul]
      rw [h4]; ring
    · ring
  have hΛ : Λ ≠ 0 := by
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hv0
    exact mul_right_cancel₀ hs (E1 s) ▸ hM
  exact funext fun s => (mul_eq_zero.mp (E2 s)).resolve_left hΛ

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

namespace ComplexParking

open NCL NCL.CRG NCL.CRG.Rp

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- under the duality each regular element for a primitive `h`-th root of unity satisfies condition (C) -/
theorem coxC_of_duality (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ h) {c : W} (hc : IsRegFor W c ρ) : CoxC W h ρ c := by
  have hh := duality_pos hW hD
  obtain ⟨f, d, θ, ds, hf, hθ, hds⟩ := id hD
  have hb : ∃ f d θ ds, BasicInv W f d ∧ BasicFields W f θ ds ∧ ∀ i, d i ≤ h := ⟨f, d, θ, ds, hf, hθ, fun i => by have := hds i; omega⟩
  exact ⟨hρ, hb, hc, (theoremA hW hh hρ hb hc).mp hD⟩

/-- under the duality the regular elements for `ρ` form one conjugacy class -/
theorem regular_conj (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ h) {c c' : W} (hc : IsRegFor W c ρ) (hc' : IsRegFor W c' ρ) :
    ∃ w : W, c' = w * c * w⁻¹ := by
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  have hh := duality_pos hW hD
  obtain ⟨c0, hc0⟩ := exists_regular hW hD (Complex.isPrimitiveRoot_exp h hh.ne')
  obtain ⟨D, hDh, -, hR⟩ := exists_datum hW hD hc0
  obtain ⟨v, hv, hcv⟩ := hc
  obtain ⟨v', hv', hcv'⟩ := hc'
  have hact : ∀ w x, D.act w x = mat w *ᵥ x := fun w x => by rw [act_apply, hR]
  obtain ⟨w0, hw0⟩ := hW.nontriv
  have hz : ∀ (u : W) (x : Fin n → ℂ), mat u *ᵥ x = ρ • x → ∀ j, j ≠ D.last → D.P x j = 0 := by
    intro u x hx j hj
    have h1 := congrFun (D.P_act u x) j
    rw [hact, hx, D.P_smul] at h1
    have h1 : ρ ^ D.d j * D.P x j = D.P x j := h1
    have h2 : ρ ^ D.d j ≠ 1 := fun h3 => by
      have h4 := Nat.le_of_dvd (by have := D.d_ge j; omega) ((hρ.pow_eq_one_iff_dvd _).mp h3)
      have := D.d_lt j hj; omega
    have h3 : (ρ ^ D.d j - 1) * D.P x j = 0 := by rw [sub_mul, h1, one_mul, sub_self]
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr h2)
  have hv0 : v ≠ 0 := fun h0 => hw0 (hv w0 (by rw [h0, mulVec_zero]))
  have hPl : D.P v D.last ≠ 0 := fun h0 => hv0 (D.P_eq_zero (funext fun j => by
    by_cases hj : j = D.last
    · rw [hj, h0]; rfl
    · exact hz c v hcv j hj))
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (D.P v' D.last / D.P v D.last) hh
  obtain ⟨w, hw⟩ := D.orbit (x := t • v) (x' := v') (by
    funext j; rw [D.P_smul]
    change t ^ D.d j * D.P v j = _
    by_cases hj : j = D.last
    · rw [hj, D.d_last, hDh, ht, div_mul_cancel₀ _ hPl]
    · rw [hz c v hcv j hj, hz c' v' hcv' j hj, mul_zero])
  refine ⟨w, ?_⟩
  have h1 : c' * (w * c * w⁻¹)⁻¹ = 1 := by
    refine hv' _ ?_
    rw [← hact, ← hw]
    have e1 : ∀ x : Fin n → ℂ, D.act c' (D.act w (t • v)) = ρ • D.act w (t • v) := fun _ => by rw [hw, hact, hcv']
    have e2 : D.act c⁻¹ v = ρ⁻¹ • v := by
      have h2 : D.act c v = ρ • v := by rw [hact, hcv]
      have h3 := D.act_inv_act c v
      rw [h2, map_smul] at h3
      rw [← h3, smul_smul, inv_mul_cancel₀ (hρ.ne_zero hh.ne'), one_smul]
      rw [h3]
    have e3 : (w * c * w⁻¹)⁻¹ = w * c⁻¹ * w⁻¹ := by group
    rw [act_mul, e3, act_mul, act_inv_act, act_mul, map_smul, e2, smul_comm t, map_smul, map_smul, e1 0, smul_smul, inv_mul_cancel₀ (hρ.ne_zero hh.ne'), one_smul]
  exact mul_inv_eq_one.mp h1

/-- a regular element for `ρ` has the order of `ρ` -/
theorem regular_order {h : ℕ} {ρ : ℂ} (hρ : IsPrimitiveRoot ρ h) {c : W} (hc : IsRegFor W c ρ) (hW : IsFinIrr W) : orderOf c = h := by
  obtain ⟨v, hv, hcv⟩ := hc
  obtain ⟨w0, hw0⟩ := hW.nontriv
  have hv0 : v ≠ 0 := fun h0 => hw0 (hv w0 (by rw [h0, mulVec_zero]))
  have h1 : ∀ k : ℕ, mat (c ^ k) *ᵥ v = ρ ^ k • v := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, one_smul]; change (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v = v; exact one_mulVec v
    | succ k ih => rw [pow_succ, mat_mulVec, hcv, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (hv _ (by rw [h1, hρ.pow_eq_one, one_smul]))) ((hρ.pow_eq_one_iff_dvd _).mp ?_)
  have h2 := h1 (orderOf c)
  rw [pow_orderOf_eq_one] at h2
  have h3 : v = ρ ^ orderOf c • v := by
    refine Eq.trans ?_ h2
    change v = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v; rw [one_mulVec]
  obtain ⟨s, hs⟩ := Function.ne_iff.mp hv0
  have h4 := congrFun h3 s
  exact (mul_right_cancel₀ hs ((one_mul (v s)).trans h4)).symm

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Filter Topology

namespace ComplexParking

open NCL NCL.CRG

open NCL.Dat (grad hom_eval)

variable {n : ℕ}

local notation "S" => MvPolynomial (Fin n) ℂ

/-- the invariants separate the orbits -/
theorem orbit_inv {W : Subgroup (GL (Fin n) ℂ)} (hfin : Finite W) {f : Fin n → S} {d : Fin n → ℕ} (hf : BasicInv W f d) {x x' : Fin n → ℂ} (h : ∀ i, eval x (f i) = eval x' (f i)) :
    ∃ w : W, mat w *ᵥ x = x' := by
  classical
  haveI := hfin
  haveI := Fintype.ofFinite W
  by_contra hne
  push Not at hne
  let Z := (Finset.univ.image fun w : W => mat w *ᵥ x) ∪ (Finset.univ.image fun w : W => mat w *ᵥ x')
  obtain ⟨g, hg⟩ := NCBez.interp' Z (fun z => if z ∈ Finset.univ.image (fun w : W => mat w *ᵥ x) then (1 : ℂ) else 0)
  obtain ⟨q, hq⟩ := hf.gen (avg (W := W) g) (avg_isInv g)
  have h1 : eval x (avg (W := W) g) = 1 := by
    rw [avg_apply, map_mul, eval_C, map_sum]
    have h2 : ∀ w : W, eval x (sb w g) = 1 := fun w => by
      have hm : mat w *ᵥ x ∈ Finset.univ.image (fun w : W => mat w *ᵥ x) := Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
      rw [eval_sb, hg _ (Finset.mem_union_left _ hm), if_pos hm]
    simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ cardW
  have h2 : eval x' (avg (W := W) g) = 0 := by
    rw [avg_apply, map_mul, eval_C, map_sum]
    have h2 : ∀ w : W, eval x' (sb w g) = 0 := fun w => by
      have hm : mat w *ᵥ x' ∉ Finset.univ.image (fun w : W => mat w *ᵥ x) := by
        intro hm
        obtain ⟨u, -, hu⟩ := Finset.mem_image.mp hm
        refine hne (w⁻¹ * u) ?_
        have hu : mat u *ᵥ x = mat w *ᵥ x' := hu
        rw [mat_mulVec, hu, ← mat_mulVec, inv_mul_cancel]; change (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ x' = x'; exact one_mulVec x'
      rw [eval_sb, hg _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩)), if_neg hm]
    simp only [h2, Finset.sum_const_zero, mul_zero]
  rw [hq, eval_aeval] at h1 h2
  rw [show (fun i => eval x (f i)) = fun i => eval x' (f i) from funext h, h2] at h1
  exact zero_ne_one h1

theorem Jac_poly (f : Fin n → S) : ∃ F : S, ∀ x, eval x F = (Jac f x).det := by
  classical
  exact ⟨(Matrix.of fun i s => pderiv s (f i) : Matrix (Fin n) (Fin n) S).det, fun x => by rw [RingHom.map_det]; rfl⟩

theorem hom_of_smul {F : S} {D : ℕ} (h : ∀ (t : ℂ) x, eval (t • x) F = t ^ D * eval x F) : F.IsHomogeneous D := by
  have h1 : F = homogeneousComponent D F := by
    refine pext fun x => ?_
    let P : Polynomial ℂ := ∑ m ∈ Finset.range (F.totalDegree + 1), Polynomial.C (eval x (homogeneousComponent m F)) * Polynomial.X ^ m
    have h2 : P = Polynomial.C (eval x F) * Polynomial.X ^ D := by
      refine Polynomial.funext fun t => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm, ← h t x]
      conv_rhs => rw [← sum_homogeneousComponent F]
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [hom_eval (homogeneousComponent_isHomogeneous m F), mul_comm]
    have h3 := congrArg (fun p => Polynomial.coeff p D) h2
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_true, mul_one, mul_ite, mul_zero] at h3
    rw [← h3, Finset.sum_ite_eq]
    split_ifs with h4
    · rfl
    · rw [homogeneousComponent_eq_zero _ _ (by rw [Finset.mem_range] at h4; omega), map_zero]
  rw [h1]; exact homogeneousComponent_isHomogeneous _ _

/-- **the subgroup theorem**: `W' ≤ W` with basic invariants of both, the degrees of `W` at most `h`, and an element of `W'` that is regular in `W` for a primitive `h`-th root of unity: then `W' = W` -/
theorem subgroup_eq {W W' : Subgroup (GL (Fin n) ℂ)} (hfin : Finite W) (hle : W' ≤ W) {f f' : Fin n → S} {d d' : Fin n → ℕ} (hf : BasicInv W f d) (hf' : BasicInv W' f' d')
    {h : ℕ} (hd : ∀ i, d i ≤ h) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ h) (hh : 0 < h) {v : Fin n → ℂ} (hv : ∀ w : W, mat w *ᵥ v = v → w = 1) (hJ : (Jac f v).det ≠ 0)
    {c : W'} (hc : mat c *ᵥ v = ρ • v) : W' = W := by
  classical
  have hfin' : Finite W' := Finite.of_injective _ (Subgroup.inclusion_injective hle)
  have hinv' : ∀ i, IsInv W' (f i) := fun i w x => hf.inv i ⟨w.1, hle w.2⟩ x
  choose φ hφ using fun i => hf'.gen (f i) (hinv' i)
  let P' : (Fin n → ℂ) → Fin n → ℂ := fun x i => eval x (f' i)
  let M : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := Jac φ
  have hchain : ∀ x, Jac f x = M (P' x) * Jac f' x := by
    intro x; ext i s
    change eval x (pderiv s (f i)) = _
    rw [hφ i, NCBez.pderiv_aeval, map_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun t _ => by rw [map_mul, eval_aeval]; rfl
  have hMv : (M (P' v)).det ≠ 0 := fun h0 => hJ (by rw [hchain, det_mul, h0, zero_mul])
  have hJ' : (Jac f' v).det ≠ 0 := fun h0 => hJ (by rw [hchain, det_mul, h0, mul_zero])
  have hpos : ∀ {g : Fin n → S} {e : Fin n → ℕ}, (∀ i, (g i).IsHomogeneous (e i)) → (Jac g v).det ≠ 0 → ∀ i, 0 < e i := by
    intro g e hg hdet i
    by_contra h0
    have h1 := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp ((hg i).totalDegree_le.trans (by omega)))
    exact hdet (det_eq_zero_of_row_eq_zero i fun s => by change eval v (pderiv s (g i)) = 0; rw [h1, pderiv_C, map_zero])
  have hd0 := hpos hf.hom hJ
  have hd0' := hpos hf'.hom hJ'
  have hP's : ∀ (t : ℂ) x i, P' (t • x) i = t ^ d' i * P' x i := fun t x i => hom_eval (hf'.hom i) t x
  have hMs : ∀ t : ℂ, t ≠ 0 → ∀ i j, M (P' (t • v)) i j * t ^ (d' j - 1) = t ^ (d i - 1) * M (P' v) i j := by
    intro t ht i j
    have h1 : M (P' (t • v)) * diagonal (fun i => t ^ (d' i - 1)) * Jac f' v = diagonal (fun i => t ^ (d i - 1)) * M (P' v) * Jac f' v := by
      rw [mul_assoc, ← Jac_smul hf'.hom, ← hchain, mul_assoc, ← hchain, Jac_smul hf.hom]
    have hu : IsUnit (Jac f' v) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hJ')
    have h2 := congrFun (congrFun (hu.mul_left_injective h1) i) j
    rwa [mul_diagonal, diagonal_mul] at h2
  have hdeg : ∀ i j, M (P' v) i j ≠ 0 → d i = d' j := by
    intro i j hij
    have h1 : d' j ≤ d i := by
      by_contra hlt
      have hcont : Continuous fun t : ℂ => M (P' (t • v)) i j * t ^ (d' j - d i) := by
        have e1 : Continuous fun t : ℂ => P' (t • v) := continuous_pi fun k => (MvPolynomial.continuous_eval (f' k)).comp (continuous_id.smul continuous_const)
        exact ((MvPolynomial.continuous_eval (pderiv j (φ i))).comp e1).mul (continuous_id.pow _)
      have h2 : (fun t : ℂ => M (P' (t • v)) i j * t ^ (d' j - d i)) = fun _ => M (P' v) i j := by
        refine Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hcont continuous_const fun t ht => ?_
        have ht : t ≠ 0 := ht
        have h3 := hMs t ht i j
        have h4 := hd0 i
        rw [show d' j - 1 = (d' j - d i) + (d i - 1) by omega, pow_add, ← mul_assoc, mul_comm (t ^ (d i - 1))] at h3
        exact mul_right_cancel₀ (pow_ne_zero _ ht) h3
      have h5 := congrFun h2 0
      beta_reduce at h5
      rw [zero_pow (by omega), mul_zero] at h5
      exact hij h5.symm
    have h2 := hMs ρ (hρ.ne_zero hh.ne') i j
    have h3 : P' (ρ • v) = P' v := by rw [← hc]; exact funext fun k => hf'.inv k c v
    rw [h3, mul_comm] at h2
    have h4 := mul_right_cancel₀ hij h2
    have h5 := hd0 i; have h6 := hd0' j; have h7 := hd i
    have h8 := hρ.pow_inj (by omega) (by omega) h4
    omega
  have hsum : ∑ i, (d i - 1) = ∑ j, (d' j - 1) := by
    rw [det_apply'] at hMv
    obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hMv
    have h1 : ∀ i, M (P' v) (σ i) i ≠ 0 := fun i => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) i (Finset.mem_univ i)
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun i _ => by rw [hdeg _ _ (h1 i)]
  have hdet0 : (M 0).det ≠ 0 := by
    obtain ⟨F, hF⟩ := Jac_poly f
    obtain ⟨F', hF'⟩ := Jac_poly f'
    obtain ⟨m, hm⟩ := Jac_poly φ
    have h1 : F = F' * aeval f' m := pext fun x => by
      rw [map_mul, eval_aeval, hm, hF, hF', hchain, det_mul, mul_comm]
    have hhom : ∀ {g : Fin n → S} {e : Fin n → ℕ} {G : S}, (∀ i, (g i).IsHomogeneous (e i)) → (∀ x, eval x G = (Jac g x).det) → G.IsHomogeneous (∑ i, (e i - 1)) := by
      intro g e G hg hG
      refine hom_of_smul fun t x => ?_
      rw [hG, hG, Jac_smul hg, det_mul, det_diagonal, Finset.prod_pow_eq_pow_sum]
    have h2 := hhom hf.hom hF
    have h3 := hhom hf'.hom hF'
    have hF'0 : F' ≠ 0 := fun h0 => hJ' (by rw [← hF', h0, map_zero])
    have h4 := comp_of_hom h2 (∑ i, (d i - 1))
    rw [if_pos rfl, h1, comp_mul h3, hsum] at h4
    have h5 := mul_left_cancel₀ hF'0 h4
    unfold ComplexParking.hc at h5
    rw [if_pos le_rfl, Nat.sub_self, homogeneousComponent_zero] at h5
    have h6 : ∀ x, (M (P' x)).det = (aeval f' m).coeff 0 := fun x => by
      have h7 := congrArg (eval x) h5
      rw [eval_C, eval_aeval, hm] at h7; exact h7.symm
    have h7 : P' 0 = 0 := funext fun i => by
      have := hP's 0 0 i
      rw [smul_zero, zero_pow (hd0' i).ne', zero_mul] at this; exact this
    rw [← h7, h6, ← h6 v]; exact hMv
  let Φ : (Fin n → ℂ) → Fin n → ℂ := fun z i => eval z (φ i)
  have hΦP : ∀ x i, Φ (P' x) i = eval x (f i) := fun x i => by conv_rhs => rw [hφ i, eval_aeval]
  have hder : HasStrictFDerivAt Φ (LinearMap.toContinuousLinearMap (M 0).mulVecLin) 0 := by
    rw [hasStrictFDerivAt_pi']
    intro j
    refine (NCL.hasStrictFDerivAt_eval (φ j) 0).congr_fderiv ?_
    ext v
    simp [mulVec, dotProduct, M, Jac, grad]
  have hinj : ∃ U ∈ 𝓝 (0 : Fin n → ℂ), Set.InjOn Φ U := by
    let L : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) := (LinearEquiv.ofInjectiveEndo (M 0).mulVecLin (LinearMap.ker_eq_bot.mp (by
      rw [LinearMap.ker_eq_bot']; intro x hx
      exact Matrix.eq_zero_of_mulVec_eq_zero hdet0 hx))).toContinuousLinearEquiv
    have h1 : HasStrictFDerivAt Φ (L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) 0 := hder.congr_fderiv (by ext; rfl)
    exact ⟨_, (h1.toOpenPartialHomeomorph Φ).open_source.mem_nhds h1.mem_toOpenPartialHomeomorph_source, (h1.toOpenPartialHomeomorph Φ).injOn⟩
  obtain ⟨U, hU, hUi⟩ := hinj
  have hinjP : ∀ a b : Fin n → ℂ, (∀ i, eval a (f i) = eval b (f i)) → ∀ i, P' a i = P' b i := by
    intro a b hab i
    have hto : ∀ x : Fin n → ℂ, Tendsto (fun t : ℂ => P' (t • x)) (𝓝[≠] 0) (𝓝 0) := by
      intro x
      have e1 : Continuous fun t : ℂ => P' (t • x) := continuous_pi fun k => (MvPolynomial.continuous_eval (f' k)).comp (continuous_id.smul continuous_const)
      have e2 : P' ((0 : ℂ) • x) = 0 := funext fun k => by rw [hP's, zero_pow (hd0' k).ne', zero_mul]; rfl
      have e3 := e1.tendsto 0
      rw [e2] at e3; exact e3.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨ha, hb⟩, ht⟩ := (((hto a).eventually hU).and ((hto b).eventually hU) |>.and self_mem_nhdsWithin).exists
    have ht : t ≠ 0 := ht
    have h1 := hUi ha hb (funext fun j => by rw [hΦP, hΦP, hom_eval (hf.hom j), hom_eval (hf.hom j), hab])
    have h2 := congrFun h1 i
    rw [hP's, hP's] at h2
    exact mul_left_cancel₀ (pow_ne_zero _ ht) h2
  refine le_antisymm hle fun g hg => ?_
  obtain ⟨w', hw'⟩ := orbit_inv hfin' hf' (x := v) (x' := mat (⟨g, hg⟩ : W) *ᵥ v) (hinjP _ _ fun i => (hf.inv i ⟨g, hg⟩ v).symm)
  have h1 : (⟨w'.1, hle w'.2⟩ : W)⁻¹ * ⟨g, hg⟩ = 1 := hv _ (by
    rw [mat_mulVec, ← hw']
    change mat (⟨w'.1, hle w'.2⟩ : W)⁻¹ *ᵥ (mat (⟨w'.1, hle w'.2⟩ : W) *ᵥ v) = v
    rw [← mat_mulVec, inv_mul_cancel]; change (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v = v; exact one_mulVec v)
  have h2 := congrArg Subtype.val (inv_mul_eq_one.mp h1)
  have h3 : w'.1 = g := h2
  rw [← h3]; exact w'.2

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

namespace ComplexParking

open NCL NCL.CRG

open NCL.Dat (hom_eval)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

local notation "S" => MvPolynomial (Fin n) ℂ

theorem exists_degrees (hW : IsCRG W) : (∃ d, IsDegrees W d) ∧ ∃ ds, IsCodegrees W ds := by
  obtain ⟨f, d, θ, ds, hf, hθ⟩ := exists_basic hW.toIsFinIrr hW.gen
  exact ⟨⟨d, f, hf⟩, ds, f, d, θ, hf, hθ⟩

/-- **condition (C)** for a reflection group: `h` bounds the degrees, `ρ` is a primitive `h`-th root of unity, `c` has a `ρ`-eigenvector on no mirror, and `c` is a product of `n` reflections -/
structure IsCox (W : Subgroup (GL (Fin n) ℂ)) (h : ℕ) (ρ : ℂ) (c : W) : Prop where
  prim : IsPrimitiveRoot ρ h
  deg : ∃ d, IsDegrees W d ∧ ∀ i, d i ≤ h
  reg : ∃ v : Fin n → ℂ, (∀ r : W, IsRefl r → mat r *ᵥ v ≠ v) ∧ mat c *ᵥ v = ρ • v
  len : ∃ t : Fin n → W, (∀ i, IsRefl (t i)) ∧ (List.ofFn t).prod = c

theorem IsCox.toCoxC (hW : IsCRG W) {h : ℕ} {ρ : ℂ} {c : W} (H : IsCox W h ρ c) : CoxC W h ρ c := by
  obtain ⟨f, d, θ, ds, hf, hθ⟩ := exists_basic hW.toIsFinIrr hW.gen
  obtain ⟨d', ⟨f', hf'⟩, hd'⟩ := H.deg
  exact ⟨H.prim, ⟨f', d', θ, ds, hf', fields_change hf' hf hθ, hd'⟩, (regFor_iff_mirror hW.finite ⟨f, d, θ, ds, hf, hθ⟩ c ρ).mpr H.reg, H.len⟩

theorem CoxC.toIsCox (hW : IsCRG W) {h : ℕ} {ρ : ℂ} {c : W} (H : CoxC W h ρ c) : IsCox W h ρ c := by
  obtain ⟨f, d, θ, ds, hf, hθ, hd⟩ := H.basic
  exact ⟨H.prim, ⟨d, ⟨f, hf⟩, hd⟩, (regFor_iff_mirror hW.finite ⟨f, d, θ, ds, hf, hθ⟩ c ρ).mp H.reg, H.len⟩

/-- **THEOREM A** for each finite irreducible complex reflection group: `ρ` a primitive root of unity of order `h`; `d`, `ds` the degrees and the codegrees, in any order.
(D) `d_i + d*_σ(i) = h` for some pairing `σ`, if and only if (C) for some `c` -/
theorem reflection_A (hW : IsCRG W) {h : ℕ} (hh : 0 < h) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ h) {d ds : Fin n → ℕ} (hd : IsDegrees W d) (hds : IsCodegrees W ds) :
    (∃ σ : Equiv.Perm (Fin n), ∀ i, d i + ds (σ i) = h) ↔ ∃ c, IsCox W h ρ c := by
  rw [← duality_iff_lists hW hd hds]
  constructor
  · intro hD
    obtain ⟨c, hc⟩ := exists_regular hW.toIsFinIrr hD hρ
    exact ⟨c, (coxC_of_duality hW.toIsFinIrr hD hρ hc).toIsCox hW⟩
  · rintro ⟨c, H⟩
    exact (H.toCoxC hW).dual hW.toIsFinIrr hh

/-- a subgroup generated by reflections has basic invariants -/
theorem closure_basic {k : ℕ} (hfin : Finite W) {t : Fin k → W} (ht : ∀ i, IsRefl (t i)) :
    ∃ f d, BasicInv (Subgroup.closure (Set.range fun i => ((t i : W) : GL (Fin n) ℂ))) f d := by
  set K : Set (GL (Fin n) ℂ) := Set.range fun i => ((t i : W) : GL (Fin n) ℂ)
  have hle : Subgroup.closure K ≤ W := (Subgroup.closure_le W).mpr (by rintro _ ⟨i, rfl⟩; exact (t i).2)
  have hfin' : Finite (Subgroup.closure K) := Finite.of_injective _ (Subgroup.inclusion_injective hle)
  obtain ⟨f, d, hf, -⟩ := exists_basicInv hfin' (top_le_iff.mp (by
    rw [← Subgroup.closure_closure_coe_preimage (k := K)]
    refine Subgroup.closure_mono ?_
    rintro ⟨x, hx⟩ ⟨i, hi⟩
    have hi : ((t i : W) : GL (Fin n) ℂ) = x := hi
    change (1 - (x : Matrix (Fin n) (Fin n) ℂ)).rank = 1
    rw [← hi]; exact ht i))
  exact ⟨f, d, hf⟩

/-- **the reflections of each shortest factorization of `c` generate `W`**; so (C) gives `n` generating reflections -/
theorem CoxC.generate (hW : IsFinIrr W) {h : ℕ} (hh : 0 < h) {ρ : ℂ} {c : W} (H : CoxC W h ρ c) {t : Fin n → W} (ht : ∀ i, IsRefl (t i)) (htc : (List.ofFn t).prod = c) :
    Subgroup.closure (Set.range t) = ⊤ := by
  obtain ⟨f, d, θ, ds, hf, hθ, hd⟩ := H.basic
  obtain ⟨v, hv, hcv⟩ := H.reg
  obtain ⟨f', d', hf'⟩ := closure_basic hW.finite ht
  set K : Set (GL (Fin n) ℂ) := Set.range fun i => ((t i : W) : GL (Fin n) ℂ)
  have hle : Subgroup.closure K ≤ W := (Subgroup.closure_le W).mpr (by rintro _ ⟨i, rfl⟩; exact (t i).2)
  have hcK : (c : GL (Fin n) ℂ) ∈ Subgroup.closure K := by
    rw [← htc, ← Subgroup.coe_subtype, map_list_prod, List.map_ofFn]
    refine Subgroup.list_prod_mem _ fun x hx => ?_
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hx
    exact Subgroup.subset_closure ⟨i, rfl⟩
  have h1 := subgroup_eq hW.finite hle hf hf' hd H.prim hh hv (Jac_ne hW.finite hf hθ hv).1 (c := ⟨c, hcK⟩) hcv
  have h2 : (Subgroup.closure (Set.range t)).map W.subtype = Subgroup.closure K := by
    rw [MonoidHom.map_closure, ← Set.range_comp]; rfl
  refine Subgroup.map_injective W.subtype_injective ?_
  rw [h2, h1, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

/-- **COROLLARY 12 AND THEOREM B** for each finite irreducible complex reflection group with (C) -/
theorem reflection_main (hW : IsCRG W) {h : ℕ} (hh : 0 < h) {ρ : ℂ} {c : W} (H : IsCox W h ρ c) :
    Set.ncard {t : Fin n → W | (∀ i, IsRefl (t i)) ∧ (List.ofFn t).prod = c} * Nat.card W = n.factorial * h ^ n ∧
    (∀ t t' : Fin n → W, (∀ i, IsRefl (t i)) → (List.ofFn t).prod = c → (∀ i, IsRefl (t' i)) → (List.ofFn t').prod = c → BraidEq (List.ofFn t) (List.ofFn t')) ∧
    (∀ t : Fin n → W, (∀ i, IsRefl (t i)) → (List.ofFn t).prod = c → Subgroup.closure (Set.range t) = ⊤) ∧
    (∀ m : ℕ, ∀ ω : ℂ, IsPrimitiveRoot ω ((m + 1) * h) → (ω ^ (m + 1))⁻¹ = ρ →
      (∃ θ, IsGoodMap W ((m + 1) * h + 1) θ) ∧
      (∀ θ, IsGoodMap W ((m + 1) * h + 1) θ → ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (VT θ) (LPark c (m + 1)) ∧
        (∀ w : W, ∀ x ∈ VT θ, mat w *ᵥ x ∈ VT θ ∧ Φ (mat w *ᵥ x) = Ract w (Φ x)) ∧
        (∀ x ∈ VT θ, ω • x ∈ VT θ ∧ Φ (ω • x) = Rgen c (Φ x))) ∧
      ∀ G : Set (W × ℕ), Set.ncard {a | a ∈ LPark c (m + 1) ∧ ∀ g ∈ G, Ract g.1 ((Rgen c)^[g.2] a) = a} =
        ((m + 1) * h + 1) ^ finrank ℂ (Efix ((fun g : W × ℕ => (g.1, (g.2 : ℤ))) '' G) ω)) := by
  have H' := H.toCoxC hW
  refine ⟨H'.count hW.toIsFinIrr hh, fun t t' h1 h2 h3 h4 => H'.orbit hW.toIsFinIrr hh h1 h2 h3 h4, fun t h1 h2 => H'.generate hW.toIsFinIrr hh h1 h2, fun m ω hω hρ => ?_⟩
  subst hρ
  exact CoxC.park hω H' hW.toIsFinIrr hh

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Filter Topology Asymptotics

namespace ComplexParking

open NCL NCL.CRG NCL.CRG.Rp

open NCL.Dat (hom_eval grad st st_lt piM hs')

variable {n : ℕ}

local notation "S" => MvPolynomial (Fin n) ℂ

theorem multi_expo {f : S} {te : Fin n → ℝ} (ht : ∀ k, 0 ≤ te k) {k1 : Fin n} (hk1 : 0 < te k1)
    (hf : ∀ ξ : Fin n → ℂ, Complex.exp (2 * Real.pi * Complex.I * te k1) * eval (fun k => Complex.exp (2 * Real.pi * Complex.I * te k) * ξ k) f = eval ξ f) :
    ∀ m ∈ f.support, 1 ≤ te k1 + ∑ k, te k * m k := by
  let ζ : Fin n → ℂ := fun k => Complex.exp (2 * Real.pi * Complex.I * te k)
  let g : S := ∑ m ∈ f.support, monomial m (f.coeff m * (ζ k1 * ∏ k, ζ k ^ m k))
  have hg : g = f := by
    refine pext fun ξ => ?_
    rw [← hf ξ, eval_eq' _ f, Finset.mul_sum]
    simp only [g, map_sum, eval_monomial, Finsupp.prod_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [mul_pow, Finset.prod_mul_distrib, ζ]
    ring
  intro m hm
  have h1 : g.coeff m = f.coeff m * (ζ k1 * ∏ k, ζ k ^ m k) := by
    simp only [g, AddMonoidAlgebra.coeff_sum, coeff_monomial, Finsupp.coe_finsetSum, Finset.sum_apply]
    rw [Finset.sum_ite_eq', if_pos hm]
  rw [hg] at h1
  have h2 : f.coeff m ≠ 0 := mem_support_iff.mp hm
  have h3 : ζ k1 * ∏ k, ζ k ^ m k = 1 := mul_left_cancel₀ h2 (by rw [← h1, mul_one])
  have h4 : ζ k1 * ∏ k, ζ k ^ m k = Complex.exp (2 * Real.pi * Complex.I * ((te k1 + ∑ k, te k * m k : ℝ) : ℂ)) := by
    simp only [ζ, ← Complex.exp_nat_mul]
    rw [← Complex.exp_sum, ← Complex.exp_add]; congr 1
    push_cast; rw [mul_add, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h4, Complex.exp_eq_one_iff] at h3
  obtain ⟨N, hN⟩ := h3
  have h5 : (((te k1 + ∑ k, te k * m k : ℝ) : ℂ)) * (2 * Real.pi * Complex.I) = N * (2 * Real.pi * Complex.I) := by rw [← hN]; ring
  have h6 : (te k1 + ∑ k, te k * m k : ℝ) = N := by exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero h5
  have h7 : (0 : ℝ) ≤ ∑ k, te k * m k := Finset.sum_nonneg fun k _ => mul_nonneg (ht k) (Nat.cast_nonneg _)
  have h8 : (0 : ℝ) < N := by rw [← h6]; linarith
  have h9 : (1 : ℤ) ≤ N := by exact_mod_cast (Int.cast_pos.mp h8)
  rw [h6]; exact_mod_cast h9

section

variable {ι : Type} {l : Filter ι} {ρ : ι → ℝ} {te : Fin n → ℝ} {ξ : ι → Fin n → ℂ}

theorem eval_order (hρ : Tendsto ρ l (𝓝[>] 0)) (hξ : ∀ k, (fun u => ξ u k) =O[l] fun u => ρ u ^ te k) {f : S} {b : ℝ} (hb : ∀ m ∈ f.support, b ≤ ∑ k, te k * m k) :
    (fun u => eval (ξ u) f) =O[l] fun u => ρ u ^ b := by
  simp only [eval_eq']
  refine IsBigO.fun_sum fun m hm => IsBigO.const_mul_left ?_ _
  have h2 : (fun u => ∏ k, ξ u k ^ m k) =O[l] fun u => ∏ k, (ρ u ^ te k) ^ m k := IsBigO.finsetProd fun k _ => (hξ k).pow _
  refine h2.trans ?_
  have h3 : (fun u => ∏ k, (ρ u ^ te k) ^ m k) =ᶠ[l] fun u => ρ u ^ (∑ k, te k * m k) := by
    have h1 : ∀ᶠ u in l, ρ u ∈ Set.Ioi (0 : ℝ) := hρ.eventually self_mem_nhdsWithin
    filter_upwards [h1] with u hu
    have hu : 0 < ρ u := hu
    rw [Real.rpow_sum_of_pos hu]
    exact Finset.prod_congr rfl fun k _ => by rw [Real.rpow_mul hu.le, Real.rpow_natCast]
  exact h3.trans_isBigO (rpow_mono hρ (hb m hm))

/-- the order of the column -/
noncomputable def bb (te : Fin n → ℝ) (k : Fin n) : ℝ := if te k = 0 then 0 else 1 - te k

theorem jac_order {f : Fin n → S} {r C : Matrix (Fin n) (Fin n) ℂ} (hr : ∀ i x, eval (r *ᵥ x) (f i) = eval x (f i)) (hC : IsUnit C.det) (ht : ∀ k, 0 ≤ te k)
    (hs : r * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * te k))) (hρ : Tendsto ρ l (𝓝[>] 0)) (hξ : ∀ k, (fun u => ξ u k) =O[l] fun u => ρ u ^ te k) :
    (fun u => (Jac f (C *ᵥ ξ u)).det) =O[l] fun u => ρ u ^ (∑ k, bb te k) := by
  let q : Fin n → Fin n → S := fun i k => ∑ s, NCL.sub C (pderiv s (f i)) * MvPolynomial.C (C s k)
  have hq : ∀ i k x, eval x (q i k) = (Jac f (C *ᵥ x) * C) i k := by
    intro i k x
    simp only [q, map_sum, map_mul, NCL.eval_sub, eval_C]; rfl
  have hJr : ∀ x, Jac f (r *ᵥ x) * r = Jac f x := by
    intro x; ext i s
    have h1 := NCL.Dat.grad_sub r (f i) x
    have h2 : NCL.sub r (f i) = f i := pext fun x => by rw [NCL.eval_sub, hr]
    rw [h2] at h1
    have h3 := congrFun h1 s
    rw [Matrix.mul_apply]
    refine Eq.trans ?_ h3.symm
    simp only [mulVec, dotProduct, transpose_apply]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hent : ∀ i k, (fun u => (Jac f (C *ᵥ ξ u) * C) i k) =O[l] fun u => ρ u ^ bb te k := by
    intro i k
    simp only [← hq]
    refine eval_order hρ hξ fun m hm => ?_
    unfold bb
    split_ifs with hk
    · exact Finset.sum_nonneg fun k _ => mul_nonneg (ht k) (Nat.cast_nonneg _)
    · have := multi_expo ht (lt_of_le_of_ne (ht k) (Ne.symm hk)) (f := q i k) (fun η => by
        rw [hq, hq]
        have h1 : C *ᵥ (fun k => Complex.exp (2 * Real.pi * Complex.I * te k) * η k) = r *ᵥ (C *ᵥ η) := by
          rw [mulVec_mulVec, hs, ← mulVec_mulVec]; congr 1; funext k; rw [mulVec_diagonal]
        rw [h1, ← hJr (C *ᵥ η), Matrix.mul_assoc, hs, ← Matrix.mul_assoc, mul_diagonal, mul_comm]) m hm
      linarith
  have h1 := det_bigO hent
  have h2 : (fun u => ∏ j, ρ u ^ bb te j) =ᶠ[l] fun u => ρ u ^ (∑ k, bb te k) := by
    have h1 : ∀ᶠ u in l, ρ u ∈ Set.Ioi (0 : ℝ) := hρ.eventually self_mem_nhdsWithin
    filter_upwards [h1] with u hu
    have hu : 0 < ρ u := hu
    rw [Real.rpow_sum_of_pos hu]
  refine ((h1.trans h2.isBigO).const_mul_left C.det⁻¹).congr_left fun u => ?_
  have := hC.ne_zero
  rw [det_mul]; field_simp

end

theorem punct [Nonempty (Fin n)] {W : Type} [Group W] [Fintype W] (D : QDat (Fin n) W) {p : W} (hp : D.cod p + D.cod (p⁻¹ * D.c) = Fintype.card (Fin n)) :
    ∃ (w1 : ℂ) (C : Matrix (Fin n) (Fin n) ℂ) (te : Fin n → ℝ) (ξ : ℂ → Fin n → ℂ) (ξ0 : Fin n → ℂ), IsUnit C.det ∧ (∀ k, 0 ≤ te k) ∧
      D.R p * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * te k)) ∧ (∀ k, (fun u => ξ u k) =O[𝓝[≠] w1] fun u => ‖u - w1‖ ^ te k) ∧
      (∀ k, Tendsto (fun u => ξ u k) (𝓝[≠] w1) (𝓝 (ξ0 k))) ∧ (∀ k, te k ≠ 0 → ξ0 k = 0) ∧
      (fun u => ‖u - w1‖ ^ (∑ k, bb te k)) =O[𝓝[≠] w1] fun u => (D.J (C *ᵥ ξ u)).det := by
  classical
  have hM : 1 ≤ 2 := by norm_num
  let y : Fin 2 → W := ![p, D.c * p⁻¹]
  have hrp : rp y = D.c := by simp [rp, y]
  have hcy : ∑ i, D.cod (y i) = Fintype.card (Fin n) := by
    rw [Fin.sum_univ_two, ← hp]
    congr 1
    have := D.cod_conj p (p⁻¹ * D.c)
    rw [← this]; congr 1; simp [y]
  let a := D.lab hM y
  obtain ⟨f0, q, α, Ce, te, hα, hPf, hCe, hte, hse, hce, hsum, hloc⟩ := QDat.sec (D := D) NCL.bgSplit hM (a := a) (D.lab_per hM y) (by rw [pr_lab, hrp]; exact inv_mul_cancel D.c)
    (by rw [sum_lab]; exact hcy)
  have ha1 : (a (1 : ℕ))⁻¹ = p := by
    have := D.lab_succ hM y 0
    rw [Fin.val_zero, Nat.cast_zero, zero_add] at this
    change (D.lab hM y ((1 : ℕ) : ℤ))⁻¹ = p
    rw [Nat.cast_one, this, inv_inv]; rfl
  obtain ⟨φJ, hφJ⟩ := D.exists_phiJ
  set v' := α • D.v with hv'
  have hreg := D.v_smul_reg hα
  have hNpos : 0 < Fintype.card W := Fintype.card_pos
  set N := Fintype.card W with hN
  have hh := D.h_ge
  have hdir : ∀ j, D.d j ≠ D.h → D.P v' j = 0 := fun j hj => by rw [hv', D.P_smul, D.P_v j hj, mul_zero]
  have hPs : ∀ (s : ℂ) z, (fun j => s ^ D.d j * D.P z j) = D.P (s • z) := fun s z => funext fun j => (D.P_smul s z j).symm
  obtain ⟨hJ0, hJd⟩ := onLine_deg φJ q (D.P v') (d := D.d) (h := D.h) (N := N * ∑ j, (D.d j - 1)) (by omega) (fun j => by have := D.d_ge j; omega) hdir
    (by rw [hφJ]; exact pow_ne_zero _ (D.det_J_ne_zero v' hreg)) (fun s z => by
      obtain ⟨x, rfl⟩ := D.P_surj z
      rw [hPs, hφJ, hφJ, D.det_J_smul, mul_pow, ← pow_mul, mul_comm (∑ j, (D.d j - 1))])
  set ΦJ := onLine φJ q (D.P v') with hΦJ
  let w : ℕ → ℂ := fun i => ⟨0, st 2 i⟩
  have hns : ∀ i < 2, ∀ᶠ u in 𝓝[≠] (w i), Complex.exp u ^ 2 ≠ 1 := by
    intro i hi
    have h2 : (Polynomial.X ^ 2 - 1 : Polynomial ℂ) ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by omega) (1 : ℂ)
    obtain ⟨h3, h4⟩ := root_order h2 (w i)
    obtain ⟨K, hK⟩ := h4.bound
    filter_upwards [hK, self_mem_nhdsWithin] with u hu hu' h5
    have h6 : (Polynomial.X ^ 2 - 1 : Polynomial ℂ).eval (Complex.exp u) = 0 := by simp [h5]
    rw [h6, norm_zero, mul_zero] at hu
    have h7 : 0 < ‖u - w i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu')
    have h8 := Real.rpow_pos_of_pos h7 ((((Polynomial.X ^ 2 - 1 : Polynomial ℂ).rootMultiplicity (Complex.exp (w i)) : ℕ) : ℝ))
    rw [Real.norm_of_nonneg h8.le] at hu
    linarith
  have hevJ : ∀ i < 2, (fun u => ΦJ.eval (Complex.exp u)) =ᶠ[𝓝[≠] (w i)] fun u => (D.J (f0 u)).det ^ N := fun i hi => by
    filter_upwards [hns i hi] with u hu
    rw [hΦJ, onLine_eval, ← hPf u hu, hφJ]
  have hL : ∀ i < 2, ∃ (ξ : ℂ → Fin n → ℂ) (ξ0 : Fin n → ℂ), (∀ k, (fun u => ξ u k) =O[𝓝[≠] (w i)] fun u => ‖u - w i‖ ^ te i k) ∧
      (∀ k, Tendsto (fun u => ξ u k) (𝓝[≠] (w i)) (𝓝 (ξ0 k))) ∧ (∀ k, te i k ≠ 0 → ξ0 k = 0) ∧ f0 =ᶠ[𝓝[≠] (w i)] fun u => Ce i *ᵥ ξ u := by
    intro i hi
    obtain ⟨φ, hφ, hf⟩ := hloc i hi
    have hψ : ∀ k, Tendsto (fun u => φ k (Complex.exp u)) (𝓝[≠] (w i)) (𝓝 (φ k (Complex.exp (w i)))) := fun k => by
      have h2 : ContinuousAt (fun u => φ k (Complex.exp u)) (w i) := ContinuousAt.comp (f := Complex.exp) (g := φ k) (hφ k).continuousAt Complex.continuous_exp.continuousAt
      exact h2.tendsto.mono_left nhdsWithin_le_nhds
    have hO : ∀ k, (fun u => Complex.exp (te i k * Complex.log (u - w i)) * φ k (Complex.exp u)) =O[𝓝[≠] (w i)] fun u => ‖u - w i‖ ^ te i k := by
      intro k
      have hσO : (fun u => Complex.exp (te i k * Complex.log (u - w i))) =O[𝓝[≠] (w i)] fun u => ‖u - w i‖ ^ te i k := by
        refine IsBigO.of_bound 1 ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        have : 0 < ‖u - w i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu)
        rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Complex.norm_exp, Real.rpow_def_of_pos this]
        refine le_of_eq ?_
        congr 1; simp [Complex.log_re, mul_comm]
      simpa using hσO.mul ((hψ k).isBigO_one ℝ)
    refine ⟨fun u k => Complex.exp (te i k * Complex.log (u - w i)) * φ k (Complex.exp u), fun k => if te i k = 0 then φ k (Complex.exp (w i)) else 0, hO, fun k => ?_, fun k hk => if_neg hk, ?_⟩
    · beta_reduce
      split_ifs with hk
      · simp only [hk, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]; exact hψ k
      · refine (hO k).trans_tendsto ?_
        have h3 : 0 < te i k := lt_of_le_of_ne (hte i k).1 (Ne.symm hk)
        have h4 := (Real.continuousAt_rpow_const 0 (te i k) (Or.inr h3.le)).tendsto
        rw [Real.zero_rpow h3.ne'] at h4
        exact h4.comp ((rho_lim (w i)).mono_right nhdsWithin_le_nhds)
    · have hS : hs' 2 i ∈ 𝓝 (w i) := (strip_open _ _).mem_nhds ⟨by change _ < st 2 i; linarith [(piM hM).1], by change st 2 i < _; linarith [(piM hM).1]⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds hS] with u hu using hf u hu
  let B : ℕ → ℝ := fun i => ∑ k, bb (te i) k
  have hJr : ∀ i < 2, (N : ℝ) * B i ≤ ΦJ.rootMultiplicity (Complex.exp (w i)) := by
    intro i hi
    obtain ⟨ξ, ξ0, h1, -, -, hfξ⟩ := hL i hi
    refine (pow_order hNpos.ne' hJ0 rfl (hevJ i hi)).1 ?_
    have h2 := jac_order (f := D.p) (r := D.R (a i)⁻¹) (C := Ce i) (te := te i) (ρ := fun u => ‖u - w i‖) (l := 𝓝[≠] (w i)) (ξ := ξ) (fun j x => D.inv_p j _ x) (hCe i) (fun k => (hte i k).1) (hse i) (rho_lim _) h1
    exact (hfξ.mono fun u hu => by beta_reduce at hu ⊢; rw [hu]; rfl).trans_isBigO h2
  have hdist : Complex.exp (w 0) ≠ Complex.exp (w 1) := by
    have e0 : Complex.exp (w 0) = 1 := by
      rw [show w 0 = 0 from Complex.ext rfl (by simp [w, st])]; exact Complex.exp_zero
    have e1 : Complex.exp (w 1) = -1 := by
      rw [show w 1 = Real.pi * Complex.I from Complex.ext (by simp [w]) (by simp [w, st]), Complex.exp_pi_mul_I]
    rw [e0, e1]; norm_num
  have hmult : ΦJ.rootMultiplicity (Complex.exp (w 0)) + ΦJ.rootMultiplicity (Complex.exp (w 1)) ≤ ΦJ.natDegree := by
    have h1 : ∑ x ∈ ({Complex.exp (w 0), Complex.exp (w 1)} : Finset ℂ), ΦJ.rootMultiplicity x ≤ ∑ x ∈ {Complex.exp (w 0), Complex.exp (w 1)} ∪ ΦJ.roots.toFinset, ΦJ.roots.count x := by
      refine (Finset.sum_congr rfl fun x _ => (Polynomial.count_roots ΦJ).symm).le.trans (Finset.sum_le_sum_of_subset Finset.subset_union_left)
    rw [Multiset.sum_count_eq_card (fun x hx => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hx)), Finset.sum_pair hdist] at h1
    exact h1.trans (Polynomial.card_roots' ΦJ)
  have hhR : (0 : ℝ) < D.h := D.hpos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hBcod : ∀ i, B i = D.cod (a i)⁻¹ - ∑ k, te i k := by
    intro i
    rw [hce i, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold bb; split_ifs with h
    · rw [h, sub_zero]
    · rfl
  have hBsum : B 0 + B 1 = (∑ j, ((D.d j : ℝ) - 1)) / D.h := by
    have h1 : D.cod (a (0 : ℕ))⁻¹ + D.cod (a (1 : ℕ))⁻¹ = Fintype.card (Fin n) := by
      have h2 := sum_lab (D := D.toRp) hM y
      rw [hcy] at h2
      have h3 := D.sum_shift (a := a) (M := 2) (D.lab_per hM y)
      have h4 : ∑ i ∈ Finset.range 2, D.cod (a ((i : ℕ) : ℤ)) = Fintype.card (Fin n) := by rw [← h3]; exact h2
      rw [Finset.sum_range_succ, Finset.sum_range_one] at h4
      rw [cod_inv, cod_inv]; exact h4
    have h2 : ∑ k, te 0 k + ∑ k, te 1 k = ∑ j, (D.h + 1 - D.d j : ℝ) / D.h := by
      have h3 := hsum
      rw [Finset.sum_range_succ, Finset.sum_range_one] at h3
      rw [← h3]; rfl
    have h5 : (D.cod (a (0 : ℕ))⁻¹ : ℝ) + D.cod (a (1 : ℕ))⁻¹ = n := by rw [← Nat.cast_add, h1, Fintype.card_fin]
    rw [hBcod, hBcod]
    have h6 : ∑ j, (D.h + 1 - D.d j : ℝ) / D.h = n - (∑ j, ((D.d j : ℝ) - 1)) / D.h := by
      rw [← Finset.sum_div, eq_sub_iff_add_eq, ← add_div, ← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl fun j _ => show ((D.h : ℝ) + 1 - D.d j + (D.d j - 1)) = D.h by ring]
      simp; field_simp
    rw [h6] at h2; linarith
  have hdegJ : (ΦJ.natDegree : ℝ) = N * B 0 + N * B 1 := by
    have h1 : (D.h : ℝ) * ΦJ.natDegree = N * ∑ j, ((D.d j : ℝ) - 1) := by
      have h2 : ((D.h * ΦJ.natDegree : ℕ) : ℝ) = ((N * ∑ j, (D.d j - 1) : ℕ) : ℝ) := by rw [hJd]
      push_cast at h2
      rw [h2]; congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_sub (by have := D.d_ge j; omega), Nat.cast_one]
    rw [← mul_add, hBsum]
    refine mul_left_cancel₀ hhR.ne' (h1.trans ?_)
    field_simp
  have heq : (ΦJ.rootMultiplicity (Complex.exp (w 1)) : ℝ) = N * B 1 := by
    have h0 := hJr 0 (by norm_num); have h1 := hJr 1 (by norm_num)
    have h2 : (ΦJ.rootMultiplicity (Complex.exp (w 0)) : ℝ) + ΦJ.rootMultiplicity (Complex.exp (w 1)) ≤ ΦJ.natDegree := by exact_mod_cast hmult
    rw [hdegJ] at h2; linarith
  obtain ⟨ξ, ξ0, h1, h2, h3, hfξ⟩ := hL 1 (by norm_num)
  refine ⟨w 1, Ce 1, te 1, ξ, ξ0, hCe 1, fun k => (hte 1 k).1, by rw [← hse 1, ha1], h1, h2, h3, ?_⟩
  have h4 := (pow_order hNpos.ne' hJ0 rfl (hevJ 1 (by norm_num))).2.2 heq
  have h5 : (fun u => (D.J (f0 u)).det) =ᶠ[𝓝[≠] (w 1)] fun u => (D.J (Ce 1 *ᵥ ξ u)).det := hfξ.mono fun u hu => by beta_reduce at hu ⊢; rw [hu]
  exact h4.trans h5.isBigO

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Filter Topology Asymptotics

namespace ComplexParking

open NCL NCL.CRG NCL.CRG.Rp

open NCL.Dat (hom_eval grad)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

local notation "S" => MvPolynomial (Fin n) ℂ

/-- a map with an invertible Jacobian matrix is injective near the point -/
theorem inj_near (φ : Fin n → S) (z : Fin n → ℂ) (h : (Jac φ z).det ≠ 0) : ∃ V ∈ 𝓝 z, Set.InjOn (fun (y : Fin n → ℂ) (i : Fin n) => eval y (φ i)) V := by
  let Φ : (Fin n → ℂ) → Fin n → ℂ := fun z i => eval z (φ i)
  have hder : HasStrictFDerivAt Φ (LinearMap.toContinuousLinearMap (Jac φ z).mulVecLin) z := by
    rw [hasStrictFDerivAt_pi']
    intro j
    refine (NCL.hasStrictFDerivAt_eval (φ j) z).congr_fderiv ?_
    ext v
    simp [mulVec, dotProduct, Jac, grad]
  let L : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) := (LinearEquiv.ofInjectiveEndo (Jac φ z).mulVecLin (LinearMap.ker_eq_bot.mp (by
    rw [LinearMap.ker_eq_bot']; intro x hx
    exact Matrix.eq_zero_of_mulVec_eq_zero h hx))).toContinuousLinearEquiv
  have h1 : HasStrictFDerivAt Φ (L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) z := hder.congr_fderiv (by ext; rfl)
  exact ⟨_, (h1.toOpenPartialHomeomorph Φ).open_source.mem_nhds h1.mem_toOpenPartialHomeomorph_source, (h1.toOpenPartialHomeomorph Φ).injOn⟩

/-- **the stabilizer theorem**: a subgroup `U ≤ W` with basic invariants that contains `p`, where `p` and `p⁻¹ c` have codimensions with the sum `n`, contains each element of `W` that fixes `Fix p` pointwise -/
theorem stab_in (hW : IsFinIrr W) {f : Fin n → S} {d : Fin n → ℕ} {θ : Fin n → Fin n → S} {ds : Fin n → ℕ}
    (hf : BasicInv W f d) (hθ : BasicFields W f θ ds) {h : ℕ} (hd : ∀ i, d i ≤ h) {c : W}
    (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h))) {p : W} (hp : (1 - mat p).rank + (1 - mat (p⁻¹ * c)).rank = n)
    {U : Subgroup (GL (Fin n) ℂ)} (hle : U ≤ W) {f' : Fin n → S} {d' : Fin n → ℕ} (hf' : BasicInv U f' d') (hpU : (p : GL (Fin n) ℂ) ∈ U)
    {g : W} (hg : ∀ y : Fin n → ℂ, mat p *ᵥ y = y → mat g *ᵥ y = y) : (g : GL (Fin n) ℂ) ∈ U := by
  classical
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  have hfin' : Finite U := Finite.of_injective _ (Subgroup.inclusion_injective hle)
  obtain ⟨v, hv, hcv⟩ := hc
  have hd2 := degree_ge_two hW hf hθ hv
  obtain ⟨w1, hw1⟩ := hW.nontriv
  have hv0 : v ≠ 0 := fun h0 => hw1 (hv w1 (by rw [h0, mulVec_zero]))
  haveI hne : Nonempty (Fin n) := by
    by_contra h; rw [not_nonempty_iff] at h
    exact hv0 (Subsingleton.elim _ _)
  let D : QDat (Fin n) W :=
    { ρ := (Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp W.subtype, c := c, p := f, q := θ, gen := fun p hp => hf.gen p hp, qgen := fun F hF => hθ.gen F hF,
      d := d, m := fun j => ds j + 1, h := h, hom := hf.hom, inv := fun w x j => hf.inv j w x, qhom := hθ.hom, qinv := fun w x j => hθ.equiv j w x,
      d_ge := hd2, d_le := hd, h_ge := (hd2 hne.some).trans (hd _), v := v, cv := hcv, v_reg := hv }
  have hR : ∀ w, D.R w = mat w := fun _ => rfl
  have hD : ∀ w, D.cod w = (1 - mat w).rank := fun w => cod_rank' hR w
  obtain ⟨w1, C, te, ξ, ξ0, hC, ht, hs, hξ, hlim, hz, hord⟩ := punct D (p := p) (by rw [hD, hD, Fintype.card_fin]; exact hp)
  set l := 𝓝[≠] w1 with hl
  have hs' : mat p * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * te k)) := hs
  have hU2 := jac_order (f := f') (r := mat p) (fun i x => hf'.inv i ⟨p.1, hpU⟩ x) hC ht hs' (rho_lim w1) hξ
  have hinv' : ∀ i, IsInv U (f i) := fun i w x => hf.inv i ⟨w.1, hle w.2⟩ x
  choose φ hφ using fun i => hf'.gen (f i) (hinv' i)
  let P' : (Fin n → ℂ) → Fin n → ℂ := fun x i => eval x (f' i)
  have hP'c : Continuous P' := continuous_pi fun k => MvPolynomial.continuous_eval (f' k)
  have hchain : ∀ x, Jac f x = Jac φ (P' x) * Jac f' x := by
    intro x; ext i s
    change eval x (pderiv s (f i)) = _
    rw [hφ i, NCBez.pderiv_aeval, map_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun t _ => by rw [map_mul, eval_aeval]; rfl
  obtain ⟨mm, hmm⟩ := Jac_poly φ
  set y0 := C *ᵥ ξ0 with hy0
  have hx : Tendsto (fun u => C *ᵥ ξ u) l (𝓝 y0) := by
    have h1 : Tendsto ξ l (𝓝 ξ0) := tendsto_pi_nhds.mpr hlim
    have h2 : Continuous fun y : Fin n → ℂ => C *ᵥ y := Continuous.matrix_mulVec continuous_const continuous_id
    exact (h2.tendsto ξ0).comp h1
  have hy0p : mat p *ᵥ y0 = y0 := by
    rw [hy0, mulVec_mulVec, hs', ← mulVec_mulVec]; congr 1; funext k
    rw [mulVec_diagonal]
    by_cases hk : te k = 0
    · rw [hk]; simp
    · rw [hz k hk, mul_zero]
  have hpos : ∀ᶠ u in l, 0 < ‖u - w1‖ := (rho_lim w1).eventually self_mem_nhdsWithin
  have hM0 : (Jac φ (P' y0)).det ≠ 0 := by
    intro h0
    have h1 : Tendsto (fun u => (Jac φ (P' (C *ᵥ ξ u))).det) l (𝓝 0) := by
      have h2 : Continuous fun x => (Jac φ (P' x)).det := by
        have : (fun x => (Jac φ (P' x)).det) = fun x => eval (P' x) mm := funext fun x => (hmm _).symm
        rw [this]; exact (MvPolynomial.continuous_eval mm).comp hP'c
      have h3 := (h2.tendsto y0).comp hx
      rw [h0] at h3; exact h3
    have h2 : (fun u => (Jac f (C *ᵥ ξ u)).det) =o[l] fun u => ‖u - w1‖ ^ (∑ k, bb te k) := by
      have h3 := ((isLittleO_one_iff ℝ).mpr h1).mul_isBigO hU2
      simp only [one_mul] at h3
      exact h3.congr_left fun u => by rw [hchain, det_mul]
    have h3 := hord.trans_isLittleO h2
    refine isLittleO_irrefl ?_ h3
    exact (hpos.mono fun u hu => (Real.rpow_pos_of_pos hu _).ne').frequently
  obtain ⟨V, hV, hVi⟩ := inj_near φ (P' y0) hM0
  have hgc : Continuous fun y : Fin n → ℂ => mat g *ᵥ y := Continuous.matrix_mulVec continuous_const continuous_id
  have e1 : ∀ᶠ u in l, P' (C *ᵥ ξ u) ∈ V := ((hP'c.tendsto y0).comp hx).eventually hV
  have e2 : ∀ᶠ u in l, P' (mat g *ᵥ (C *ᵥ ξ u)) ∈ V := by
    have h1 := ((hP'c.comp hgc).tendsto y0).comp hx
    have h2 : (P' ∘ fun y => mat g *ᵥ y) y0 = P' y0 := by change P' (mat g *ᵥ y0) = _; rw [hg y0 hy0p]
    rw [h2] at h1; exact h1.eventually hV
  have e3 : ∀ᶠ u in l, (D.J (C *ᵥ ξ u)).det ≠ 0 := by
    obtain ⟨K, hK⟩ := hord.bound
    filter_upwards [hK, hpos] with u hu hu' h0
    rw [h0, norm_zero, mul_zero] at hu
    have := Real.rpow_pos_of_pos hu' (∑ k, bb te k)
    rw [Real.norm_of_nonneg this.le] at hu; linarith
  obtain ⟨u, ⟨h1, h2⟩, h3⟩ := ((e1.and e2).and e3).exists
  set x := C *ᵥ ξ u
  have h4 := hVi h2 h1 (funext fun i => by
    beta_reduce
    rw [show eval (P' (mat g *ᵥ x)) (φ i) = eval (mat g *ᵥ x) (f i) by conv_rhs => rw [hφ i, eval_aeval],
      show eval (P' x) (φ i) = eval x (f i) by conv_rhs => rw [hφ i, eval_aeval], hf.inv i g x])
  obtain ⟨w', hw'⟩ := orbit_inv hfin' hf' (x := x) (x' := mat g *ᵥ x) fun i => (congrFun h4 i).symm
  have h5 : (⟨w'.1, hle w'.2⟩ : W)⁻¹ * g = 1 := D.stab_of_J h3 _ (by
    change mat ((⟨w'.1, hle w'.2⟩ : W)⁻¹ * g) *ᵥ x = x
    rw [mat_mulVec, ← hw']
    change mat (⟨w'.1, hle w'.2⟩ : W)⁻¹ *ᵥ (mat (⟨w'.1, hle w'.2⟩ : W) *ᵥ x) = x
    rw [← mat_mulVec, inv_mul_cancel]; change (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ x = x; exact one_mulVec x)
  have h6 := congrArg Subtype.val (inv_mul_eq_one.mp h5)
  have h7 : w'.1 = g.1 := h6
  rw [← h7]; exact w'.2

/-- the reflections of a list generate the stabilizer, for the root of unity `exp(2 pi i/h)` -/
theorem parabolic_exp (hW : IsFinIrr W) {f : Fin n → S} {d : Fin n → ℕ} {θ : Fin n → Fin n → S} {ds : Fin n → ℕ}
    (hf : BasicInv W f d) (hθ : BasicFields W f θ ds) {h : ℕ} (hd : ∀ i, d i ≤ h) {c : W}
    (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h))) {p : W} (hp : (1 - mat p).rank + (1 - mat (p⁻¹ * c)).rank = n)
    {k : ℕ} {t : Fin k → W} (ht : ∀ i, IsRefl (t i)) (hpt : p ∈ Subgroup.closure (Set.range t))
    {g : W} (hg : ∀ y : Fin n → ℂ, mat p *ᵥ y = y → mat g *ᵥ y = y) : g ∈ Subgroup.closure (Set.range t) := by
  obtain ⟨f', d', hf'⟩ := closure_basic hW.finite ht
  set K : Set (GL (Fin n) ℂ) := Set.range fun i => ((t i : W) : GL (Fin n) ℂ)
  have hle : Subgroup.closure K ≤ W := (Subgroup.closure_le W).mpr (by rintro _ ⟨i, rfl⟩; exact (t i).2)
  have h2 : (Subgroup.closure (Set.range t)).map W.subtype = Subgroup.closure K := by
    rw [MonoidHom.map_closure, ← Set.range_comp]; rfl
  have h3 : (p : GL (Fin n) ℂ) ∈ Subgroup.closure K := by rw [← h2]; exact ⟨p, hpt, rfl⟩
  have h4 := stab_in hW hf hθ hd hc hp hle hf' h3 hg
  rw [← h2] at h4
  obtain ⟨g', hg', hgg⟩ := h4
  rwa [← Subtype.ext hgg]

namespace CoxC

variable {h : ℕ} {ρ : ℂ} {c : W}

/-- **Lemma 11, first sentence, general form**: `p` in `[1,c]`, `t_1..t_k` reflections of `W` whose group contains `p`; then this group contains each element that fixes `Fix p` pointwise -/
theorem parabolic_le (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) {p : W} (hp : p ∈ NCpart c) {k : ℕ} {t : Fin k → W} (ht : ∀ i, IsRefl (t i))
    (hpt : p ∈ Subgroup.closure (Set.range t)) {g : W} (hg : ∀ y : Fin n → ℂ, mat p *ᵥ y = y → mat g *ᵥ y = y) : g ∈ Subgroup.closure (Set.range t) := by
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  obtain ⟨τ, hτ⟩ := exists_tau hh H.prim
  obtain ⟨f, d, θ, ds, hf, hθ, hd⟩ := H.basic
  obtain ⟨hf', hθ'⟩ := t_basic τ hf hθ
  have h1 := t_reg τ H.reg
  rw [hτ] at h1
  have hp1 := (H.mem_NC hW hh p).mp hp
  rw [Rep_cod, Rep_cod, Fintype.card_fin] at hp1
  have hmap : (Subgroup.closure (Set.range t)).map (ti τ W).toMonoidHom = Subgroup.closure (Set.range fun i => ti τ W (t i)) := by
    rw [MonoidHom.map_closure, ← Set.range_comp]; rfl
  have h2 := parabolic_exp (t_fin τ hW) hf' hθ' hd h1 (p := ti τ W p) (by rw [← map_inv, ← map_mul, ti_refl, ti_refl]; exact hp1) (t := fun i => ti τ W (t i))
    (fun i => (ti_refl' τ _).mpr (ht i)) (by rw [← hmap]; exact ⟨p, hpt, rfl⟩) (g := ti τ W g) (fun y hy => by
      have h3 : y = tv τ (tv τ.symm y) := (tv_symm τ y).symm
      rw [h3, ti_act] at hy ⊢
      have h4 := congrArg (tv τ.symm) hy
      rw [symm_tv, symm_tv] at h4
      rw [hg _ h4])
  rw [← hmap] at h2
  obtain ⟨g', hg', hgg⟩ := h2
  rwa [← (ti τ W).injective hgg]

theorem rlen_mul (p q : W) : rlen (p * q) ≤ rlen p + rlen q := by
  unfold rlen
  rw [ENat.iInf_add]
  refine le_iInf fun l => ?_
  rw [ENat.add_iInf]
  refine le_iInf fun l' => ?_
  have h1 := rlen_le (w := p * q) (l := l.1 ++ l'.1) (fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact l.2.1 x h
    · exact l'.2.1 x h) (by rw [List.prod_append, l.2.2, l'.2.2])
  rw [List.length_append, Nat.cast_add] at h1; exact h1

theorem isRefl_conj {t : W} (ht : IsRefl t) (g : W) : IsRefl (g * t * g⁻¹) := by
  have h1 : 1 - mat (g * t * g⁻¹) = mat g * (1 - mat t) * mat g⁻¹ := by
    rw [mul_sub, sub_mul, mul_one, ← mat_mul, ← mat_mul, ← mat_mul, mul_inv_cancel]; rfl
  have hu : ∀ g : W, IsUnit (mat g).det := fun g => by
    rw [← Matrix.isUnit_iff_isUnit_det]; exact (g : GL (Fin n) ℂ).isUnit
  rw [IsRefl, h1, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (hu _), Matrix.rank_mul_eq_right_of_isUnit_det _ _ (hu _)]; exact ht

/-- each reflection of a shortest factorization of `p` is below `p` -/
theorem below_of_mem {p : W} {l : List W} (hl : ∀ x ∈ l, IsRefl x) (hp : l.prod = p) (hlen : (l.length : ℕ∞) = rlen p) {t : W} (ht : t ∈ l) : absLe t p := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ht
  have htr := hl t ht
  have h1 : rlen (t⁻¹ * p) ≤ ((l1.length + l2.length : ℕ) : ℕ∞) := by
    have h2 := rlen_le (w := t⁻¹ * p) (l := l1.map (fun x => t⁻¹ * x * t⁻¹⁻¹) ++ l2) (fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        exact isRefl_conj (hl y (by simp [hy])) t⁻¹
      · exact hl x (by simp [h])) (by
      have h3 : (l1.map fun x => t⁻¹ * x * t⁻¹⁻¹).prod = t⁻¹ * l1.prod * t⁻¹⁻¹ := (map_list_prod (MulAut.conj t⁻¹) l1).symm
      rw [List.prod_append, h3, ← hp, List.prod_append, List.prod_cons]; group)
    rwa [List.length_append, List.length_map] at h2
  have h3 : rlen t ≤ 1 := by
    have := rlen_le (w := t) (l := [t]) (fun x hx => by rw [List.mem_singleton.mp hx]; exact htr) (by simp)
    simpa using this
  refine le_antisymm ?_ ?_
  · rw [← hlen]
    refine (add_le_add h3 h1).trans (le_of_eq ?_)
    simp only [List.length_append, List.length_cons]; push_cast; ring
  · have := rlen_mul t (t⁻¹ * p); rwa [mul_inv_cancel_left] at this

/-- elements below `p` in `[1,c]` are in `[1,c]` -/
theorem mem_of_below (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) {p t : W} (hp : p ∈ NCpart c) (ht : absLe t p) : t ∈ NCpart c := by
  have hp1 : rlen p + rlen (p⁻¹ * c) = n := hp
  have ht1 : rlen t + rlen (t⁻¹ * p) = rlen p := ht
  refine le_antisymm ?_ ?_
  · have h1 := rlen_mul (t⁻¹ * p) (p⁻¹ * c)
    rw [show t⁻¹ * p * (p⁻¹ * c) = t⁻¹ * c by group] at h1
    refine (add_le_add le_rfl h1).trans ?_
    rw [← add_assoc, ht1, hp1]
  · have := rlen_mul t (t⁻¹ * c)
    rwa [mul_inv_cancel_left, H.rlen_c hW hh] at this

/-- **Lemma 11, first sentence**: `p` in `[1,c]`; the reflections `t ≤ p` generate the pointwise stabilizer of `Fix p`; the reflections of each shortest factorization of `p` generate it already -/
theorem parabolic (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) {p : W} (hp : p ∈ NCpart c) :
    (∀ g : W, g ∈ Subgroup.closure {t : W | IsRefl t ∧ absLe t p} ↔ ∀ y : Fin n → ℂ, mat p *ᵥ y = y → mat g *ᵥ y = y) ∧
    ∀ {k : ℕ} {t : Fin k → W}, (∀ i, IsRefl (t i)) → (List.ofFn t).prod = p → (k : ℕ∞) = rlen p →
      ∀ g : W, g ∈ Subgroup.closure (Set.range t) ↔ ∀ y : Fin n → ℂ, mat p *ᵥ y = y → mat g *ᵥ y = y := by
  have hup : ∀ T : Set W, T ⊆ {t : W | IsRefl t ∧ absLe t p} → ∀ g ∈ Subgroup.closure T, ∀ y : Fin n → ℂ, mat p *ᵥ y = y → mat g *ᵥ y = y := by
    intro T hT g hg y hy
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact (H.order hW hh (H.mem_of_below hW hh hp (hT hx).2) hp).1.mp (hT hx).2 y hy
    | one => change (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ y = y; exact one_mulVec y
    | mul a b _ _ ha hb => rw [mat_mulVec, hb, ha]
    | inv a _ ha => exact mat_inv_mulVec ha
  have hlist : ∀ {k : ℕ} {t : Fin k → W}, (∀ i, IsRefl (t i)) → (List.ofFn t).prod = p → (k : ℕ∞) = rlen p → Set.range t ⊆ {t : W | IsRefl t ∧ absLe t p} := by
    rintro k t ht htp hk _ ⟨i, rfl⟩
    exact ⟨ht i, below_of_mem (l := List.ofFn t) (fun x hx => by obtain ⟨j, rfl⟩ := (List.mem_ofFn' t x).mp hx; exact ht j) htp (by rw [List.length_ofFn, hk]) ((List.mem_ofFn' t _).mpr ⟨i, rfl⟩)⟩
  have hmem : ∀ {k : ℕ} {t : Fin k → W}, (List.ofFn t).prod = p → p ∈ Subgroup.closure (Set.range t) := by
    intro k t htp
    rw [← htp]
    exact Subgroup.list_prod_mem _ fun x hx => Subgroup.subset_closure ((List.mem_ofFn' t x).mp hx)
  refine ⟨fun g => ⟨hup _ subset_rfl g, fun hg => ?_⟩, fun {k t} ht htp hk g => ⟨hup _ (hlist ht htp hk) g, H.parabolic_le hW hh hp ht (hmem htp)⟩⟩
  have hfin : rlen p ≠ ⊤ := fun h6 => by
    have hp1 : rlen p + rlen (p⁻¹ * c) = n := hp
    rw [h6, top_add] at hp1; exact ENat.top_ne_coe n hp1
  haveI : Nonempty {l : List W // (∀ x ∈ l, IsRefl x) ∧ l.prod = p} := by
    by_contra hne; rw [not_nonempty_iff] at hne
    exact hfin (by unfold rlen; exact iInf_of_empty _)
  obtain ⟨⟨l, hl1, hl2⟩, hl⟩ := ENat.exists_eq_iInf fun l : {l : List W // (∀ x ∈ l, IsRefl x) ∧ l.prod = p} => (l.1.length : ℕ∞)
  have ht : ∀ i, IsRefl (l.get i) := fun i => hl1 _ (l.get_mem i)
  have htp : (List.ofFn l.get).prod = p := by rw [List.ofFn_get]; exact hl2
  exact Subgroup.closure_mono (hlist ht htp hl) (H.parabolic_le hW hh hp ht (hmem htp) hg)

end CoxC

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

namespace ComplexParking

open NCL NCL.CRG

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- **LEMMA 11** for each finite irreducible complex reflection group with (C): `[1,c]` with the absolute order.
(a) for `p` in `[1,c]` the reflections `t ≤ p` generate the pointwise stabilizer of `Fix p`; the reflections of each shortest factorization of `p` generate it already;
(b) `p ↦ Fix p` is injective on `[1,c]` and reverses the order;
(c) the parking functions are the chains of cosets, with the action of `W` -/
theorem reflection_lattice (hW : IsCRG W) {h : ℕ} (hh : 0 < h) {ρ : ℂ} {c : W} (H : IsCox W h ρ c) :
    (∀ p ∈ NCpart c, (∀ g : W, g ∈ Subgroup.closure {t : W | IsRefl t ∧ absLe t p} ↔ ∀ y : Fin n → ℂ, mat p *ᵥ y = y → mat g *ᵥ y = y) ∧
      ∀ (k : ℕ) (t : Fin k → W), (∀ i, IsRefl (t i)) → (List.ofFn t).prod = p → (k : ℕ∞) = rlen p →
        ∀ g : W, g ∈ Subgroup.closure (Set.range t) ↔ ∀ y : Fin n → ℂ, mat p *ᵥ y = y → mat g *ᵥ y = y) ∧
    (∀ p ∈ NCpart c, ∀ q ∈ NCpart c, (absLe p q ↔ ∀ y : Fin n → ℂ, mat q *ᵥ y = y → mat p *ᵥ y = y) ∧
      ((∀ y : Fin n → ℂ, mat q *ᵥ y = y ↔ mat p *ᵥ y = y) → p = q)) ∧
    (∀ k : ℕ, 0 < k → Set.BijOn (toChain (k := k)) (LPark c k) (ChainPark c k) ∧
      ∀ (w : W) (a : Set W × (Fin (k + 1) → W)) (i : Fin k), toChain (Ract w a) i = {g | ∃ t ∈ toChain a i, g = w * t}) := by
  have H' := H.toCoxC hW
  exact ⟨fun p hp => ⟨(H'.parabolic hW.toIsFinIrr hh hp).1, fun k t => (H'.parabolic hW.toIsFinIrr hh hp).2⟩, fun p hp q hq => H'.order hW.toIsFinIrr hh hp hq,
    fun k hk => H'.chains hW.toIsFinIrr hh hk⟩

end ComplexParking

end
