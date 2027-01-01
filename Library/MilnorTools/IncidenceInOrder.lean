/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.LptLinearIndependentOfFace
public import Library.MilnorTools.SingletonComplement

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The signs of determinants give a top cycle of the cluster complex

HAND PROOF. Let `N = n + 1` be the rank. Fix a listing `e` of the nodes. For a facet `C` of the cluster complex put `o(C) = sign det(λ(c_0), ..., λ(c_n))`, where `c_0 < ... < c_n` are the roots of `C` in the fixed order (`coefficient`), and `0` for the other sets.
(1) The vectors `λ(c)`, `c ∈ C`, are linearly independent, so `o(C) = ± 1` (`coefficient_unit`).
(2) `incidence_in_order`: the incidence sign of the `p`-th element of `C` is `(-1)^p`, because exactly `p` elements are smaller.
(3) `front_listing`: move the element `a = c_p` to the front and keep the order of the others. This is a cycle of sign `(-1)^p`, so the determinant is multiplied by `(-1)^p` (`tupleDet_shift`). By (2) the sign of the determinant of the list `(a, C ∖ {a})` is `[C : a] o(C)`.
(4) `ridge_cancellation`: let `D`, `D'` be facets with `D ∩ D' = E`, `D ∖ {a} = E = D' ∖ {a'}`. The lists `(a, E)` and `(a', E)` differ in one entry only. By the theorem on the two sides of a ridge (`unitProof_P6RDG`) their determinants have opposite signs. So by (3) `[D : a] o(D) + [D' : a'] o(D') = 0`.
(5) `coefficient_cycle`: the coefficient of the boundary of `o` at a face `E` with `N - 1` elements is the sum of `[C : c] o(C)` over the facets `C ⊇ E` with `C ∖ {c} = E`. Exactly two facets contain `E` (`gamma_ridge2`), and their intersection is `E`; so by (4) the sum is `0`, and `o` is a cycle.

The Coxeter system is irreducible and finite of rank at least `2` in (4) and (5).

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXP6ORIAux

open Classical F16

open scoped BigOperators

attribute [local instance] P6V.rootOrder

noncomputable section

private theorem incidence_in_order {α : Type*} [LinearOrder α] (C : Finset α)
    {m : ℕ} (hc : C.card = m) (p : Fin m) :
    F1.sign C (C.orderEmbOfFin hc p) = (-1 : ℤ) ^ p.val := by
  let f := C.orderEmbOfFin hc
  have h : C.filter (fun a => a < f p) = (Finset.Iio p).map f.toEmbedding := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio]
    constructor
    · rintro ⟨ha, hp⟩
      obtain ⟨i, hi⟩ := (C.orderIsoOfFin hc).surjective ⟨a, ha⟩
      have hi' : f i = a := congrArg Subtype.val hi
      exact ⟨i, f.lt_iff_lt.mp (hi'.symm ▸ hp), hi'⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem C hc i, f.strictMono hi⟩
  change (-1 : ℤ) ^ (C.filter (fun a => a < f p)).card = _
  rw [h, Finset.card_map, Fin.card_Iio]

private theorem ordered_erase {α : Type*} [LinearOrder α] [DecidableEq α]
    {C E : Finset α} {m : ℕ} (hc : C.card = m + 1) (he : E.card = m) (p : Fin (m + 1))
    (hErase : C.erase (C.orderEmbOfFin hc p) = E) :
    p.removeNth (C.orderEmbOfFin hc : Fin (m + 1) → α) = (E.orderEmbOfFin he : Fin m → α) := by
  let f := C.orderEmbOfFin hc
  apply Finset.orderEmbOfFin_unique he
  · intro j
    rw [← hErase]
    exact Finset.mem_erase.mpr ⟨fun h => Fin.succAbove_ne p j (f.injective h),
      Finset.orderEmbOfFin_mem C hc _⟩
  · exact f.strictMono.comp (Fin.strictMono_succAbove p)

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) {n : ℕ}

local notation "V" => (B →₀ ℝ)

private def tupleDet (e : B ≃ Fin (n + 1)) (f : Fin (n + 1) → V) : ℝ :=
  (Matrix.of fun (i j : B) => TWU.lamV χ (f (e j)) i).det

omit [Finite W] in
private theorem tupleDet_shift (e : B ≃ Fin (n + 1)) (f : Fin (n + 1) → V)
    (p : Fin (n + 1)) :
    tupleDet χ e (f ∘ p.cycleRange.symm) = (-1 : ℝ) ^ p.val * tupleDet χ e f := by
  let q := e.symm.permCongr p.cycleRange.symm
  let A : Matrix B B ℝ := Matrix.of fun i j => TWU.lamV χ (f (e j)) i
  have h : A.submatrix id q = Matrix.of (fun (i j : B) =>
      TWU.lamV χ ((f ∘ p.cycleRange.symm) (e j)) i) := by
    ext i j
    simp [A, q, Matrix.submatrix_apply]
  change (Matrix.of fun (i j : B) => TWU.lamV χ ((f ∘ p.cycleRange.symm) (e j)) i).det = _
  rw [← h, Matrix.det_permute']
  simp [q, Fin.sign_cycleRange, A, tupleDet]

private def coefficient (e : B ≃ Fin (n + 1)) (C : Finset V) : ℤ :=
  if hc : C ∈ gammaC χ ∧ C.card = n + 1 then
    (SignType.sign (tupleDet χ e (C.orderEmbOfFin hc.2)) : ℤ)
  else 0

private theorem coefficient_unit (e : B ≃ Fin (n + 1)) {C : Finset V}
    (hC : C ∈ gammaC χ) (hc : C.card = n + 1) :
    coefficient χ e C = 1 ∨ coefficient χ e C = -1 := by
  let k := e.trans (C.orderIsoOfFin hc).toEquiv
  let A : Matrix B B ℝ := Matrix.of fun i j => TWU.lamV χ (C.orderEmbOfFin hc (e j)) i
  have hli := (HXP1L34Aux.face_independent χ hC).comp k k.injective
  have hcols : LinearIndependent ℝ A.col := by
    exact hli.map' (Finsupp.lcoeFun : V →ₗ[ℝ] (B → ℝ))
      (LinearMap.ker_eq_bot.mpr fun _ _ h => Finsupp.ext fun i => congrFun h i)
  have hdet : tupleDet χ e (C.orderEmbOfFin hc) ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.linearIndependent_col_iff_isUnit.mp hcols)).ne_zero
  rw [coefficient, dite_eq_left ⟨hC, hc⟩]
  rcases lt_or_gt_of_ne hdet with h | h
  · exact Or.inr (by simp only [sign_neg h, SignType.coe_neg_one])
  · exact Or.inl (by simp only [sign_pos h, SignType.coe_one])

private theorem front_listing (e : B ≃ Fin (n + 1)) {C E : Finset V}
    (hC : C ∈ gammaC χ) (hc : C.card = n + 1) (he : E.card = n)
    {a : V} (ha : a ∈ C) (hErase : C.erase a = E) :
    Function.Injective (Fin.cons a (E.orderEmbOfFin he)) ∧
      (SignType.sign (tupleDet χ e (Fin.cons a (E.orderEmbOfFin he))) : ℤ) =
        F1.sign C a * coefficient χ e C := by
  let f := C.orderEmbOfFin hc
  let k : Fin (n + 1) ≃ C := (C.orderIsoOfFin hc).toEquiv
  obtain ⟨p, hp⟩ := k.surjective ⟨a, ha⟩
  have hp' : f p = a := congrArg Subtype.val hp
  have htail : p.removeNth (⇑f) = (E.orderEmbOfFin he : Fin n → V) := by
    apply ordered_erase hc he p
    change C.erase (f p) = E
    rw [hp', hErase]
  have hlist : Fin.cons a (E.orderEmbOfFin he) = ⇑f ∘ p.cycleRange.symm := by
    rw [← Fin.cons_removeNth_eq_comp_cycleRange_symm, htail, hp']
  have hinc : F1.sign C a = (-1 : ℤ) ^ p.val := by
    rw [← hp']
    exact incidence_in_order C hc p
  constructor
  · rw [hlist]
    exact f.injective.comp p.cycleRange.symm.injective
  · rw [hlist, tupleDet_shift, coefficient, dite_eq_left ⟨hC, hc⟩, hinc, sign_mul, sign_pow]
    simp only [f, sign_neg (neg_lt_zero.mpr (zero_lt_one : (0 : ℝ) < 1)),
      SignType.coe_mul, SignType.coe_pow, SignType.coe_neg_one]

private theorem ridge_cancellation (e : B ≃ Fin (n + 1)) (hrank : n + 1 = Fintype.card B)
    (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B) {E D D' : Finset V}
    (he : E.card = n) (hD : D ∈ gammaC χ) (hd : D.card = n + 1)
    (hD' : D' ∈ gammaC χ) (hd' : D'.card = n + 1) (hInter : D ∩ D' = E)
    {a a' : V} (ha : a ∈ D) (ha' : a' ∈ D') (hErase : D.erase a = E) (hErase' : D'.erase a' = E) :
    F1.sign D a * coefficient χ e D + F1.sign D' a' * coefficient χ e D' = 0 := by
  let f : Fin (n + 1) → V := Fin.cons a (E.orderEmbOfFin he)
  let g : Fin (n + 1) → V := Fin.cons a' (E.orderEmbOfFin he)
  have hf := front_listing χ e hD hd he ha hErase
  have hg := front_listing χ e hD' hd' he ha' hErase'
  have haE : a ∉ E := hErase ▸ Finset.notMem_erase a D
  have ha'E : a' ∉ E := hErase' ▸ Finset.notMem_erase a' D'
  have haDiff : a ∈ D \ D' := Finset.mem_sdiff.mpr
    ⟨ha, fun h => haE (hInter ▸ Finset.mem_inter.mpr ⟨ha, h⟩)⟩
  have haDiff' : a' ∈ D' \ D := Finset.mem_sdiff.mpr
    ⟨ha', fun h => ha'E (hInter ▸ Finset.mem_inter.mpr ⟨h, ha'⟩)⟩
  have hs (j : B) (hj : j ≠ e.symm 0) : ∃ i : Fin n, i.succ = e j :=
    Fin.exists_succ_eq_of_ne_zero (fun h => hj (e.injective (by simpa using h)))
  have htail (j : B) (hj : j ≠ e.symm 0) : (f ∘ e) j ∈ D ∩ D' := by
    obtain ⟨i, hi⟩ := hs j hj
    rw [hInter]
    simpa only [Function.comp_apply, ← hi, f, Fin.cons_succ] using Finset.orderEmbOfFin_mem E he i
  have hupdate : Function.update (f ∘ e) (e.symm 0) a' = g ∘ e := by
    funext j
    by_cases hj : j = e.symm 0
    · subst j
      simp [g]
    · obtain ⟨i, hi⟩ := hs j hj
      simp only [Function.update_of_ne hj, Function.comp_apply, ← hi, f, g, Fin.cons_succ]
  have hrdg := (P6RDG.unitProof_P6RDG B W M cs hirr hn χ D D'
    hD (hd.trans hrank) hD' (hd'.trans hrank) (by rw [hInter, he, hrank])).2
  have hdet := hrdg (e.symm 0) (f ∘ e) (hf.1.comp e.injective)
    (by simpa [f] using haDiff) htail a' haDiff'
  rw [hupdate] at hdet
  change tupleDet χ e f * tupleDet χ e g < 0 at hdet
  rw [← hf.2, ← hg.2]
  change (SignType.sign (tupleDet χ e f) : ℤ) + (SignType.sign (tupleDet χ e g) : ℤ) = 0
  rcases mul_neg_iff.mp hdet with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [sign_pos h, sign_neg h']
    norm_num
  · rw [sign_neg h, sign_pos h']
    norm_num

private theorem coefficient_cycle (e : B ≃ Fin (n + 1)) (hrank : n + 1 = Fintype.card B)
    (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B) :
    P6V.IsTopCycle χ (coefficient χ e) := by
  unfold P6V.IsTopCycle
  apply funext
  intro t
  rw [F1.Bridge.bd_apply']
  simp only [F1.bdMatrix, Pi.zero_apply]
  let E := t.1
  obtain ⟨hE, he'⟩ := F1.Glue.mem_faces_iff.mp t.2
  have he : E.card = n := by change (t.1).card = n; omega
  let tops := F1.faces (gammaC χ) ((Fintype.card B : ℤ) - 1)
  let incident := tops.filter (fun D => E ⊆ D)
  have hIncident : incident = (gammaC χ).filter (fun D => E ⊆ D ∧ D.card = Fintype.card B) := by
    ext D
    simp only [incident, tops, Finset.mem_filter, F1.Glue.mem_faces_iff]
    constructor
    · rintro ⟨⟨hD, hd⟩, hsub⟩
      exact ⟨hD, hsub, by omega⟩
    · rintro ⟨hD, hsub, hd⟩
      exact ⟨⟨hD, by omega⟩, hsub⟩
  have htwo : incident.card = 2 := by
    rw [hIncident]
    have h := F60.gamma_ridge2 cs χ E hE (by omega)
    convert h using 2
    ext D
    simp only [Finset.mem_filter]
  obtain ⟨D, D', hne, hpair⟩ := Finset.card_eq_two.mp htwo
  have hmem : D ∈ incident := by rw [hpair]; simp
  have hmem' : D' ∈ incident := by rw [hpair]; simp
  have hcont {C : Finset V} (hC : C ∈ incident) :
      C ∈ gammaC χ ∧ C.card = n + 1 ∧ E ⊆ C := by
    rw [hIncident] at hC
    obtain ⟨hC, hsub, hcard⟩ := Finset.mem_filter.mp hC
    exact ⟨hC, hcard.trans hrank.symm, hsub⟩
  obtain ⟨hD, hd, hED⟩ := hcont hmem
  obtain ⟨hD', hd', hED'⟩ := hcont hmem'
  have hInter : D ∩ D' = E := by
    have hlt : (D ∩ D').card < D.card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩
      intro h
      exact hne (Finset.eq_of_subset_of_card_le (h ▸ Finset.inter_subset_right) (by omega))
    exact (Finset.eq_of_subset_of_card_le (Finset.subset_inter hED hED') (by omega)).symm
  obtain ⟨a, haE, hIns⟩ := Finset.exists_eq_insert_iff.mpr ⟨hED, by omega⟩
  obtain ⟨a', ha'E, hIns'⟩ := Finset.exists_eq_insert_iff.mpr ⟨hED', by omega⟩
  have ha : a ∈ D := hIns ▸ Finset.mem_insert_self _ _
  have ha' : a' ∈ D' := hIns' ▸ Finset.mem_insert_self _ _
  have hErase : D.erase a = E := by simp [← hIns, haE]
  have hErase' : D'.erase a' = E := by simp [← hIns', ha'E]
  let term (d : DecidableEq V) (C : Finset V) : ℤ :=
    letI := d
    (∑ b ∈ C, if C.erase b = E then F1.sign C b else 0) * coefficient χ e C
  let weight := term (inferInstance : DecidableEq V)
  have hsum : (∑ C ∈ incident, weight C) = ∑ C ∈ tops, weight C := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro C hC hnot
    have hzero : (∑ b ∈ C, if C.erase b = E then F1.sign C b else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      exact ite_eq_right (fun (h : C.erase b = E) => hnot
        (Finset.mem_filter.mpr ⟨hC, h ▸ Finset.erase_subset b C⟩))
    simp only [weight, term, hzero, zero_mul]
  have hterm {C : Finset V} {b : V} (hb : b ∈ C) (hEraseC : C.erase b = E) :
      weight C = F1.sign C b * coefficient χ e C := by
    unfold weight term
    rw [Finset.sum_eq_single_of_mem b hb]
    · rw [ite_eq_left hEraseC]
    · intro x _ hxb
      exact ite_eq_right (fun h => hxb ((Finset.erase_inj C hb).mp (hEraseC.trans h.symm)).symm)
  change (∑ C : tops, term (P6V.rootOrder B).toDecidableEq C.1) = 0
  rw [show (P6V.rootOrder B).toDecidableEq = (inferInstance : DecidableEq V) from Subsingleton.elim _ _]
  change (∑ C : tops, weight C.1) = 0
  rw [Finset.sum_coe_sort tops weight, ← hsum, hpair, Finset.sum_pair hne, hterm ha hErase, hterm ha' hErase']
  exact ridge_cancellation χ e hrank hirr hn he hD hd hD' hd' hInter ha ha' hErase hErase'

end

end HXP6ORIAux
