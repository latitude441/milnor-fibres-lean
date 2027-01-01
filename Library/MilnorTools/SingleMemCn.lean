/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ParkingComplex.Step8.BR
public import Library.MilnorTools.RotToPMul
public import Library.MilnorTools.ConjZp
public import Library.MilnorTools.ConnectedGraph
public import Library.MilnorTools.FaithfulTrace

@[expose] public section

/-!
# A two-dimensional complex on a fixed space of dimension 3 for `E₈`

HAND PROOF. (1) Order complexes. For a finite simplicial complex `K` let `Q K` be the poset of its nonempty faces, and let `D1`, `D2` be the boundary maps of the chains of `Q K` with at most three members. `main_mem` compares a 1-chain `c` with its image in the 1-chains of `K` (each face goes to its greatest vertex): `c - ψ(L c) - H(D1 c)` is a boundary. The reason is that each term is in a cone with a top face (`cone`). So if the homology of `K` is 0 in the degree 1, the kernel of `D1` is the image of `D2` (`ex1`), and if the reduced homology in the degree 0 is 0, two vertices differ by a boundary (`ex0`). `count`: the Euler number of the order complex is that of `K`; count the subsets of each face.
(2) `Dat` is a finite poset with an action of the monomial group `Gam D`, in which the fixed poset of each `g` is the face poset of a complex with the homology that belongs to the dimension of the fixed space of `g`. By (1) its chains give a complex `cx2` with the needed exactness, connectedness and counts for each `g`.
(3) Faces and points. In the complete fan the sum of the rays of a face determines the face (`sub_fan`, `zc_inj`), and the maps `R^k w` act on these points linearly up to a root of 1 (`zc_rot`). So a face is kept by a set of maps if and only if its point is in the fixed space (`Inv_iff`). The homology of the invariant faces is known (`ROTLEV.unitProof_ROTLEV`), so they make a term of `Dat` if each element of `Gam D` has a lift (`Lift`, `dat`).
(4) `E₈` in coordinates. The integral matrices `M2`, `E2` change between the simple roots and the standard basis; their products are checked by computation. The theorems `r_...` give, one conjugation at a time, that the listed vectors are twice a root of `W`. Products of these reflections give `w0` with `w0² = -1` and the maps that permute the three coordinates of the space `E3` and multiply them with `i`. With the scalars they give a lift of each element of `Gam D` (`lift_all`). `E3` is the set of the `v` with `w0 v = i v` and `s_a v = v` (`mem_E3`).
(5) The group. In the standard basis each `w` is an orthogonal matrix that keeps the lattice of the roots (`isMat_all`). If `w` keeps `E3`, the images of three lattice vectors have integral coordinates with the sum of squares 1, so `w` is monomial on `E3` with entries in the fourth roots of 1 (`mono`). So the normaliser of `E3` maps onto `Gam D`, and the kernel is the pointwise stabiliser (`group_id`).
(6) `unitProof_L101G1` collects: the space, the group, the faces, no chain of four faces, and the complex with its boundary maps, its action and the two statements on the projective summands and the trace ideal, which come from `unitProof_L101E3`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/


set_option linter.deprecated false

namespace Fr1X

open F1 Finsupp

section OC

variable (P : Type) [PartialOrder P]

/-- chains with 2 members -/
abbrev E1 : Type := {e : P × P // e.1 < e.2}

/-- chains with 3 members -/
abbrev E2 : Type := {t : P × P × P // t.1 < t.2.1 ∧ t.2.1 < t.2.2}

variable {P}

noncomputable def b1 (e : E1 P) : P →₀ ℤ := single e.1.2 1 - single e.1.1 1

noncomputable def b2 (t : E2 P) : E1 P →₀ ℤ :=
  single ⟨(t.1.2.1, t.1.2.2), t.2.2⟩ 1 - single ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩ 1 + single ⟨(t.1.1, t.1.2.1), t.2.1⟩ 1

variable (P)

/-- the boundary map of the order complex, degree 1 to 0 -/
noncomputable def D1 : (E1 P →₀ ℤ) →ₗ[ℤ] (P →₀ ℤ) := linearCombination ℤ b1

/-- the boundary map of the order complex, degree 2 to 1 -/
noncomputable def D2 : (E2 P →₀ ℤ) →ₗ[ℤ] (E1 P →₀ ℤ) := linearCombination ℤ b2

variable {P}

theorem D1_single (e : E1 P) : D1 P (single e 1) = b1 e := by simp [D1]

theorem D2_single (e : E2 P) : D2 P (single e 1) = b2 e := by simp [D2]

theorem D1_D2 (x : E2 P →₀ ℤ) : D1 P (D2 P x) = 0 := by
  have : D1 P ∘ₗ D2 P = 0 := by
    refine Finsupp.lhom_ext' fun t => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, lsingle_apply, D2_single, b2, map_add, map_sub, D1_single, b1, LinearMap.zero_apply]
    abel
  exact LinearMap.congr_fun this x

/-- the edge to the top `G` -/
noncomputable def rho (G : P) : (P →₀ ℤ) →ₗ[ℤ] (E1 P →₀ ℤ) := by
  classical exact linearCombination ℤ fun x => if h : x < G then single (⟨(x, G), h⟩ : E1 P) 1 else 0

/-- the chains to which the cone over `G` applies -/
noncomputable def Cn (G : P) : Submodule ℤ (E1 P →₀ ℤ) := (LinearMap.range (D2 P)).comap (LinearMap.id + rho G ∘ₗ D1 P)

theorem single_mem_Cn {G : P} (e : E1 P) (h : e.1.2 ≤ G) : single e 1 ∈ Cn G := by
  classical
  obtain ⟨⟨a, b⟩, hab⟩ := e
  change a < b at hab
  change b ≤ G at h
  rw [Cn, Submodule.mem_comap, LinearMap.add_apply, LinearMap.comp_apply, D1_single, LinearMap.id_apply]
  simp only [b1, map_sub, rho, linearCombination_single, one_smul]
  rw [dif_pos (hab.trans_le h)]
  rcases h.lt_or_eq with h | rfl
  · rw [dif_pos h]
    refine ⟨single ⟨(a, b, G), hab, h⟩ 1, ?_⟩
    rw [D2_single, b2]; dsimp only; abel
  · rw [dif_neg (lt_irrefl _), zero_sub, add_neg_cancel]; exact Submodule.zero_mem _

theorem cone {G : P} {c : E1 P →₀ ℤ} (hc : c ∈ Cn G) (h : D1 P c = 0) : c ∈ LinearMap.range (D2 P) := by
  rw [Cn, Submodule.mem_comap, LinearMap.add_apply, LinearMap.comp_apply, h, map_zero, add_zero] at hc; exact hc

end OC

section K

variable {U : Type} [LinearOrder U] (K : Finset (Finset U))

/-- the poset of the nonempty faces -/
abbrev Q : Type := {σ : Finset U // σ ∈ K ∧ σ.Nonempty}

open Classical in
noncomputable def pt (t : Finset U) : Q K →₀ ℤ := if h : t ∈ K ∧ t.Nonempty then single ⟨t, h⟩ 1 else 0

open Classical in
noncomputable def ed (t t' : Finset U) : E1 (Q K) →₀ ℤ :=
  if h : ((t ∈ K ∧ t.Nonempty) ∧ (t' ∈ K ∧ t'.Nonempty)) ∧ t < t' then single ⟨(⟨t, h.1.1⟩, ⟨t', h.1.2⟩), h.2⟩ 1 else 0

variable {K}

theorem D1_ed {t t' : Finset U} (h : t ∈ K ∧ t.Nonempty) (h' : t' ∈ K ∧ t'.Nonempty) (hl : t < t') : D1 (Q K) (ed K t t') = pt K t' - pt K t := by
  rw [ed, dif_pos ⟨⟨h, h'⟩, hl⟩, D1_single, b1, pt, pt, dif_pos h, dif_pos h']

theorem ed_mem {t t' : Finset U} (G : Q K) (h : t' ⊆ G.1) : ed K t t' ∈ Cn G := by
  unfold ed; split_ifs with h1
  · exact single_mem_Cn _ h
  · exact Submodule.zero_mem _

noncomputable def SS (s : Finset U) : E1 (Q K) →₀ ℤ := ∑ v ∈ s, sign s v • ed K {v} s

theorem sum_pair' {M : Type} [AddCommGroup M] {a b : U} (h : a < b) (f : U → M) :
    ∑ v ∈ ({a, b} : Finset U), sign {a, b} v • f v = f a - f b := by
  rw [Finset.sum_pair h.ne]
  have h1 : ({a, b} : Finset U).filter (fun u => u < a) = ∅ := by
    ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl | rfl, h2⟩
    · exact lt_irrefl _ h2
    · exact lt_asymm h h2
  have h2 : ({a, b} : Finset U).filter (fun u => u < b) = {a} := by
    ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h2⟩
      · rfl
      · exact absurd h2 (lt_irrefl _)
    · rintro rfl; exact ⟨Or.inl rfl, h⟩
  rw [sign, sign, h1, h2]; simp [sub_eq_add_neg]

variable (K) in
noncomputable def phi : Chains K 0 →ₗ[ℤ] (Q K →₀ ℤ) := Fintype.linearCombination ℤ fun s : faces K 0 => pt K s.1

variable (K) in
noncomputable def psi : Chains K 1 →ₗ[ℤ] (E1 (Q K) →₀ ℤ) := Fintype.linearCombination ℤ fun s : faces K 1 => SS s.1

theorem fmem {n : ℕ} {s : Finset U} (h : s ∈ faces K n) : s ∈ K ∧ s.card = n + 1 := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h; exact ⟨h1, by exact_mod_cast h2⟩

theorem pair_of {s : Finset U} (h : s.card = 2) : ∃ a b, a < b ∧ s = {a, b} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b, h, rfl⟩
  · exact ⟨b, a, h, Finset.pair_comm _ _⟩

theorem ssub_pair {a b : U} (h : a ≠ b) : ({a} : Finset U) < {a, b} ∧ ({b} : Finset U) < {a, b} := by
  constructor <;> rw [Finset.lt_iff_ssubset, Finset.ssubset_iff_of_subset (by simp)]
  · exact ⟨b, by simp, by simpa using h.symm⟩
  · exact ⟨a, by simp, by simpa using h⟩

theorem SS_pair (hK : IsComplex K) {a b : U} (h : a < b) (hs : {a, b} ∈ K) :
    (SS {a, b} : E1 (Q K) →₀ ℤ) = ed K {a} {a, b} - ed K {b} {a, b} ∧ D1 (Q K) (SS {a, b}) = pt K {b} - pt K {a} := by
  have h1 : (SS {a, b} : E1 (Q K) →₀ ℤ) = ed K {a} {a, b} - ed K {b} {a, b} := sum_pair' h _
  refine ⟨h1, ?_⟩
  have ha : ({a} : Finset U) ∈ K := hK.2 _ hs _ (by simp)
  have hb : ({b} : Finset U) ∈ K := hK.2 _ hs _ (by simp)
  rw [h1, map_sub, D1_ed ⟨ha, by simp⟩ ⟨hs, by simp⟩ (ssub_pair h.ne).1, D1_ed ⟨hb, by simp⟩ ⟨hs, by simp⟩ (ssub_pair h.ne).2]; abel

theorem bd_single (m n : ℤ) (s : faces K m) (t : faces K n) : bd K m n (Pi.single s 1) t = bdMatrix K m n t s := by
  rw [bd, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl

/-- the sum over the faces of a boundary -/
theorem sum_bd (hK : IsComplex K) {M : Type} [AddCommGroup M] {n : ℤ} (s : faces K (n + 1)) (f : Finset U → M) :
    ∑ t : faces K n, bdMatrix K (n + 1) n t s • f t.1 = ∑ v ∈ s.1, sign s.1 v • f (s.1.erase v) := by
  obtain ⟨hs, hc⟩ := Finset.mem_filter.1 s.2
  simp only [bdMatrix, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hm : s.1.erase v ∈ faces K n := Finset.mem_filter.2 ⟨hK.2 _ hs _ (Finset.erase_subset _ _), by
    have := Finset.card_erase_add_one hv; omega⟩
  rw [Finset.sum_eq_single (⟨_, hm⟩ : faces K n)]
  · simp
  · intro t _ ht; rw [if_neg]; intro h; exact ht (Subtype.ext h.symm)
  · simp

theorem D1_psi (hK : IsComplex K) (x : Chains K 1) : D1 (Q K) (psi K x) = phi K (bd K 1 0 x) := by
  have : D1 (Q K) ∘ₗ psi K = phi K ∘ₗ bd K 1 0 := by
    refine LinearMap.pi_ext' fun s => LinearMap.ext_ring ?_
    have hs := fmem (n := 1) s.2
    obtain ⟨a, b, hab, he⟩ := pair_of hs.2
    simp only [LinearMap.comp_apply, LinearMap.single_apply]
    rw [psi, Fintype.linearCombination_apply_single, one_smul, phi, Fintype.linearCombination_apply]
    simp only [bd_single]
    have := sum_bd hK (n := 0) s (pt K)
    refine Eq.trans ?_ this.symm
    rw [he, (SS_pair hK hab (he ▸ hs.1)).2, sum_pair' hab]
    congr 2
    · ext u; simp only [Finset.mem_singleton, Finset.mem_erase, Finset.mem_insert]; constructor
      · rintro rfl; exact ⟨hab.ne', Or.inr rfl⟩
      · rintro ⟨h1, h2⟩; exact h2.resolve_left h1
    · ext u; simp only [Finset.mem_singleton, Finset.mem_erase, Finset.mem_insert]; constructor
      · rintro rfl; exact ⟨hab.ne, Or.inl rfl⟩
      · rintro ⟨h1, h2⟩; exact h2.resolve_right h1
  exact LinearMap.congr_fun this x

theorem phi_inj : Function.Injective (phi K) := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  ext s
  have hs := fmem (n := 0) s.2
  have hn : s.1.Nonempty := Finset.card_pos.1 (by omega)
  have := congrArg (Finsupp.lapply (R := ℤ) (⟨s.1, hs.1, hn⟩ : Q K)) hx
  rw [phi, Fintype.linearCombination_apply, map_sum, Finset.sum_eq_single s] at this
  · rw [pt, dif_pos ⟨hs.1, hn⟩] at this; simpa using this
  · intro t _ ht
    have h1 := fmem (n := 0) t.2
    rw [pt, dif_pos ⟨h1.1, Finset.card_pos.1 (by omega)⟩, map_smul, Finsupp.lapply_apply, single_apply, if_neg, smul_zero]
    intro h; exact ht (Subtype.ext (congrArg (fun q : Q K => q.1) h))
  · simp

/-- the greatest vertex -/
noncomputable def mx (F : Q K) : U := F.1.max' F.2.2

theorem mx_mem (F : Q K) : mx F ∈ F.1 := Finset.max'_mem _ _

theorem lam_mem (hK : IsComplex K) (F : Q K) : ({mx F} : Finset U) ∈ K ∧ ({mx F} : Finset U).Nonempty :=
  ⟨hK.2 _ F.2.1 _ (Finset.singleton_subset_iff.2 (mx_mem F)), by simp⟩

theorem pt_val (F : Q K) : pt K F.1 = single F 1 := by rw [pt, dif_pos F.2]

noncomputable def hh (F : Q K) : E1 (Q K) →₀ ℤ := ed K {mx F} F.1

theorem D1_hh (hK : IsComplex K) (F : Q K) : D1 (Q K) (hh F) = single F 1 - pt K {mx F} := by
  rcases (Finset.singleton_subset_iff.2 (mx_mem F) : ({mx F} : Finset U) ≤ F.1).lt_or_eq with h | h
  · rw [hh, D1_ed (lam_mem hK F) F.2 h, pt_val]
  · rw [hh, ed, dif_neg (fun h' => h'.2.ne h), map_zero, h, pt_val, sub_self]

open Classical in
/-- the class of an edge of the order complex in the 1-chains of `K` -/
noncomputable def Lb (e : E1 (Q K)) : Chains K 1 :=
  if h : ({mx e.1.1, mx e.1.2} : Finset U) ∈ faces K 1 then Pi.single ⟨_, h⟩ 1 else 0

theorem mx_le (e : E1 (Q K)) : mx e.1.1 ≤ mx e.1.2 := Finset.le_max' _ _ ((e.2.le : e.1.1.1 ⊆ e.1.2.1) (mx_mem _))

theorem psi_Lb (hK : IsComplex K) (e : E1 (Q K)) : psi K (Lb e) ∈ Cn e.1.2 ∧ D1 (Q K) (psi K (Lb e)) = pt K {mx e.1.2} - pt K {mx e.1.1} := by
  have hsub : ({mx e.1.1, mx e.1.2} : Finset U) ⊆ e.1.2.1 := by
    intro u hu; rcases Finset.mem_insert.1 hu with rfl | h
    · exact (e.2.le : e.1.1.1 ⊆ e.1.2.1) (mx_mem _)
    · rw [Finset.mem_singleton.1 h]; exact mx_mem _
  have hf := hK.2 _ e.1.2.2.1 _ hsub
  rcases (mx_le e).lt_or_eq with h | h
  · have hm : ({mx e.1.1, mx e.1.2} : Finset U) ∈ faces K 1 := Finset.mem_filter.2 ⟨hf, by rw [Finset.card_pair h.ne]; norm_num⟩
    have hp : psi K (Lb e) = SS {mx e.1.1, mx e.1.2} := by
      rw [Lb, dif_pos hm, psi, Fintype.linearCombination_apply_single, one_smul]
    rw [hp]
    refine ⟨?_, (SS_pair hK h hf).2⟩
    rw [(SS_pair hK h hf).1]
    exact Submodule.sub_mem _ (ed_mem _ hsub) (ed_mem _ hsub)
  · have hm : ({mx e.1.1, mx e.1.2} : Finset U) ∉ faces K 1 := fun h' => by
      have := (fmem (n := 1) h').2; rw [h] at this; simp at this
    rw [Lb, dif_neg hm, map_zero, map_zero, h, sub_self]; exact ⟨Submodule.zero_mem _, rfl⟩

variable (K) in
noncomputable def LL : (E1 (Q K) →₀ ℤ) →ₗ[ℤ] Chains K 1 := linearCombination ℤ Lb

variable (K) in
noncomputable def HH : (Q K →₀ ℤ) →ₗ[ℤ] (E1 (Q K) →₀ ℤ) := linearCombination ℤ hh

theorem main_mem (hK : IsComplex K) (c : E1 (Q K) →₀ ℤ) : c - psi K (LL K c) - HH K (D1 (Q K) c) ∈ LinearMap.range (D2 (Q K)) := by
  have key : ∀ e : E1 (Q K), single e 1 - psi K (Lb e) - HH K (b1 e) ∈ LinearMap.range (D2 (Q K)) := by
    intro e
    have h2 : HH K (b1 e) = hh e.1.2 - hh e.1.1 := by simp [HH, b1]
    refine cone (G := e.1.2) ?_ ?_
    · rw [h2]
      refine Submodule.sub_mem _ (Submodule.sub_mem _ (single_mem_Cn e le_rfl) (psi_Lb hK e).1) (Submodule.sub_mem _ (ed_mem _ subset_rfl) (ed_mem _ e.2.le))
    · rw [h2, map_sub, map_sub, map_sub, (psi_Lb hK e).2, D1_hh hK, D1_hh hK, D1_single, b1]; abel
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    have := Submodule.add_mem _ hf hg
    simp only [map_add]; convert this using 1; abel
  | single e a =>
    have := Submodule.smul_mem _ a (key e)
    have h1 : (single e a : E1 (Q K) →₀ ℤ) = a • single e 1 := by simp
    rw [h1]; simp only [map_smul, D1_single]
    rw [show LL K (single e 1) = Lb e by simp [LL], ← smul_sub, ← smul_sub]; exact this

theorem bd_LL (hK : IsComplex K) {c : E1 (Q K) →₀ ℤ} (h : D1 (Q K) c = 0) : bd K 1 0 (LL K c) = 0 := by
  apply phi_inj
  rw [← D1_psi hK, map_zero]
  obtain ⟨y, hy⟩ := main_mem hK c
  have h1 := D1_D2 y
  rw [hy, h, map_zero, sub_zero, map_sub, h, zero_sub, neg_eq_zero] at h1; exact h1

theorem exact_of {n : ℤ} [Subsingleton (homology K n)] {x : Chains K n} (hx : bd K n (n - 1) x = 0) : ∃ y : Chains K (n + 1), bd K (n + 1) n y = x := by
  have h := Subsingleton.elim (Submodule.Quotient.mk (⟨x, hx⟩ : LinearMap.ker (bd K n (n - 1))) : homology K n) 0
  exact (Submodule.Quotient.mk_eq_zero _).1 h

/-- EXACT in degree 1 -/
theorem ex1 (hK : IsComplex K) (h1 : Subsingleton (homology K 1)) : LinearMap.range (D2 (Q K)) = LinearMap.ker (D1 (Q K)) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩; exact D1_D2 x
  intro c hc
  rw [LinearMap.mem_ker] at hc
  obtain ⟨z, hz⟩ := exact_of (K := K) (n := 1) (bd_LL hK hc)
  have key : ∀ z : Chains K (1 + 1), psi K (bd K (1 + 1) 1 z) ∈ LinearMap.range (D2 (Q K)) := by
    intro z
    have : z = ∑ T, z T • Pi.single T 1 := by
      ext T; simp [Finset.sum_apply, Pi.single_apply]
    rw [this, map_sum, map_sum]
    refine Submodule.sum_mem _ fun T _ => ?_
    rw [map_smul, map_smul]
    refine Submodule.smul_mem _ _ ?_
    have hT := fmem (n := 2) T.2
    refine cone (G := ⟨T.1, hT.1, Finset.card_pos.1 (by omega)⟩) ?_ ?_
    · rw [psi, Fintype.linearCombination_apply]
      refine Submodule.sum_mem _ fun t _ => ?_
      rw [bd_single]
      by_cases ht : t.1 ⊆ T.1
      · exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (ed_mem _ ht))
      · have : bdMatrix K (1 + 1) 1 t T = 0 := Finset.sum_eq_zero fun v _ => if_neg fun h => ht (by rw [← h]; exact Finset.erase_subset _ _)
        rw [this, zero_smul]; exact Submodule.zero_mem _
    · rw [D1_psi hK, F8.BR.bdBd K hK.2, map_zero]
  have h2 := main_mem hK c
  rw [hc, map_zero, sub_zero] at h2
  have h3 := Submodule.add_mem _ h2 (key z)
  rwa [hz, sub_add_cancel] at h3

/-- CONNECTED -/
theorem ex0 (hK : IsComplex K) (h0 : Subsingleton (homology K 0)) (F F' : Q K) : single F 1 - single F' 1 ∈ LinearMap.range (D1 (Q K)) := by
  have hv : ∀ F : Q K, ({mx F} : Finset U) ∈ faces K 0 := fun F => Finset.mem_filter.2 ⟨(lam_mem hK F).1, by simp⟩
  have hx : bd K 0 (0 - 1) (Pi.single ⟨_, hv F⟩ 1 - Pi.single ⟨_, hv F'⟩ 1) = 0 := by
    ext t
    have ht : t.1 = ∅ := Finset.card_eq_zero.1 (by have := (Finset.mem_filter.1 t.2).2; omega)
    rw [map_sub, Pi.sub_apply, bd_single, bd_single, bdMatrix, bdMatrix, Finset.sum_singleton, Finset.sum_singleton]
    simp [ht, sign, Finset.filter_singleton]
  obtain ⟨y, hy⟩ := exact_of (K := K) (n := 0) hx
  have h1 : pt K {mx F} - pt K {mx F'} ∈ LinearMap.range (D1 (Q K)) := by
    refine ⟨psi K y, ?_⟩
    rw [D1_psi hK]
    have : phi K (bd K 1 0 y) = phi K (Pi.single ⟨_, hv F⟩ 1 - Pi.single ⟨_, hv F'⟩ 1) := congrArg _ hy
    rw [this, map_sub, phi, Fintype.linearCombination_apply_single, Fintype.linearCombination_apply_single, one_smul, one_smul]
  have h2 := Submodule.sub_mem _ (Submodule.add_mem _ (⟨_, D1_hh hK F⟩ : _ ∈ LinearMap.range (D1 (Q K))) h1) (⟨_, D1_hh hK F'⟩ : _ ∈ LinearMap.range (D1 (Q K)))
  convert h2 using 1; abel

end K

end Fr1X

namespace Fr1X

open F1 Finsupp L101E8GRP L101E8E3

section Fun

variable {P P' : Type} [PartialOrder P] [PartialOrder P']

def m1 (j : P' → P) (hj : StrictMono j) (e : E1 P') : E1 P := ⟨(j e.1.1, j e.1.2), hj e.2⟩

def m2 (j : P' → P) (hj : StrictMono j) (t : E2 P') : E2 P := ⟨(j t.1.1, j t.1.2.1, j t.1.2.2), hj t.2.1, hj t.2.2⟩

theorem D1_map (j : P' → P) (hj : StrictMono j) (y : E1 P' →₀ ℤ) : D1 P (mapDomain (m1 j hj) y) = mapDomain j (D1 P' y) := by
  have : D1 P ∘ₗ lmapDomain ℤ ℤ (m1 j hj) = lmapDomain ℤ ℤ j ∘ₗ D1 P' := by
    refine Finsupp.lhom_ext' fun t => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, lsingle_apply, lmapDomain_apply, mapDomain_single, D1_single, b1]
    rw [← lmapDomain_apply ℤ ℤ, map_sub]; simp [m1, mapDomain_single]
  exact LinearMap.congr_fun this y

theorem D2_map (j : P' → P) (hj : StrictMono j) (y : E2 P' →₀ ℤ) : D2 P (mapDomain (m2 j hj) y) = mapDomain (m1 j hj) (D2 P' y) := by
  have : D2 P ∘ₗ lmapDomain ℤ ℤ (m2 j hj) = lmapDomain ℤ ℤ (m1 j hj) ∘ₗ D2 P' := by
    refine Finsupp.lhom_ext' fun t => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, lsingle_apply, lmapDomain_apply, mapDomain_single, D2_single, b2]
    rw [← lmapDomain_apply ℤ ℤ, map_add, map_sub]; simp [m1, m2, mapDomain_single]
  exact LinearMap.congr_fun this y

end Fun

section Count

variable {U : Type} [LinearOrder U] {K : Finset (Finset U)}

noncomputable instance : Fintype (Q K) := Fintype.ofInjective (fun q : Q K => (⟨q.1, q.2.1⟩ : {x // x ∈ K})) fun a b h => Subtype.ext (congrArg (fun q : {x // x ∈ K} => q.1) h)

theorem sum_lt (hK : IsComplex K) (F : Q K) (f : ℕ → ℤ) [Fintype {a : Q K // a < F}] :
    ∑ a : {a : Q K // a < F}, f a.1.1.card = ∑ b ∈ F.1.powerset, f b.card - f F.1.card - f 0 := by
  classical
  have h1 : ∑ b ∈ (F.1.powerset.erase F.1).erase ∅, f b.card = ∑ b ∈ F.1.powerset, f b.card - f F.1.card - f 0 := by
    have hne : (∅ : Finset U) ≠ F.1 := F.2.2.ne_empty.symm
    have e1 := Finset.add_sum_erase F.1.powerset (fun b => f b.card) (Finset.mem_powerset_self F.1)
    have e2 := Finset.add_sum_erase (F.1.powerset.erase F.1) (fun b => f b.card) (a := ∅) (Finset.mem_erase.2 ⟨hne, Finset.empty_mem_powerset _⟩)
    simp only [Finset.card_empty] at e2
    linarith
  rw [← h1]
  refine Finset.sum_bij (fun a _ => a.1.1) (fun a _ => ?_) (fun a _ b _ h => Subtype.ext (Subtype.ext h)) (fun b hb => ?_) (fun a _ => rfl)
  · have h2 : a.1.1 ⊂ F.1 := a.2
    exact Finset.mem_erase.2 ⟨a.1.2.2.ne_empty, Finset.mem_erase.2 ⟨h2.ne, Finset.mem_powerset.2 h2.subset⟩⟩
  · obtain ⟨hb0, hb1⟩ := Finset.mem_erase.1 hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_erase.1 hb1
    have hb2 := Finset.mem_powerset.1 hb2
    exact ⟨⟨⟨b, hK.2 _ F.2.1 _ hb2, Finset.nonempty_iff_ne_empty.2 hb0⟩, (Finset.ssubset_iff_subset_ne.2 ⟨hb2, hb1⟩ : b ⊂ F.1)⟩, Finset.mem_univ _, rfl⟩

def eE1 (P : Type) [PartialOrder P] : E1 P ≃ (Σ F : P, {a : P // a < F}) where
  toFun e := ⟨e.1.2, e.1.1, e.2⟩
  invFun s := ⟨(s.2.1, s.1), s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def eE2 (P : Type) [PartialOrder P] : E2 P ≃ (Σ F : P, Σ b : {b : P // b < F}, {a : P // a < b.1}) where
  toFun e := ⟨e.1.2.2, ⟨e.1.2.1, e.2.2⟩, e.1.1, e.2.1⟩
  invFun s := ⟨(s.2.2.1, s.2.1.1, s.1), s.2.2.2, s.2.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- the Euler number of the order complex -/
theorem count (hK : IsComplex K) (h3 : ∀ σ ∈ K, σ.card ≤ 3) :
    (Nat.card (Q K) : ℤ) - Nat.card (E1 (Q K)) + Nat.card (E2 (Q K)) = LCTRE.rchi K + 1 := by
  classical
  have n1 : ∀ F : Q K, (Fintype.card {a : Q K // a < F} : ℤ) = 2 ^ F.1.card - 2 := by
    intro F
    have := sum_lt hK F fun _ => 1
    simp only [Finset.sum_const, Finset.card_univ, Finset.card_powerset, nsmul_eq_mul, mul_one] at this
    rw [this]; push_cast; ring
  have n2 : ∀ F : Q K, (∑ b : {b : Q K // b < F}, (Fintype.card {a : Q K // a < b.1} : ℤ)) = ∑ b ∈ F.1.powerset, ((2 : ℤ) ^ b.card - 2) - (2 ^ F.1.card - 2) + 1 := by
    intro F
    have := sum_lt hK F fun n => (2 : ℤ) ^ n - 2
    simp only [n1]; rw [this]; ring
  rw [Nat.card_congr (eE1 (Q K)), Nat.card_congr (eE2 (Q K)), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_sigma]
  push_cast
  rw [Fintype.card_eq_sum_ones]; push_cast
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have h4 : ∀ F : Q K, (1 : ℤ) - (Fintype.card {a : Q K // a < F} : ℤ) + ∑ b : {b : Q K // b < F}, (Fintype.card {a : Q K // a < b.1} : ℤ) = -((-1) ^ F.1.card) := by
    intro F
    rw [n1, n2, Finset.sum_powerset_apply_card (fun n => (2 : ℤ) ^ n - 2)]
    have h5 := h3 F.1 F.2.1
    have h6 := Finset.card_pos.2 F.2.2
    generalize F.1.card = c at h5 h6 ⊢
    interval_cases c <;> simp [Finset.sum_range_succ, Nat.choose]
  rw [Finset.sum_congr rfl fun F _ => h4 F]
  have h7 := Finset.sum_subtype (F := (inferInstance : Fintype (Q K))) (K.erase ∅) (p := fun σ => σ ∈ K ∧ σ.Nonempty) (fun x => by rw [Finset.mem_erase, Finset.nonempty_iff_ne_empty, and_comm]) (fun A => -((-1 : ℤ) ^ A.card))
  rw [LCTRE.rchi, ← Finset.sum_erase_add _ _ hK.1, h7]; simp

end Count

/-- the data: a finite poset with an action of `Gam D`; the fixed poset of each `g` is the face poset of a complex with the homology of a rotation row of rank `fd g`; the members are points of `ℂ³` -/
structure Dat (D : ℕ) where
  P : Type
  [po : PartialOrder P]
  [ft : Fintype P]
  [ma : MulAction (Gam D) P]
  mono : ∀ (g : Gam D) (a b : P), a ≤ b → g • a ≤ g • b
  fx : ∀ g : Gam D, ∃ (U : Type) (_ : LinearOrder U) (K : Finset (Finset U)), IsComplex K ∧ (∀ σ ∈ K, σ.card ≤ fd g) ∧ LCTRE.rchi K = -(-((D : ℤ) - 1)) ^ fd g ∧
    (∀ i : ℤ, i ≠ (fd g : ℤ) - 1 → Subsingleton (homology K i)) ∧ Nonempty ({x : P // g • x = x} ≃o Q K)
  pos : P → Fin 3 → ℂ
  pos_ne : ∀ v, pos v ≠ 0
  pos_inj : Function.Injective pos
  pos_eq : ∀ (g : Gam D) (v : P), pos (g • v) = (mat g).mulVec (pos v)

attribute [instance] Dat.po Dat.ft Dat.ma

namespace Dat

variable {D : ℕ} (T : Dat D)

theorem smul_lt (g : Gam D) {a b : T.P} (h : a < b) : g • a < g • b :=
  lt_of_le_of_ne (T.mono g a b h.le) fun e => h.ne (MulAction.injective g e)

theorem sm (g : Gam D) : StrictMono (fun x : T.P => g • x) := fun _ _ h => T.smul_lt g h

instance act1 : MulAction (Gam D) (E1 T.P) where
  smul g e := m1 _ (T.sm g) e
  one_smul e := Subtype.ext (Prod.ext (one_smul _ _) (one_smul _ _))
  mul_smul g h e := Subtype.ext (Prod.ext (mul_smul _ _ _) (mul_smul _ _ _))

instance act2 : MulAction (Gam D) (E2 T.P) where
  smul g e := m2 _ (T.sm g) e
  one_smul e := Subtype.ext (Prod.ext (one_smul _ _) (Prod.ext (one_smul _ _) (one_smul _ _)))
  mul_smul g h e := Subtype.ext (Prod.ext (mul_smul _ _ _) (Prod.ext (mul_smul _ _ _) (mul_smul _ _ _)))

theorem fix1 {g : Gam D} {e : E1 T.P} : g • e = e ↔ g • e.1.1 = e.1.1 ∧ g • e.1.2 = e.1.2 :=
  ⟨fun h => ⟨congrArg (fun x : E1 T.P => x.1.1) h, congrArg (fun x : E1 T.P => x.1.2) h⟩, fun h => Subtype.ext (Prod.ext h.1 h.2)⟩

theorem fix2 {g : Gam D} {e : E2 T.P} : g • e = e ↔ g • e.1.1 = e.1.1 ∧ g • e.1.2.1 = e.1.2.1 ∧ g • e.1.2.2 = e.1.2.2 :=
  ⟨fun h => ⟨congrArg (fun x : E2 T.P => x.1.1) h, congrArg (fun x : E2 T.P => x.1.2.1) h, congrArg (fun x : E2 T.P => x.1.2.2) h⟩, fun h => Subtype.ext (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))⟩

/-- two vertices that `g` fixes are joined by a chain of edges that `g` fixes, if `fd g ≠ 1` -/
theorem conn (g : Gam D) (h : fd g ≠ 1) (v v' : T.P) (hv : g • v = v) (hv' : g • v' = v') :
    ∃ y : E1 T.P →₀ ℤ, (∀ e ∈ y.support, g • e = e) ∧ D1 T.P y = single v 1 - single v' 1 := by
  classical
  obtain ⟨U, _, K, hK, h1, h2, h3, ⟨i⟩⟩ := T.fx g
  obtain ⟨y, hy⟩ := ex0 hK (h3 0 (by omega)) (i ⟨v, hv⟩) (i ⟨v', hv'⟩)
  let j : Q K → T.P := fun q => (i.symm q).1
  have hj : StrictMono j := fun a b hab => (i.symm.lt_iff_lt.2 hab : i.symm a < i.symm b)
  refine ⟨mapDomain (m1 j hj) y, fun e he => ?_, ?_⟩
  · obtain ⟨e', -, rfl⟩ := Finset.mem_image.1 (mapDomain_support he)
    exact T.fix1.2 ⟨(i.symm _).2, (i.symm _).2⟩
  · rw [D1_map, hy, ← lmapDomain_apply ℤ ℤ, map_sub]
    simp [j, mapDomain_single]

theorem exact1 (h : fd (1 : Gam D) = 3) : LinearMap.range (D2 T.P) = LinearMap.ker (D1 T.P) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩; exact D1_D2 x
  intro c hc
  rw [LinearMap.mem_ker] at hc
  obtain ⟨U, _, K, hK, h1, h2, h3, ⟨i⟩⟩ := T.fx 1
  let j : Q K → T.P := fun q => (i.symm q).1
  have hj : StrictMono j := fun a b hab => (i.symm.lt_iff_lt.2 hab : i.symm a < i.symm b)
  let k : T.P → Q K := fun q => i ⟨q, one_smul _ q⟩
  have hk : StrictMono k := fun a b hab => i.lt_iff_lt.2 hab
  have hjk : ∀ x, j (k x) = x := fun x => by simp [j, k]
  have e1 : mapDomain (m1 k hk) c ∈ LinearMap.ker (D1 (Q K)) := by rw [LinearMap.mem_ker, D1_map, hc, mapDomain_zero]
  rw [← ex1 hK (h3 1 (by omega))] at e1
  obtain ⟨y, hy⟩ := e1
  refine ⟨mapDomain (m2 j hj) y, ?_⟩
  rw [D2_map, hy, ← mapDomain_comp]
  have : m1 j hj ∘ m1 k hk = id := funext fun e => Subtype.ext (Prod.ext (hjk _) (hjk _))
  rw [this, mapDomain_id]

theorem exact0 (h : fd (1 : Gam D) = 3) : LinearMap.range (D1 T.P) = LinearMap.ker (aug T.P) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have : aug T.P ∘ₗ D1 T.P = 0 := by
      refine Finsupp.lhom_ext' fun t => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, lsingle_apply, D1_single, b1, map_sub, LinearMap.zero_apply, aug, linearCombination_single, sub_self]
    exact LinearMap.congr_fun this x
  intro c hc
  rcases isEmpty_or_nonempty T.P with h0 | ⟨⟨v0⟩⟩
  · rw [Subsingleton.elim c 0]; exact Submodule.zero_mem _
  have key : ∀ c : T.P →₀ ℤ, c - single v0 (aug T.P c) ∈ LinearMap.range (D1 T.P) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => have := Submodule.add_mem _ hf hg; rw [map_add, single_add]; convert this using 1; abel
    | single e a =>
      obtain ⟨y, -, hy⟩ := T.conn 1 (by omega) e v0 (one_smul _ _) (one_smul _ _)
      have := Submodule.smul_mem _ a (show single e 1 - single v0 1 ∈ LinearMap.range (D1 T.P) from ⟨y, hy⟩)
      convert this using 1
      simp [aug, smul_sub]
  have := key c
  rwa [LinearMap.mem_ker.1 hc, single_zero, sub_zero] at this

def eF1 (g : Gam D) {Q' : Type} [PartialOrder Q'] (i : {x : T.P // g • x = x} ≃o Q') : MulAction.fixedBy (E1 T.P) g ≃ E1 Q' where
  toFun e := ⟨(i ⟨e.1.1.1, (T.fix1.1 e.2).1⟩, i ⟨e.1.1.2, (T.fix1.1 e.2).2⟩), i.lt_iff_lt.2 e.1.2⟩
  invFun e := ⟨⟨((i.symm e.1.1).1, (i.symm e.1.2).1), i.symm.lt_iff_lt.2 e.2⟩, T.fix1.2 ⟨(i.symm _).2, (i.symm _).2⟩⟩
  left_inv e := by apply Subtype.ext; apply Subtype.ext; simp
  right_inv e := by apply Subtype.ext; simp

def eF2 (g : Gam D) {Q' : Type} [PartialOrder Q'] (i : {x : T.P // g • x = x} ≃o Q') : MulAction.fixedBy (E2 T.P) g ≃ E2 Q' where
  toFun e := ⟨(i ⟨e.1.1.1, (T.fix2.1 e.2).1⟩, i ⟨e.1.1.2.1, (T.fix2.1 e.2).2.1⟩, i ⟨e.1.1.2.2, (T.fix2.1 e.2).2.2⟩), i.lt_iff_lt.2 e.1.2.1, i.lt_iff_lt.2 e.1.2.2⟩
  invFun e := ⟨⟨((i.symm e.1.1).1, (i.symm e.1.2.1).1, (i.symm e.1.2.2).1), i.symm.lt_iff_lt.2 e.2.1, i.symm.lt_iff_lt.2 e.2.2⟩, T.fix2.2 ⟨(i.symm _).2, (i.symm _).2, (i.symm _).2⟩⟩
  left_inv e := by apply Subtype.ext; apply Subtype.ext; simp
  right_inv e := by apply Subtype.ext; simp

noncomputable instance fE1 : Fintype (E1 T.P) := by classical exact Subtype.fintype _

noncomputable instance fE2 : Fintype (E2 T.P) := by classical exact Subtype.fintype _

/-- **the term of `Cx2`** -/
noncomputable def cx2 [NeZero D] : Cx2 D where
  Ω₀ := T.P
  Ω₁ := E1 T.P
  Ω₂ := E2 T.P
  d1 := D1 T.P
  d2 := D2 T.P
  eq1 g x := D1_map _ (T.sm g) x
  eq2 g x := D2_map _ (T.sm g) x
  ex0 := T.exact0 fd_one
  ex1 := T.exact1 fd_one
  st0 g v h := by
    obtain ⟨U, _, K, hK, h1, h2, h3, ⟨i⟩⟩ := T.fx g
    exact (Finset.card_pos.2 (i ⟨v, h⟩).2.2).trans_le (h1 _ (i ⟨v, h⟩).2.1)
  st1 g v h := by
    obtain ⟨U, _, K, hK, h1, h2, h3, ⟨i⟩⟩ := T.fx g
    have e := T.eF1 g i ⟨v, h⟩
    have a1 := Finset.card_pos.2 e.1.1.2.2
    have a2 := Finset.card_lt_card (show e.1.1.1 ⊂ e.1.2.1 from e.2)
    have a3 := h1 _ e.1.2.2.1
    omega
  st2 g v h := by
    obtain ⟨U, _, K, hK, h1, h2, h3, ⟨i⟩⟩ := T.fx g
    have e := T.eF2 g i ⟨v, h⟩
    have a1 := Finset.card_pos.2 e.1.1.2.2
    have a2 := Finset.card_lt_card (show e.1.1.1 ⊂ e.1.2.1.1 from e.2.1)
    have a4 := Finset.card_lt_card (show e.1.2.1.1 ⊂ e.1.2.2.1 from e.2.2)
    have a3 := h1 _ e.1.2.2.2.1
    omega
  euler g := by
    obtain ⟨U, _, K, hK, h1, h2, h3, ⟨i⟩⟩ := T.fx g
    have h4 := count hK fun σ hσ => (h1 σ hσ).trans (fd_le g)
    rw [Nat.card_congr (T.eF1 g i), Nat.card_congr (T.eF2 g i), show Nat.card (MulAction.fixedBy T.P g) = Nat.card (Q K) from Nat.card_congr i.toEquiv, h4, h2]; ring
  pos := T.pos
  pos_ne := T.pos_ne
  pos_inj := T.pos_inj
  pos_eq := T.pos_eq
  con g h v v' hv hv' := T.conn g (by omega) v v' hv hv'

end Dat

end Fr1X

namespace Fr1X

open F1 F16 F74 F18 FUSS P1OF ROTCM FUSSRAY FUSSRED F16.Glue L101E8GRP L101E8E3

open scoped TensorProduct

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Orb

variable {V : Type} [LinearOrder V] {Y : Finset (Finset V)} {𝒯 : Set (V → V)}

/-- the poset of the nonempty invariant faces -/
abbrev IF (Y : Finset (Finset V)) (𝒯 : Set (V → V)) : Type := {τ : Finset V // τ ∈ Y ∧ τ.Nonempty ∧ Inv 𝒯 τ}

/-- it is the face poset of the orbit complex -/
theorem orb_iso (hY : IsComplex Y) : Nonempty (IF Y 𝒯 ≃o Q (orbitS Y 𝒯)) := by
  classical
  let f : Q (orbitS Y 𝒯) → IF Y 𝒯 := fun S => ⟨S.1.biUnion AtomOf.val, (mem_orbitS.1 S.2.1).2, by
    obtain ⟨A, hA⟩ := S.2.2
    obtain ⟨v, hv⟩ := (mem_atomsS.1 (atom_val ((mem_orbitS.1 S.2.1).1 hA))).2.1
    exact ⟨v, Finset.mem_biUnion.2 ⟨A, hA, hv⟩⟩, union_inv (mem_orbitS.1 S.2.1).1⟩
  have hf : ∀ S S' : Q (orbitS Y 𝒯), f S ≤ f S' ↔ S ≤ S' := by
    intro S S'
    constructor
    · intro h A hA
      have hA1 := atom_val ((mem_orbitS.1 S.2.1).1 hA)
      obtain ⟨v, hv⟩ := (mem_atomsS.1 hA1).2.1
      obtain ⟨A', hA', hv'⟩ := Finset.mem_biUnion.1 ((show S.1.biUnion AtomOf.val ⊆ S'.1.biUnion AtomOf.val from h) (Finset.mem_biUnion.2 ⟨A, hA, hv⟩))
      have hA2 := atom_val ((mem_orbitS.1 S'.2.1).1 hA')
      have : A = A' := by
        have := atomS_eq hY hA1 hA2 hv hv'
        cases A; cases A'; exact congrArg AtomOf.mk this
      rw [this]; exact hA'
    · intro h
      exact (Finset.biUnion_subset_biUnion_of_subset_left _ h : S.1.biUnion AtomOf.val ⊆ S'.1.biUnion AtomOf.val)
  have hs : Function.Surjective f := by
    rintro ⟨τ, h1, h2, h3⟩
    obtain ⟨S, hS, e⟩ := exists_face hY h1 h3
    refine ⟨⟨S, hS, ?_⟩, Subtype.ext e⟩
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl
    rw [Finset.biUnion_empty] at e; exact h2.ne_empty e.symm
  exact ⟨(RelIso.ofSurjective (OrderEmbedding.ofMapLEIff f hf) hs).symm⟩

end Orb

/-- in a complete fan the sum of the rays determines the face -/
theorem sub_fan {U ι : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ)
    {c c' : Finset ι} (hc : c ∈ Φ) (hc' : c' ∈ Φ) (h : ∑ a ∈ c, ρ a = ∑ a ∈ c', ρ a) : c ⊆ c' := by
  have e1 : ∀ t : Finset ι, ∑ a ∈ t, ρ a = ∑ a ∈ t, (1 : ℝ) • ρ a := fun t => by simp
  have m1 : ∑ a ∈ c, ρ a ∈ coneOf ρ c := ⟨fun _ => 1, fun _ _ => zero_le_one, e1 c⟩
  have m2 : ∑ a ∈ c, ρ a ∈ coneOf ρ c' := ⟨fun _ => 1, fun _ _ => zero_le_one, h.trans (e1 c')⟩
  have m3 : ∑ a ∈ c, ρ a ∈ coneOf ρ (c ∩ c') := by
    rw [← hF.2.2.2.1 _ hc _ hc']; exact ⟨m1, m2⟩
  obtain ⟨l, -, hl⟩ := m3
  have e2 : ∑ a ∈ c, (1 : ℝ) • ρ a = ∑ a ∈ c, (if a ∈ c' then l a else 0) • ρ a := by
    rw [← e1 c, hl, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  intro v hv
  have h3 := eq_of (hF.2.2.1 _ hc) e2 hv
  by_contra hv'
  rw [if_neg hv'] at h3
  exact one_ne_zero h3

section Pos

variable (Q' : CoxFactor) {χ : Bicolouring Q'.cs} (hχ : Q'.chi = P1MKB.swapC χ) {m : ℕ} (hm : 2 ≤ m)

local notation "XX" => P1OF.cpfL Q'.cs χ m

local notation "Vx" => FUSS.FussVtx Q'.B

local notation "V2" => ((Q'.B →₀ ℝ) × (Q'.B →₀ ℝ))

/-- the sum of the rays of a face -/
noncomputable def zs (χ : Bicolouring Q'.cs) (m : ℕ) (s : Finset Vx) : V2 := ∑ v ∈ s, ray χ m false v

theorem sub_of_zs {Φ : Finset (Finset (Cop Bool Vx))} (hF : IsFussFan Q'.cs χ m Φ) {s s' : Finset Vx} (hs : s ∈ XX) (hs' : s' ∈ XX)
    (h : zs Q' χ m s = zs Q' χ m s') : s ⊆ s' := by
  have hinj : Function.Injective (Cop.mk (V := Vx) false) := FUSSRED.mk_inj false
  have e1 : ∀ t : Finset Vx, ∑ a ∈ t.image (Cop.mk false), ray χ m a.cp a.vx = zs Q' χ m t := by
    intro t
    exact Finset.sum_image fun a _ b _ hab => hinj hab
  have key := sub_fan hF.1 ((hF.2.1 false s).2 hs) ((hF.2.1 false s').2 hs') ((e1 s).trans (h.trans (e1 s').symm))
  intro v hv
  obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 (key (Finset.mem_image_of_mem _ hv))
  exact hinj hwv ▸ hw

/-- the point of `V_ℂ` of a face -/
noncomputable def zc (χ : Bicolouring Q'.cs) (m : ℕ) (s : Finset Vx) : ROTHOM.VC Q'.B := (N3Mixed.thE Q'.B).symm (zs Q' χ m s)

include hχ hm in
theorem cplx : IsComplex XX := FUSSRAY.cpf_cx Q' (χ := χ) hχ (by omega)

include hm in
theorem zc_inj {s s' : Finset Vx} (hs : s ∈ XX) (hs' : s' ∈ XX) (h : zc Q' χ m s = zc Q' χ m s') : s = s' := by
  obtain ⟨Φ, hF, -⟩ := FUSSFAN.unitProof_FUSSFAN.1 Q'.B Q'.G Q'.M Q'.cs Q'.irr χ m hm
  have h1 := (N3Mixed.thE Q'.B).symm.injective h
  exact Finset.Subset.antisymm (sub_of_zs Q' hF hs hs' h1) (sub_of_zs Q' hF hs' hs h1.symm)

include hm in
theorem rot_mem (p : ℕ × Q'.G) {s : Finset Vx} (hs : s ∈ XX) : s.image (rotT χ m p) ∈ XX := by
  obtain ⟨Φ, hF, -⟩ := FUSSFAN.unitProof_FUSSFAN.1 Q'.B Q'.G Q'.M Q'.cs Q'.irr χ m hm
  have h := FUSSRED.fan_rot Q' hF p ((hF.2.1 false s).2 hs)
  rw [← hF.2.1 false]
  convert h using 1
  rw [Finset.image_image, Finset.image_image]; rfl

theorem wL_inj (w : Q'.G) : Function.Injective (wL Q'.cs w) := by
  intro a b h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have key : ∀ x y : Q'.B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation Q'.cs w x = F16.CoxeterSystem.geometricRepresentation Q'.cs w y → x = y := by
    intro x y h
    have := congrArg (F16.CoxeterSystem.geometricRepresentation Q'.cs w⁻¹) h
    rwa [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel,
      F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_one_apply] at this
  exact Prod.ext (key _ _ h1) (key _ _ h2)

include hχ hm in
theorem ray_mv (p : ℕ × Q'.G) {v : Vx} (hv : v ∈ verts XX) : rotL Q'.B (FUSSRED.ang Q' χ m p.1) (ray χ m false (rotT χ m p v)) = wL Q'.cs p.2 (ray χ m false v) := by
  rw [FUSSRED.ray_row' Q' hχ (by omega) false p hv, FUSSRED.lin, LinearMap.comp_apply, FUSSRED.rotL_inv]

include hχ hm in
theorem rot_inj (p : ℕ × Q'.G) {s : Finset Vx} (hs : s ∈ XX) : Set.InjOn (rotT χ m p) s := by
  intro v hv v' hv' h
  have hV : ∀ {v : Vx}, v ∈ s → v ∈ verts XX := fun h => FUSSRAY.face_vert Q' hχ (by omega : 1 ≤ m) hs h
  have h1 := (ray_mv Q' hχ hm p (hV hv)).symm.trans ((congrArg _ (congrArg _ h)).trans (ray_mv Q' hχ hm p (hV hv')))
  exact (((FUSSRAY.unitProof_FUSSRAY Q'.B Q'.G Q'.M Q'.cs Q'.irr χ m (by omega)).2.1 v (hV hv) false).2 v' (hV hv') false 1 one_pos
    (by rw [one_smul]; exact wL_inj Q' _ h1)).2

/-- the factor `exp(2πi k/L)` -/
noncomputable def mu (χ : Bicolouring Q'.cs) (m k : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * k / ((m : ℂ) * χ.order + 2))

include hχ hm in
theorem zc_rot (p : ℕ × Q'.G) {s : Finset Vx} (hs : s ∈ XX) :
    LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation Q'.cs p.2) (zc Q' χ m s) = mu Q' χ m p.1 • zc Q' χ m (s.image (rotT χ m p)) := by
  have hμ : mu Q' χ m p.1 = Complex.exp ((FUSSRED.ang Q' χ m p.1 : ℝ) * Complex.I) := by
    unfold mu FUSSRED.ang; congr 1; push_cast; ring
  have _ : Fintype Q'.G := Fintype.ofFinite _
  apply (N3Mixed.thE Q'.B).injective
  rw [N3Mixed.thE_w, hμ, N3Mixed.thE_mul, zc, zc, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, zs, zs, Finset.sum_image fun a ha b hb hab => rot_inj Q' hχ hm p hs ha hb hab, map_sum, map_sum]
  exact Finset.sum_congr rfl fun v hv => (ray_mv Q' hχ hm p (FUSSRAY.face_vert Q' hχ (by omega) hs hv)).symm

theorem mu_ne (k : ℕ) : mu Q' χ m k ≠ 0 := Complex.exp_ne_zero _

include hχ hm in
theorem inv_iff (p : ℕ × Q'.G) {s : Finset Vx} (hs : s ∈ XX) : s.image (rotT χ m p) = s ↔ zc Q' χ m s ∈ ROTLEV.EigC Q'.cs χ m p := by
  rw [ROTLEV.EigC, Module.End.mem_eigenspace_iff, zc_rot Q' hχ hm p hs]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact zc_inj Q' hm (rot_mem Q' hm p hs) hs (smul_right_injective _ (mu_ne Q' p.1) h)

include hχ hm in
theorem Inv_iff (H : Set (ℕ × Q'.G)) {s : Finset Vx} (hs : s ∈ XX) : Inv (rotT χ m '' H) s ↔ zc Q' χ m s ∈ ROTLEV.EM Q'.cs χ m ∅ H := by
  rw [ROTLEV.mem_EM]
  constructor
  · intro h; exact ⟨fun g hg => hg.elim, fun p hp => (inv_iff Q' hχ hm p hs).1 (h _ ⟨p, hp, rfl⟩)⟩
  · rintro ⟨-, h⟩ _ ⟨p, hp, rfl⟩; exact (inv_iff Q' hχ hm p hs).2 (h p hp)

theorem on_empty : cpfmOn Q'.cs χ m (fixSet Q'.cs ∅) = XX := by
  classical
  unfold cpfmOn; rw [Finset.filter_eq_self]; intro t _ v _; rw [ROTLEV.mem_fix]; intro g hg; exact hg.elim

include hm in
theorem hom_of (H : Set (ℕ × Q'.G)) : ROTHOM.HOM (orbitS XX (rotT χ m '' H)) (Module.finrank ℂ (ROTLEV.EM Q'.cs χ m ∅ H)) (m * χ.order) := by
  have := (ROTLEV.unitProof_ROTLEV.1 Q'.B Q'.G Q'.M Q'.cs Q'.irr χ m hm ∅ H).1
  rwa [on_empty Q'] at this

/-- a linear parametrisation of the fixed space of `H` with a lift `R^k w` of each element of `Gam D` -/
structure Lift (χ : Bicolouring Q'.cs) (m : ℕ) (H : Set (ℕ × Q'.G)) (D : ℕ) where
  φ : (Fin 3 → ℂ) →ₗ[ℂ] ROTHOM.VC Q'.B
  inj : Function.Injective φ
  range : LinearMap.range φ = ROTLEV.EM Q'.cs χ m ∅ H
  p : Gam D → ℕ × Q'.G
  lift : ∀ g x, LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation Q'.cs (p g).2) (φ x) = mu Q' χ m (p g).1 • φ ((mat g).mulVec x)

variable {Q'} {H : Set (ℕ × Q'.G)} {D : ℕ} (Λ : Lift Q' χ m H D)

include hχ hm in
theorem ex_pos (τ : IF XX (rotT χ m '' H)) : ∃ x, Λ.φ x = zc Q' χ m τ.1 := by
  have := (Inv_iff Q' hχ hm H τ.2.1).1 τ.2.2.2
  rw [← Λ.range] at this; exact this

noncomputable def ps (τ : IF XX (rotT χ m '' H)) : Fin 3 → ℂ := (ex_pos hχ hm Λ τ).choose

theorem ps_eq (τ : IF XX (rotT χ m '' H)) : Λ.φ (ps hχ hm Λ τ) = zc Q' χ m τ.1 := (ex_pos hχ hm Λ τ).choose_spec

theorem ps_inj : Function.Injective (ps hχ hm Λ) := fun τ τ' h =>
  Subtype.ext (zc_inj Q' hm τ.2.1 τ'.2.1 (by rw [← ps_eq hχ hm Λ, ← ps_eq hχ hm Λ, h]))

include hχ hm in
theorem zc_g (g : Gam D) (τ : IF XX (rotT χ m '' H)) : zc Q' χ m (τ.1.image (rotT χ m (Λ.p g))) = Λ.φ ((mat g).mulVec (ps hχ hm Λ τ)) := by
  have h := zc_rot Q' hχ hm (Λ.p g) τ.2.1
  rw [← ps_eq hχ hm Λ, Λ.lift] at h
  exact (smul_right_injective _ (mu_ne Q' (Λ.p g).1) h).symm

noncomputable def sg (g : Gam D) (τ : IF XX (rotT χ m '' H)) : IF XX (rotT χ m '' H) :=
  ⟨τ.1.image (rotT χ m (Λ.p g)), rot_mem Q' hm _ τ.2.1, τ.2.2.1.image _, (Inv_iff Q' hχ hm H (rot_mem Q' hm _ τ.2.1)).2 (by
    rw [zc_g hχ hm Λ, ← Λ.range]; exact ⟨_, rfl⟩)⟩

theorem ps_sg (g : Gam D) (τ : IF XX (rotT χ m '' H)) : ps hχ hm Λ (sg hχ hm Λ g τ) = (mat g).mulVec (ps hχ hm Λ τ) := by
  apply Λ.inj; rw [ps_eq]; exact zc_g hχ hm Λ g τ

@[reducible] noncomputable def actP [NeZero D] : MulAction (Gam D) (IF XX (rotT χ m '' H)) where
  smul := sg hχ hm Λ
  one_smul τ := by
    apply ps_inj hχ hm Λ
    refine (ps_sg hχ hm Λ 1 τ).trans ?_
    ext i; rw [mat_vec, ent_one, zz_zero, one_mul]; rfl
  mul_smul g h τ := by
    apply ps_inj hχ hm Λ
    refine (ps_sg hχ hm Λ _ τ).trans ?_
    refine Eq.trans ?_ (ps_sg hχ hm Λ g _).symm
    refine Eq.trans ?_ (congrArg _ (ps_sg hχ hm Λ h τ)).symm
    rw [mat_mul, Matrix.mulVec_mulVec]

theorem fd_eq (g : Gam D) : Module.finrank ℂ (ROTLEV.EM Q'.cs χ m ∅ (H ∪ {Λ.p g})) = fd g := by
  have : ROTLEV.EM Q'.cs χ m ∅ (H ∪ {Λ.p g}) = (LinearMap.ker (Matrix.toLin' (mat g) - 1)).map Λ.φ := by
    ext x
    rw [ROTLEV.EM_union, Submodule.mem_inf, ← Λ.range, Submodule.mem_map]
    constructor
    · rintro ⟨⟨y, rfl⟩, h⟩
      refine ⟨y, ?_, rfl⟩
      rw [ROTLEV.EigC, Module.End.mem_eigenspace_iff, Λ.lift] at h
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, Module.End.one_apply, sub_eq_zero]
      exact Λ.inj (smul_right_injective _ (mu_ne Q' (Λ.p g).1) h)
    · rintro ⟨y, h, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, Module.End.one_apply, sub_eq_zero] at h
      refine ⟨⟨y, rfl⟩, ?_⟩
      rw [ROTLEV.EigC, Module.End.mem_eigenspace_iff, Λ.lift, h]; rfl
  rw [this]; exact (Submodule.equivMapOfInjective Λ.φ Λ.inj _).finrank_eq.symm

/-- **the data of the orbit complex of `H`** -/
noncomputable def dat [NeZero D] (hD : D = m * χ.order + 2) : Dat D :=
  letI := actP hχ hm Λ
  { P := IF XX (rotT χ m '' H)
    ft := Fintype.ofInjective (fun q : IF XX (rotT χ m '' H) => (⟨q.1, q.2.1⟩ : {x // x ∈ XX})) fun a b h => Subtype.ext (congrArg (fun q : {x // x ∈ XX} => q.1) h)
    mono := fun g a b h => (Finset.image_subset_image h : a.1.image (rotT χ m (Λ.p g)) ⊆ b.1.image (rotT χ m (Λ.p g)))
    fx := fun g => by
      have hc := cplx Q' hχ hm
      have h := hom_of (χ := χ) Q' hm (H ∪ {Λ.p g})
      rw [fd_eq Λ g] at h
      refine ⟨_, inferInstance, orbitS XX (rotT χ m '' (H ∪ {Λ.p g})), orbitS_isComplex hc, fun σ hσ => ?_, ?_, h.2.2.2, ?_⟩
      · have h1 := h.1.2.2
        have h2 := Finset.le_sup (f := Finset.card) hσ
        unfold F1.dim at h1; omega
      · have hD' : (D : ℤ) - 1 = ((m * χ.order : ℕ) : ℤ) + 1 := by rw [hD]; push_cast; ring
        rw [h.2.1, hD', show -((m * χ.order : ℕ) : ℤ) - 1 = -(((m * χ.order : ℕ) : ℤ) + 1) by ring]
      · obtain ⟨i⟩ := orb_iso (𝒯 := rotT χ m '' (H ∪ {Λ.p g})) hc
        have hI : ∀ s : Finset Vx, Inv (rotT χ m '' (H ∪ {Λ.p g})) s ↔ Inv (rotT χ m '' H) s ∧ s.image (rotT χ m (Λ.p g)) = s := by
          intro s; constructor
          · intro h; exact ⟨fun T hT => h T (Set.image_mono Set.subset_union_left hT), h _ ⟨_, Or.inr rfl, rfl⟩⟩
          · rintro ⟨h1, h2⟩ _ ⟨q, hq | hq, rfl⟩
            · exact h1 _ ⟨q, hq, rfl⟩
            · rw [Set.mem_singleton_iff.1 hq]; exact h2
        let j : {x : IF XX (rotT χ m '' H) // g • x = x} ≃o IF XX (rotT χ m '' (H ∪ {Λ.p g})) :=
          { toFun := fun x => ⟨x.1.1, x.1.2.1, x.1.2.2.1, (hI _).2 ⟨x.1.2.2.2, congrArg Subtype.val x.2⟩⟩
            invFun := fun x => ⟨⟨x.1, x.2.1, x.2.2.1, ((hI _).1 x.2.2.2).1⟩, Subtype.ext ((hI _).1 x.2.2.2).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        exact ⟨j.trans i⟩
    pos := ps hχ hm Λ
    pos_ne := fun v h => by
      have h1 := ps_eq hχ hm Λ v
      rw [h, map_zero] at h1
      have h2 : zc Q' χ m ∅ = 0 := by simp [zc, zs]
      exact v.2.2.1.ne_empty (zc_inj Q' hm v.2.1 (cplx Q' hχ hm).1 (h1.symm.trans h2.symm))
    pos_inj := ps_inj hχ hm Λ
    pos_eq := ps_sg hχ hm Λ }

end Pos

end Fr1X

namespace Fr1X.E8

open F16

open scoped TensorProduct Matrix

/-- the vectors `2 e_j` in the simple roots (columns) -/
def M2 : Matrix (Fin 8) (Fin 8) ℤ := !![0,0,0,0,0,0,0,4; 1,1,1,1,1,1,1,5; -1,1,1,1,1,1,1,7; 0,0,2,2,2,2,2,10; 0,0,0,2,2,2,2,8; 0,0,0,0,2,2,2,6; 0,0,0,0,0,2,2,4; 0,0,0,0,0,0,2,2]

/-- the simple roots times 2 in the coordinates `e_j` (columns) -/
def E2 : Matrix (Fin 8) (Fin 8) ℤ := !![1,2,-2,0,0,0,0,0; -1,2,2,-2,0,0,0,0; -1,0,0,2,-2,0,0,0; -1,0,0,0,2,-2,0,0; -1,0,0,0,0,2,-2,0; -1,0,0,0,0,0,2,-2; -1,0,0,0,0,0,0,2; 1,0,0,0,0,0,0,0]

/-- the Cartan matrix -/
def A : Matrix (Fin 8) (Fin 8) ℤ := !![2,0,-1,0,0,0,0,0; 0,2,0,-1,0,0,0,0; -1,0,2,-1,0,0,0,0; 0,-1,-1,2,-1,0,0,0; 0,0,0,-1,2,-1,0,0; 0,0,0,0,-1,2,-1,0; 0,0,0,0,0,-1,2,-1; 0,0,0,0,0,0,-1,2]

theorem M2E2 : M2 * E2 = 4 := by decide +kernel

theorem E2M2 : E2 * M2 = 4 := by decide +kernel

theorem AM2 : A * M2 = E2ᵀ := by decide +kernel

theorem nrm : ∀ i : Fin 8, (fun j => E2 j i) ⬝ᵥ (fun j => E2 j i) = 8 := by decide +kernel

theorem form (i j : Fin 8) : 2 * CoxeterMatrix.geometricForm CoxeterMatrix.E₈ (simpleRoot i) (simpleRoot j) = (A i j : ℝ) := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have h : ∀ i j : Fin 8, (CoxeterMatrix.E₈ i j = 1 ∧ A i j = 2) ∨ (CoxeterMatrix.E₈ i j = 2 ∧ A i j = 0) ∨ (CoxeterMatrix.E₈ i j = 3 ∧ A i j = -1) := by
    intro i; fin_cases i <;> decide
  rcases h i j with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> norm_num

/-- the simple roots as a basis of `V_ℂ` -/
noncomputable def bs : Module.Basis (Fin 8) ℂ (ℂ ⊗[ℝ] (Fin 8 →₀ ℝ)) := (Finsupp.basisSingleOne (R := ℝ) (ι := Fin 8)).baseChange ℂ

/-- the vector with the given coefficients on the simple roots -/
noncomputable def emC : (Fin 8 → ℂ) ≃ₗ[ℂ] (ℂ ⊗[ℝ] (Fin 8 →₀ ℝ)) := bs.equivFun.symm

theorem emC_single (j : Fin 8) : emC (Pi.single j 1) = (1 : ℂ) ⊗ₜ[ℝ] (simpleRoot j) := by
  rw [emC, Module.Basis.equivFun_symm_apply]
  simp [Pi.single_apply, bs, simpleRoot]

/-- the vector `2 Σ y_j e_j` -/
noncomputable def emE : (Fin 8 → ℂ) →ₗ[ℂ] (ℂ ⊗[ℝ] (Fin 8 →₀ ℝ)) := emC.toLinearMap ∘ₗ Matrix.mulVecLin (M2.map (Int.cast : ℤ → ℂ))

theorem M2E2C : M2.map (Int.cast : ℤ → ℂ) * E2.map (Int.cast : ℤ → ℂ) = 4 := by
  rw [← Matrix.map_mul_intCast, M2E2]; ext i j; simp [Matrix.ofNat_apply]

theorem E2M2C : E2.map (Int.cast : ℤ → ℂ) * M2.map (Int.cast : ℤ → ℂ) = 4 := by
  rw [← Matrix.map_mul_intCast, E2M2]; ext i j; simp [Matrix.ofNat_apply]

theorem emE_inj : Function.Injective emE := by
  intro x y h
  have h1 : (M2.map (Int.cast : ℤ → ℂ)).mulVec x = (M2.map (Int.cast : ℤ → ℂ)).mulVec y := emC.injective h
  have h2 := congrArg (E2.map (Int.cast : ℤ → ℂ)).mulVec h1
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, E2M2C] at h2
  ext i
  have := congrFun h2 i
  rw [show (4 : Matrix (Fin 8) (Fin 8) ℂ) = (4 : ℂ) • 1 by ext a b; simp [Matrix.ofNat_apply, Matrix.one_apply], Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at this
  simpa using this

theorem emE_surj (v : ℂ ⊗[ℝ] (Fin 8 →₀ ℝ)) : ∃ y, emE y = v := by
  refine ⟨(1 / 4 : ℂ) • (E2.map (Int.cast : ℤ → ℂ)).mulVec (emC.symm v), ?_⟩
  rw [emE, LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec, M2E2C,
    show (4 : Matrix (Fin 8) (Fin 8) ℂ) = (4 : ℂ) • 1 by ext a b; simp [Matrix.ofNat_apply, Matrix.one_apply], Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
  simp

section Gen

variable {W : Type} [Group W] (cs : CoxeterSystem CoxeterMatrix.E₈ W)

/-- `w` on `V_ℂ` -/
noncomputable def bc (w : W) : (ℂ ⊗[ℝ] (Fin 8 →₀ ℝ)) →ₗ[ℂ] (ℂ ⊗[ℝ] (Fin 8 →₀ ℝ)) := LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w)

theorem bc_mul (w w' : W) (x) : bc cs (w * w') x = bc cs w (bc cs w' x) := by
  have : bc cs (w * w') = bc cs w ∘ₗ bc cs w' := by
    unfold bc; rw [← LinearMap.baseChange_comp]; congr 1
    exact LinearMap.ext fun v => F16.Glue.geometricRepresentation_mul_apply cs w w' v
  rw [this]; rfl

theorem bc_one (x) : bc cs 1 x = x := by
  have : bc cs 1 = LinearMap.id := by
    unfold bc; rw [← LinearMap.baseChange_id]; congr 1
    exact LinearMap.ext fun v => F16.Glue.geometricRepresentation_one_apply cs v
  rw [this]; rfl

/-- the pairing with a vector `u` (twice a root) -/
noncomputable def pr (u : Fin 8 → ℤ) (y : Fin 8 → ℂ) : ℂ := ∑ j, (u j : ℂ) * y j

/-- the reflection in `u / 2` -/
noncomputable def rr (u : Fin 8 → ℤ) (y : Fin 8 → ℂ) : Fin 8 → ℂ := fun j => y j - pr u y / 4 * u j

/-- some reflection of `W` acts as the reflection in `u / 2` -/
def IsR (u : Fin 8 → ℤ) : Prop := ∃ w : W, (∀ y, bc cs w (emE y) = emE (rr u y)) ∧ ∃ (g : W) (i : Fin 8), w = g * cs.simple i * g⁻¹

theorem bc_simple (i : Fin 8) (x : Fin 8 → ℂ) : bc cs (cs.simple i) (emC x) = emC (x - ((A.map (Int.cast : ℤ → ℂ)).mulVec x i) • Pi.single i 1) := by
  have : bc cs (cs.simple i) ∘ₗ emC.toLinearMap = emC.toLinearMap ∘ₗ (LinearMap.id - (LinearMap.toSpanSingleton ℂ (Fin 8 → ℂ) (Pi.single i 1)) ∘ₗ LinearMap.proj i ∘ₗ Matrix.mulVecLin (A.map (Int.cast : ℤ → ℂ))) := by
    refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, LinearMap.single_apply, LinearEquiv.coe_coe, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.proj_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_single_one, LinearMap.toSpanSingleton_apply, map_sub, map_smul, emC_single]
    unfold bc
    rw [LinearMap.baseChange_tmul, F16.Glue.geometricRepresentation_simple_apply, form, TensorProduct.tmul_sub, TensorProduct.tmul_smul]
    congr 1
  exact LinearMap.congr_fun this x

theorem isR_simple' (i : Fin 8) (y : Fin 8 → ℂ) : bc cs (cs.simple i) (emE y) = emE (rr (fun j => E2 j i) y) := by
  rw [emE, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, bc_simple, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  congr 1
  have h1 : (A.map (Int.cast : ℤ → ℂ)).mulVec ((M2.map (Int.cast : ℤ → ℂ)).mulVec y) i = pr (fun j => E2 j i) y := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul_intCast, AM2]; rfl
  have h2 : rr (fun j => E2 j i) y = y - (pr (fun j => E2 j i) y / 4) • (E2.map (Int.cast : ℤ → ℂ)).mulVec (Pi.single i 1) := by
    ext j; simp [rr, Matrix.mulVec_single_one]
  rw [h1, h2, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, M2E2C]
  congr 1
  rw [show (4 : Matrix (Fin 8) (Fin 8) ℂ) = (4 : ℂ) • 1 by ext a b; simp [Matrix.ofNat_apply, Matrix.one_apply], Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
  congr 1; ring

theorem isR_simple (i : Fin 8) : IsR cs (fun j => E2 j i) := ⟨cs.simple i, isR_simple' cs i, 1, i, by simp⟩

theorem isR_cg {u u' : Fin 8 → ℤ} (h : ∀ j, u' j = u j) (hu : IsR cs u) : IsR cs u' := by rwa [funext h]

/-- conjugation by a simple reflection -/
theorem isR_step (i : Fin 8) {u u' : Fin 8 → ℤ} (h : ∀ j, 4 * u' j = 4 * u j - ((fun j => E2 j i) ⬝ᵥ u) * E2 j i) (hu : IsR cs u) : IsR cs u' := by
  obtain ⟨w, hw, g, i', hg⟩ := hu
  obtain ⟨s, hs, hss⟩ : ∃ s : W, (∀ y, bc cs s (emE y) = emE (rr (fun j => E2 j i) y)) ∧ s⁻¹ = s := ⟨cs.simple i, isR_simple' cs i, cs.inv_simple i⟩
  refine ⟨s * (w * s), fun y => ?_, s * g, i', by rw [hg, mul_inv_rev, hss]; group⟩
  rw [bc_mul, bc_mul, hs, hw, hs]
  congr 1
  set a : Fin 8 → ℤ := fun j => E2 j i with ha
  have hn : ∑ j, (a j : ℂ) * a j = 8 := by
    have := nrm i; rw [dotProduct] at this; exact_mod_cast this
  set c : ℂ := ∑ j, (a j : ℂ) * u j with hc
  have h' : ∀ j, (u' j : ℂ) = u j - c / 4 * a j := by
    intro j
    have h1 : (4 : ℂ) * u' j = 4 * u j - c * a j := by
      have := h j; rw [dotProduct] at this; rw [hc]; exact_mod_cast this
    linear_combination h1 / 4
  have p1 : ∀ y, pr u' y = pr u y - c / 4 * pr a y := by
    intro y; simp only [pr, h', sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  have p2 : ∀ v : Fin 8 → ℤ, ∀ (y : Fin 8 → ℂ) (t : ℂ) (b : Fin 8 → ℤ), pr v (fun j => y j - t * b j) = pr v y - t * ∑ j, (v j : ℂ) * b j := by
    intro v y t b; simp only [pr, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  have hc' : ∑ j, (u j : ℂ) * a j = c := by rw [hc]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  ext j
  have e1 : pr u (rr a y) = pr u y - pr a y / 4 * c := by unfold rr; rw [p2, hc']
  have e2 : pr a (rr u (rr a y)) = pr a (rr a y) - pr u (rr a y) / 4 * c := by
    have := p2 a (rr a y) (pr u (rr a y) / 4) u
    rw [← hc] at this; exact this
  have e3 : pr a (rr a y) = pr a y - pr a y / 4 * 8 := by unfold rr; rw [p2, hn]
  show rr u (rr a y) j - pr a (rr u (rr a y)) / 4 * a j = y j - pr u' y / 4 * u' j
  rw [e2, e3, p1, h', show rr u (rr a y) j = rr a y j - pr u (rr a y) / 4 * u j from rfl, e1, show rr a y j = y j - pr a y / 4 * a j from rfl]
  ring

theorem isR_use {u : Fin 8 → ℤ} (h : IsR cs u) {f : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → Fin 8 → ℂ}
    (hf : ∀ y1 y2 y3 y4 y5 y6 y7 y8 : ℂ, rr u ![y1, y2, y3, y4, y5, y6, y7, y8] = f y1 y2 y3 y4 y5 y6 y7 y8) :
    ∃ w : W, ∀ y1 y2 y3 y4 y5 y6 y7 y8 : ℂ, bc cs w (emE ![y1, y2, y3, y4, y5, y6, y7, y8]) = emE (f y1 y2 y3 y4 y5 y6 y7 y8) := by
  obtain ⟨w, hw, -⟩ := h; exact ⟨w, fun y1 y2 y3 y4 y5 y6 y7 y8 => by rw [hw, hf]⟩

theorem r_0_0_0_0_0_m2_2_0 : IsR cs ![0, 0, 0, 0, 0, -2, 2, 0] := isR_cg cs (by decide) (isR_simple cs 7)

theorem r_0_0_0_0_m2_0_2_0 : IsR cs ![0, 0, 0, 0, -2, 0, 2, 0] := isR_step cs 6 (by decide) (r_0_0_0_0_0_m2_2_0 cs)

theorem r_0_0_0_m2_0_0_2_0 : IsR cs ![0, 0, 0, -2, 0, 0, 2, 0] := isR_step cs 5 (by decide) (r_0_0_0_0_m2_0_2_0 cs)

theorem r_0_0_m2_0_0_0_2_0 : IsR cs ![0, 0, -2, 0, 0, 0, 2, 0] := isR_step cs 4 (by decide) (r_0_0_0_m2_0_0_2_0 cs)

theorem r_0_m2_0_0_0_0_2_0 : IsR cs ![0, -2, 0, 0, 0, 0, 2, 0] := isR_step cs 3 (by decide) (r_0_0_m2_0_0_0_2_0 cs)

theorem r_m2_0_0_0_0_0_2_0 : IsR cs ![-2, 0, 0, 0, 0, 0, 2, 0] := isR_step cs 2 (by decide) (r_0_m2_0_0_0_0_2_0 cs)

theorem r_m2_2_0_0_0_0_0_0 : IsR cs ![-2, 2, 0, 0, 0, 0, 0, 0] := isR_cg cs (by decide) (isR_simple cs 2)

theorem r_0_2_0_0_0_0_2_0 : IsR cs ![0, 2, 0, 0, 0, 0, 2, 0] := isR_step cs 1 (by decide) (r_m2_0_0_0_0_0_2_0 cs)

theorem r_0_0_2_0_0_0_2_0 : IsR cs ![0, 0, 2, 0, 0, 0, 2, 0] := isR_step cs 3 (by decide) (r_0_2_0_0_0_0_2_0 cs)

theorem r_0_0_m2_2_0_0_0_0 : IsR cs ![0, 0, -2, 2, 0, 0, 0, 0] := isR_cg cs (by decide) (isR_simple cs 4)

theorem r_0_0_0_2_0_0_2_0 : IsR cs ![0, 0, 0, 2, 0, 0, 2, 0] := isR_step cs 4 (by decide) (r_0_0_2_0_0_0_2_0 cs)

theorem r_0_0_0_0_2_0_2_0 : IsR cs ![0, 0, 0, 0, 2, 0, 2, 0] := isR_step cs 5 (by decide) (r_0_0_0_2_0_0_2_0 cs)

theorem r_0_0_0_0_m2_2_0_0 : IsR cs ![0, 0, 0, 0, -2, 2, 0, 0] := isR_cg cs (by decide) (isR_simple cs 6)

theorem r_0_m2_2_0_0_0_0_0 : IsR cs ![0, -2, 2, 0, 0, 0, 0, 0] := isR_cg cs (by decide) (isR_simple cs 3)

theorem r_m2_0_2_0_0_0_0_0 : IsR cs ![-2, 0, 2, 0, 0, 0, 0, 0] := isR_step cs 2 (by decide) (r_0_m2_2_0_0_0_0_0 cs)

theorem r_2_0_2_0_0_0_0_0 : IsR cs ![2, 0, 2, 0, 0, 0, 0, 0] := isR_step cs 1 (by decide) (r_0_m2_2_0_0_0_0_0 cs)

theorem r_0_0_0_m2_0_2_0_0 : IsR cs ![0, 0, 0, -2, 0, 2, 0, 0] := isR_step cs 5 (by decide) (r_0_0_0_0_m2_2_0_0 cs)

theorem r_0_0_m2_0_0_2_0_0 : IsR cs ![0, 0, -2, 0, 0, 2, 0, 0] := isR_step cs 4 (by decide) (r_0_0_0_m2_0_2_0_0 cs)

theorem r_0_m2_0_0_0_2_0_0 : IsR cs ![0, -2, 0, 0, 0, 2, 0, 0] := isR_step cs 3 (by decide) (r_0_0_m2_0_0_2_0_0 cs)

theorem r_m2_0_0_0_0_2_0_0 : IsR cs ![-2, 0, 0, 0, 0, 2, 0, 0] := isR_step cs 2 (by decide) (r_0_m2_0_0_0_2_0_0 cs)

theorem r_0_2_0_0_0_2_0_0 : IsR cs ![0, 2, 0, 0, 0, 2, 0, 0] := isR_step cs 1 (by decide) (r_m2_0_0_0_0_2_0_0 cs)

theorem r_0_0_2_0_0_2_0_0 : IsR cs ![0, 0, 2, 0, 0, 2, 0, 0] := isR_step cs 3 (by decide) (r_0_2_0_0_0_2_0_0 cs)

theorem r_0_0_0_2_0_2_0_0 : IsR cs ![0, 0, 0, 2, 0, 2, 0, 0] := isR_step cs 4 (by decide) (r_0_0_2_0_0_2_0_0 cs)

theorem r_0_0_0_0_2_2_0_0 : IsR cs ![0, 0, 0, 0, 2, 2, 0, 0] := isR_step cs 5 (by decide) (r_0_0_0_2_0_2_0_0 cs)

theorem r_1_m1_m1_m1_1_1_m1_1 : IsR cs ![1, -1, -1, -1, 1, 1, -1, 1] := isR_step cs 0 (by decide) (r_0_0_0_0_2_2_0_0 cs)

theorem r_m1_1_m1_m1_1_1_m1_1 : IsR cs ![-1, 1, -1, -1, 1, 1, -1, 1] := isR_step cs 2 (by decide) (r_1_m1_m1_m1_1_1_m1_1 cs)

theorem r_m1_m1_1_m1_1_1_m1_1 : IsR cs ![-1, -1, 1, -1, 1, 1, -1, 1] := isR_step cs 3 (by decide) (r_m1_1_m1_m1_1_1_m1_1 cs)

theorem r_m1_m1_m1_1_1_1_m1_1 : IsR cs ![-1, -1, -1, 1, 1, 1, -1, 1] := isR_step cs 4 (by decide) (r_m1_m1_1_m1_1_1_m1_1 cs)

theorem r_1_1_m1_1_1_1_m1_1 : IsR cs ![1, 1, -1, 1, 1, 1, -1, 1] := isR_step cs 1 (by decide) (r_m1_m1_m1_1_1_1_m1_1 cs)

theorem r_1_m1_1_1_1_1_m1_1 : IsR cs ![1, -1, 1, 1, 1, 1, -1, 1] := isR_step cs 3 (by decide) (r_1_1_m1_1_1_1_m1_1 cs)

theorem r_m1_1_1_1_1_1_m1_1 : IsR cs ![-1, 1, 1, 1, 1, 1, -1, 1] := isR_step cs 2 (by decide) (r_1_m1_1_1_1_1_m1_1 cs)

theorem r_0_0_0_0_0_0_m2_2 : IsR cs ![0, 0, 0, 0, 0, 0, -2, 2] := isR_step cs 0 (by decide) (r_m1_1_1_1_1_1_m1_1 cs)

theorem r_0_0_0_0_0_2_2_0 : IsR cs ![0, 0, 0, 0, 0, 2, 2, 0] := isR_step cs 6 (by decide) (r_0_0_0_0_2_0_2_0 cs)

theorem r_1_m1_m1_m1_m1_1_1_1 : IsR cs ![1, -1, -1, -1, -1, 1, 1, 1] := isR_step cs 0 (by decide) (r_0_0_0_0_0_2_2_0 cs)

theorem r_m1_1_m1_m1_m1_1_1_1 : IsR cs ![-1, 1, -1, -1, -1, 1, 1, 1] := isR_step cs 2 (by decide) (r_1_m1_m1_m1_m1_1_1_1 cs)

theorem r_m1_m1_1_m1_m1_1_1_1 : IsR cs ![-1, -1, 1, -1, -1, 1, 1, 1] := isR_step cs 3 (by decide) (r_m1_1_m1_m1_m1_1_1_1 cs)

theorem r_m1_m1_m1_1_m1_1_1_1 : IsR cs ![-1, -1, -1, 1, -1, 1, 1, 1] := isR_step cs 4 (by decide) (r_m1_m1_1_m1_m1_1_1_1 cs)

theorem r_m1_m1_m1_m1_1_1_1_1 : IsR cs ![-1, -1, -1, -1, 1, 1, 1, 1] := isR_step cs 5 (by decide) (r_m1_m1_m1_1_m1_1_1_1 cs)

theorem r_1_1_m1_m1_1_1_1_1 : IsR cs ![1, 1, -1, -1, 1, 1, 1, 1] := isR_step cs 1 (by decide) (r_m1_m1_m1_m1_1_1_1_1 cs)

theorem r_1_m1_1_m1_1_1_1_1 : IsR cs ![1, -1, 1, -1, 1, 1, 1, 1] := isR_step cs 3 (by decide) (r_1_1_m1_m1_1_1_1_1 cs)

theorem r_1_m1_m1_1_1_1_1_1 : IsR cs ![1, -1, -1, 1, 1, 1, 1, 1] := isR_step cs 4 (by decide) (r_1_m1_1_m1_1_1_1_1 cs)

theorem r_m1_1_m1_1_1_1_1_1 : IsR cs ![-1, 1, -1, 1, 1, 1, 1, 1] := isR_step cs 2 (by decide) (r_1_m1_m1_1_1_1_1_1 cs)

theorem r_m1_m1_1_1_1_1_1_1 : IsR cs ![-1, -1, 1, 1, 1, 1, 1, 1] := isR_step cs 3 (by decide) (r_m1_1_m1_1_1_1_1_1 cs)

theorem r_0_m2_0_0_0_0_0_2 : IsR cs ![0, -2, 0, 0, 0, 0, 0, 2] := isR_step cs 0 (by decide) (r_m1_m1_1_1_1_1_1_1 cs)

theorem r_m2_0_0_0_0_0_0_2 : IsR cs ![-2, 0, 0, 0, 0, 0, 0, 2] := isR_step cs 2 (by decide) (r_0_m2_0_0_0_0_0_2 cs)

theorem r_0_2_0_0_0_0_0_2 : IsR cs ![0, 2, 0, 0, 0, 0, 0, 2] := isR_step cs 1 (by decide) (r_m2_0_0_0_0_0_0_2 cs)

theorem r_0_0_2_0_0_0_0_2 : IsR cs ![0, 0, 2, 0, 0, 0, 0, 2] := isR_step cs 3 (by decide) (r_0_2_0_0_0_0_0_2 cs)

theorem r_0_0_0_2_0_0_0_2 : IsR cs ![0, 0, 0, 2, 0, 0, 0, 2] := isR_step cs 4 (by decide) (r_0_0_2_0_0_0_0_2 cs)

theorem r_0_0_0_0_2_0_0_2 : IsR cs ![0, 0, 0, 0, 2, 0, 0, 2] := isR_step cs 5 (by decide) (r_0_0_0_2_0_0_0_2 cs)

theorem r_0_0_0_0_0_2_0_2 : IsR cs ![0, 0, 0, 0, 0, 2, 0, 2] := isR_step cs 6 (by decide) (r_0_0_0_0_2_0_0_2 cs)

theorem r_0_0_0_0_0_0_2_2 : IsR cs ![0, 0, 0, 0, 0, 0, 2, 2] := isR_step cs 7 (by decide) (r_0_0_0_0_0_2_0_2 cs)

theorem r_0_m2_0_2_0_0_0_0 : IsR cs ![0, -2, 0, 2, 0, 0, 0, 0] := isR_step cs 3 (by decide) (r_0_0_m2_2_0_0_0_0 cs)

theorem r_0_0_0_m2_2_0_0_0 : IsR cs ![0, 0, 0, -2, 2, 0, 0, 0] := isR_cg cs (by decide) (isR_simple cs 5)

theorem r_0_0_m2_0_2_0_0_0 : IsR cs ![0, 0, -2, 0, 2, 0, 0, 0] := isR_step cs 4 (by decide) (r_0_0_0_m2_2_0_0_0 cs)

theorem R12m : ∃ w : W, ∀ y1 y2 y3 y4 y5 y6 y7 y8 : ℂ, bc cs w (emE ![y1, y2, y3, y4, y5, y6, y7, y8]) = emE ![y2, y1, y3, y4, y5, y6, y7, y8] := isR_use cs (r_m2_2_0_0_0_0_0_0 cs) fun y1 y2 y3 y4 y5 y6 y7 y8 => by
  (ext j; fin_cases j <;> simp [rr, pr, Fin.sum_univ_eight] <;> ring)

theorem R37m : ∃ w : W, ∀ y1 y2 y3 y4 y5 y6 y7 y8 : ℂ, bc cs w (emE ![y1, y2, y3, y4, y5, y6, y7, y8]) = emE ![y1, y2, y7, y4, y5, y6, y3, y8] := isR_use cs (r_0_0_m2_0_0_0_2_0 cs) fun y1 y2 y3 y4 y5 y6 y7 y8 => by
  (ext j; fin_cases j <;> simp [rr, pr, Fin.sum_univ_eight] <;> ring)

theorem R37p : ∃ w : W, ∀ y1 y2 y3 y4 y5 y6 y7 y8 : ℂ, bc cs w (emE ![y1, y2, y3, y4, y5, y6, y7, y8]) = emE ![y1, y2, -y7, y4, y5, y6, -y3, y8] := isR_use cs (r_0_0_2_0_0_0_2_0 cs) fun y1 y2 y3 y4 y5 y6 y7 y8 => by
  (ext j; fin_cases j <;> simp [rr, pr, Fin.sum_univ_eight] <;> ring)

theorem R34m : ∃ w : W, ∀ y1 y2 y3 y4 y5 y6 y7 y8 : ℂ, bc cs w (emE ![y1, y2, y3, y4, y5, y6, y7, y8]) = emE ![y1, y2, y4, y3, y5, y6, y7, y8] := isR_use cs (r_0_0_m2_2_0_0_0_0 cs) fun y1 y2 y3 y4 y5 y6 y7 y8 => by
  (ext j; fin_cases j <;> simp [rr, pr, Fin.sum_univ_eight] <;> ring)

theorem R57m : ∃ w : W, ∀ y1 y2 y3 y4 y5 y6 y7 y8 : ℂ, bc cs w (emE ![y1, y2, y3, y4, y5, y6, y7, y8]) = emE ![y1, y2, y3, y4, y7, y6, y5, y8] := isR_use cs (r_0_0_0_0_m2_0_2_0 cs) fun y1 y2 y3 y4 y5 y6 y7 y8 => by
  (ext j; fin_cases j <;> simp [rr, pr, Fin.sum_univ_eight] <;> ring)

theorem R57p : ∃ w : W, ∀ y1 y2 y3 y4 y5 y6 y7 y8 : ℂ, bc cs w (emE ![y1, y2, y3, y4, y5, y6, y7, y8]) = emE ![y1, y2, y3, y4, -y7, y6, -y5, y8] := isR_use cs (r_0_0_0_0_2_0_2_0 cs) fun y1 y2 y3 y4 y5 y6 y7 y8 => by
  (ext j; fin_cases j <;> simp [rr, pr, Fin.sum_univ_eight] <;> ring)

theorem R56m : ∃ w : W, ∀ y1 y2 y3 y4 y5 y6 y7 y8 : ℂ, bc cs w (emE ![y1, y2, y3, y4, y5, y6, y7, y8]) = emE ![y1, y2, y3, y4, y6, y5, y7, y8] := isR_use cs (r_0_0_0_0_m2_2_0_0 cs) fun y1 y2 y3 y4 y5 y6 y7 y8 => by
  (ext j; fin_cases j <;> simp [rr, pr, Fin.sum_univ_eight] <;> ring)

theorem R13m : ∃ w : W, ∀ y1 y2 y3 y4 y5 y6 y7 y8 : ℂ, bc cs w (emE ![y1, y2, y3, y4, y5, y6, y7, y8]) = emE ![y3, y2, y1, y4, y5, y6, y7, y8] := isR_use cs (r_m2_0_2_0_0_0_0_0 cs) fun y1 y2 y3 y4 y5 y6 y7 y8 => by
  (ext j; fin_cases j <;> simp [rr, pr, Fin.sum_univ_eight] <;> ring)

theorem R13p : ∃ w : W, ∀ y1 y2 y3 y4 y5 y6 y7 y8 : ℂ, bc cs w (emE ![y1, y2, y3, y4, y5, y6, y7, y8]) = emE ![-y3, y2, -y1, y4, y5, y6, y7, y8] := isR_use cs (r_2_0_2_0_0_0_0_0 cs) fun y1 y2 y3 y4 y5 y6 y7 y8 => by
  (ext j; fin_cases j <;> simp [rr, pr, Fin.sum_univ_eight] <;> ring)

theorem R78m : ∃ w : W, ∀ y1 y2 y3 y4 y5 y6 y7 y8 : ℂ, bc cs w (emE ![y1, y2, y3, y4, y5, y6, y7, y8]) = emE ![y1, y2, y3, y4, y5, y6, y8, y7] := isR_use cs (r_0_0_0_0_0_0_m2_2 cs) fun y1 y2 y3 y4 y5 y6 y7 y8 => by
  (ext j; fin_cases j <;> simp [rr, pr, Fin.sum_univ_eight] <;> ring)

theorem R24m : ∃ w : W, ∀ y1 y2 y3 y4 y5 y6 y7 y8 : ℂ, bc cs w (emE ![y1, y2, y3, y4, y5, y6, y7, y8]) = emE ![y1, y4, y3, y2, y5, y6, y7, y8] := isR_use cs (r_0_m2_0_2_0_0_0_0 cs) fun y1 y2 y3 y4 y5 y6 y7 y8 => by
  (ext j; fin_cases j <;> simp [rr, pr, Fin.sum_univ_eight] <;> ring)

theorem R35m : ∃ w : W, ∀ y1 y2 y3 y4 y5 y6 y7 y8 : ℂ, bc cs w (emE ![y1, y2, y3, y4, y5, y6, y7, y8]) = emE ![y1, y2, y5, y4, y3, y6, y7, y8] := isR_use cs (r_0_0_m2_0_2_0_0_0 cs) fun y1 y2 y3 y4 y5 y6 y7 y8 => by
  (ext j; fin_cases j <;> simp [rr, pr, Fin.sum_univ_eight] <;> ring)

theorem R46m : ∃ w : W, ∀ y1 y2 y3 y4 y5 y6 y7 y8 : ℂ, bc cs w (emE ![y1, y2, y3, y4, y5, y6, y7, y8]) = emE ![y1, y2, y3, y6, y5, y4, y7, y8] := isR_use cs (r_0_0_0_m2_0_2_0_0 cs) fun y1 y2 y3 y4 y5 y6 y7 y8 => by
  (ext j; fin_cases j <;> simp [rr, pr, Fin.sum_univ_eight] <;> ring)

end Gen

end Fr1X.E8

namespace Fr1X.E8

open F16 L101E8GRP L101E8E3 L101E8LT

open scoped TensorProduct Matrix

open Complex (I)

/-- the coordinates of the point `x` of `ℂ³`: `Σ x_k (e_(2k+1) - i e_(2k+2))` -/
noncomputable def ff : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 8 → ℂ) where
  toFun x := ![x 0, -I * x 0, x 1, -I * x 1, x 2, -I * x 2, 0, 0]
  map_add' x y := by ext j; fin_cases j <;> simp <;> ring
  map_smul' c x := by ext j; fin_cases j <;> simp <;> ring

noncomputable def phi3 : (Fin 3 → ℂ) →ₗ[ℂ] (ℂ ⊗[ℝ] (Fin 8 →₀ ℝ)) := emE ∘ₗ ff

theorem phi3_def (x) : phi3 x = emE ![x 0, -I * x 0, x 1, -I * x 1, x 2, -I * x 2, 0, 0] := rfl

theorem phi3_ff (x) : phi3 x = emE (ff x) := rfl

theorem ff_w0 (x : Fin 3 → ℂ) : ![-ff x 1, ff x 0, -ff x 3, ff x 2, -ff x 5, ff x 4, -ff x 7, ff x 6] = I • ff x := by
  have e : ∀ z : ℂ, z = I * (-I * z) := fun z => by linear_combination z * Complex.I_sq
  have e' : ∀ z : ℂ, -(-I * z) = I * z := fun z => by ring
  funext j
  fin_cases j
  · exact e' (x 0)
  · exact e (x 0)
  · exact e' (x 1)
  · exact e (x 1)
  · exact e' (x 2)
  · exact e (x 2)
  · show -(0 : ℂ) = I * 0; ring
  · show (0 : ℂ) = I * 0; ring

theorem ff_sa (x : Fin 3 → ℂ) : ![ff x 0, ff x 1, ff x 2, ff x 3, ff x 4, ff x 5, -ff x 7, -ff x 6] = ff x := by
  funext j
  fin_cases j
  · exact Eq.refl (x 0)
  · exact Eq.refl (-I * x 0)
  · exact Eq.refl (x 1)
  · exact Eq.refl (-I * x 1)
  · exact Eq.refl (x 2)
  · exact Eq.refl (-I * x 2)
  · exact (neg_zero : -(0 : ℂ) = 0)
  · exact (neg_zero : -(0 : ℂ) = 0)

theorem phi3_inj : Function.Injective phi3 := by
  intro x y h
  have h1 : ff x = ff y := emE_inj h
  ext k; fin_cases k
  · exact congrFun h1 0
  · exact congrFun h1 2
  · exact congrFun h1 4

section Gen

variable {W : Type} [Group W] (cs : CoxeterSystem CoxeterMatrix.E₈ W)

theorem ex_w0 : ∃ w : W, ∀ y1 y2 y3 y4 y5 y6 y7 y8 : ℂ, bc cs w (emE ![y1, y2, y3, y4, y5, y6, y7, y8]) = emE ![-y2, y1, -y4, y3, -y6, y5, -y8, y7] := by
  obtain ⟨a, ha⟩ := R12m cs; obtain ⟨b, hb⟩ := R34m cs; obtain ⟨c, hc⟩ := R56m cs; obtain ⟨d, hd⟩ := R78m cs
  obtain ⟨e, he⟩ := R13p cs; obtain ⟨f, hf⟩ := R13m cs; obtain ⟨g, hg⟩ := R57p cs; obtain ⟨h, hh⟩ := R57m cs
  exact ⟨h * (g * (f * (e * (d * (c * (b * a)))))), fun y1 y2 y3 y4 y5 y6 y7 y8 => by simp only [bc_mul, ha, hb, hc, hd, he, hf, hg, hh]⟩

/-- an element of `W` with square `-1` -/
noncomputable def w0 : W := (ex_w0 cs).choose

theorem w0_eq (y : Fin 8 → ℂ) : bc cs (w0 cs) (emE y) = emE ![-y 1, y 0, -y 3, y 2, -y 5, y 4, -y 7, y 6] := by
  have := (ex_w0 cs).choose_spec (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) (y 7)
  rwa [show ![y 0, y 1, y 2, y 3, y 4, y 5, y 6, y 7] = y by ext j; fin_cases j <;> rfl] at this

/-- the reflection in the root `e_7 + e_8` -/
noncomputable def sa : W := (r_0_0_0_0_0_0_2_2 cs).choose

/-- `sa` is a reflection of `W` -/
theorem sa_refl : ∃ (g : W) (i : Fin 8), sa cs = g * cs.simple i * g⁻¹ := (r_0_0_0_0_0_0_2_2 cs).choose_spec.2

theorem rr78 (y1 y2 y3 y4 y5 y6 y7 y8 : ℂ) : rr ![0, 0, 0, 0, 0, 0, 2, 2] ![y1, y2, y3, y4, y5, y6, y7, y8] = ![y1, y2, y3, y4, y5, y6, -y8, -y7] := by (ext j; fin_cases j <;> simp [rr, pr, Fin.sum_univ_eight] <;> ring)

theorem sa_eq (y : Fin 8 → ℂ) : bc cs (sa cs) (emE y) = emE ![y 0, y 1, y 2, y 3, y 4, y 5, -y 7, -y 6] := by
  have := (r_0_0_0_0_0_0_2_2 cs).choose_spec.1 ![y 0, y 1, y 2, y 3, y 4, y 5, y 6, y 7]
  rwa [rr78, show ![y 0, y 1, y 2, y 3, y 4, y 5, y 6, y 7] = y by ext j; fin_cases j <;> rfl] at this

theorem ex_d1 : ∃ w : W, ∀ x : Fin 3 → ℂ, bc cs w (phi3 x) = phi3 ![x 0, I * x 1, x 2] := by
  obtain ⟨a, ha⟩ := R34m cs; obtain ⟨b, hb⟩ := R37p cs; obtain ⟨c, hc⟩ := R37m cs
  refine ⟨c * (b * a), fun x => ?_⟩
  simp only [phi3_def, bc_mul, ha, hb, hc]; congr 1; ext j; fin_cases j <;> simp <;> ring_nf <;> simp

theorem ex_d2 : ∃ w : W, ∀ x : Fin 3 → ℂ, bc cs w (phi3 x) = phi3 ![x 0, x 1, I * x 2] := by
  obtain ⟨a, ha⟩ := R56m cs; obtain ⟨b, hb⟩ := R57p cs; obtain ⟨c, hc⟩ := R57m cs
  refine ⟨c * (b * a), fun x => ?_⟩
  simp only [phi3_def, bc_mul, ha, hb, hc]; congr 1; ext j; fin_cases j <;> simp <;> ring_nf <;> simp

theorem ex_t01 : ∃ w : W, ∀ x : Fin 3 → ℂ, bc cs w (phi3 x) = phi3 ![x 1, x 0, x 2] := by
  obtain ⟨a, ha⟩ := R13m cs; obtain ⟨b, hb⟩ := R24m cs
  exact ⟨b * a, fun x => by simp only [phi3_def, bc_mul, ha, hb]; rfl⟩

theorem ex_t12 : ∃ w : W, ∀ x : Fin 3 → ℂ, bc cs w (phi3 x) = phi3 ![x 0, x 2, x 1] := by
  obtain ⟨a, ha⟩ := R35m cs; obtain ⟨b, hb⟩ := R46m cs
  exact ⟨b * a, fun x => by simp only [phi3_def, bc_mul, ha, hb]; rfl⟩

/-- `f` is the action on `E3` of a map `ζ^k w`, `ζ = exp(2πi/D)`, up to the sign of the exponent -/
def Lf (D : ℕ) (f : (Fin 3 → ℂ) → (Fin 3 → ℂ)) : Prop := ∃ q : ℕ × W, ∀ x, bc cs q.2 (phi3 x) = Complex.exp (2 * Real.pi * I / D) ^ q.1 • phi3 (f x)

theorem Lf_comp {D : ℕ} {f f'} (h : Lf cs D f) (h' : Lf cs D f') : Lf cs D (fun x => f (f' x)) := by
  obtain ⟨q, hq⟩ := h; obtain ⟨q', hq'⟩ := h'
  exact ⟨(q.1 + q'.1, q.2 * q'.2), fun x => by rw [bc_mul, hq', map_smul, hq, smul_smul, pow_add, mul_comm]⟩

theorem Lf_of {D : ℕ} {f} (h : ∃ w : W, ∀ x, bc cs w (phi3 x) = phi3 (f x)) : Lf cs D f := by
  obtain ⟨w, hw⟩ := h; exact ⟨(0, w), fun x => by rw [hw, pow_zero, one_smul]⟩

theorem Lf_scal {D : ℕ} [NeZero D] (n : ℕ) : Lf cs D (fun x => Complex.exp (2 * Real.pi * I / D) ^ n • x) := by
  refine ⟨((D - 1) * n, 1), fun x => ?_⟩
  rw [bc_one, map_smul, smul_smul, ← pow_add]
  have h : (D - 1) * n + n = D * n := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne D); simp; ring
  rw [h, pow_mul, (Complex.isPrimitiveRoot_exp D (NeZero.ne D)).pow_eq_one, one_pow, one_smul]

theorem Lf_id {D : ℕ} : Lf cs D (fun x => x) := ⟨(0, 1), fun x => by rw [bc_one, pow_zero, one_smul]⟩

theorem Lf_d1 {D : ℕ} (c : ℕ) : Lf cs D (fun x => ![x 0, I ^ c * x 1, x 2]) := by
  induction c with
  | zero => convert Lf_id cs (D := D) using 2 with x; ext j; fin_cases j <;> simp
  | succ c ih => convert Lf_comp cs (Lf_of cs (D := D) (ex_d1 cs)) ih using 2 with x; ext j; fin_cases j <;> simp [pow_succ] ; ring

theorem Lf_d2 {D : ℕ} (c : ℕ) : Lf cs D (fun x => ![x 0, x 1, I ^ c * x 2]) := by
  induction c with
  | zero => convert Lf_id cs (D := D) using 2 with x; ext j; fin_cases j <;> simp
  | succ c ih => convert Lf_comp cs (Lf_of cs (D := D) (ex_d2 cs)) ih using 2 with x; ext j; fin_cases j <;> simp [pow_succ] ; ring

theorem four_root {z : ℂ} (h : z ^ 4 = 1) : ∃ c : ℕ, z = I ^ c := by
  have h1 : (z - 1) * ((z + 1) * ((z - I) * (z + I))) = 0 := by linear_combination h - (z ^ 2 - 1) * Complex.I_sq
  rcases mul_eq_zero.1 h1 with h | h
  · exact ⟨0, by rw [pow_zero]; exact sub_eq_zero.1 h⟩
  rcases mul_eq_zero.1 h with h | h
  · exact ⟨2, by rw [Complex.I_sq]; exact eq_neg_of_add_eq_zero_left h⟩
  rcases mul_eq_zero.1 h with h | h
  · exact ⟨1, by rw [pow_one]; exact sub_eq_zero.1 h⟩
  · exact ⟨3, by rw [Complex.I_pow_three]; exact eq_neg_of_add_eq_zero_left h⟩

theorem zz_nsmul {D : ℕ} [NeZero D] (n : ℕ) (a : ZMod D) : zz D (n * a) = zz D a ^ n := by
  induction n with
  | zero => simp [zz_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, zz_add, ih, pow_succ]

/-- every element of `Gam D` has a lift -/
theorem lift_all {D : ℕ} [NeZero D] (g : Gam D) : Lf cs D (fun x => (mat g).mulVec x) := by
  have hmul : ∀ g h : Gam D, Lf cs D (fun x => (mat g).mulVec x) → Lf cs D (fun x => (mat h).mulVec x) → Lf cs D (fun x => (mat (g * h)).mulVec x) := by
    intro g h hg hh
    convert Lf_comp cs hg hh using 2 with x
    rw [mat_mul, Matrix.mulVec_mulVec]
  have h1 : Lf cs D (fun x => (mat (SemidirectProduct.inr (Equiv.swap 0 1) : Gam D)).mulVec x) := by
    convert Lf_of cs (D := D) (ex_t01 cs) using 2 with x
    ext i; rw [mat_vec]
    have : ent (SemidirectProduct.inr (Equiv.swap 0 1) : Gam D) i = 0 := rfl
    rw [this, zz_zero, one_mul]
    fin_cases i <;> simp <;> rfl
  have h2 : Lf cs D (fun x => (mat (SemidirectProduct.inr (Equiv.swap 1 2) : Gam D)).mulVec x) := by
    convert Lf_of cs (D := D) (ex_t12 cs) using 2 with x
    ext i; rw [mat_vec]
    have : ent (SemidirectProduct.inr (Equiv.swap 1 2) : Gam D) i = 0 := rfl
    rw [this, zz_zero, one_mul]
    fin_cases i <;> simp <;> rfl
  have h3 : ∀ s : Equiv.Perm (Fin 3), Lf cs D (fun x => (mat (SemidirectProduct.inr s : Gam D)).mulVec x) := by
    have hs : ∀ s : Equiv.Perm (Fin 3), s = 1 ∨ s = Equiv.swap 0 1 ∨ s = Equiv.swap 1 2 ∨ s = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ s = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
        s = Equiv.swap 0 1 * (Equiv.swap 1 2 * Equiv.swap 0 1) := by decide
    intro s
    rcases hs s with rfl | rfl | rfl | rfl | rfl | rfl
    · convert Lf_id cs (D := D) using 2 with x
      ext i; rw [map_one, mat_vec, ent_one, zz_zero, one_mul]; rfl
    · exact h1
    · exact h2
    · rw [map_mul]; exact hmul _ _ h1 h2
    · rw [map_mul]; exact hmul _ _ h2 h1
    · rw [map_mul, map_mul]; exact hmul _ _ h1 (hmul _ _ h2 h1)
  have h4 : ∀ a : Multiplicative (AA D), Lf cs D (fun x => (mat (SemidirectProduct.inl a : Gam D)).mulVec x) := by
    intro a
    let b : Fin 3 → ZMod D := (Multiplicative.toAdd a).1
    have hb : ∀ i, ∃ c : ℕ, zz D (b i - b 0) = I ^ c := fun i => four_root (by
      rw [← zz_nsmul, Nat.cast_ofNat, (Multiplicative.toAdd a).2 i 0, zz_zero])
    obtain ⟨c1, e1⟩ := hb 1
    obtain ⟨c2, e2⟩ := hb 2
    convert Lf_comp cs (Lf_scal cs (D := D) (b 0).val) (Lf_comp cs (Lf_d1 cs c1) (Lf_d2 cs c2)) using 2 with x
    ext i; rw [mat_vec]
    have h5 : ent (SemidirectProduct.inl a : Gam D) i = b i := rfl
    have h6 : (SemidirectProduct.inl a : Gam D).right = 1 := rfl
    have h7 : ∀ i, zz D (b i) = zz D (b 0) * zz D (b i - b 0) := fun i => by rw [← zz_add]; congr 1; ring
    rw [h5, h6, inv_one, Equiv.Perm.one_apply, h7 i]
    have h8 : Complex.exp (2 * Real.pi * I / D) ^ (b 0).val = zz D (b 0) := rfl
    rw [h8]
    fin_cases i
    · simp [zz_zero]
    · simp [e1, mul_assoc]
    · simp [e2, mul_assoc]
  rw [← SemidirectProduct.inl_left_mul_inr_right g]
  exact hmul _ _ (h4 _) (h3 _)

end Gen

section Main

variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₈ W) (χ : Bicolouring cs) (m : ℕ)

theorem irr : IsIrreducible CoxeterMatrix.E₈ := RowBase.irr_of 3 ![2, 3, 3, 3, 3, 4, 5, 6] ![2, 1, 1, 0, 1, 2, 3, 4] (by decide)

/-- `W` with the colouring exchanged, as the library needs it -/
noncomputable abbrev QE : F18.CoxFactor := F18.CoxFactor.mk (Fin 8) CoxeterMatrix.E₈ W cs (P1MKB.swapC χ) irr

/-- **the fixed space `E3`** in `V_ℂ`: the span of `e_1 - i e_2`, `e_3 - i e_4`, `e_5 - i e_6` -/
noncomputable def E3 : Submodule ℂ (ROTHOM.VC (Fin 8)) := LinearMap.range phi3

/-- the two maps whose fixed space is `E3`: `R^(L/4) w0` and `s_a`, `L = 30 m + 2` -/
noncomputable def HE : Set (ℕ × W) := {((30 * m + 2) / 4, w0 cs), (0, sa cs)}

theorem mu_eq (k : ℕ) : mu (QE cs χ) χ m k = Complex.exp (2 * Real.pi * I / ((30 * m + 2 : ℕ) : ℂ)) ^ k := by
  unfold mu; rw [← Complex.exp_nat_mul, RowBase.e8 W cs χ]; congr 1; push_cast; ring

theorem mu_quarter (h4 : 4 ∣ 30 * m + 2) : mu (QE cs χ) χ m ((30 * m + 2) / 4) = I := by
  obtain ⟨d, hd⟩ := h4
  have hd0 : (d : ℂ) ≠ 0 := by have : d ≠ 0 := by omega
                               exact_mod_cast this
  rw [mu_eq, ← Complex.exp_nat_mul, hd, Nat.mul_div_cancel_left _ (by norm_num : 0 < 4)]
  rw [show (d : ℂ) * (2 * Real.pi * I / ((4 * d : ℕ) : ℂ)) = Real.pi / 2 * I by push_cast; field_simp; ring]
  exact Complex.exp_pi_div_two_mul_I

theorem mem_eig (k : ℕ) (w : W) (x : ROTHOM.VC (Fin 8)) : x ∈ ROTLEV.EigC cs χ m (k, w) ↔ bc cs w x = mu (QE cs χ) χ m k • x := by
  rw [ROTLEV.EigC, Module.End.mem_eigenspace_iff]; rfl

theorem range_E3 (h4 : 4 ∣ 30 * m + 2) : E3 = ROTLEV.EM cs χ m ∅ (HE cs m) := by
  ext v
  rw [ROTLEV.mem_EM]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun g hg => hg.elim, ?_⟩
    rintro p (rfl | rfl)
    · rw [mem_eig, mu_quarter cs χ m h4, phi3_ff, w0_eq, ← map_smul, ff_w0]
    · rw [mem_eig, mu_eq, pow_zero, one_smul, phi3_ff, sa_eq, ff_sa]
  · rintro ⟨-, h⟩
    obtain ⟨y, rfl⟩ := emE_surj v
    have h1 := (mem_eig cs χ m _ _ _).1 (h _ (Or.inl rfl))
    have h2 := (mem_eig cs χ m _ _ _).1 (h _ (Or.inr rfl))
    rw [mu_quarter cs χ m h4, w0_eq, ← map_smul] at h1
    rw [mu_eq, pow_zero, one_smul, sa_eq] at h2
    have h1 := emE_inj h1
    have h2 := emE_inj h2
    have a0 : -y 1 = I * y 0 := congrFun h1 0
    have a2 : -y 3 = I * y 2 := congrFun h1 2
    have a4 : -y 5 = I * y 4 := congrFun h1 4
    have a6 : -y 7 = I * y 6 := congrFun h1 6
    have b6 : -y 7 = y 6 := congrFun h2 6
    have hI : (I - 1 : ℂ) ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this
    have c6 : y 6 = 0 := by
      have : (I - 1) * y 6 = 0 := by linear_combination b6 - a6
      exact (mul_eq_zero.1 this).resolve_left hI
    have c7 : y 7 = 0 := by linear_combination -b6 - c6
    refine ⟨![y 0, y 2, y 4], ?_⟩
    rw [phi3_def]; congr 1; ext j
    fin_cases j
    · rfl
    · show -I * y 0 = y 1; linear_combination a0
    · rfl
    · show -I * y 2 = y 3; linear_combination a2
    · rfl
    · show -I * y 4 = y 5; linear_combination a4
    · exact c6.symm
    · exact c7.symm

/-- the lifts of `Gam D` -/
noncomputable def LiftE (h4 : 4 ∣ 30 * m + 2) : Lift (QE cs χ) χ m (HE cs m) (30 * m + 2) where
  φ := phi3
  inj := phi3_inj
  range := range_E3 cs χ m h4
  p g := (lift_all cs g).choose
  lift g x := by rw [mu_eq]; exact (lift_all cs g).choose_spec x

/-- **the complex `X ∩ E3`**: `X = CPF^(m)(W)`, `W` of type `E₈`; the order complex of the faces of `X` whose point (the sum of the rays of the vertices) lies in `E3`, with the action of `Gam D` -/
noncomputable def XE3 (hm : 2 ≤ m) (h4 : 4 ∣ 30 * m + 2) : Cx2 (30 * m + 2) :=
  (dat (Q' := QE cs χ) rfl hm (LiftE cs χ m h4) (by rw [RowBase.e8 W cs χ]; ring)).cx2

end Main

theorem four_dvd {m : ℕ} (h : Odd m) : 4 ∣ 30 * m + 2 := by obtain ⟨k, rfl⟩ := h; omega

theorem E3_MAIN {W : Type} [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₈ W) (χ : Bicolouring cs) (m : ℕ) (hm : 3 ≤ m) (ho : Odd m) :
    (∀ (p : ℕ) [Fact p.Prime], Pims p (XE3 cs χ m (by omega) (four_dvd ho)).K) ∧
      traceIdeal (MonoidAlgebra ℤ (Gam (30 * m + 2))) (XE3 cs χ m (by omega) (four_dvd ho)).K.asModule = ⊤ := by
  refine ⟨fun p _ => ?_, unitProof_L101E3.2.2 m hm ho _⟩
  by_cases h : p = 2
  · subst h; exact unitProof_L101E3.2.1 m hm ho _
  · exact unitProof_L101E3.1 m hm ho _ p h

end Fr1X.E8

namespace Fr1X.E8

open F16 L101E8GRP

open scoped TensorProduct Matrix

open Complex (I)

section Gen

variable {W : Type} [Group W] (cs : CoxeterSystem CoxeterMatrix.E₈ W)

/-- `w` in the coordinates `e_j`: twice the matrix, integers; it maps the lattice into itself and keeps the standard form -/
def IsMat (w : W) (C : Matrix (Fin 8) (Fin 8) ℝ) : Prop :=
  (∀ y : Fin 8 → ℂ, bc cs w (emE y) = emE ((C.map (fun r : ℝ => (r : ℂ))).mulVec y)) ∧ Cᵀ * C = 1 ∧
    ∀ v : Fin 8 → ℤ, ∃ v' : Fin 8 → ℤ, C.mulVec (fun j => ((E2.mulVec v) j : ℝ)) = fun j => ((E2.mulVec v') j : ℝ)

theorem isMat_simple (i : Fin 8) : ∃ C, IsMat cs (cs.simple i) C := by
  set a : Fin 8 → ℤ := fun j => E2 j i with ha
  have hn : ∑ j, (a j : ℝ) * a j = 8 := by
    have := nrm i; rw [dotProduct] at this; exact_mod_cast this
  obtain ⟨C, hCa⟩ : ∃ C : Matrix (Fin 8) (Fin 8) ℝ, ∀ j k, C j k = (if j = k then 1 else 0) - (a j : ℝ) * a k / 4 := ⟨Matrix.of fun j k => (if j = k then 1 else 0) - (a j : ℝ) * a k / 4, fun _ _ => rfl⟩
  have hC : ∀ v : Fin 8 → ℝ, C.mulVec v = fun j => v j - (∑ k, (a k : ℝ) * v k) / 4 * a j := by
    intro v; ext j
    simp only [hCa, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_div, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨C, fun y => ?_, ?_, fun v => ?_⟩
  · have h := isR_simple' cs i y
    rw [h]; congr 1; ext j
    rw [show rr (fun j => E2 j i) y j = y j - pr a y / 4 * (a j : ℂ) from rfl]
    simp only [pr, Matrix.mulVec, dotProduct, Matrix.map_apply, hCa, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · simp [apply_ite]
    · rw [Finset.sum_div, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
  · ext j k
    rw [Matrix.mul_apply]
    simp only [hCa, Matrix.transpose_apply, Matrix.one_apply]
    have : ∀ l, ((if l = j then (1 : ℝ) else 0) - a l * a j / 4) * ((if l = k then 1 else 0) - a l * a k / 4) =
        (if l = j then (if l = k then 1 else 0) else 0) - (if l = j then (a l * a k / 4 : ℝ) else 0) - (if l = k then (a l * a j / 4 : ℝ) else 0) + (a l * a l) * (a j * a k / 16) := by
      intro l; split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul, hn]
    ring
  · refine ⟨v - ((A.mulVec v) i) • Pi.single i 1, ?_⟩
    rw [hC]; ext j
    have h1 : ∑ k, (a k : ℝ) * ((E2.mulVec v) k : ℝ) = 4 * ((A.mulVec v) i : ℝ) := by
      have : (fun j => E2 j i) ⬝ᵥ E2.mulVec v = 4 * (A.mulVec v) i := by
        have h2 : E2ᵀ * E2 = 4 * A := by decide +kernel
        have h3 : (fun j => E2 j i) ⬝ᵥ E2.mulVec v = (E2ᵀ * E2).mulVec v i := by rw [← Matrix.mulVec_mulVec]; rfl
        rw [h3, h2, show (4 : Matrix (Fin 8) (Fin 8) ℤ) = (4 : ℤ) • 1 by ext a b; simp [Matrix.ofNat_apply, Matrix.one_apply], Matrix.smul_mul, one_mul, Matrix.smul_mulVec]; rfl
      rw [dotProduct] at this; exact_mod_cast this
    rw [h1, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_single_one]
    simp only [Pi.sub_apply, Pi.smul_apply, Matrix.col, Matrix.transpose_apply, smul_eq_mul, ha]
    push_cast; ring

theorem isMat_all (w : W) : ∃ C, IsMat cs w C := by
  induction w using cs.simple_induction with
  | simple i => exact isMat_simple cs i
  | one => exact ⟨1, fun y => by rw [bc_one]; congr 1; ext j; simp [Matrix.mulVec, dotProduct, Matrix.one_apply, apply_ite], by simp, fun v => ⟨v, by simp⟩⟩
  | mul g h hg hh =>
    obtain ⟨C, h1, h2, h3⟩ := hg
    obtain ⟨C', h1', h2', h3'⟩ := hh
    refine ⟨C * C', fun y => ?_, ?_, fun v => ?_⟩
    · rw [bc_mul, h1', h1, Matrix.mulVec_mulVec]; congr 2
      ext i j; simp [Matrix.mul_apply]
    · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Cᵀ, h2, Matrix.one_mul, h2']
    · obtain ⟨v', e⟩ := h3' v
      obtain ⟨v'', e'⟩ := h3 v'
      exact ⟨v'', by rw [← Matrix.mulVec_mulVec, e, e']⟩

/-- the parity of the lattice vectors -/
theorem par (v : Fin 8 → ℤ) (j : Fin 8) : (2 : ℤ) ∣ (E2.mulVec v) j - v 0 := by
  have h : ∀ j k : Fin 8, (2 : ℤ) ∣ E2 j k - (if k = 0 then 1 else 0) := by decide
  have : (E2.mulVec v) j - v 0 = ∑ k, (E2 j k - (if k = 0 then 1 else 0)) * v k := by
    simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
  rw [this]; exact Finset.dvd_sum fun k _ => (h j k).mul_right _

theorem sq1 (t s : Fin 3 → ℤ) (h : ∑ l, (t l ^ 2 + s l ^ 2) = 1) :
    ∃ l, (∀ l', l' ≠ l → t l' = 0 ∧ s l' = 0) ∧ ((t l = 1 ∧ s l = 0) ∨ (t l = -1 ∧ s l = 0) ∨ (t l = 0 ∧ s l = 1) ∨ (t l = 0 ∧ s l = -1)) := by
  obtain ⟨l, hl⟩ : ∃ l, 1 ≤ t l ^ 2 + s l ^ 2 := by
    by_contra hne
    push_neg at hne
    have : ∑ l, (t l ^ 2 + s l ^ 2) = 0 := Finset.sum_eq_zero fun l _ => by have := hne l; nlinarith [sq_nonneg (t l), sq_nonneg (s l)]
    omega
  have h1 : (t l ^ 2 + s l ^ 2) + ∑ x ∈ Finset.univ.erase l, (t x ^ 2 + s x ^ 2) = ∑ l, (t l ^ 2 + s l ^ 2) := Finset.add_sum_erase Finset.univ (fun l => t l ^ 2 + s l ^ 2) (Finset.mem_univ l)
  have h2 : 0 ≤ ∑ x ∈ Finset.univ.erase l, (t x ^ 2 + s x ^ 2) := Finset.sum_nonneg fun x _ => by positivity
  have h3 : ∑ x ∈ Finset.univ.erase l, (t x ^ 2 + s x ^ 2) = 0 := by linarith
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => by positivity).1 h3
  refine ⟨l, fun l' hl' => ?_, ?_⟩
  · have := h4 l' (Finset.mem_erase.2 ⟨hl', Finset.mem_univ _⟩)
    constructor <;> nlinarith [sq_nonneg (t l'), sq_nonneg (s l')]
  · have h5 : t l ^ 2 + s l ^ 2 = 1 := by linarith
    have b1 : t l ≤ 1 := by nlinarith [sq_nonneg (s l)]
    have b2 : -1 ≤ t l := by nlinarith [sq_nonneg (s l)]
    have b3 : s l ≤ 1 := by nlinarith [sq_nonneg (t l)]
    have b4 : -1 ≤ s l := by nlinarith [sq_nonneg (t l)]
    generalize t l = a at *; generalize s l = b at *
    interval_cases a <;> interval_cases b <;> simp_all

def od : Fin 3 → Fin 8 := ![0, 2, 4]

def ev : Fin 3 → Fin 8 := ![1, 3, 5]

def vv : Fin 3 → Fin 8 → ℤ := ![![0,1,0,1,1,1,1,1], ![0,1,1,2,1,1,1,1], ![0,1,1,2,2,2,1,1]]

theorem vv_eq : ∀ k j, (E2.mulVec (vv k)) j = 2 * (if j = od k then 1 else 0) + 2 * (if j = 6 then 1 else 0) := by decide +kernel

theorem ff_od (x l) : ff x (od l) = x l := by fin_cases l <;> rfl

theorem ff_ev (x l) : ff x (ev l) = -I * x l := by fin_cases l <;> rfl

theorem sum8 {M : Type} [AddCommMonoid M] (f : Fin 8 → M) : ∑ j, f j = ∑ l, (f (od l) + f (ev l)) + (f 6 + f 7) := by
  rw [Fin.sum_univ_eight, Fin.sum_univ_three]
  change _ = (f 0 + f 1) + (f 2 + f 3) + (f 4 + f 5) + (f 6 + f 7)
  abel

/-- **an element of `W` that keeps `E3` is monomial there, with entries in `μ_4`** -/
theorem mono (w : W) (hw : ∀ x, ∃ x', bc cs w (phi3 x) = phi3 x') (k : Fin 3) : ∃ (l : Fin 3) (c : ℕ), bc cs w (phi3 (Pi.single k 1)) = phi3 (I ^ c • Pi.single l 1) := by
  obtain ⟨C, h1, h2, h3⟩ := isMat_all cs w
  have key : ∀ k, ∃ x', ∀ j, (C j (od k) : ℂ) - I * C j (ev k) = ff x' j := by
    intro k
    obtain ⟨x', hx⟩ := hw (Pi.single k 1)
    rw [phi3_ff, phi3_ff, h1] at hx
    refine ⟨x', fun j => ?_⟩
    rw [← emE_inj hx]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [sum8]
    simp only [ff_od, ff_ev, show ∀ x, ff x 6 = 0 from fun _ => rfl, show ∀ x, ff x 7 = 0 from fun _ => rfl, mul_zero, add_zero]
    rw [Finset.sum_eq_single k]
    · simp; ring
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · simp
  have z6 : ∀ k, C 6 (od k) = 0 ∧ C 6 (ev k) = 0 := fun k => by
    obtain ⟨x', hx⟩ := key k
    have := hx 6
    rw [show ff x' 6 = 0 from rfl] at this
    exact ⟨by simpa using congrArg Complex.re this, by simpa using congrArg Complex.im this⟩
  have z7 : ∀ k, C 7 (od k) = 0 ∧ C 7 (ev k) = 0 := fun k => by
    obtain ⟨x', hx⟩ := key k
    have := hx 7
    rw [show ff x' 7 = 0 from rfl] at this
    exact ⟨by simpa using congrArg Complex.re this, by simpa using congrArg Complex.im this⟩
  have h2' : C * Cᵀ = 1 := mul_eq_one_comm.1 h2
  have row : ∀ i j, ∑ l, C i l * C j l = if i = j then 1 else 0 := fun i j => by
    have := congrFun (congrFun h2' i) j; rwa [Matrix.mul_apply, Matrix.one_apply] at this
  have colm : ∀ i j, ∑ l, C l i * C l j = if i = j then 1 else 0 := fun i j => by
    have := congrFun (congrFun h2 i) j; rwa [Matrix.mul_apply, Matrix.one_apply] at this
  have r66 := row 6 6
  have r77 := row 7 7
  have r67 := row 6 7
  rw [sum8] at r66 r77 r67
  simp only [z6, z7, mul_zero, zero_mul, add_zero, Finset.sum_const_zero, zero_add, if_true] at r66 r77 r67
  rw [if_neg (by decide)] at r67
  have hc : C 6 6 * C 6 6 + C 7 6 * C 7 6 = 1 := by
    set a := C 6 6; set b := C 6 7; set c := C 7 6; set d := C 7 7
    have hd2 : (a * d - b * c) ^ 2 = 1 := by linear_combination (c * c + d * d) * r66 + r77 - (a * c + b * d) * r67
    have e1 : c = -b * (a * d - b * c) := by linear_combination (-c) * r66 + a * r67
    have e2 : c * c = b * b := by
      calc c * c = (-b * (a * d - b * c)) * (-b * (a * d - b * c)) := by rw [← e1]
        _ = b * b * (a * d - b * c) ^ 2 := by ring
        _ = b * b := by rw [hd2, mul_one]
    rw [e2]; exact r66
  have c6 := colm 6 6
  rw [sum8, if_pos rfl] at c6
  have c6' : ∑ l, (C (od l) 6 * C (od l) 6 + C (ev l) 6 * C (ev l) 6) = 0 := by linarith
  have c60 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).1 c6'
  have u6 : ∀ l, C (od l) 6 = 0 ∧ C (ev l) 6 = 0 := fun l => by
    have := c60 l (Finset.mem_univ _)
    constructor <;> nlinarith [mul_self_nonneg (C (od l) 6), mul_self_nonneg (C (ev l) 6)]
  obtain ⟨v', hv⟩ := h3 (vv k)
  have hv' : ∀ j, 2 * C j (od k) + 2 * C j 6 = ((E2.mulVec v') j : ℝ) := by
    intro j
    rw [← congrFun hv j]
    simp only [Matrix.mulVec, dotProduct]
    have : ∀ x, ((∑ i, E2 x i * vv k i : ℤ) : ℝ) = 2 * (if x = od k then 1 else 0) + 2 * (if x = 6 then 1 else 0) := fun x => by
      have := vv_eq k x; simp only [Matrix.mulVec, dotProduct] at this; rw [this]; push_cast; rfl
    simp only [this, mul_add, Finset.sum_add_distrib]
    simp [mul_comm]
  have ev0 : (2 : ℤ) ∣ v' 0 := by
    have q6 := hv' 6; have q7 := hv' 7
    rw [(z6 k).1] at q6; rw [(z7 k).1] at q7
    have s : (E2.mulVec v') 6 ^ 2 + (E2.mulVec v') 7 ^ 2 = 4 := by
      have : (((E2.mulVec v') 6 : ℤ) : ℝ) ^ 2 + ((E2.mulVec v') 7 : ℝ) ^ 2 = 4 := by rw [← q6, ← q7]; linear_combination 4 * hc
      exact_mod_cast this
    obtain ⟨p, hp⟩ := par v' 6
    obtain ⟨q, hq⟩ := par v' 7
    by_contra hodd
    obtain ⟨r, hr⟩ : ∃ r, v' 0 = 2 * r + 1 := ⟨v' 0 / 2, by omega⟩
    have e6 : (E2.mulVec v') 6 = 2 * (p + r) + 1 := by omega
    have e7 : (E2.mulVec v') 7 = 2 * (q + r) + 1 := by omega
    rw [e6, e7] at s
    have : 4 * ((p + r) ^ 2 + (p + r) + (q + r) ^ 2 + (q + r)) = 2 := by linear_combination s
    omega
  have hint : ∀ j, ∃ t : ℤ, (E2.mulVec v') j = 2 * t := fun j => by
    obtain ⟨p, hp⟩ := par v' j; obtain ⟨r, hr⟩ := ev0; exact ⟨p + r, by omega⟩
  choose t ht using hint
  have t1 : ∀ l, C (od l) (od k) = t (od l) := fun l => by
    have := hv' (od l); rw [(u6 l).1, ht] at this; push_cast at this; linarith
  have t2 : ∀ l, C (ev l) (od k) = t (ev l) := fun l => by
    have := hv' (ev l); rw [(u6 l).2, ht] at this; push_cast at this; linarith
  have ck := colm (od k) (od k)
  rw [sum8, if_pos rfl, (z6 k).1, (z7 k).1] at ck
  simp only [t1, t2, mul_zero, add_zero] at ck
  obtain ⟨l, hl0, hl⟩ := sq1 (fun l => t (od l)) (fun l => t (ev l)) (by
    have : ((∑ l, (t (od l) ^ 2 + t (ev l) ^ 2) : ℤ) : ℝ) = 1 := by push_cast; rw [← ck]; exact Finset.sum_congr rfl fun _ _ => by ring
    exact_mod_cast this)
  obtain ⟨x', hx⟩ := key k
  have hx' : ∀ l, x' l = (t (od l) : ℂ) + I * t (ev l) := by
    intro l
    have a1 := hx (od l)
    have a2 := hx (ev l)
    rw [ff_od, t1] at a1
    rw [ff_ev, t2, ← a1] at a2
    have r1 : (t (ev l) : ℝ) = -C (od l) (ev k) := by simpa using congrArg Complex.re a2
    rw [← a1]
    have : (C (od l) (ev k) : ℂ) = -((t (ev l) : ℝ) : ℂ) := by rw [r1]; push_cast; ring
    rw [this]; push_cast; ring
  have hfin : bc cs w (phi3 (Pi.single k 1)) = phi3 x' := by
    obtain ⟨x'', hx''⟩ := hw (Pi.single k 1)
    rw [hx'']; congr 1
    rw [phi3_ff, phi3_ff, h1] at hx''
    have h5 := emE_inj hx''
    ext l
    rw [← ff_od x'' l, ← h5, ← ff_od x' l, ← hx (od l)]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [sum8]
    simp only [ff_od, ff_ev, show ∀ x, ff x 6 = 0 from fun _ => rfl, show ∀ x, ff x 7 = 0 from fun _ => rfl, mul_zero, add_zero]
    rw [Finset.sum_eq_single k]
    · simp; ring
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · simp
  have hval : ∀ c : ℕ, (t (od l) : ℂ) + I * t (ev l) = I ^ c → ∃ (l : Fin 3) (c : ℕ), bc cs w (phi3 (Pi.single k 1)) = phi3 (I ^ c • Pi.single l 1) := by
    intro c hc
    refine ⟨l, c, ?_⟩
    rw [hfin]; congr 1; ext l'
    rw [hx']
    by_cases h : l' = l
    · subst h; rw [hc]; simp
    · rw [(hl0 l' h).1, (hl0 l' h).2]; simp [Pi.single_eq_of_ne h]
  rcases hl with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact hval 0 (by rw [show t (od l) = 1 from e1, show t (ev l) = 0 from e2]; simp)
  · exact hval 2 (by rw [show t (od l) = -1 from e1, show t (ev l) = 0 from e2]; simp)
  · exact hval 1 (by rw [show t (od l) = 0 from e1, show t (ev l) = 1 from e2]; simp)
  · exact hval 3 (by rw [show t (od l) = 0 from e1, show t (ev l) = -1 from e2, Complex.I_pow_three]; simp)

end Gen

end Fr1X.E8

namespace Fr1X.E8

open F16 F18 P1OF ROTCM FUSSRAY L101E8GRP L101E8E3 L101E8LT

open scoped TensorProduct Matrix

open Complex (I)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

section Grp

variable {W : Type} [Group W] (cs : CoxeterSystem CoxeterMatrix.E₈ W) (D : ℕ) [NeZero D]

/-- the group `G = W × μ_D` on `V_ℂ`: `(w, z)` acts as `ζ^z w`, `ζ = exp(2πi/D)` -/
noncomputable def ac (p : W × Multiplicative (ZMod D)) : ROTHOM.VC (Fin 8) →ₗ[ℂ] ROTHOM.VC (Fin 8) := zz D (Multiplicative.toAdd p.2) • bc cs p.1

theorem ac_mul (p q) : ac cs D (p * q) = ac cs D p ∘ₗ ac cs D q := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, ac, ac, ac, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul, Prod.fst_mul, bc_mul, Prod.snd_mul, toAdd_mul, zz_add]

theorem ac_one : ac cs D 1 = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  rw [ac, LinearMap.smul_apply]; show zz D 0 • bc cs 1 x = x
  rw [zz_zero, one_smul, bc_one]

/-- the normaliser `N_G(E3)`: the elements of `G` that map `E3` onto itself -/
noncomputable def NE : Subgroup (W × Multiplicative (ZMod D)) where
  carrier := {p | E3.map (ac cs D p) = E3}
  mul_mem' {p q} hp hq := by
    show E3.map (ac cs D (p * q)) = E3
    rw [ac_mul, Submodule.map_comp, show E3.map (ac cs D q) = E3 from hq]; exact hp
  one_mem' := by show E3.map (ac cs D 1) = E3; rw [ac_one, Submodule.map_id]
  inv_mem' {p} hp := by
    show E3.map (ac cs D p⁻¹) = E3
    have h : (E3.map (ac cs D p)).map (ac cs D p⁻¹) = E3 := by rw [← Submodule.map_comp, ← ac_mul, inv_mul_cancel, ac_one, Submodule.map_id]
    rwa [show E3.map (ac cs D p) = E3 from hp] at h

theorem zz_quarter (h4 : 4 ∣ D) : zz D ((D / 4 : ℕ) : ZMod D) = I := by
  have hD := NeZero.pos D
  obtain ⟨d, rfl⟩ := h4
  have hd : 0 < d := by omega
  rw [zz, ZMod.val_natCast, Nat.mul_div_cancel_left _ (by norm_num : 0 < 4), Nat.mod_eq_of_lt (by omega), ← Complex.exp_nat_mul]
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [show (d : ℂ) * (2 * Real.pi * I / ((4 * d : ℕ) : ℂ)) = Real.pi / 2 * I by push_cast; field_simp; ring]
  exact Complex.exp_pi_div_two_mul_I

theorem bc_inj (w : W) : Function.Injective (bc cs w) := fun x y h => by
  have := congrArg (bc cs w⁻¹) h
  rwa [← bc_mul, ← bc_mul, inv_mul_cancel, bc_one, bc_one] at this

/-- every element of `N_G(E3)` acts on `E3` as an element of `Gam D` -/
theorem ex_g (h4 : 4 ∣ D) (p : W × Multiplicative (ZMod D)) (hp : p ∈ NE cs D) : ∃ g : Gam D, ∀ x, ac cs D p (phi3 x) = phi3 ((mat g).mulVec x) := by
  have hw : ∀ x, ∃ x', bc cs p.1 (phi3 x) = phi3 x' := by
    intro x
    have h1 : ac cs D p (phi3 x) ∈ E3 := by
      have : E3.map (ac cs D p) = E3 := hp
      rw [← this]; exact Submodule.mem_map_of_mem ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := h1
    refine ⟨(zz D (Multiplicative.toAdd p.2))⁻¹ • y, ?_⟩
    rw [map_smul, hy, ac, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ (zz_ne _), one_smul]
  choose l c hlc using mono cs p.1 hw
  have hl : Function.Injective l := by
    intro k k' h
    by_contra hne
    have h1 : bc cs p.1 (phi3 (I ^ c k' • Pi.single k 1)) = bc cs p.1 (phi3 (I ^ c k • Pi.single k' 1)) := by
      rw [map_smul, map_smul, map_smul, map_smul, hlc, hlc, h, map_smul, map_smul, smul_smul, smul_smul, mul_comm]
    have h2 := congrFun (phi3_inj (bc_inj cs _ h1)) k
    simp [Pi.single_eq_of_ne hne] at h2
  let s : Equiv.Perm (Fin 3) := Equiv.ofBijective l (Finite.injective_iff_bijective.1 hl)
  let b : AA D := ⟨fun i => (c (s⁻¹ i) : ZMod D) * ((D / 4 : ℕ) : ZMod D), fun i j => by
    have h1 : (4 : ZMod D) * ((D / 4 : ℕ) : ZMod D) = 0 := by
      have : ((4 * (D / 4) : ℕ) : ZMod D) = 0 := by rw [Nat.mul_div_cancel' h4, ZMod.natCast_self]
      exact_mod_cast this
    linear_combination ((c (s⁻¹ i) : ZMod D) - c (s⁻¹ j)) * h1⟩
  let g0 : Gam D := ⟨Multiplicative.ofAdd b, s⟩
  have hg0 : ∀ x, bc cs p.1 (phi3 x) = phi3 ((mat g0).mulVec x) := by
    have : bc cs p.1 ∘ₗ phi3 = phi3 ∘ₗ Matrix.mulVecLin (mat g0) := by
      refine LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, LinearMap.single_apply, Matrix.mulVecLin_apply]
      rw [hlc]; congr 1; ext i
      rw [mat_vec, show ent g0 i = (c (s⁻¹ i) : ZMod D) * ((D / 4 : ℕ) : ZMod D) from rfl, zz_nsmul, zz_quarter D h4, show g0.right = s from rfl]
      by_cases h : i = l k
      · have h1 : s⁻¹ i = k := by rw [h]; exact s.symm_apply_apply k
        rw [h1, h]; simp
      · have h1 : s⁻¹ i ≠ k := fun h' => h (by rw [← h']; exact (s.apply_symm_apply i).symm)
        rw [Pi.smul_apply, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h1, smul_zero, mul_zero]
    exact fun x => LinearMap.congr_fun this x
  refine ⟨SemidirectProduct.inl (Multiplicative.ofAdd ⟨fun _ => Multiplicative.toAdd p.2, fun i j => by simp⟩) * g0, fun x => ?_⟩
  rw [ac, LinearMap.smul_apply, hg0, mat_mul, ← Matrix.mulVec_mulVec, ← map_smul]; congr 1; ext i
  rw [mat_vec]; rfl

/-- **THE GROUP.** The action of `N_G(E3)` on `E3` in the coordinates of `phi3` is a homomorphism onto `Gam D`, and its kernel is the pointwise stabiliser `P_E3`. -/
theorem group_id (h4 : 4 ∣ D) : ∃ π : NE cs D →* Gam D, Function.Surjective π ∧ (∀ p x, ac cs D p.1 (phi3 x) = phi3 ((mat (π p)).mulVec x)) ∧
    ∀ p, π p = 1 ↔ ∀ v ∈ E3, ac cs D p.1 v = v := by
  choose f hf using fun p : NE cs D => ex_g cs D h4 p.1 p.2
  have uniq : ∀ g h : Gam D, (∀ x, phi3 ((mat g).mulVec x) = phi3 ((mat h).mulVec x)) → g = h := fun g h e =>
    mat_inj (Matrix.mulVec_injective (funext fun x => phi3_inj (e x)))
  have hone : ∀ x, (mat (1 : Gam D)).mulVec x = x := fun x => by ext i; rw [mat_vec, ent_one, zz_zero, one_mul]; rfl
  let π : NE cs D →* Gam D := MonoidHom.mk' f fun p q => uniq _ _ fun x => by
    rw [← hf, mat_mul, ← Matrix.mulVec_mulVec, ← hf p, ← hf q, Subgroup.coe_mul, ac_mul]; rfl
  refine ⟨π, fun g => ?_, hf, fun p => ?_⟩
  · obtain ⟨q, hq⟩ := lift_all cs g
    let p : W × Multiplicative (ZMod D) := (q.2, Multiplicative.ofAdd (-(q.1 : ZMod D)))
    have h1 : ∀ x, ac cs D p (phi3 x) = phi3 ((mat g).mulVec x) := by
      intro x
      rw [ac, LinearMap.smul_apply, hq, smul_smul]
      have h2 : Complex.exp (2 * Real.pi * I / D) ^ q.1 = zz D (q.1 : ZMod D) := by
        have := zz_nsmul (D := D) q.1 1
        rw [mul_one] at this; rw [this, zz]
        rcases Nat.lt_or_ge 1 D with h | h
        · rw [ZMod.val_one'' (by omega), pow_one]
        · have : D = 1 := by have := NeZero.pos D; omega
          have := NeZero.pos D; obtain ⟨d, hd⟩ := h4; omega
      rw [h2, show Multiplicative.toAdd p.2 = -(q.1 : ZMod D) from rfl, ← zz_add, neg_add_cancel, zz_zero, one_smul]
    have hp : p ∈ NE cs D := by
      show E3.map (ac cs D p) = E3
      ext v; rw [Submodule.mem_map]; constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; rw [h1]; exact ⟨_, rfl⟩
      · rintro ⟨x, rfl⟩
        refine ⟨phi3 ((mat g⁻¹).mulVec x), ⟨_, rfl⟩, ?_⟩
        rw [h1, Matrix.mulVec_mulVec, ← mat_mul, mul_inv_cancel, hone]
    exact ⟨⟨p, hp⟩, uniq _ _ fun x => by rw [← h1]; exact (hf ⟨p, hp⟩ x).symm⟩
  · constructor
    · rintro h _ ⟨x, rfl⟩
      rw [hf, show f p = 1 from h, hone]
    · intro h
      exact uniq _ _ fun x => by rw [hone, ← h _ ⟨x, rfl⟩]; exact (hf p x).symm

end Grp

section Act

variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₈ W) (χ : Bicolouring cs) (m : ℕ) (hm : 2 ≤ m) (h4 : 4 ∣ 30 * m + 2)

/-- the vertices of `X ∩ E3`: the nonempty faces of `CPF^(m)(W)` that the two maps of `HE` keep -/
abbrev VX : Type := IF (cpfL cs χ m) (rotT χ m '' HE cs m)

/-- the point of a face: the sum `Σ ρ_1(v)` of the rays of its vertices, in `V_ℂ` -/
noncomputable def ptF (τ : Finset (FUSS.FussVtx (Fin 8))) : ROTHOM.VC (Fin 8) := (N3Mixed.thE (Fin 8)).symm (∑ v ∈ τ, ray χ m false v)

theorem faces_in (hm : 2 ≤ m) (h4 : 4 ∣ 30 * m + 2) (τ : Finset (FUSS.FussVtx (Fin 8))) (h : τ ∈ cpfL cs χ m) : Inv (rotT χ m '' HE cs m) τ ↔ ptF cs χ m τ ∈ E3 := by
  rw [range_E3 cs χ m h4]; exact Inv_iff (QE cs χ) rfl hm (HE cs m) h

theorem pos_X (τ : VX cs χ m) : phi3 ((XE3 cs χ m hm h4).pos τ) = ptF cs χ m τ.1 := ps_eq rfl hm (LiftE cs χ m h4) τ

/-- **THE ACTION.** A map `R^k w` that acts on `E3` as `g` (`R` acts as `ζ^(-1)`) maps each vertex `τ` of `X ∩ E3` to `g • τ` -/
theorem act_X (g : Gam (30 * m + 2)) (k : ℕ) (w : W) (h : ∀ x, ac cs (30 * m + 2) (w, Multiplicative.ofAdd (-(k : ZMod (30 * m + 2)))) (phi3 x) = phi3 ((mat g).mulVec x)) (τ : VX cs χ m) :
    ((g • (show (XE3 cs χ m hm h4).Ω₀ from τ) : (XE3 cs χ m hm h4).Ω₀) : VX cs χ m).1 = τ.1.image (rotT χ m (k, w)) := by
  have e2 : ((g • (show (XE3 cs χ m hm h4).Ω₀ from τ) : (XE3 cs χ m hm h4).Ω₀) : VX cs χ m) = sg (Q' := QE cs χ) rfl hm (LiftE cs χ m h4) g τ := rfl
  rw [e2]
  refine zc_inj (QE cs χ) hm (sg (Q' := QE cs χ) rfl hm (LiftE cs χ m h4) g τ).2.1 (rot_mem (QE cs χ) hm (k, w) τ.2.1) ?_
  refine (zc_g rfl hm (LiftE cs χ m h4) g τ).trans ?_
  have h1 := zc_rot (QE cs χ) rfl hm (k, w) τ.2.1
  rw [← ps_eq rfl hm (LiftE cs χ m h4) τ] at h1
  have h2 := h (ps rfl hm (LiftE cs χ m h4) τ)
  refine h2.symm.trans ?_
  rw [ac, LinearMap.smul_apply]
  refine (congrArg _ h1).trans ?_
  have h3 : mu (QE cs χ) χ m k = zz (30 * m + 2) (k : ZMod (30 * m + 2)) := by
    rw [mu_eq]
    have := zz_nsmul (D := 30 * m + 2) k 1
    rw [mul_one] at this; rw [this, zz, ZMod.val_one'' (by omega), pow_one]
  show zz (30 * m + 2) (-(k : ZMod (30 * m + 2))) • mu (QE cs χ) χ m k • _ = _
  rw [h3, smul_smul, ← zz_add, neg_add_cancel, zz_zero, one_smul]

/-- `w0² = -1` on `V_ℂ` -/
theorem w0_sq (v : ROTHOM.VC (Fin 8)) : bc cs (w0 cs) (bc cs (w0 cs) v) = -v := by
  obtain ⟨y, rfl⟩ := emE_surj v
  rw [w0_eq, w0_eq, ← map_neg]
  refine congrArg emE (funext fun j => ?_)
  fin_cases j <;> first | rfl | exact neg_neg _

/-- `E3` is the space of the `v` with `w0 v = i v` and `s_a v = v` -/
theorem mem_E3 (v : ROTHOM.VC (Fin 8)) : v ∈ E3 ↔ bc cs (w0 cs) v = I • v ∧ bc cs (sa cs) v = v := by
  have χ' : Bicolouring cs := ⟨fun i => ![false, true, true, false, true, false, true, false] i, fun i j h => by
    by_cases hij : i = j
    · rw [hij]
    · refine F16.Opt.commute_simple_of_eq_two _ ?_
      revert i j; intro i; fin_cases i <;> decide⟩
  rw [range_E3 cs χ' 3 (by norm_num), ROTLEV.mem_EM]
  have e1 := mem_eig cs χ' 3 ((30 * 3 + 2) / 4) (w0 cs) v
  have e2 := mem_eig cs χ' 3 0 (sa cs) v
  rw [mu_quarter cs χ' 3 (by norm_num)] at e1
  rw [mu_eq, pow_zero, one_smul] at e2
  constructor
  · rintro ⟨-, h⟩; exact ⟨e1.1 (h _ (Or.inl rfl)), e2.1 (h _ (Or.inr rfl))⟩
  · rintro ⟨h1, h2⟩; refine ⟨fun g hg => hg.elim, ?_⟩; rintro p (rfl | rfl); exacts [e1.2 h1, e2.2 h2]

end Act

end Fr1X.E8

namespace L101G1

open F16 F18 P1OF ROTCM FUSSRAY L101E8GRP L101E8E3 L101E8LT Fr1X Fr1X.E8 Finsupp

open scoped TensorProduct

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder

/-- (1) `w0² = -1`; `s_a` is a reflection; `E3` is the space of the `v` with `w0 v = i v`, `s_a v = v`; its dimension is 3 -/
def SPACE : Prop := ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₈ W),
  (∀ v, bc cs (w0 cs) (bc cs (w0 cs) v) = -v) ∧ (∃ (g : W) (i : Fin 8), sa cs = g * cs.simple i * g⁻¹) ∧
    (∀ v, v ∈ E3 ↔ bc cs (w0 cs) v = Complex.I • v ∧ bc cs (sa cs) v = v) ∧ Module.finrank ℂ E3 = 3

/-- (2) `N_G(E3) / P_E3 = Gam D` for `4 ∣ D`, `G = W × μ_D` -/
def GROUP : Prop := ∀ (W : Type) [Group W] (cs : CoxeterSystem CoxeterMatrix.E₈ W) (D : ℕ) [NeZero D], 4 ∣ D →
  ∃ π : NE cs D →* Gam D, Function.Surjective π ∧ (∀ p x, ac cs D p.1 (phi3 x) = phi3 ((mat (π p)).mulVec x)) ∧ ∀ p, π p = 1 ↔ ∀ v ∈ E3, ac cs D p.1 v = v

/-- (3) the vertices of the complex: the faces that the maps `R^(L/4) w0` and `s_a` keep are the faces with their point in `E3` -/
def FACES : Prop := ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₈ W) (χ : Bicolouring cs) (m : ℕ), 3 ≤ m → Odd m →
  ∀ τ ∈ cpfL cs χ m, Inv (rotT χ m '' HE cs m) τ ↔ ptF cs χ m τ ∈ E3

/-- (4) the poset `VX` of these faces has no chain with 4 members, so its order complex has no simplex above the triangles -/
def DIM : Prop := ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₈ W) (χ : Bicolouring cs) (m : ℕ), 3 ≤ m → Odd m →
  ∀ a b c d : VX cs χ m, a < b → b < c → ¬ c < d

/-- (5) THE COMPLEX AND THE THEOREMS. There is a term `C` of `Cx2 D`, `D = 30 m + 2`, whose cells are the chains with 1, 2, 3 members of the poset `VX` of these faces, with the simplicial boundary maps, the points of the faces as
vertices, and the action of the maps `R^k w` that keep `E3`; for `C`, each projective indecomposable `ℤ_p[Gam D]`-lattice is a direct summand of `K ⊗ ℤ_p` for every prime `p`, and the trace ideal of `K` is `ℤ[Gam D]`. -/
def COMPLEX : Prop := ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₈ W) (χ : Bicolouring cs) (m : ℕ), 3 ≤ m → Odd m →
  ∃ (C : Cx2 (30 * m + 2)) (e₀ : C.Ω₀ ≃ VX cs χ m) (e₁ : C.Ω₁ ≃ E1 (VX cs χ m)) (e₂ : C.Ω₂ ≃ E2 (VX cs χ m)),
    (∀ v, phi3 (C.pos v) = ptF cs χ m (e₀ v).1) ∧
    (∀ e, C.d1 (single e 1) = single (e₀.symm (e₁ e).1.2) 1 - single (e₀.symm (e₁ e).1.1) 1) ∧
    (∀ t, C.d2 (single t 1) = single (e₁.symm ⟨((e₂ t).1.2.1, (e₂ t).1.2.2), (e₂ t).2.2⟩) 1 - single (e₁.symm ⟨((e₂ t).1.1, (e₂ t).1.2.2), (e₂ t).2.1.trans (e₂ t).2.2⟩) 1 +
      single (e₁.symm ⟨((e₂ t).1.1, (e₂ t).1.2.1), (e₂ t).2.1⟩) 1) ∧
    (∀ (g : Gam (30 * m + 2)), ∃ (k : ℕ) (w : W), ∀ x, ac cs (30 * m + 2) (w, Multiplicative.ofAdd (-(k : ZMod (30 * m + 2)))) (phi3 x) = phi3 ((mat g).mulVec x)) ∧
    (∀ (g : Gam (30 * m + 2)) (k : ℕ) (w : W), (∀ x, ac cs (30 * m + 2) (w, Multiplicative.ofAdd (-(k : ZMod (30 * m + 2)))) (phi3 x) = phi3 ((mat g).mulVec x)) →
      ∀ v : C.Ω₀, (e₀ (g • v)).1 = (e₀ v).1.image (rotT χ m (k, w))) ∧
    (∀ (g : Gam (30 * m + 2)) (e : C.Ω₁), (e₁ (g • e)).1 = (e₀ (g • e₀.symm (e₁ e).1.1), e₀ (g • e₀.symm (e₁ e).1.2))) ∧
    (∀ (g : Gam (30 * m + 2)) (t : C.Ω₂), (e₂ (g • t)).1 = (e₀ (g • e₀.symm (e₂ t).1.1), e₀ (g • e₀.symm (e₂ t).1.2.1), e₀ (g • e₀.symm (e₂ t).1.2.2))) ∧
    (∀ (p : ℕ) [Fact p.Prime], Pims p C.K) ∧ traceIdeal (MonoidAlgebra ℤ (Gam (30 * m + 2))) C.K.asModule = ⊤

def UNIT_L101G1 : Prop := SPACE ∧ GROUP ∧ FACES ∧ DIM ∧ COMPLEX

end L101G1

namespace L101G1

open F16 F18 P1OF ROTCM FUSSRAY L101E8GRP L101E8E3 L101E8LT Fr1X Fr1X.E8 Finsupp

open scoped TensorProduct

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder

theorem space : SPACE := fun W _ _ cs => ⟨w0_sq cs, sa_refl cs, mem_E3 cs, by rw [E3, LinearMap.finrank_range_of_inj phi3_inj]; simp⟩

theorem group : GROUP := fun W _ cs D _ h => group_id cs D h

theorem faces : FACES := fun W _ _ cs χ m hm ho τ h => faces_in cs χ m (by omega) (four_dvd ho) τ h

theorem no4 {D : ℕ} (T : Dat D) (a b c d : T.P) (h1 : a < b) (h2 : b < c) (h3 : c < d) : False := by
  obtain ⟨U, _, K, -, hc, -, -, ⟨i⟩⟩ := T.fx 1
  have hf : fd (1 : Gam D) ≤ 3 := by unfold fd; exact (Submodule.finrank_le _).trans (by simp)
  let j : T.P → {x : T.P // (1 : Gam D) • x = x} := fun x => ⟨x, one_smul _ x⟩
  have lt : ∀ x y : T.P, x < y → (i (j x)).1 ⊂ (i (j y)).1 := fun x y h => i.strictMono (show j x < j y from h)
  have a0 := Finset.card_pos.2 (i (j a)).2.2
  have a1 := Finset.card_lt_card (lt _ _ h1)
  have a2 := Finset.card_lt_card (lt _ _ h2)
  have a3 := Finset.card_lt_card (lt _ _ h3)
  have a4 := hc _ (i (j d)).2.1
  omega

theorem dim : DIM := fun W _ _ cs χ m hm ho a b c d h1 h2 h3 =>
  no4 (dat (Q' := QE cs χ) rfl (by omega : 2 ≤ m) (LiftE cs χ m (four_dvd ho)) (by rw [RowBase.e8 W cs χ]; ring)) a b c d h1 h2 h3

theorem complex : COMPLEX := fun W _ _ cs χ m hm ho => by
  refine ⟨XE3 cs χ m (by omega) (four_dvd ho), Equiv.refl _, Equiv.refl _, Equiv.refl _, fun v => pos_X cs χ m (by omega) (four_dvd ho) v, fun e => D1_single e, fun t => D2_single t, fun g => ?_,
    fun g k w h v => act_X cs χ m (by omega) (four_dvd ho) g k w h v, fun g e => rfl, fun g t => rfl, E3_MAIN cs χ m hm ho⟩
  obtain ⟨q, hq⟩ := lift_all cs (D := 30 * m + 2) g
  refine ⟨q.1, q.2, fun x => ?_⟩
  rw [ac, LinearMap.smul_apply]
  refine (congrArg _ (hq x)).trans ?_
  have h3 : Complex.exp (2 * Real.pi * Complex.I / ((30 * m + 2 : ℕ) : ℂ)) ^ q.1 = zz (30 * m + 2) (q.1 : ZMod (30 * m + 2)) := by
    have := zz_nsmul (D := 30 * m + 2) q.1 1
    rw [mul_one] at this; rw [this, zz, ZMod.val_one'' (by omega), pow_one]
  rw [h3, smul_smul, show Multiplicative.toAdd (Multiplicative.ofAdd (-(q.1 : ZMod (30 * m + 2)))) = -(q.1 : ZMod (30 * m + 2)) from rfl, ← zz_add, neg_add_cancel, zz_zero, one_smul]

theorem unitProof_L101G1 : UNIT_L101G1 := ⟨space, group, faces, dim, complex⟩

end L101G1
