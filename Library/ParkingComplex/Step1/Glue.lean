/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Defs

@[expose] public section

/-!
# Alexander duality from the rows and the columns

HAND PROOF. `GH D G E n` is the homology in degree `n` of the subcomplex `E`. An injective chain map
onto `E` with a degree shift gives an isomorphism (`GH_transport`). If `E ≤ F` are subcomplexes and
`F/E` is acyclic in the degrees `n` and `n + 1`, the inclusion gives `H_n(E) ≅ H_n(F)` (`GH_qiso`):
acyclicity in degree `n + 1` gives injectivity and acyclicity in degree `n` gives surjectivity.

`adProp_of`: let `Δ` be a homology `d`-sphere and `B = Aᶜ`. The double complex of `(Δ, B)` contains
two subcomplexes with an acyclic quotient. The column subcomplex is a copy of the chains of `Δ[A]`
with the shift `1`. The row subcomplex is a copy of the cochains of `Δ[B]` with the shift `d`. So
`H~_i(Δ[A]) ≅ H_{i+1}(double complex) ≅ H~^{d-1-i}(Δ[Aᶜ])`.

`rsjProp_of`: let each facet of the sphere meet `W` in exactly `k` vertices. For a face `s` of
`Δ[W]` the link is `(lk s)[W]`, and `lk s` is a homology `(d - |s|)`-sphere. Each face of it has at
most `k - |s|` vertices in `W` and at most `d + 1 - k` vertices outside `W` (`face_bounds`). By
duality the homology of `(lk s)[W]` below its dimension is a cohomology group of `(lk s)[Wᶜ]` in a
dimension with no faces, thus `0`. So `Δ[W]` is Cohen-Macaulay.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F1.Glue

open F1

attribute [local instance high] Finset.decidableDforallFinset

section Generic

variable {M : Type*} [AddCommGroup M]

/-- (internal) Reindexing along an equality of degrees. -/
theorem GH_congr (D : M →ₗ[ℤ] M) (G : ℤ → Submodule ℤ M) (E : Submodule ℤ M) {n m : ℤ} (h : n = m) :
    Nonempty (GH D G E n ≃ₗ[ℤ] GH D G E m) := by
  subst h
  exact ⟨LinearEquiv.refl ℤ _⟩

/-- (internal) Transport data give an isomorphism of `GH` with the degree shift. -/
theorem GH_transport {M' : Type*} [AddCommGroup M'] {D' : M' →ₗ[ℤ] M'} {G' : ℤ → Submodule ℤ M'}
    {E' : Submodule ℤ M'} {D : M →ₗ[ℤ] M} {G : ℤ → Submodule ℤ M} {E : Submodule ℤ M} {k : ℤ}
    (hT : Transport D' G' E' D G E k) (n : ℤ) : Nonempty (GH D' G' E' n ≃ₗ[ℤ] GH D G E (n + k)) := by
  obtain ⟨Φ, hstab, hcomm, hmap, hinj⟩ := hT
  have hmapsto : ∀ x ∈ E' ⊓ G' n ⊓ LinearMap.ker D', Φ x ∈ E ⊓ G (n + k) ⊓ LinearMap.ker D := by
    intro x hx
    simp only [Submodule.mem_inf, LinearMap.mem_ker] at hx
    obtain ⟨⟨hxE, hxG⟩, hxD⟩ := hx
    have h1 : Φ x ∈ E ⊓ G (n + k) := by
      rw [← hmap n]
      exact Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨hxE, hxG⟩)
    simp only [Submodule.mem_inf, LinearMap.mem_ker]
    refine ⟨Submodule.mem_inf.1 h1, ?_⟩
    rw [← hcomm x hxE, hxD, map_zero]
  let f : ↥(E' ⊓ G' n ⊓ LinearMap.ker D') →ₗ[ℤ] ↥(E ⊓ G (n + k) ⊓ LinearMap.ker D) :=
    Φ.restrict hmapsto
  have hfval : ∀ a, (f a : M) = Φ a := fun a => rfl
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hab' : Φ a = Φ b := by rw [← hfval, ← hfval, hab]
    have haE : (a : M') ∈ E' := (Submodule.mem_inf.1 (Submodule.mem_inf.1 a.2).1).1
    have hbE : (b : M') ∈ E' := (Submodule.mem_inf.1 (Submodule.mem_inf.1 b.2).1).1
    apply Subtype.ext
    have := hinj ((a : M') - b) (E'.sub_mem haE hbE) (by rw [map_sub, hab', sub_self])
    exact sub_eq_zero.1 this
  have hf_surj : Function.Surjective f := by
    rintro ⟨z, hz⟩
    have hz' := hz
    simp only [Submodule.mem_inf, LinearMap.mem_ker] at hz'
    obtain ⟨⟨hzE, hzG⟩, hzD⟩ := hz'
    have hzm : z ∈ (E' ⊓ G' n).map Φ := by
      rw [hmap n]
      exact Submodule.mem_inf.2 ⟨hzE, hzG⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hzm
    have hxE : x ∈ E' := (Submodule.mem_inf.1 hx).1
    have hDx : D' x = 0 := hinj _ (hstab x hxE) (by rw [hcomm x hxE, hzD])
    refine ⟨⟨x, ?_⟩, ?_⟩
    · simp only [Submodule.mem_inf, LinearMap.mem_ker]
      exact ⟨Submodule.mem_inf.1 hx, hDx⟩
    · apply Subtype.ext
      rfl
  let e := LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have heval : ∀ a, (e a : M) = Φ a := fun a => rfl
  have hmap1 : (E' ⊓ G' (n + 1)).map Φ = E ⊓ G (n + k + 1) := by
    rw [hmap (n + 1), show n + 1 + k = n + k + 1 by ring]
  refine ⟨Submodule.Quotient.equiv _ _ e ?_⟩
  ext z
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨z', hz', rfl⟩
    rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_map] at hz'
    obtain ⟨y, hy, hyz⟩ := hz'
    rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_map]
    refine ⟨Φ y, ?_, ?_⟩
    · rw [← hmap1]
      exact Submodule.mem_map_of_mem hy
    · rw [LinearEquiv.coe_coe, heval, ← hcomm y (Submodule.mem_inf.1 hy).1, hyz]
  · intro hz
    rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_map] at hz
    obtain ⟨y, hy, hyz⟩ := hz
    rw [← hmap1] at hy
    obtain ⟨y', hy', rfl⟩ := Submodule.mem_map.1 hy
    refine ⟨e.symm z, ?_, by rw [LinearEquiv.coe_coe, e.apply_symm_apply]⟩
    rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_map]
    refine ⟨y', hy', ?_⟩
    have hy'E : y' ∈ E' := (Submodule.mem_inf.1 hy').1
    have hw : Φ (e.symm z : M') = z := by rw [← heval, e.apply_symm_apply]
    have hwE : ((e.symm z : _) : M') ∈ E' :=
      (Submodule.mem_inf.1 (Submodule.mem_inf.1 (e.symm z).2).1).1
    have h0 : D' y' - (e.symm z : M') = 0 :=
      hinj _ (E'.sub_mem (hstab y' hy'E) hwE) (by rw [map_sub, hcomm y' hy'E, hyz, hw, sub_self])
    exact sub_eq_zero.1 h0

theorem GH_qiso (D : M →ₗ[ℤ] M) (G : ℤ → Submodule ℤ M) (E F : Submodule ℤ M)
    (hDD : ∀ x, D (D x) = 0) (hG : ∀ (n : ℤ) (x : M), x ∈ G (n + 1) → D x ∈ G n) (hEF : E ≤ F)
    (n : ℤ) (h0 : RelAcyclic D G E F n) (h1 : RelAcyclic D G E F (n + 1)) :
    Nonempty (GH D G E n ≃ₗ[ℤ] GH D G F n) := by
  have hZ : E ⊓ G n ⊓ LinearMap.ker D ≤ F ⊓ G n ⊓ LinearMap.ker D :=
    inf_le_inf_right _ (inf_le_inf_right _ hEF)
  let ι := Submodule.inclusion hZ
  have hB : (Submodule.map D (E ⊓ G (n + 1))).comap (E ⊓ G n ⊓ LinearMap.ker D).subtype ≤
      ((Submodule.map D (F ⊓ G (n + 1))).comap (F ⊓ G n ⊓ LinearMap.ker D).subtype).comap ι := by
    intro x hx
    rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_map] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_map]
    exact ⟨y, Submodule.mem_inf.2 ⟨hEF (Submodule.mem_inf.1 hy).1, (Submodule.mem_inf.1 hy).2⟩, hyx⟩
  let q := Submodule.mapQ _ _ ι hB
  have hinj : Function.Injective q := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    induction a using Submodule.Quotient.induction_on with
    | H z =>
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.subtype_apply, Submodule.mem_map] at ha
    obtain ⟨y, hy, hyz⟩ := ha
    have hz := z.2
    simp only [Submodule.mem_inf, LinearMap.mem_ker] at hz
    obtain ⟨⟨hzE, hzG⟩, hzD⟩ := hz
    have hyz' : D y = (z : M) := hyz
    obtain ⟨y', hy', hdiff⟩ := h1 y hy (by rw [hyz']; exact hzE)
    have heG : y - D y' ∈ G (n + 1) :=
      (G (n + 1)).sub_mem (Submodule.mem_inf.1 hy).2 (hG (n + 1) y' (Submodule.mem_inf.1 hy').2)
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.mem_map]
    exact ⟨y - D y', Submodule.mem_inf.2 ⟨hdiff, heG⟩, by rw [map_sub, hDD, sub_zero, hyz']⟩
  have hsurj : Function.Surjective q := by
    intro a
    induction a using Submodule.Quotient.induction_on with
    | H z =>
    obtain ⟨z, hz⟩ := z
    have hz' := hz
    simp only [Submodule.mem_inf, LinearMap.mem_ker] at hz'
    obtain ⟨⟨hzF, hzG⟩, hzD⟩ := hz'
    obtain ⟨y, hy, hyE⟩ := h0 z (Submodule.mem_inf.2 ⟨hzF, hzG⟩) (by rw [hzD]; exact E.zero_mem)
    have hDyG : D y ∈ G n := hG n y (Submodule.mem_inf.1 hy).2
    have hmem : z - D y ∈ E ⊓ G n ⊓ LinearMap.ker D := by
      simp only [Submodule.mem_inf, LinearMap.mem_ker]
      exact ⟨⟨hyE, (G n).sub_mem hzG hDyG⟩, by rw [map_sub, hzD, hDD, sub_zero]⟩
    refine ⟨Submodule.Quotient.mk ⟨z - D y, hmem⟩, ?_⟩
    rw [Submodule.mapQ_apply, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.mem_map]
    refine ⟨-y, (F ⊓ G (n + 1)).neg_mem hy, ?_⟩
    rw [map_neg]
    exact (sub_sub_cancel_left z (D y)).symm
  exact ⟨LinearEquiv.ofBijective q ⟨hinj, hsurj⟩⟩

end Generic

section Complexes

variable {V : Type*} [LinearOrder V]

theorem mem_link_iff {Δ : Finset (Finset V)} {s t : Finset V} :
    t ∈ link Δ s ↔ t ∈ Δ ∧ Disjoint t s ∧ t ∪ s ∈ Δ := by
  simp only [link, Finset.mem_filter]

theorem mem_induced_iff {Δ : Finset (Finset V)} {A t : Finset V} :
    t ∈ induced Δ A ↔ t ∈ Δ ∧ t ⊆ A := by
  simp only [induced, Finset.mem_filter]

omit [LinearOrder V] in
theorem mem_faces_iff {Δ : Finset (Finset V)} {n : ℤ} {s : Finset V} :
    s ∈ faces Δ n ↔ s ∈ Δ ∧ (s.card : ℤ) = n + 1 := by
  simp only [faces, Finset.mem_filter]

theorem mem_facets_iff {Δ : Finset (Finset V)} {s : Finset V} :
    s ∈ facets Δ ↔ s ∈ Δ ∧ ∀ t ∈ Δ, s ⊆ t → s = t := by
  simp only [facets, Finset.mem_filter]

theorem dual_subsingleton (M : Type*) [AddCommGroup M] [Module ℤ M] [Subsingleton M] :
    Subsingleton (Module.Dual ℤ M) :=
  ⟨fun f g => LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩

theorem cohomology_subsingleton_of_isEmpty (Δ : Finset (Finset V)) (n : ℤ) [IsEmpty (faces Δ n)] :
    Subsingleton (cohomology Δ n) := by
  have := dual_subsingleton (Chains Δ n)
  constructor
  intro a b
  induction a using Submodule.Quotient.induction_on
  induction b using Submodule.Quotient.induction_on
  congr 1
  apply Subtype.ext
  exact Subsingleton.elim _ _

end Complexes

variable {V : Type*} [LinearOrder V] [Fintype V]

omit [Fintype V] in
/-- (internal) In a homology `d`-sphere whose facets all meet `W` in `k` vertices, every face `u` meets
`W` in at most `k` vertices and `Wᶜ` in at most `d + 1 - k` vertices (`u` lies in a facet with `d + 1`
vertices). -/
theorem face_bounds (hS : SphereFacts V) {Δ : Finset (Finset V)} {d : ℤ} {W : Finset V} {k : ℕ}
    (hΔ : IsHomologySphere Δ d) (hk : ∀ F ∈ facets Δ, (F ∩ W).card = k) {u : Finset V}
    (hu : u ∈ Δ) : (u ∩ W).card ≤ k ∧ ((u \ W).card : ℤ) ≤ d + 1 - k := by
  obtain ⟨F, hFΔ, huF, hFcard⟩ := hS.sphere_facet Δ d hΔ u hu
  have hFfac : F ∈ facets Δ := by
    rw [mem_facets_iff]
    refine ⟨hFΔ, fun t ht hFt => ?_⟩
    have htc := hS.sphere_card_le Δ d hΔ t ht
    exact Finset.eq_of_subset_of_card_le hFt (by omega)
  have hkF := hk F hFfac
  have hsplit := Finset.card_sdiff_add_card_inter F W
  have h1 : (u ∩ W).card ≤ (F ∩ W).card :=
    Finset.card_le_card (Finset.inter_subset_inter huF (Finset.Subset.refl W))
  have h2 : (u \ W).card ≤ (F \ W).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff huF (Finset.Subset.refl W))
  constructor
  · omega
  · omega

theorem adProp_of (hC : ChainFacts V) (hB : BridgeFacts V) (hS : SphereFacts V) (hcol : ColFacts V)
    (hor : OrientExists V) (hrow : RowFacts V) (hdual : DualFacts V) : ADProp V := by
  intro Δ d hΔ A i
  have hΔc : IsComplex Δ := hΔ.1
  obtain ⟨ζ, hζ⟩ := hor Δ d hΔ
  obtain ⟨hcolT, hcolLe, hcolAc⟩ := hcol Δ A hΔc
  obtain ⟨hrowLe, hrowAc⟩ := hrow Δ d ζ Aᶜ hΔ hζ
  have hdualT := hdual Δ d ζ Aᶜ hΔ hζ
  have hDD : ∀ x, idcD Aᶜ (idcD Aᶜ x) = 0 := hC.idcD_idcD Aᶜ
  have hG : ∀ (n : ℤ) (x : Finset V → Finset V → ℤ), x ∈ gradeT V (n + 1) → idcD Aᶜ x ∈ gradeT V n :=
    hC.idcD_grade Aᶜ
  obtain ⟨e1⟩ := hB.homology_equiv (induced Δ A) i (hS.isComplex_induced Δ A hΔc)
  obtain ⟨e2⟩ := GH_transport hcolT i
  obtain ⟨e3⟩ := GH_qiso (idcD Aᶜ) (gradeT V) (colSub Δ A) (cellsT Δ Aᶜ) hDD hG hcolLe (i + 1)
    (hcolAc (i + 1)) (hcolAc (i + 1 + 1))
  obtain ⟨e4⟩ := GH_qiso (idcD Aᶜ) (gradeT V) (rowSub Δ Aᶜ ζ) (cellsT Δ Aᶜ) hDD hG hrowLe (i + 1)
    (hrowAc (i + 1)) (hrowAc (i + 1 + 1))
  obtain ⟨e5⟩ := GH_transport hdualT (i + 1 - d)
  obtain ⟨e6⟩ := GH_congr (idcD Aᶜ) (gradeT V) (rowSub Δ Aᶜ ζ) (show i + 1 - d + d = i + 1 by ring)
  obtain ⟨e7⟩ := hB.cohomology_equiv (induced Δ Aᶜ) (d - 1 - i) (hS.isComplex_induced Δ Aᶜ hΔc)
  obtain ⟨e8⟩ := GH_congr (gcobd (induced Δ Aᶜ)) (gradeRev V) (supp (induced Δ Aᶜ))
    (show -(d - 1 - i) = i + 1 - d by ring)
  exact ⟨e1.trans (e2.trans (e3.trans (e4.symm.trans ((e5.trans e6).symm.trans (e8.symm.trans e7.symm)))))⟩

theorem rsjProp_of (hS : SphereFacts V) (had : ADProp V) : RSJProp V := by
  intro Δ d W k hΔ hk
  refine ⟨hS.isComplex_induced Δ W hΔ.1, ?_⟩
  intro s hs i hi
  rw [mem_induced_iff] at hs
  obtain ⟨hsΔ, hsW⟩ := hs
  rw [hS.link_induced Δ W s hsW] at hi ⊢
  have hL : IsHomologySphere (link Δ s) (d - s.card) := hS.sphere_link Δ d s hΔ hsΔ
  have hLW : ∀ t ∈ induced (link Δ s) W, t.card + s.card ≤ k := by
    intro t ht
    rw [mem_induced_iff, mem_link_iff] at ht
    obtain ⟨⟨_, hdisj, htsΔ⟩, htW⟩ := ht
    have hb := (face_bounds hS hΔ hk htsΔ).1
    rwa [Finset.inter_eq_left.2 (Finset.union_subset htW hsW),
      Finset.card_union_of_disjoint hdisj] at hb
  have hLWc : ∀ t ∈ induced (link Δ s) Wᶜ, (t.card : ℤ) ≤ d + 1 - k := by
    intro t ht
    rw [mem_induced_iff, mem_link_iff] at ht
    obtain ⟨⟨_, _, htsΔ⟩, htW⟩ := ht
    have hb := (face_bounds hS hΔ hk htsΔ).2
    have hsub : t ⊆ (t ∪ s) \ W := by
      intro x hx
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_union_left _ hx, Finset.mem_compl.1 (htW hx)⟩
    have hc := Finset.card_le_card hsub
    omega
  have hsk : s.card ≤ k := by
    have hb := (face_bounds hS hΔ hk hsΔ).1
    rwa [Finset.inter_eq_left.2 hsW] at hb
  have hsup : (induced (link Δ s) W).sup Finset.card ≤ k - s.card :=
    Finset.sup_le fun t ht => by have := hLW t ht; omega
  have hdim : i < (((induced (link Δ s) W).sup Finset.card : ℕ) : ℤ) - 1 := hi
  obtain ⟨e⟩ := had (link Δ s) (d - s.card) hL W i
  have hempty : IsEmpty (faces (induced (link Δ s) Wᶜ) (d - s.card - 1 - i)) :=
    ⟨fun ⟨t, ht⟩ => by
      rw [mem_faces_iff] at ht
      have := hLWc t ht.1
      omega⟩
  have := cohomology_subsingleton_of_isEmpty (induced (link Δ s) Wᶜ) (d - s.card - 1 - i)
  exact e.toEquiv.subsingleton

end F1.Glue
