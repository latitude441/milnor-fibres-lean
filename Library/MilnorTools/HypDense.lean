/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.NonnegOfRay
public import Library.MilnorTools.PlanCloses
public import Library.MilnorTools.FlatHomeo
public import Library.MilnorTools.PfSum
public import Library.MilnorTools.OverUniq
public import Library.MilnorTools.ScalOfComm
public import Library.MilnorTools.RemovableFinite

@[expose] public section

/-!
# The period map at an even level, glued from the sections of the flat map

HAND PROOF. Let `m` be even, `d = mh/2 + 1`, and `Q` the flat map of `V_ℂ`: homogeneous of degree `d`, equivariant, and locally invertible exactly at the regular points. Each facet `A` of the fan has a cell of `Q`, with a section `G_A` of `Q` over the tube of the cone of `A`, continuous on the closed tube.
1. `homeo_of`: a closed map with finite fibres that is a local homeomorphism over a dense connected open set `R` (locally connected in the target), and that has one fibre of one point over `R`, is a homeomorphism. The complement of finitely many complex hyperplanes is dense and connected, also inside a ball (`hyp_dense`, `hyp_conn`).
2. A section is determined by one value and is homogeneous (`Sec.uniq`, `Sec.hom`), because `Q` is locally injective on the regular set. The half turn around a wall gives one common value of the two sections at the wall (`half_base`). By homogeneity there is one over each height (`base_all`), and the uniqueness along the wall gives equality on the closed half wall (`wall_eq`, `wall_G`).
3. The developing map `D` of the fan has the coordinates of the facet `A` on the star of `A` (`DD_St`, `DD_cH`). It is continuous, it is a local homeomorphism off the mirrors (`DD_loc`), and it commutes with `W` and with the conjugation; `D(ζz) = i D(z)` (`DD_W`, `DD_cj`, `DD_ze`).
4. Put `Ψ = G_A ∘ D` on the star of `A`. Two facets at a point are joined by a chain of walls (`chain_ws`), so step 2 shows that `Ψ` is well defined (`ws_eq`, `psi_ex`). It is continuous, and `Q Ψ = D` (`P_cont`, `QP`). It commutes with `W` and with the conjugation (`P_W`, `P_cj`).
5. `P_homeo`: `Ψ` satisfies step 1 with the regular set as `R`. It is closed because `D` has no zero but 0 and grows linearly (`closed_of`). The fibres are finite because `D` is injective on each star. The fibre over a point of the chamber is one point (`base_pt`).
6. `P_ze`: `Ψ(ζz) = ζ Ψ(z)` with `ζ = e^(πi/(mh+2))`, `ζ^d = i`. At the base point this is the lift of a path (`DD_path`), and it holds on the regular set by the uniqueness of lifts (`lift_eq`), then everywhere by density. `P_cham`: `Ψ` keeps the regular real points, and a connected set of them that meets the chamber is in the chamber.
7. `flat_D`, `perm_of`: the flat coordinates of a point in a facet are the coordinates of `D`. So the inverse `Φ` of `Ψ` satisfies `D ∘ Φ = Q`, and `Φ` is a period map. `unitProof_GLUE` collects the properties of `Φ`.

FIDELITY. This is a support file and states no printed result. `unitProof_GLUE` has as hypotheses the statements on the cells, on the chamber and on the cells of the facets, which other files prove.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

namespace GLU

open Set Metric Filter Topology

section Top

variable {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]

/-- **a proper map that is a local homeomorphism over a dense connected set `R`, with one fibre of one point, is a homeomorphism**, if `R` is locally connected in `Y` and the fibres are finite -/
theorem homeo_of {P : X → Y} (hP : Continuous P) (hcl : IsClosedMap P) {R : Set Y} (hRo : IsOpen R) (hRd : Dense R) (hRc : IsPreconnected R)
    (hloc : ∀ y, ∀ U ∈ 𝓝 y, ∃ V ⊆ U, IsOpen V ∧ y ∈ V ∧ IsPreconnected (V ∩ R)) (hd : Dense (P ⁻¹' R))
    (hinj : ∀ x, P x ∈ R → ∃ U ∈ 𝓝 x, InjOn P U) (hop : ∀ x, P x ∈ R → ∀ U ∈ 𝓝 x, P '' U ∈ 𝓝 (P x))
    (hfin : ∀ y, (P ⁻¹' {y}).Finite) {x₀ : X} (h0 : P x₀ ∈ R) (h1 : ∀ x, P x = P x₀ → x = x₀) : IsHomeomorph P := by
  have opn : ∀ O : Set X, IsOpen O → IsOpen (P '' (O ∩ P ⁻¹' R)) := fun O hO => by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact hop x hx' _ ((hO.inter (hRo.preimage hP)).mem_nhds ⟨hx, hx'⟩)
  have s1 : R ⊆ P '' (univ ∩ P ⁻¹' R) := by
    refine hRc.subset_of_closure_inter_subset (opn _ isOpen_univ) ⟨P x₀, h0, x₀, ⟨mem_univ _, h0⟩, rfl⟩ ?_
    rintro y ⟨hy, hyR⟩
    have h2 : closure (P '' (univ ∩ P ⁻¹' R)) ⊆ range P := closure_minimal (image_subset_range _ _) hcl.isClosed_range
    obtain ⟨x, rfl⟩ := h2 hy
    exact ⟨x, ⟨mem_univ _, hyR⟩, rfl⟩
  have surj : Function.Surjective P := fun y => by
    have h2 : closure R ⊆ range P := closure_minimal (s1.trans (image_subset_range _ _)) hcl.isClosed_range
    exact h2 (hRd y)
  have nb : ∀ (y : Y) (O : Set X), IsOpen O → P ⁻¹' {y} ⊆ O → ∃ V, IsOpen V ∧ y ∈ V ∧ P ⁻¹' V ⊆ O := fun y O hO h => by
    refine ⟨(P '' Oᶜ)ᶜ, (hcl _ hO.isClosed_compl).isOpen_compl, ?_, fun x hx => ?_⟩
    · rintro ⟨x, hx, hx'⟩; exact hx (h hx')
    · by_contra h'; exact hx ⟨x, h', rfl⟩
  have inj : ∀ x x', P x ∈ R → P x = P x' → x = x' := by
    by_contra hne
    push Not at hne
    obtain ⟨a, a', ha, haa, hn⟩ := hne
    let U2 : Set Y := {y | ∃ x x', x ≠ x' ∧ P x ∈ R ∧ P x = y ∧ P x' = y}
    have o2 : IsOpen U2 := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨x, x', hxx, hx, rfl, hx'⟩
      obtain ⟨O, O', hO, hO', m, m', hdj⟩ := t2_separation hxx
      have n1 := (opn O hO).mem_nhds ⟨x, ⟨m, hx⟩, rfl⟩
      have n2 := (opn O' hO').mem_nhds ⟨x', ⟨m', show P x' ∈ R by rw [hx']; exact hx⟩, rfl⟩
      rw [hx'] at n2
      filter_upwards [n1, n2] with y ⟨z, ⟨hz, hzR⟩, e⟩ ⟨z', ⟨hz', _⟩, e'⟩
      exact ⟨z, z', fun h => Set.disjoint_left.1 hdj hz (h ▸ hz'), hzR, e, e'⟩
    have h2 : R ⊆ U2 := by
      refine hRc.subset_of_closure_inter_subset o2 ⟨P a, ha, a, a', hn, ha, rfl, haa.symm⟩ ?_
      rintro y ⟨hy, hyR⟩
      by_contra hy2
      obtain ⟨x, rfl⟩ := surj y
      have hf : P ⁻¹' {P x} ⊆ {x} := fun x' hx' => by
        by_contra h; exact hy2 ⟨x', x, h, by rw [show P x' = P x from hx']; exact hyR, hx', rfl⟩
      obtain ⟨U, hU, hUi⟩ := hinj x hyR
      obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.1 hU
      obtain ⟨V, hV, hyV, hVO⟩ := nb (P x) O hO (hf.trans (singleton_subset_iff.2 hxO))
      obtain ⟨y', hy', z, z', hzz, -, e, e'⟩ := mem_closure_iff.1 hy V hV hyV
      exact hzz (hUi (hOU (hVO (show P z ∈ V by rw [e]; exact hy'))) (hOU (hVO (show P z' ∈ V by rw [e']; exact hy'))) (e.trans e'.symm))
    obtain ⟨x, x', hxx, -, e, e'⟩ := h2 h0
    exact hxx ((h1 x e).trans (h1 x' e').symm)
  have injall : Function.Injective P := by
    intro a a' haa
    by_contra hne
    have c1 : IsCompact (P ⁻¹' {P a} \ {a}) := ((hfin (P a)).subset sdiff_subset).isCompact
    obtain ⟨O, O', hO, hO', m, m', hdj⟩ := SeparatedNhds.of_isCompact_isCompact (isCompact_singleton (x := a)) c1 (disjoint_left.2 fun x hx hx' => hx'.2 hx)
    have ma' : a' ∈ O' := m' ⟨haa.symm, fun h => hne (Set.mem_singleton_iff.1 h).symm⟩
    obtain ⟨V, hV, hyV, hVO⟩ := nb (P a) (O ∪ O') (hO.union hO') fun x hx => by
      by_cases h : x = a
      · exact Or.inl (m h)
      · exact Or.inr (m' ⟨hx, h⟩)
    obtain ⟨V', hVV, hV', hyV', hc⟩ := hloc (P a) V (hV.mem_nhds hyV)
    have near : ∀ x : X, P x = P a → ∀ T : Set X, IsOpen T → x ∈ T → ((V' ∩ R) ∩ P '' (T ∩ P ⁻¹' R)).Nonempty := fun x hx T hT hxT => by
      obtain ⟨z, hz, hz'⟩ := hd.inter_open_nonempty (T ∩ P ⁻¹' V') (hT.inter (hV'.preimage hP)) ⟨x, hxT, show P x ∈ V' by rw [hx]; exact hyV'⟩
      exact ⟨P z, ⟨hz.2, hz'⟩, z, ⟨hz.1, hz'⟩, rfl⟩
    obtain ⟨y, -, ⟨z, ⟨hz, hzR⟩, e⟩, z', ⟨hz', -⟩, e'⟩ := hc _ _ (opn O hO) (opn O' hO') (fun y hy => by
      obtain ⟨x, rfl⟩ := surj y
      rcases hVO (hVV hy.1) with h | h
      · exact Or.inl ⟨x, ⟨h, hy.2⟩, rfl⟩
      · exact Or.inr ⟨x, ⟨h, hy.2⟩, rfl⟩) (near a rfl O hO (m rfl)) (near a' haa.symm O' hO' ma')
    have := inj z z' hzR (e.trans e'.symm)
    exact disjoint_left.1 hdj hz (this ▸ hz')
  exact isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hP, hcl, injall, surj⟩

/-- if `Q ∘ P = D`, `Q` is injective near `P x`, `D` is injective near `x` and open at `x`, then `P` is injective near `x` and open at `x` -/
theorem loc_of {Z : Type} [TopologicalSpace Z] {P : X → Y} {Q : Y → Z} {D : X → Z} (hP : Continuous P) (hQ : Continuous Q) (h : ∀ x, Q (P x) = D x) {x : X}
    (h1 : ∃ N ∈ 𝓝 (P x), InjOn Q N) (h2 : ∃ U ∈ 𝓝 x, InjOn D U) (h3 : ∀ U ∈ 𝓝 x, D '' U ∈ 𝓝 (D x)) :
    (∃ U ∈ 𝓝 x, InjOn P U) ∧ ∀ U ∈ 𝓝 x, P '' U ∈ 𝓝 (P x) := by
  obtain ⟨N, hN, hNi⟩ := h1
  obtain ⟨U0, hU0, hUi⟩ := h2
  refine ⟨⟨U0, hU0, fun a ha b hb e => hUi ha hb (by rw [← h, ← h, e])⟩, fun U hU => ?_⟩
  have h4 := h3 _ (inter_mem hU (hP.continuousAt.preimage_mem_nhds hN))
  rw [← h] at h4
  filter_upwards [hN, hQ.continuousAt.preimage_mem_nhds h4] with y hy ⟨x', ⟨hx1, hx2⟩, e⟩
  exact ⟨x', hx1, hNi hx2 hy (by rw [h, e])⟩

/-- two maps on a connected set with the same composition with `Q` are equal, if they are equal at one point and `Q` is injective near each value of the first -/
theorem lift_eq {T : Type} [TopologicalSpace T] {Z : Type} {Q : Y → Z} {S : Set T} (hS : IsPreconnected S) {f g : T → Y} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hQ : ∀ t ∈ S, ∃ N ∈ 𝓝 (f t), InjOn Q N) (h : ∀ t ∈ S, Q (f t) = Q (g t)) {t₀ : T} (h0 : t₀ ∈ S) (he : f t₀ = g t₀) : EqOn f g S := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  have hf' := continuousOn_iff_continuous_domRestrict.1 hf
  have hg' := continuousOn_iff_continuous_domRestrict.1 hg
  have hc : IsClopen {t : S | f t = g t} := by
    refine ⟨isClosed_eq hf' hg', ?_⟩
    rw [isOpen_iff_mem_nhds]
    rintro ⟨t, ht⟩ (e : f t = g t)
    obtain ⟨N, hN, hNi⟩ := hQ t ht
    have n1 : ∀ᶠ s : S in 𝓝 ⟨t, ht⟩, f s ∈ N := (hf'.tendsto ⟨t, ht⟩).eventually hN
    have n2 : ∀ᶠ s : S in 𝓝 ⟨t, ht⟩, g s ∈ N := (hg'.tendsto ⟨t, ht⟩).eventually (show N ∈ 𝓝 (g t) by rw [← e]; exact hN)
    filter_upwards [n1, n2] with s m1 m2
    exact hNi m1 m2 (h s s.2)
  have := hc.eq_univ ⟨⟨t₀, h0⟩, he⟩
  exact fun t ht => (this ▸ mem_univ (⟨t, ht⟩ : S) : (⟨t, ht⟩ : S) ∈ {t : S | f t = g t})

end Top

/-- in a convex open set of `ℂ` two points can be joined off a finite set -/
theorem join_off {Ω F : Set ℂ} (hc : Convex ℝ Ω) (ho : IsOpen Ω) (hF : F.Finite) (h0 : (0 : ℂ) ∈ Ω \ F) (h1 : (1 : ℂ) ∈ Ω \ F) : JoinedIn (Ω \ F) 0 1 := by
  have hm : (1 / 2 : ℂ) ∈ Ω := by
    have := hc h0.1 h1.1 (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have e : (1 / 2 : ℝ) • (0 : ℂ) + (1 / 2 : ℝ) • (1 : ℂ) = 1 / 2 := by
      rw [smul_zero, zero_add, Complex.real_smul, mul_one]; push_cast; ring
    rwa [e] at this
  have hct : Continuous fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I := by fun_prop
  have n1 : ∀ᶠ t : ℝ in 𝓝 0, (1 / 2 : ℂ) + (t : ℂ) * Complex.I ∈ Ω := hct.continuousAt.eventually (by simpa using ho.mem_nhds hm)
  have n2 : (⋃ x ∈ F, ({x.im / (2 * x.re), x.im / (2 * (1 - x.re))} : Set ℝ)).Finite := hF.biUnion fun x _ => by simp
  obtain ⟨t, ht, ht'⟩ : ∃ t : ℝ, (1 / 2 : ℂ) + (t : ℂ) * Complex.I ∈ Ω ∧ t ∉ ⋃ x ∈ F, ({x.im / (2 * x.re), x.im / (2 * (1 - x.re))} : Set ℝ) := by
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 n1
    obtain ⟨t, ht, ht'⟩ := ((Set.Ioo_infinite hε).sdiff n2).nonempty
    exact ⟨t, hb t (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2), ht'⟩
  set c : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I with hcdef
  have cr : c.re = 1 / 2 := by simp [hcdef]
  have ci : c.im = t := by simp [hcdef]
  have bad : ∀ x ∈ F, t ≠ x.im / (2 * x.re) ∧ t ≠ x.im / (2 * (1 - x.re)) := fun x hx =>
    ⟨fun e => ht' (mem_iUnion₂.2 ⟨x, hx, Or.inl e⟩), fun e => ht' (mem_iUnion₂.2 ⟨x, hx, Or.inr e⟩)⟩
  have s1 : segment ℝ 0 c ⊆ Ω \ F := fun x hx => by
    refine ⟨hc.segment_subset h0.1 ht hx, fun hxF => ?_⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
    have e1 : (a • (0 : ℂ) + b • c).re = b / 2 := by simp [cr]; ring
    have e2 : (a • (0 : ℂ) + b • c).im = b * t := by simp [ci]
    have hb0 : b ≠ 0 := fun h => h0.2 (by rw [h] at hxF; simpa using hxF)
    refine (bad _ hxF).1 ?_
    rw [e1, e2]; field_simp
  have s2 : segment ℝ c 1 ⊆ Ω \ F := fun x hx => by
    refine ⟨hc.segment_subset ht h1.1 hx, fun hxF => ?_⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
    have hb' : b = 1 - a := by linarith
    have e1 : 1 - (a • c + b • (1 : ℂ)).re = a / 2 := by simp [cr, hb']; ring
    have e2 : (a • c + b • (1 : ℂ)).im = a * t := by simp [ci]
    have ha0 : a ≠ 0 := fun h => h1.2 (by rw [hb', h] at hxF; simpa using hxF)
    refine (bad _ hxF).2 ?_
    rw [e1, e2]; field_simp
  exact (JoinedIn.of_segment_subset s1).trans (JoinedIn.of_segment_subset s2)

section Hyp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {I : Type} [Finite I]

/-- a convex open set minus finitely many zero sets of linear forms is connected -/
theorem hyp_conn (L : I → E →L[ℂ] ℂ) {S : Set E} (hc : Convex ℝ S) (ho : IsOpen S) : IsPreconnected (S ∩ {z | ∀ i, L i z ≠ 0}) := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  let f : ℂ → E := fun t => a + t • (b - a)
  have hf : Continuous f := by fun_prop
  have f0 : f 0 = a := by simp [f]
  have f1 : f 1 = b := by simp [f]
  let F : Set ℂ := ⋃ i, {t | L i (f t) = 0}
  have hF : F.Finite := Set.finite_iUnion fun i => by
    refine Set.Subsingleton.finite fun t (ht : L i (f t) = 0) s (hs : L i (f s) = 0) => ?_
    have h1 : L i a + t * L i (b - a) = 0 := by simpa [f] using ht
    have h2 : L i a + s * L i (b - a) = 0 := by simpa [f] using hs
    have h3 : (t - s) * L i (b - a) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.1 h3 with h | h
    · exact sub_eq_zero.1 h
    · rw [h, mul_zero, add_zero] at h1; exact absurd h1 (ha.2 i)
  have hΩ : Convex ℝ (f ⁻¹' S) := by
    intro x hx y hy p q hp hq hpq
    have e : f (p • x + q • y) = p • f x + q • f y := by
      have hpq' : (p : ℂ) + q = 1 := by exact_mod_cast hpq
      simp only [f, Complex.real_smul, smul_add]
      rw [← Complex.coe_smul p a, ← Complex.coe_smul q a, ← Complex.coe_smul p, ← Complex.coe_smul q]
      calc a + ((p : ℂ) * x + q * y) • (b - a) = ((p : ℂ) + q) • a + ((p : ℂ) * x + q * y) • (b - a) := by rw [hpq', one_smul]
        _ = _ := by module
    show f _ ∈ S
    rw [e]; exact hc hx hy hp hq hpq
  have key : ∀ t, t ∈ f ⁻¹' S \ F ↔ f t ∈ S ∩ {z | ∀ i, L i z ≠ 0} := fun t => by
    simp only [F, Set.mem_sdiff, mem_iUnion, not_exists, mem_inter_iff]; rfl
  have hj := join_off hΩ (ho.preimage hf) hF ((key 0).2 (by rw [f0]; exact ha)) ((key 1).2 (by rw [f1]; exact hb))
  obtain ⟨γ, hγ⟩ := hj
  refine ⟨range (f ∘ γ), ?_, ⟨0, by simp [f0]⟩, ⟨1, by simp [f1]⟩, isPreconnected_range (hf.comp γ.continuous)⟩
  rintro _ ⟨t, rfl⟩
  exact (key _).1 (hγ t)

/-- finitely many nonzero linear forms do not vanish on a dense set -/
theorem hyp_dense [CompleteSpace E] (L : I → E →L[ℂ] ℂ) (h : ∀ i, L i ≠ 0) : Dense {z | ∀ i, L i z ≠ 0} := by
  have e : {z | ∀ i, L i z ≠ 0} = ⋂ i, {z | L i z ≠ 0} := by ext z; simp
  rw [e]
  refine dense_iInter_of_isOpen (fun i => isOpen_ne_fun (L i).continuous continuous_const) fun i => ?_
  intro z
  obtain ⟨v, hv⟩ : ∃ v, L i v ≠ 0 := by
    by_contra hn; push Not at hn; exact h i (ContinuousLinearMap.ext hn)
  by_cases hz : L i z = 0
  · have hc : Continuous fun t : ℝ => z + (t : ℂ) • v := by fun_prop
    have hl : Tendsto (fun t : ℝ => z + (t : ℂ) • v) (𝓝[>] 0) (𝓝 z) := by
      have := hc.tendsto 0; simp only [Complex.ofReal_zero, zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hl ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    show L i (z + (t : ℂ) • v) ≠ 0
    rw [map_add, hz, zero_add, map_smul, smul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast ht.ne') hv
  · exact subset_closure hz

end Hyp

end GLU

namespace GLU

open Set Metric Filter Topology

open EVEN (rc TK)

section Sec

variable {B : Type} [Fintype B]

/-- the real part -/
def Rp (w : B → ℂ) : B → ℝ := fun j => (w j).re

/-- the imaginary part -/
def Ip (w : B → ℂ) : B → ℝ := fun j => (w j).im

theorem Rp_cont : Continuous (Rp : (B → ℂ) → B → ℝ) := continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j)

theorem Ip_cont : Continuous (Ip : (B → ℂ) → B → ℝ) := continuous_pi fun j => Complex.continuous_im.comp (continuous_apply j)

theorem rc_cont : Continuous (rc : (B → ℝ) → B → ℂ) := continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)

theorem Rp_add (w v : B → ℂ) : Rp (w + v) = Rp w + Rp v := by funext j; simp [Rp]

theorem Ip_add (w v : B → ℂ) : Ip (w + v) = Ip w + Ip v := by funext j; simp [Ip]

theorem Rp_sub (w v : B → ℂ) : Rp (w - v) = Rp w - Rp v := by funext j; simp [Rp]

theorem Ip_sub (w v : B → ℂ) : Ip (w - v) = Ip w - Ip v := by funext j; simp [Ip]

theorem Rp_smul (t : ℂ) (w : B → ℂ) : Rp (t • w) = t.re • Rp w - t.im • Ip w := by funext j; simp [Rp, Ip]

theorem Ip_smul (t : ℂ) (w : B → ℂ) : Ip (t • w) = t.re • Ip w + t.im • Rp w := by funext j; simp [Rp, Ip]

theorem Rp_rc (v : B → ℝ) : Rp (rc v) = v := by funext j; simp [Rp, rc]

theorem Ip_rc (v : B → ℝ) : Ip (rc v) = 0 := by funext j; simp [Ip, rc]

theorem ri_eq (w : B → ℂ) : w = rc (Rp w) + Complex.I • rc (Ip w) := by
  funext j; simp only [rc, Rp, Ip, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm]; exact (Complex.re_add_im (w j)).symm

theorem rc_smul (r : ℝ) (v : B → ℝ) : rc (r • v) = (r : ℂ) • rc v := by funext j; simp [rc]

theorem mem_TK {K : Set (B → ℝ)} {w : B → ℂ} : w ∈ TK K ↔ Rp w ∈ K := Iff.rfl

theorem cl_TK (K : Set (B → ℝ)) : closure (TK K) = {w | Rp w ∈ closure K} := by
  have h : IsOpenMap (Rp : (B → ℂ) → B → ℝ) := IsOpenMap.piMap (f := fun _ : B => Complex.re) (fun _ => Complex.isOpenMap_re) (Eventually.of_forall fun _ => Complex.re_surjective)
  exact (h.preimage_closure_eq_closure_preimage Rp_cont K).symm

/-- `G` is a section of `Q` over the tube of the open convex cone `K`, with values in `R`, continuous on the closed tube -/
structure Sec (R : Set (B → ℂ)) (Q : (B → ℂ) → B → ℂ) (K : Set (B → ℝ)) (G : (B → ℂ) → B → ℂ) : Prop where
  o : IsOpen K
  c : Convex ℝ K
  n : K.Nonempty
  s : ∀ r : ℝ, 0 < r → ∀ v ∈ K, r • v ∈ K
  ct : ContinuousOn G (closure (TK K))
  an : ∀ w ∈ TK K, AnalyticAt ℂ G w
  rg : ∀ w ∈ TK K, G w ∈ R
  q : ∀ w ∈ TK K, Q (G w) = w

variable {R : Set (B → ℂ)} {Q : (B → ℂ) → B → ℂ} {K K' : Set (B → ℝ)} {G G' : (B → ℂ) → B → ℂ}

theorem Sec.TKc (S : Sec R Q K G) : Convex ℝ (TK K) := by
  intro x hx y hy a b ha hb hab
  have e : Rp (a • x + b • y) = a • Rp x + b • Rp y := by funext j; simp [Rp]
  rw [mem_TK, e]; exact S.c hx hy ha hb hab

/-- a point of the closed cone plus a point of the open cone -/
theorem Sec.add (S : Sec R Q K G) {v u : B → ℝ} (hv : v ∈ closure K) (hu : u ∈ K) : v + u ∈ K := by
  have h := S.c.combo_closure_interior_mem_interior hv (by rw [S.o.interior_eq]; exact hu) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have h2 := S.s 2 two_pos _ (interior_subset h)
  have e : (2 : ℝ) • ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • u) = v + u := by module
  rwa [e] at h2

theorem Sec.q' (S : Sec R Q K G) (hQ : Continuous Q) {w : B → ℂ} (hw : w ∈ closure (TK K)) : Q (G w) = w :=
  (show EqOn (fun w => Q (G w)) id (TK K) from S.q).of_subset_closure (hQ.comp_continuousOn S.ct) continuousOn_id subset_closure le_rfl hw

/-- the section is determined by one value -/
theorem Sec.uniq (S : Sec R Q K G) (hR : ∀ z ∈ R, ∃ N ∈ 𝓝 z, InjOn Q N) {G₁ : (B → ℂ) → B → ℂ} (h1 : ContinuousOn G₁ (closure (TK K))) (h2 : ∀ w ∈ TK K, Q (G₁ w) = w)
    {w₀ : B → ℂ} (h0 : w₀ ∈ TK K) (he : G w₀ = G₁ w₀) : EqOn G G₁ (closure (TK K)) :=
  (lift_eq S.TKc.isPreconnected (S.ct.mono subset_closure) (h1.mono subset_closure) (fun w hw => hR _ (S.rg w hw)) (fun w hw => (S.q w hw).trans (h2 w hw).symm) h0 he).of_subset_closure S.ct h1 subset_closure le_rfl

theorem Sec.scl (S : Sec R Q K G) {r : ℝ} (hr : 0 < r) {w : B → ℂ} (hw : w ∈ closure (TK K)) : (r : ℂ) • w ∈ closure (TK K) := by
  have hc : Continuous fun w : B → ℂ => (r : ℂ) • w := continuous_const_smul _
  refine (show MapsTo (fun w : B → ℂ => (r : ℂ) • w) (TK K) (TK K) from fun w hw => ?_).closure hc hw
  have e : Rp ((r : ℂ) • w) = r • Rp w := by rw [Rp_smul]; simp
  rw [mem_TK, e]; exact S.s r hr _ hw

/-- the section is homogeneous -/
theorem Sec.hom (S : Sec R Q K G) (hR : ∀ z ∈ R, ∃ N ∈ 𝓝 z, InjOn Q N) {d : ℕ} (hd : ∀ (c : ℂ) z, Q (c • z) = c ^ d • Q z) {r : ℝ} (hr : 0 < r) {v : B → ℝ} (hv : v ∈ K)
    (he : G (((r ^ d : ℝ) : ℂ) • rc v) = (r : ℂ) • G (rc v)) : ∀ w ∈ closure (TK K), G (((r ^ d : ℝ) : ℂ) • w) = (r : ℂ) • G w := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrd : 0 < r ^ d := pow_pos hr d
  have h1 : ContinuousOn (fun w => (r : ℂ)⁻¹ • G (((r ^ d : ℝ) : ℂ) • w)) (closure (TK K)) :=
    ((S.ct.comp (continuous_const_smul _).continuousOn fun w hw => S.scl hrd hw).const_smul ((r : ℂ)⁻¹)).congr fun w _ => rfl
  have h2 : ∀ w ∈ TK K, Q ((r : ℂ)⁻¹ • G (((r ^ d : ℝ) : ℂ) • w)) = w := fun w hw => by
    have h3 : ((r ^ d : ℝ) : ℂ) • w ∈ TK K := by
      have e : Rp (((r ^ d : ℝ) : ℂ) • w) = (r ^ d) • Rp w := by rw [Rp_smul, Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero]
      rw [mem_TK, e]; exact S.s _ hrd _ hw
    rw [hd, S.q _ h3, smul_smul, Complex.ofReal_pow, ← mul_pow, inv_mul_cancel₀ hr', one_pow, one_smul]
  intro w hw
  have h4 := S.uniq hR h1 h2 (w₀ := rc v) (by rw [mem_TK, Rp_rc]; exact hv) (by rw [he, smul_smul, inv_mul_cancel₀ hr', one_smul]) hw
  rw [h4, smul_smul, mul_inv_cancel₀ hr', one_smul]

/-- the section is holomorphic on complex lines in the closed tube -/
theorem Sec.hol (S : Sec R Q K G) {w₀ v : B → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (h : ∀ t ∈ Ω, w₀ + t • v ∈ closure (TK K)) : DifferentiableOn ℂ (fun t : ℂ => G (w₀ + t • v)) Ω := by
  obtain ⟨u, hu⟩ := S.n
  let F : ℝ → ℂ → B → ℂ := fun x t => G (w₀ + t • v + (x : ℂ) • rc u)
  have hin : ∀ x : ℝ, 0 < x → ∀ t ∈ Ω, w₀ + t • v + (x : ℂ) • rc u ∈ TK K := fun x hx t ht => by
    have e : Rp (w₀ + t • v + (x : ℂ) • rc u) = Rp (w₀ + t • v) + x • u := by rw [Rp_add, ← rc_smul, Rp_rc]
    rw [mem_TK, e]
    exact S.add (by have := h t ht; rwa [cl_TK] at this) (S.s x hx u hu)
  have hcl : ∀ x : ℝ, 0 ≤ x → ∀ t ∈ Ω, w₀ + t • v + (x : ℂ) • rc u ∈ closure (TK K) := fun x hx t ht => by
    rcases hx.eq_or_lt with rfl | hx
    · simpa using h t ht
    · exact subset_closure (hin x hx t ht)
  have hlim : TendstoLocallyUniformlyOn F (fun t => G (w₀ + t • v)) (𝓝[>] (0 : ℝ)) Ω := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ]
    intro T hT hTc U hU
    have hF : ContinuousOn (Function.uncurry F) (Ici (0 : ℝ) ×ˢ T) := by
      refine S.ct.comp (Continuous.continuousOn ?_) fun p hp => hcl p.1 hp.1 p.2 (hT hp.2)
      fun_prop
    obtain ⟨V, hV, hV2⟩ := hTc.mem_uniformity_of_prod hF (Set.mem_Ici.2 le_rfl) (UniformSpace.symm hU)
    filter_upwards [nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self hV] with x hx t ht
    have := hV2 x hx t ht
    simpa [F] using this
  refine hlim.differentiableOn ?_ hΩ
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) t ht
  refine DifferentiableAt.differentiableWithinAt ?_
  exact ((S.an _ (hin x hx t ht)).differentiableAt).comp t (by fun_prop)

/-- **THE HALF TURN GIVES ONE COMMON VALUE** at a point over the wall -/
theorem half_base (S : Sec R Q K G) (S' : Sec R Q K' G') (hQ : Continuous Q) (hR : ∀ z ∈ R, ∃ N ∈ 𝓝 z, InjOn Q N) {η y : B → ℝ} {a : ℝ} (ha : 0 < a) (h1 : ∀ s ∈ Ioc 0 a, η + s • y ∈ K)
    (h2 : ∀ s ∈ Ioc 0 a, η - s • y ∈ K') {l : ℝ → B → ℂ} (hl : ContinuousOn l (Icc 0 Real.pi))
    (hlR : ∀ θ ∈ Icc 0 Real.pi, l θ ∈ R ∧ Q (l θ) = rc η + ((a : ℂ) * Complex.exp (-(θ * Complex.I))) • rc y) (e0 : G (Q (l 0)) = l 0) (e1 : G' (Q (l Real.pi)) = l Real.pi) :
    G (rc η - ((a : ℂ) * Complex.I) • rc y) = G' (rc η - ((a : ℂ) * Complex.I) • rc y) ∧ G (rc η - ((a : ℂ) * Complex.I) • rc y) ∈ R := by
  have hπ := Real.pi_pos
  let γ : ℝ → B → ℂ := fun θ => rc η + ((a : ℂ) * Complex.exp (-(θ * Complex.I))) • rc y
  have hγ : Continuous γ := by fun_prop
  have re : ∀ θ : ℝ, Rp (γ θ) = η + (a * Real.cos θ) • y := fun θ => by
    have e : ((a : ℂ) * Complex.exp (-(θ * Complex.I))).re = a * Real.cos θ := by
      rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    show Rp (rc η + _ • rc y) = _
    rw [Rp_add, Rp_rc, Rp_smul, Rp_rc, Ip_rc, smul_zero, sub_zero, e]
  have cK : ∀ θ ∈ Icc 0 (Real.pi / 2), γ θ ∈ closure (TK K) := by
    have h3 : ∀ θ ∈ Ico 0 (Real.pi / 2), γ θ ∈ TK K := fun θ hθ => by
      have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
      rw [mem_TK, re]; exact h1 _ ⟨mul_pos ha hc, by nlinarith [Real.cos_le_one θ]⟩
    intro θ hθ
    rw [← closure_Ico (by linarith : (0 : ℝ) ≠ Real.pi / 2)] at hθ
    exact (show MapsTo γ (Ico 0 (Real.pi / 2)) (TK K) from h3).closure hγ hθ
  have cK' : ∀ θ ∈ Icc (Real.pi / 2) Real.pi, γ θ ∈ closure (TK K') := by
    have h3 : ∀ θ ∈ Ioc (Real.pi / 2) Real.pi, γ θ ∈ TK K' := fun θ hθ => by
      have hc : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [hθ.2])
      rw [mem_TK, re]
      have := h2 (-(a * Real.cos θ)) ⟨by nlinarith, by nlinarith [Real.neg_one_le_cos θ]⟩
      rwa [neg_smul, sub_neg_eq_add] at this
    intro θ hθ
    rw [← closure_Ioc (by linarith : Real.pi / 2 ≠ Real.pi)] at hθ
    exact (show MapsTo γ (Ioc (Real.pi / 2) Real.pi) (TK K') from h3).closure hγ hθ
  have s1 : Icc 0 (Real.pi / 2) ⊆ Icc 0 Real.pi := Icc_subset_Icc le_rfl (by linarith)
  have s2 : Icc (Real.pi / 2) Real.pi ⊆ Icc 0 Real.pi := Icc_subset_Icc (by linarith) le_rfl
  have k1 := lift_eq (Q := Q) isPreconnected_Icc (hl.mono s1) (S.ct.comp hγ.continuousOn cK) (fun θ hθ => hR _ (hlR θ (s1 hθ)).1)
    (fun θ hθ => (hlR θ (s1 hθ)).2.trans (S.q' hQ (cK θ hθ)).symm) (t₀ := 0) ⟨le_rfl, by linarith⟩ (by
      show l 0 = G (γ 0); rw [← e0, (hlR 0 ⟨le_rfl, hπ.le⟩).2])
  have k2 := lift_eq (Q := Q) isPreconnected_Icc (hl.mono s2) (S'.ct.comp hγ.continuousOn cK') (fun θ hθ => hR _ (hlR θ (s2 hθ)).1)
    (fun θ hθ => (hlR θ (s2 hθ)).2.trans (S'.q' hQ (cK' θ hθ)).symm) (t₀ := Real.pi) ⟨by linarith, le_rfl⟩ (by
      show l Real.pi = G' (γ Real.pi); rw [← e1, (hlR Real.pi ⟨hπ.le, le_rfl⟩).2])
  have m1 := k1 (show Real.pi / 2 ∈ Icc 0 (Real.pi / 2) from ⟨by linarith, le_rfl⟩)
  have m2 := k2 (show Real.pi / 2 ∈ Icc (Real.pi / 2) Real.pi from ⟨le_rfl, by linarith⟩)
  have e : γ (Real.pi / 2) = rc η - ((a : ℂ) * Complex.I) • rc y := by
    show rc η + _ • rc y = _
    rw [show -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -((Real.pi : ℂ) / 2 * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I, mul_neg, neg_smul, ← sub_eq_add_neg]
  have m1' : l (Real.pi / 2) = G (γ (Real.pi / 2)) := m1
  have m2' : l (Real.pi / 2) = G' (γ (Real.pi / 2)) := m2
  rw [e] at m1' m2'
  exact ⟨m1'.symm.trans m2', m1' ▸ (hlR _ (s1 ⟨by linarith, le_rfl⟩)).1⟩

/-- **THE WALL**: two sections over neighbouring tubes, with a common value over each height `-i q`, are equal on the closed half wall -/
theorem wall_eq (S : Sec R Q K G) (S' : Sec R Q K' G') (hQ : Continuous Q) (hR : ∀ z ∈ R, ∃ N ∈ 𝓝 z, InjOn Q N) {I : Type} [Finite I] (L : (B → ℝ) →ₗ[ℝ] ℝ) (l : I → (B → ℝ) →ₗ[ℝ] ℝ) {y : B → ℝ} (hy : L y = 1)
    (hf : ∀ v, L v = 0 → (∀ i, 0 < l i v) → v ∈ closure K ∧ v ∈ closure K')
    (base : ∀ q : ℝ, 0 < q → ∃ η, L η = 0 ∧ (∀ i, 0 < l i η) ∧ G (rc η - ((q : ℂ) * Complex.I) • rc y) = G' (rc η - ((q : ℂ) * Complex.I) • rc y) ∧ G (rc η - ((q : ℂ) * Complex.I) • rc y) ∈ R) :
    ∀ w, L (Rp w) = 0 → (∀ i, 0 ≤ l i (Rp w)) → L (Ip w) ≤ 0 → G w = G' w := by
  have Lc : Continuous L := L.continuous_of_finiteDimensional
  have lc : ∀ i, Continuous (l i) := fun i => (l i).continuous_of_finiteDimensional
  have strict : ∀ w, L (Rp w) = 0 → (∀ i, 0 < l i (Rp w)) → L (Ip w) < 0 → G w = G' w := by
    intro w h1 h2 h3
    obtain ⟨η, k1, k2, k3, k4⟩ := base (-L (Ip w)) (by linarith)
    set w₀ : B → ℂ := rc η - (((-L (Ip w) : ℝ) : ℂ) * Complex.I) • rc y with hw₀
    have r0 : Rp w₀ = η := by rw [hw₀, Rp_sub, Rp_smul, Rp_rc, Rp_rc, Ip_rc]; simp
    have i0 : Ip w₀ = (L (Ip w)) • y := by rw [hw₀, Ip_sub, Ip_smul, Rp_rc, Ip_rc, Ip_rc]; simp
    set v := w - w₀ with hv
    have rv0 : L (Rp v) = 0 := by rw [hv, Rp_sub, map_sub, h1, r0, k1, sub_zero]
    have iv0 : L (Ip v) = 0 := by rw [hv, Ip_sub, map_sub, i0, map_smul, hy]; simp
    have rt : ∀ t : ℂ, Rp (w₀ + t • v) = η + (t.re • Rp v - t.im • Ip v) := fun t => by rw [Rp_add, r0, Rp_smul]
    let Ω : Set ℂ := {t | ∀ i, 0 < l i (Rp (w₀ + t • v))}
    have hΩo : IsOpen Ω := by
      have : Ω = ⋂ i, {t | 0 < l i (Rp (w₀ + t • v))} := by ext t; simp [Ω]
      rw [this]
      refine isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((lc i).comp (Rp_cont.comp ?_))
      fun_prop
    have hΩc : Convex ℝ Ω := by
      intro s hs t ht a b ha hb hab i
      have e : l i (Rp (w₀ + (a • s + b • t) • v)) = a * l i (Rp (w₀ + s • v)) + b * l i (Rp (w₀ + t • v)) := by
        rw [rt, rt, rt]
        simp only [map_add, map_sub, map_smul, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        have hb' : b = 1 - a := by linarith
        rw [hb']; ring
      rw [e]
      rcases ha.eq_or_lt with h | h
      · have hb1 : b = 1 := by linarith
        rw [← h, hb1]; simpa using ht i
      · exact add_pos_of_pos_of_nonneg (mul_pos h (hs i)) (mul_nonneg hb (ht i).le)
    have hin : ∀ t ∈ Ω, w₀ + t • v ∈ closure (TK K) ∧ w₀ + t • v ∈ closure (TK K') := fun t ht => by
      have := hf (Rp (w₀ + t • v)) (by rw [rt, map_add, map_sub, map_smul, map_smul, rv0, iv0, k1]; simp) ht
      rw [cl_TK, cl_TK]; exact this
    have m0 : (0 : ℂ) ∈ Ω := fun i => by rw [zero_smul, add_zero, r0]; exact k2 i
    have m1 : (1 : ℂ) ∈ Ω := fun i => by rw [one_smul, hv, add_sub_cancel]; exact h2 i
    have d1 := S.hol hΩo fun t ht => (hin t ht).1
    have d2 := S'.hol hΩo fun t ht => (hin t ht).2
    have ev : (fun t : ℂ => G (w₀ + t • v)) =ᶠ[𝓝 0] fun t : ℂ => G' (w₀ + t • v) := by
      obtain ⟨N, hN, hNi⟩ := hR _ k4
      have c1 := (d1.differentiableAt (hΩo.mem_nhds m0)).continuousAt
      have c2 := (d2.differentiableAt (hΩo.mem_nhds m0)).continuousAt
      have n1 : ∀ᶠ t : ℂ in 𝓝 0, G (w₀ + t • v) ∈ N := c1.eventually (by simpa using hN)
      have n2 : ∀ᶠ t : ℂ in 𝓝 0, G' (w₀ + t • v) ∈ N := c2.eventually (by simpa [← k3] using hN)
      filter_upwards [n1, n2, hΩo.mem_nhds m0] with t a1 a2 a3
      exact hNi a1 a2 ((S.q' hQ (hin t a3).1).trans (S'.q' hQ (hin t a3).2).symm)
    have := (d1.analyticOnNhd hΩo).eqOn_of_preconnected_of_eventuallyEq (d2.analyticOnNhd hΩo) hΩc.isPreconnected m0 ev m1
    simpa [hv] using this
  intro w h1 h2 h3
  obtain ⟨η, k1, k2, -⟩ := base 1 one_pos
  let g : ℝ → B → ℂ := fun ε => w + ((ε : ℂ) • rc η + (-(ε : ℂ) * Complex.I) • rc y)
  have hg : Continuous g := by fun_prop
  have rg : ∀ ε, Rp (g ε) = Rp w + ε • η := fun ε => by
    show Rp (w + _) = _
    rw [Rp_add, Rp_add, Rp_smul, Rp_smul, Rp_rc, Rp_rc, Ip_rc, Ip_rc]; simp
  have ig : ∀ ε, Ip (g ε) = Ip w - ε • y := fun ε => by
    show Ip (w + _) = _
    rw [Ip_add, Ip_add, Ip_smul, Ip_smul, Rp_rc, Rp_rc, Ip_rc, Ip_rc]; simp [sub_eq_add_neg]
  have g0 : g 0 = w := by simp [g]
  have pos : ∀ ε : ℝ, 0 < ε → L (Rp (g ε)) = 0 ∧ ∀ i, 0 < l i (Rp (g ε)) := fun ε hε => by
    rw [rg]
    refine ⟨by rw [map_add, map_smul, h1, k1]; simp, fun i => ?_⟩
    rw [map_add, map_smul, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (h2 i) (mul_pos hε (k2 i))
  have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, G (g ε) = G' (g ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine strict _ (pos ε hε).1 (pos ε hε).2 ?_
    rw [ig, map_sub, map_smul, hy, smul_eq_mul, mul_one]; linarith
  have ht : Tendsto g (𝓝[>] 0) (𝓝 w) := by
    have := hg.tendsto 0; rw [g0] at this; exact this.mono_left nhdsWithin_le_nhds
  have t1 : Tendsto g (𝓝[>] 0) (𝓝[closure (TK K)] w) := tendsto_nhdsWithin_iff.2 ⟨ht, by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [cl_TK]; exact (hf _ (pos ε hε).1 (pos ε hε).2).1⟩
  have t2 : Tendsto g (𝓝[>] 0) (𝓝[closure (TK K')] w) := tendsto_nhdsWithin_iff.2 ⟨ht, by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [cl_TK]; exact (hf _ (pos ε hε).1 (pos ε hε).2).2⟩
  have w1 : w ∈ closure (TK K) := isClosed_closure.mem_of_tendsto ht ((tendsto_nhdsWithin_iff.1 t1).2)
  have w2 : w ∈ closure (TK K') := isClosed_closure.mem_of_tendsto ht ((tendsto_nhdsWithin_iff.1 t2).2)
  exact tendsto_nhds_unique (((S.ct w w1).tendsto.comp t1).congr' ev) ((S'.ct w w2).tendsto.comp t2)

/-- a common value over one height gives a common value over each height -/
theorem base_all (S : Sec R Q K G) (S' : Sec R Q K' G') (hRs : ∀ r : ℝ, 0 < r → ∀ z ∈ R, (r : ℂ) • z ∈ R) {d : ℕ} (hd : d ≠ 0)
    (hG : ∀ r : ℝ, 0 < r → ∀ w ∈ closure (TK K), G (((r ^ d : ℝ) : ℂ) • w) = (r : ℂ) • G w) (hG' : ∀ r : ℝ, 0 < r → ∀ w ∈ closure (TK K'), G' (((r ^ d : ℝ) : ℂ) • w) = (r : ℂ) • G' w)
    {η y : B → ℝ} {a : ℝ} (ha : 0 < a) (hη : η ∈ closure K) (hη' : η ∈ closure K') (h : G (rc η - ((a : ℂ) * Complex.I) • rc y) = G' (rc η - ((a : ℂ) * Complex.I) • rc y)) (h' : G (rc η - ((a : ℂ) * Complex.I) • rc y) ∈ R)
    {q : ℝ} (hq : 0 < q) : ∃ s : ℝ, 0 < s ∧ G (rc (s • η) - ((q : ℂ) * Complex.I) • rc y) = G' (rc (s • η) - ((q : ℂ) * Complex.I) • rc y) ∧ G (rc (s • η) - ((q : ℂ) * Complex.I) • rc y) ∈ R := by
  have hs : 0 < q / a := div_pos hq ha
  obtain ⟨r, hr, hrd⟩ : ∃ r : ℝ, 0 < r ∧ r ^ d = q / a := ⟨(q / a) ^ ((d : ℝ)⁻¹), Real.rpow_pos_of_pos hs _, Real.rpow_inv_natCast_pow hs.le hd⟩
  have e : rc ((q / a) • η) - ((q : ℂ) * Complex.I) • rc y = ((r ^ d : ℝ) : ℂ) • (rc η - ((a : ℂ) * Complex.I) • rc y) := by
    rw [hrd, rc_smul, smul_sub, smul_smul]
    congr 2
    push_cast
    rw [← mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast ha.ne')]
  have rw' : Rp (rc η - ((a : ℂ) * Complex.I) • rc y) = η := by rw [Rp_sub, Rp_smul, Rp_rc, Rp_rc, Ip_rc]; simp
  have m1 : rc η - ((a : ℂ) * Complex.I) • rc y ∈ closure (TK K) := by
    rw [cl_TK]; show Rp (rc η - ((a : ℂ) * Complex.I) • rc y) ∈ closure K; rw [rw']; exact hη
  have m2 : rc η - ((a : ℂ) * Complex.I) • rc y ∈ closure (TK K') := by
    rw [cl_TK]; show Rp (rc η - ((a : ℂ) * Complex.I) • rc y) ∈ closure K'; rw [rw']; exact hη'
  refine ⟨q / a, hs, ?_, ?_⟩
  · rw [e, hG r hr _ m1, hG' r hr _ m2, h]
  · rw [e, hG r hr _ m1]; exact hRs r hr _ h'

end Sec

end GLU

namespace GLU

open Topology Filter

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC TUBE FLATCHARTS

section Wall

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C C' : Set (ℤ × B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {b b' q : ℤ × B}

include hM hst hm2 in
/-- the next complement of FIVEFLIPS is the next complement of PERC; the coefficients are the same -/
theorem nxt_next (hC : IsCl χ st m C) (hb : b ∈ C) {c : ℝ} {g : (ℤ × B) →₀ ℝ} (h : IsNext χ st m (Rem χ st m C b) b q c g) :
    Nxt χ st m (Rem χ st m C b) b q ∧ lv χ b + lv χ q = g.sum fun e r => r • lv χ e := by
  have hm : 1 ≤ m := by omega
  obtain ⟨-, -, h0⟩ := FIVEFLIPS.flip1 χ hM hm2 hst C hC b hb
  obtain ⟨h1, h2, h3⟩ := h0 q c g h
  obtain ⟨p1, p2⟩ := (cpl_iff hM χ hm hst _ _).1 h.cpl
  obtain ⟨q1, q2⟩ := (cpl_iff hM χ hm hst _ _).1 h.cpl₁
  have hl : lv χ b + lv χ q = g.sum fun e r => r • lv χ e := by
    refine gam_inj hM χ hm hst (cs := cs) ?_
    have e1 : (g.sum fun e r => r • lv χ e) - ρ cs gg (g.sum fun e r => r • lv χ e) = g.sum fun e r => r • dv χ e := by
      unfold Finsupp.sum
      rw [map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e he => by rw [map_smul, ← smul_sub, ← dl hM χ (hC.1.pl e (h.sup e he).1.1)]
    rw [e1, map_add, add_sub_add_comm, ← dl hM χ p1, ← dl hM χ q1, h2.2]
  refine ⟨⟨p1, q1, p2, q2, h.lo, h.hi, by have := h.brk; rw [h2.1] at this; simpa using this, fun r r1 r2 r3 r4 => h1 r ((cpl_iff hM χ hm hst _ _).2 ⟨r1, r2⟩) r3 r4, g, h.sup, h3, h2.2, hl⟩, hl⟩

include hM hst hm2 in
/-- **the change of the chart to the next complement is the wall to the next facet** -/
theorem chg_next {A : Finset Cl} (hA : Fct χ st m C y f (A : Set Cl)) (hb : b ∈ C) {c : ℝ} {g : (ℤ × B) →₀ ℝ} (h : IsNext χ st m (Rem χ st m C b) b q c g) :
    ∃ c', WallF χ st m (A : Set Cl) (newF χ st m A y b q g : Set Cl) (cl χ st m b (y b)) (nwv χ st m y b q g) c' := by
  have hm : 1 ≤ m := by omega
  have hL := LL_ge hM χ hm
  obtain ⟨hN, hl⟩ := nxt_next hM χ hm2 hst hA.clu hb h
  obtain ⟨c₀, hc⟩ := wallC_ex hM χ hm hst hA.clu hb hN
  obtain ⟨y', f', h1, h2⟩ := fct_ex hM χ hm hst hN.cl' (f b.1) b.1
  obtain ⟨c', h3, h4⟩ := wd_core hM χ hm hst hc hA h1 h2
  have a1 := hN.lo
  have a2 := hN.hi
  have ev : cl χ st m q (y' q) = nwv χ st m y b q g := by
    have e1 : y' q = ρ cs (f b.1) (lv χ q) := by
      rw [h1.el b.1 q ((mem_Wn χ).2 ⟨mem_add χ q, by omega, by omega⟩), h2]
    have e2 : y b = ρ cs (f b.1) (lv χ b) := hA.el b.1 b ((mem_Wn χ).2 ⟨hb, le_rfl, by omega⟩)
    have e3 : (g.sum fun e r => r • y e) = ρ cs (f b.1) (g.sum fun e r => r • lv χ e) := by
      unfold Finsupp.sum
      rw [map_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨s1, s2, s3⟩ := h.sup e he
      show g e • y e = _
      rw [map_smul, hA.el b.1 e ((mem_Wn χ).2 ⟨s1.1, by omega, by omega⟩)]
    unfold nwv
    rw [e1, e2, e3, ← map_sub, ← hl, add_sub_cancel_left]
  have es : (fac χ st m (Add χ st m (Rem χ st m C b) q) (f b.1) b.1 : Set Cl) = (newF χ st m A y b q g : Set Cl) := by
    ext e
    rw [newF_eq, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase, ← ev]
    have k1 := wd_oth' hM χ hm hst h4 e
    have k2 := wd_oth hM χ hm hst hA hb e
    rw [Finset.mem_coe] at k2
    have k3 := (wall1 hM χ hm hst h3).2.1
    constructor
    · intro he
      by_cases h5 : e = cl χ st m q (y' q)
      · exact Or.inl h5
      · obtain ⟨h6, h7⟩ := k2.2 (k1.1 ⟨he, h5⟩)
        exact Or.inr ⟨h7, h6⟩
    · rintro (rfl | ⟨h6, h7⟩)
      · exact k3
      · exact (k1.2 (k2.1 ⟨h7, h6⟩)).1
  rw [es, ev] at h3
  exact ⟨c', h3⟩

include hM hst hm2 in
/-- the change to the previous complement is the wall from the previous facet -/
theorem chg_prev {A : Finset Cl} (hA : Fct χ st m C y f (A : Set Cl)) (hb : b ∈ C) {c : ℝ} {g : (ℤ × B) →₀ ℝ} (h : IsNext χ st m (Rem χ st m C b) q b c g) :
    ∃ c', WallF χ st m (newF χ st m A y b q g : Set Cl) (A : Set Cl) (nwv χ st m y b q g) (cl χ st m b (y b)) c' := by
  have hm : 1 ≤ m := by omega
  have hL := LL_ge hM χ hm
  have hq := (cpl_iff hM χ hm hst _ _).1 h.cpl
  have hn := nin hM χ hst hA.clu.1 hb hq.2
  have er := rem_add hM χ hst hA.clu.1 hn
  obtain ⟨hN, hl⟩ := nxt_next hM χ hm2 hst hq.2 (mem_add χ q) (q := b) (c := c) (g := g) (by rw [er]; exact h)
  rw [er] at hN
  obtain ⟨c₀, hc⟩ := prev_wall hM χ hm hst hA.clu hb hN
  obtain ⟨y₀, f₀, h1, h2⟩ := fct_ex hM χ hm hst hN.cl (f q.1) q.1
  obtain ⟨c', h3, h4⟩ := wd_core hM χ hm hst hc h1 hA h2.symm
  have a1 := hN.lo
  have a2 := hN.hi
  have ev : cl χ st m q (y₀ q) = nwv χ st m y b q g := by
    have e1 : y₀ q = ρ cs (f q.1) (lv χ q) := by
      rw [h1.el q.1 q ((mem_Wn χ).2 ⟨mem_add χ q, le_rfl, by omega⟩), h2]
    have e2 : y b = ρ cs (f q.1) (lv χ b) := hA.el q.1 b ((mem_Wn χ).2 ⟨hb, by omega, by omega⟩)
    have e3 : (g.sum fun e r => r • y e) = ρ cs (f q.1) (g.sum fun e r => r • lv χ e) := by
      unfold Finsupp.sum
      rw [map_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨s1, s2, s3⟩ := h.sup e he
      show g e • y e = _
      rw [map_smul, hA.el q.1 e ((mem_Wn χ).2 ⟨s1.1, by omega, by omega⟩)]
    unfold nwv
    rw [e1, e2, e3, ← map_sub, ← hl, add_sub_cancel_right]
  have es : (fac χ st m (Add χ st m (Rem χ st m C b) q) (f q.1) q.1 : Set Cl) = (newF χ st m A y b q g : Set Cl) := by
    ext e
    rw [newF_eq, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase, ← ev]
    have k1 := (wall1 hM χ hm hst h3).2.2.2.2 e
    rw [Finset.mem_coe] at k1
    have k3 := (wall1 hM χ hm hst h3).1
    constructor
    · intro he
      by_cases h5 : e = cl χ st m q (y₀ q)
      · exact Or.inl h5
      · obtain ⟨h6, h7⟩ := k1.1 ⟨he, h5⟩
        exact Or.inr ⟨h7, h6⟩
    · rintro (rfl | ⟨h6, h7⟩)
      · exact k3
      · exact (k1.2 ⟨h7, h6⟩).1
  rw [es, ev] at h3
  exact ⟨c', h3⟩

/-- the vector of a vertex `[x; y]`, for an even level -/
noncomputable def yv (v : Cl) : B → ℝ := open Classical in if h : v.Nonempty then (h.some.2 : B → ℝ) else 0

theorem yv_cl (he : Even m) (x : ℤ × B) (u : V) : yv (cl χ st m x u) = (u : B → ℝ) := by
  have hne : (cl χ st m x u).Nonempty := ⟨_, 0, rfl⟩
  unfold yv
  rw [dite_eq_left hne]
  obtain ⟨k, hk⟩ := hne.some_mem
  rw [hk, sgv_even (((Int.even_natCast m).2 he).mul_right k)]

include hM hst hm in
/-- a sum over the vertices of `A - [b; y_b]` is a sum over the lifts in a window -/
theorem sum_rem {A : Finset Cl} (hA : Fct χ st m C y f (A : Set Cl)) (hb : b ∈ C) (s : ℤ) {N : Type} [AddCommMonoid N] (F : Cl → N) :
    ∑ e ∈ A.erase (cl χ st m b (y b)), F e = ∑ a ∈ Wn χ m (Rem χ st m C b) s, F (cl χ st m a (y a)) := by
  have e1 : A.erase (cl χ st m b (y b)) = (Wn χ m (Rem χ st m C b) s).image fun a => cl χ st m a (y a) := by
    ext e
    rw [Finset.mem_erase, Finset.mem_image, and_comm]
    have k := wd_oth hM χ hm hst hA hb e
    rw [Finset.mem_coe] at k
    refine k.trans ⟨?_, ?_⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨k, hk⟩ := win_ex hM χ (st := st) (m := m) s a
      exact ⟨_, (mem_Wn χ).2 ⟨(rem_pc hM χ hst hA.clu.1 b).sh a ha k, hk⟩, vtx_sh hM χ hst hA ha.1 k⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ((mem_Wn χ).1 ha).1, rfl⟩
  rw [e1, Finset.sum_image fun a ha a' ha' h => ?_]
  have m1 := (mem_Wn χ).1 (Finset.mem_coe.1 ha)
  have m2 := (mem_Wn χ).1 (Finset.mem_coe.1 ha')
  exact cl_win hM χ hst ((mem_Wn χ).2 ⟨m1.1.1, m1.2⟩) ((mem_Wn χ).2 ⟨m2.1.1, m2.2⟩) h

include hM hst hm in
/-- **the new vector at a wall** -/
theorem wall_vec (he : Even m) {A : Finset Cl} {A' : Set Cl} {v v' : Cl} {c : Cl → ℝ} (h : WallF χ st m (A : Set Cl) A' v v' c) :
    yv v' = ∑ e ∈ A.erase v, c e • yv e - yv v ∧ ∀ e ∈ A.erase v, 0 ≤ c e := by
  have hL := LL_ge hM χ hm
  obtain ⟨C, C', b, b', c₀, y, y', f, f', h⟩ := wd_of hM χ hm hst h
  obtain ⟨h1, h2, h3, h4, h5⟩ := wc_facts hM χ hm hst h.wc
  have a1 := h.wc.nx.lo
  have a2 := h.wc.nx.hi
  constructor
  · have e1 : y' b' = ρ cs (f b.1) (lv χ b') := by rw [h.fa'.el b.1 b' ((mem_Wn χ).2 ⟨h2, by omega, by omega⟩), h.el]
    have e2 : y b = ρ cs (f b.1) (lv χ b) := h.fa.el b.1 b ((mem_Wn χ).2 ⟨h.wc.mem, le_rfl, by omega⟩)
    have e3 : y' b' = ∑ e ∈ Wn χ m (Rem χ st m C b) b.1, c₀ e • y e - y b := by
      have e4 : lv χ b' = ∑ e ∈ Wn χ m (Rem χ st m C b) b.1, c₀ e • lv χ e - lv χ b := by rw [← h.wc.lr]; abel
      rw [e1, e4, map_sub, map_sum, ← e2]
      congr 1
      exact Finset.sum_congr rfl fun e he => by
        have := (mem_Wn χ).1 he
        rw [map_smul, h.fa.el b.1 e ((mem_Wn χ).2 ⟨this.1.1, this.2⟩)]
    rw [h.hv, h.hv', yv_cl χ he, yv_cl χ he, sum_rem hM χ hm hst h.fa h.wc.mem b.1, e3, Finsupp.coe_sub, Finsupp.coe_finsetSum]
    congr 1
    exact Finset.sum_congr rfl fun e he' => by rw [yv_cl χ he, h.hc e ((mem_Wn χ).1 he').1, Finsupp.coe_smul]
  · intro e he'
    rw [h.hv] at he'
    obtain ⟨a, ha, rfl⟩ := (wd_oth hM χ hm hst h.fa h.wc.mem e).1 ⟨Finset.mem_coe.2 (Finset.mem_erase.1 he').2, (Finset.mem_erase.1 he').1⟩
    rw [h.hc a ha]; exact h.wc.nn a ha

include hM hst hm2 in
/-- the vectors of the vertices of a facet are a basis -/
theorem yv_basis (he : Even m) {A : Finset Cl} (hA : (A : Set Cl) ∈ Fcs χ st m) : ∃ Y : Module.Basis A ℝ (B → ℝ), ∀ a : A, Y a = yv a.1 := by
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hF⟩ := fcs_ex hM χ hm hst hA
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range fun a : A => yv a.1) := by
    intro u _
    obtain ⟨c, hc⟩ := y_span hM χ hm2 hst hF 0 (Finsupp.equivFunOnFinite.symm u)
    have hu : u = ∑ a ∈ Wn χ m C 0, c a • (y a : B → ℝ) := by
      have := congrArg (fun v : B →₀ ℝ => (v : B → ℝ)) hc
      simp only [Finsupp.coe_finsetSum, Finsupp.coe_smul] at this
      exact this
    rw [hu]
    refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨cl χ st m a (y a), ?_⟩, yv_cl χ he _ _⟩)
    exact Finset.mem_coe.1 ((hF.vec _).2 ⟨a, ((mem_Wn χ).1 ha).1, rfl⟩)
  have hc : Fintype.card A = Module.finrank ℝ (B → ℝ) := by rw [Fintype.card_coe, A_card hM χ hm hst hF, Module.finrank_fintype_fun_eq_card]
  exact ⟨basisOfTopLeSpanOfCardEqFinrank _ hsp hc, fun a => by rw [coe_basisOfTopLeSpanOfCardEqFinrank]⟩

include hM hst hm2 in
/-- `∑_a G_ab y_a = y_b` for a linked pair -/
theorem gV_vec (he : Even m) {A A' : Finset Cl} (h : LK χ st m A A') {v : Cl} (hv : v ∈ A') : ∑ a ∈ A, gV χ st m (A : Set Cl) a v • yv a = yv v := by
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst h.1
  obtain ⟨D, y', f', hA'⟩ := fcs_ex hM χ hm hst h.2.1
  obtain ⟨-, -, -, h7, -⟩ := (unitProof_VIII11M cs hM χ m hm2).2 st hst
  obtain ⟨⟨G, hG⟩, ⟨K, hK⟩, h8⟩ := h7 C y f A D y' f' A' hA hA' h.2.2
  obtain ⟨-, h9, -⟩ := h8 G K hG hK
  obtain ⟨b, hb, rfl⟩ := (hA'.vec v).1 (Finset.mem_coe.2 hv)
  have e1 : A = (Wn χ m C (b.1 - LL + 1)).image fun a => cl χ st m a (y a) := Finset.coe_injective (by rw [Finset.coe_image]; exact A_img hM χ hst hA _)
  have e2 : ∑ a ∈ A, gV χ st m (A : Set Cl) a (cl χ st m b (y' b)) • yv a = ∑ a ∈ Wn χ m C (b.1 - LL + 1), G a b • (y a : B → ℝ) := by
    conv_lhs => rw [show ∑ a ∈ A, gV χ st m (A : Set Cl) a (cl χ st m b (y' b)) • yv a = ∑ a ∈ (Wn χ m C (b.1 - LL + 1)).image (fun a => cl χ st m a (y a)), gV χ st m (A : Set Cl) a (cl χ st m b (y' b)) • yv a from by rw [← e1]]
    rw [Finset.sum_image fun a ha a' ha' h => cl_win hM χ hst (Finset.mem_coe.1 ha) (Finset.mem_coe.1 ha') h]
    exact Finset.sum_congr rfl fun a ha => by rw [yv_cl χ he, gV_eq hM χ hm hst hA hG hA'.clu.1.pl hb ha]
  rw [e2, yv_cl χ he, h9 b hb, Finsupp.coe_finsetSum]
  exact Finset.sum_congr rfl fun a _ => (Finsupp.coe_smul _ _).symm

end Wall

end GLU

namespace GLU

open Topology Filter

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC TUBE FLATCHARTS

open EVEN (rc TK)

section CH

variable {B ι : Type} [Fintype B] [Fintype ι]

/-- the complex coordinates for a real basis -/
noncomputable def cH (Y : Module.Basis ι ℝ (B → ℝ)) : (B → ℂ) ≃ₜ (ι → ℂ) where
  toFun w a := (Y.equivFun (Rp w) a : ℂ) + Complex.I * (Y.equivFun (Ip w) a : ℂ)
  invFun q := rc (∑ a, (q a).re • Y a) + Complex.I • rc (∑ a, (q a).im • Y a)
  left_inv w := by
    have h1 : ∀ u : B → ℝ, ∑ a, Y.equivFun u a • Y a = u := fun u => Y.sum_equivFun u
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_mul_re, Complex.I_mul_im, neg_zero, add_zero, zero_add, h1]
    exact (ri_eq w).symm
  right_inv q := by
    have r1 : Rp (rc (∑ a, (q a).re • Y a) + Complex.I • rc (∑ a, (q a).im • Y a)) = ∑ a, (q a).re • Y a := by rw [Rp_add, Rp_smul, Rp_rc, Rp_rc, Ip_rc]; simp
    have r2 : Ip (rc (∑ a, (q a).re • Y a) + Complex.I • rc (∑ a, (q a).im • Y a)) = ∑ a, (q a).im • Y a := by rw [Ip_add, Ip_smul, Rp_rc, Ip_rc, Ip_rc]; simp
    have h1 : ∀ p : ι → ℝ, Y.equivFun (∑ a, p a • Y a) = p := fun p => by rw [← Y.equivFun_symm_apply, LinearEquiv.apply_symm_apply]
    funext a
    dsimp only
    rw [r1, r2, h1, h1, mul_comm]; exact Complex.re_add_im (q a)
  continuous_toFun := by
    have h : Continuous Y.equivFun := Y.equivFun.toLinearMap.continuous_of_finiteDimensional
    refine continuous_pi fun a => ((Complex.continuous_ofReal.comp ((continuous_apply a).comp (h.comp Rp_cont)))).add (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply a).comp (h.comp Ip_cont))))
  continuous_invFun := by
    have h1 : Continuous fun q : ι → ℂ => ∑ a, (q a).re • Y a := continuous_finsetSum _ fun a _ => (Complex.continuous_re.comp (continuous_apply a)).smul continuous_const
    have h2 : Continuous fun q : ι → ℂ => ∑ a, (q a).im • Y a := continuous_finsetSum _ fun a _ => (Complex.continuous_im.comp (continuous_apply a)).smul continuous_const
    exact (rc_cont.comp h1).add ((rc_cont.comp h2).const_smul Complex.I)

theorem cH_apply (Y : Module.Basis ι ℝ (B → ℝ)) (w : B → ℂ) (a : ι) : cH Y w a = (Y.equivFun (Rp w) a : ℂ) + Complex.I * (Y.equivFun (Ip w) a : ℂ) := rfl

theorem cH_re (Y : Module.Basis ι ℝ (B → ℝ)) (w : B → ℂ) (a : ι) : (cH Y w a).re = Y.equivFun (Rp w) a := by rw [cH_apply]; simp

theorem cH_im (Y : Module.Basis ι ℝ (B → ℝ)) (w : B → ℂ) (a : ι) : (cH Y w a).im = Y.equivFun (Ip w) a := by rw [cH_apply]; simp

end CH

section Dev

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

/-- **the developing map** `D z = ∑_v (ψ_v(z) + i φ_v(z)) y_v` of the fan -/
noncomputable def DD (χ : Bicolouring cs) (st : B → B) (m : ℕ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : B → ℂ :=
  fun j => ((∑ᶠ v, psiV χ st m z v * yv v j : ℝ) : ℂ) + Complex.I * ((∑ᶠ v, phiV χ st m z v * yv v j : ℝ) : ℂ)

theorem Rp_DD (z : V × V) : Rp (DD χ st m z) = fun j => ∑ᶠ v, psiV χ st m z v * yv v j := by funext j; simp [Rp, DD]

theorem Ip_DD (z : V × V) : Ip (DD χ st m z) = fun j => ∑ᶠ v, phiV χ st m z v * yv v j := by funext j; simp [Ip, DD]

theorem fsum_y {p : Cl → ℝ} {S : Finset Cl} (h : ∀ v, v ∉ S → p v = 0) : (fun j => ∑ᶠ v, p v * yv v j) = ∑ v ∈ S, p v • yv v := by
  funext j
  rw [Finset.sum_apply, finsum_eq_sum_of_support_subset _ fun v hv => Finset.mem_coe.2 (by by_contra h'; exact hv (by show p v * _ = 0; rw [h v h', zero_mul]))]
  rfl

theorem Rp_at {z : V × V} {A : Finset Cl} (h : ∀ v, v ∉ A → psiV χ st m z v = 0) : Rp (DD χ st m z) = ∑ v ∈ A, psiV χ st m z v • yv v := by rw [Rp_DD, fsum_y h]

theorem Ip_at {z : V × V} {A : Finset Cl} (h : ∀ v, v ∉ A → phiV χ st m z v = 0) : Ip (DD χ st m z) = ∑ v ∈ A, phiV χ st m z v • yv v := by rw [Ip_DD, fsum_y h]

theorem ext_ri {w w' : B → ℂ} (h1 : Rp w = Rp w') (h2 : Ip w = Ip w') : w = w' := by rw [ri_eq w, ri_eq w', h1, h2]

include hM hst hm2 in
theorem DD_cont : Continuous (DD χ st m) := by
  obtain ⟨k1, k2, k3, -⟩ := crd_all hM χ hm2 hst
  have e1 : ∀ z j, ∑ᶠ v, psiV χ st m z v * yv v j = ∑ v ∈ (MP hM χ hm2 hst).V, psiV χ st m z v * yv v j := fun z j => by
    obtain ⟨A, A', h, -, -, h1, h2, -⟩ := k3 z
    exact fsum_V hM χ hm2 hst ((MP hM χ hm2 hst).lkF h).1 fun i hi => by rw [h1 i hi, zero_mul]
  have e2 : ∀ z j, ∑ᶠ v, phiV χ st m z v * yv v j = ∑ v ∈ (MP hM χ hm2 hst).V, phiV χ st m z v * yv v j := fun z j => by
    obtain ⟨A, A', h, -, -, h1, h2, -⟩ := k3 z
    exact fsum_V hM χ hm2 hst ((MP hM χ hm2 hst).lkF h).2 fun i hi => by rw [h2 i hi, zero_mul]
  refine continuous_pi fun j => ?_
  unfold DD
  simp only [e1, e2]
  refine (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun v _ => (k1 v).mul continuous_const)).add (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun v _ => (k2 v).mul continuous_const)))

include hM hst hm2 in
/-- **`D = ∑_a Q^A_a y_a` on the star of `A`** -/
theorem DD_St (he : Even m) {A : Finset Cl} {z : V × V} (hz : z ∈ Stc χ st m A) :
    Rp (DD χ st m z) = ∑ a ∈ A, (QU χ st m A z a).re • yv a ∧ Ip (DD χ st m z) = ∑ a ∈ A, (QU χ st m A z a).im • yv a := by
  obtain ⟨A', hl, hz⟩ := hz
  obtain ⟨-, -, F, -⟩ := flat2 hM χ hm2 hst
  obtain ⟨h1, h2, -, h4, -⟩ := F A A' hl z hz
  have r1 : ∀ a ∈ A, (QU χ st m A z a).re = psiV χ st m z a := fun a _ => by unfold QU; simp
  have r2 : ∀ a ∈ A, (QU χ st m A z a).im = ∑ b ∈ A', gV χ st m (A : Set Cl) a b * phiV χ st m z b := fun a ha => by
    rw [h4 a ha]
    have : (∑ b ∈ A', (gV χ st m (A : Set Cl) a b : ℂ) * phiV χ st m z b) = ((∑ b ∈ A', gV χ st m (A : Set Cl) a b * phiV χ st m z b : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; simp
  constructor
  · rw [Rp_at χ h1]; exact Finset.sum_congr rfl fun a ha => by rw [r1 a ha]
  · rw [Ip_at χ h2]
    calc ∑ b ∈ A', phiV χ st m z b • yv b = ∑ b ∈ A', ∑ a ∈ A, (gV χ st m (A : Set Cl) a b * phiV χ st m z b) • yv a :=
          Finset.sum_congr rfl fun b hb => by rw [← gV_vec hM χ hm2 hst he hl hb, Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [smul_smul, mul_comm]
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a ha => by rw [r2 a ha, Finset.sum_smul]

include hM hst hm2 in
/-- `D = ∑_b Q_(A')_b y_b` on the second star -/
theorem DD_Sd (he : Even m) {A' : Finset Cl} {z : V × V} (hz : z ∈ Std χ st m A') :
    Rp (DD χ st m z) = ∑ b ∈ A', (QL χ st m A' z b).re • yv b ∧ Ip (DD χ st m z) = ∑ b ∈ A', (QL χ st m A' z b).im • yv b := by
  obtain ⟨A, hl, hz⟩ := hz
  obtain ⟨-, -, F, -⟩ := flat2 hM χ hm2 hst
  obtain ⟨h1, h2, -, -, -, h6⟩ := F A A' hl z hz
  have r1 : ∀ a ∈ A, psiV χ st m z a = ∑ b ∈ A', gV χ st m (A : Set Cl) a b * (QL χ st m A' z b).re := fun a ha => by
    have := congrArg Complex.re (h6 a ha)
    rw [Complex.re_sum] at this
    simp only [Complex.re_ofReal_mul] at this
    rw [← this]; unfold QU; simp
  constructor
  · rw [Rp_at χ h1]
    calc ∑ a ∈ A, psiV χ st m z a • yv a = ∑ a ∈ A, ∑ b ∈ A', (gV χ st m (A : Set Cl) a b * (QL χ st m A' z b).re) • yv a :=
          Finset.sum_congr rfl fun a ha => by rw [r1 a ha, Finset.sum_smul]
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b hb => by rw [← gV_vec hM χ hm2 hst he hl hb, Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [smul_smul, mul_comm]
  · rw [Ip_at χ h2]; exact Finset.sum_congr rfl fun b hb => by congr 1; unfold QL; simp

include hM hst hm2 in
/-- the coordinates of `D` in the basis of a facet -/
theorem DD_cH (he : Even m) {A : Finset Cl} {Y : Module.Basis A ℝ (B → ℝ)} (hY : ∀ a : A, Y a = yv a.1) {z : V × V} (hz : z ∈ Stc χ st m A) (a : A) : cH Y (DD χ st m z) a = QU χ st m A z a := by
  obtain ⟨h1, h2⟩ := DD_St hM χ hm2 hst he hz
  have h3 : ∀ p : Cl → ℝ, Y.equivFun (∑ a ∈ A, p a • yv a) = fun a : A => p a := fun p => by
    have : ∑ a ∈ A, p a • yv a = ∑ a : A, (fun a : A => p a) a • Y a := by
      rw [← Finset.sum_coe_sort A]; exact Finset.sum_congr rfl fun a _ => by rw [hY]
    rw [this, ← Y.equivFun_symm_apply, LinearEquiv.apply_symm_apply]
  apply Complex.ext
  · rw [cH_re, h1, h3]
  · rw [cH_im, h2, h3]

include hM hst hm2 in
/-- the inverse of `D` on a star -/
theorem chartD (he : Even m) {A : Finset Cl} (hA : (A : Set Cl) ∈ Fcs χ st m) {Y : Module.Basis A ℝ (B → ℝ)} (hY : ∀ a : A, Y a = yv a.1) :
    ∃ i : {w : B → ℂ // ∀ a, 0 ≤ Y.equivFun (Rp w) a} → V × V, Continuous i ∧ (∀ w, i w ∈ Stc χ st m A ∧ DD χ st m (i w) = w.1) ∧ ∀ z ∈ Stc χ st m A, ∃ h, i ⟨DD χ st m z, h⟩ = z := by
  obtain ⟨-, -, -, F, -⟩ := flat2 hM χ hm2 hst
  obtain ⟨e, he'⟩ := F A hA
  have key : ∀ z : Stc χ st m A, (e z).1 = cH Y (DD χ st m z) := fun z => funext fun a => by rw [he' z a, DD_cH hM χ hm2 hst he hY z.2 a]
  let k : {w : B → ℂ // ∀ a, 0 ≤ Y.equivFun (Rp w) a} → {q : A → ℂ | ∀ a, 0 ≤ (q a).re} := fun w => ⟨cH Y w.1, fun a => by rw [cH_re]; exact w.2 a⟩
  have hk : Continuous k := Continuous.subtype_mk ((cH Y).continuous.comp continuous_subtype_val) _
  refine ⟨fun w => (e.symm (k w)).1, continuous_subtype_val.comp (e.symm.continuous.comp hk), fun w => ⟨(e.symm (k w)).2, ?_⟩, fun z hz => ?_⟩
  · apply (cH Y).injective
    rw [← key, Homeomorph.apply_symm_apply]
  · have h0 : ∀ a, 0 ≤ Y.equivFun (Rp (DD χ st m z)) a := fun a => by rw [← cH_re, ← congrFun (key ⟨z, hz⟩) a]; exact (e ⟨z, hz⟩).2 a
    refine ⟨h0, ?_⟩
    have : k ⟨DD χ st m z, h0⟩ = e ⟨z, hz⟩ := Subtype.ext (key ⟨z, hz⟩).symm
    show (e.symm (k ⟨DD χ st m z, h0⟩)).1 = z
    rw [this, Homeomorph.symm_apply_apply]

/-- `S` and `T` are at `z`, `T` is the next facet after `S` at a vertex `v` with `ψ_v(z) = 0` and `Im Q^S(z)_v ≤ 0` -/
def WS (χ : Bicolouring cs) (st : B → B) (m : ℕ) (z : (B →₀ ℝ) × (B →₀ ℝ)) (S T : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) : Prop :=
  z ∈ Stc χ st m S ∧ z ∈ Stc χ st m T ∧ ∃ v v' c, WallF χ st m (S : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (T : Set (Set ((ℤ × B) × (B →₀ ℝ)))) v v' c ∧ psiV χ st m z v = 0 ∧ (QU χ st m S z v).im ≤ 0

include hM hst hm2 in
/-- two facets at `z` are joined by walls at `z` -/
theorem chain_ws {z : V × V} {A A₁ : Finset Cl} (h : z ∈ Stc χ st m A) (h' : z ∈ Stc χ st m A₁) : Relation.ReflTransGen (fun S T => WS χ st m z S T ∨ WS χ st m z T S) A A₁ := by
  obtain ⟨-, F2, F3, -⟩ := flat3 hM χ hm2 hst
  refine Relation.ReflTransGen.mono (fun S T hST => ?_) _ _ (F3 z A A₁ h h')
  obtain ⟨C, y, f, a₀, q₀, c, g, hc, rfl⟩ := hST
  obtain ⟨-, k2, -, k4, -⟩ := F2 z S C y f a₀ q₀ c g hc
  obtain ⟨g1, g2, g3, g4, g5⟩ := hc
  rcases g5 with ⟨g5, g6⟩ | ⟨g5, g6⟩
  · right
    obtain ⟨c', hw⟩ := chg_prev hM χ hm2 hst g1 g2 g5
    refine ⟨k2, g3, _, _, c', hw, ?_, by rw [k4, Complex.neg_im]; linarith⟩
    have := congrArg Complex.re k4
    have r : ∀ (S : Finset Cl) (a : Cl), (QU χ st m S z a).re = psiV χ st m z a := fun S a => by unfold QU; simp
    rw [Complex.neg_re, r, r, g4, neg_zero] at this
    exact this
  · left
    obtain ⟨c', hw⟩ := chg_next hM χ hm2 hst g1 g2 g5
    exact ⟨g3, k2, _, _, c', hw, g4, g6⟩

include hM hst hm2 in
theorem Stc_closed (A : Finset Cl) : IsClosed (Stc χ st m A) := by
  classical
  obtain ⟨k1, k2, -⟩ := crd_all hM χ hm2 hst
  have e : Stc χ st m A = ⋃ A' ∈ (Fs χ st m).filter fun A' => LK χ st m A A', ((⋂ i, ⋂ (_ : i ∉ A), {z | psiV χ st m z i = 0}) ∩ ⋂ i, ⋂ (_ : i ∉ A'), {z | phiV χ st m z i = 0}) := by
    rw [Stc_eq hM χ hm2 hst]
    ext z
    simp only [Set.mem_iUnion, Finset.mem_filter, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨A', h1, h2, h3⟩; exact ⟨A', ⟨((MP hM χ hm2 hst).lkF h1).2, h1⟩, h2, h3⟩
    · rintro ⟨A', ⟨-, h1⟩, h2, h3⟩; exact ⟨A', h1, h2, h3⟩
  rw [e]
  refine isClosed_biUnion_finset fun A' _ => IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (k1 i) continuous_const
  · exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (k2 i) continuous_const

include hM hst hm2 in
theorem Stc_cover (z : V × V) : ∃ A : Finset Cl, (A : Set Cl) ∈ Fcs χ st m ∧ z ∈ Stc χ st m A := by
  obtain ⟨A, A', h⟩ := (MP hM χ hm2 hst).at_ex z
  exact ⟨A, h.1.1, by rw [Stc_eq hM χ hm2 hst]; exact ⟨A', h⟩⟩

theorem Stc_fcs {A : Finset Cl} {z : V × V} (h : z ∈ Stc χ st m A) : (A : Set Cl) ∈ Fcs χ st m := by obtain ⟨A', h, -⟩ := h; exact h.1

include hM hst hm2 in
/-- the points in the inner part of a star are dense -/
theorem inner_dense (z : V × V) : ∃ (A : Finset Cl) (g : ℝ → V × V), Continuous g ∧ g 0 = z ∧ ∀ ε : ℝ, 0 < ε → g ε ∈ Stc χ st m A ∧ ∀ a ∈ A, 0 < psiV χ st m (g ε) a := by
  obtain ⟨A, A', h⟩ := (MP hM χ hm2 hst).at_ex z
  have h3 := h.eq
  refine ⟨A, fun ε => z + ε • ∑ a ∈ A, rv χ m false a, continuous_const.add (continuous_id.smul continuous_const), by simp, fun ε hε => ?_⟩
  obtain ⟨u1, u2⟩ := (MP hM χ hm2 hst).uni h.1 (fun i => psiV χ st m z i + if i ∈ A then ε else 0) (fun i => phiV χ st m z i)
    (fun i => add_nonneg ((MP hM χ hm2 hst).psi0 z i) (by split_ifs <;> linarith)) (fun i => (MP hM χ hm2 hst).phi0 z i) (fun i hi => by rw [ite_eq_right hi, add_zero]; exact h.2.1 i hi) h.2.2
    (z + ε • ∑ a ∈ A, rv χ m false a) (by
      conv_lhs => rw [h3]
      rw [add_right_comm]
      congr 1
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left ha, add_smul]; rfl)
  refine ⟨?_, fun a ha => ?_⟩
  · rw [Stc_eq hM χ hm2 hst]
    exact ⟨A', h.1, fun i hi => by rw [u1]; show psiV χ st m z i + (if i ∈ A then ε else 0) = 0; rw [ite_eq_right hi, add_zero]; exact h.2.1 i hi, fun i hi => by rw [u2]; exact h.2.2 i hi⟩
  · show 0 < (MP hM χ hm2 hst).psi _ a
    rw [u1]; show 0 < psiV χ st m z a + (if a ∈ A then ε else 0); rw [ite_eq_left ha]
    exact add_pos_of_nonneg_of_pos ((MP hM χ hm2 hst).psi0 z a) hε

include hM hst hm2 in
/-- **`D` is a homeomorphism near each point off the mirrors** -/
theorem DD_loc (he : Even m) {z₀ : V × V} (hz : ¬ OnMir cs z₀) : (∃ U ∈ 𝓝 z₀, Set.InjOn (DD χ st m) U) ∧ ∀ U ∈ 𝓝 z₀, DD χ st m '' U ∈ 𝓝 (DD χ st m z₀) := by
  have hm : 1 ≤ m := by omega
  obtain ⟨As, hAs, hzs⟩ := Stc_cover hM χ hm2 hst z₀
  obtain ⟨Y, hY⟩ := yv_basis hM χ hm2 hst he hAs
  obtain ⟨-, F⟩ := flat4 hM χ hm2 hst hz
  obtain ⟨T, -, e, h0, -, -, -, -, -, huq⟩ := F As hzs
  have ev : ∀ᶠ z in 𝓝 z₀, cH Y (DD χ st m z) = e z := by
    refine huq (fun z => cH Y (DD χ st m z)) (Eventually.of_forall fun z h a => DD_cH hM χ hm2 hst he hY h a) fun A hA => ?_
    refine ⟨fun a' a => if h : a' ∈ As then Y.equivFun (yv a) ⟨a', h⟩ else 0, Eventually.of_forall fun z hz a' => ?_⟩
    obtain ⟨h1, h2⟩ := DD_St hM χ hm2 hst he hz
    have h3 : ∀ p : Cl → ℝ, Y.equivFun (∑ a ∈ A, p a • yv a) a' = ∑ a ∈ A, p a * Y.equivFun (yv a) a' := fun p => by
      rw [map_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun a _ => by rw [map_smul]; rfl
    rw [cH_apply, h1, h2, h3, h3]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dite_eq_left a'.2]
    conv_rhs => rw [← Complex.re_add_im (QU χ st m A z a)]
    ring
  obtain ⟨U0, hU0, hU0'⟩ : ∃ U0 ∈ 𝓝 z₀, U0 ⊆ e.source ∧ ∀ z ∈ U0, cH Y (DD χ st m z) = e z := ⟨_, inter_mem (e.open_source.mem_nhds h0) ev, Set.inter_subset_left, fun z hz => hz.2⟩
  refine ⟨⟨U0, hU0, fun a ha b hb h => e.injOn (hU0'.1 ha) (hU0'.1 hb) (by rw [← hU0'.2 a ha, ← hU0'.2 b hb, h])⟩, fun U hU => ?_⟩
  have h1 : e '' (U ∩ U0) ∈ 𝓝 (e z₀) := by
    rw [← e.map_nhds_eq h0]; exact image_mem_map (inter_mem hU hU0)
  rw [← hU0'.2 z₀ (mem_of_mem_nhds hU0)] at h1
  have h2 := (cH Y).continuous.continuousAt.preimage_mem_nhds h1
  filter_upwards [h2] with w hw
  obtain ⟨z, ⟨hz1, hz2⟩, h3⟩ := hw
  exact ⟨z, hz1, (cH Y).injective (by rw [hU0'.2 z hz2]; exact h3)⟩

include hM hst hm2 in
theorem DD_W (he : Even m) (w : W) (z : V × V) : DD χ st m (FUSSRAY.wL cs w z) = EVEN.wC cs w (DD χ st m z) := by
  have hm : 1 ≤ m := by omega
  obtain ⟨A, hA, hz⟩ := Stc_cover hM χ hm2 hst z
  obtain ⟨F, -⟩ := flat5 hM χ hm2 hst
  obtain ⟨h1, h2⟩ := F w z A hz
  obtain ⟨a1, a2⟩ := DD_St hM χ hm2 hst he hz
  obtain ⟨b1, b2⟩ := DD_St hM χ hm2 hst he h1
  obtain ⟨C, y, f, hF⟩ := fcs_ex hM χ hm hst hA
  have ey : ∀ a ∈ A, ∃ u : V, yv a = (u : B → ℝ) ∧ yv (Wa cs w a) = (ρ cs w u : B → ℝ) := fun a ha => by
    obtain ⟨x, hx, rfl⟩ := (hF.vec a).1 (Finset.mem_coe.2 ha)
    exact ⟨y x, yv_cl χ he _ _, by rw [Wa_cl, yv_cl χ he]⟩
  choose! u hu1 hu2 using ey
  have sm : ∀ q : ℂ → ℝ, ∑ a ∈ img (Wa cs w) A, q (QU χ st m (img (Wa cs w) A) (FUSSRAY.wL cs w z) a) • yv a = ((ρ cs w (∑ a ∈ A, q (QU χ st m A z a) • u a) : V) : B → ℝ) := fun q => by
    rw [img_eq]
    rw [Finset.sum_image fun a _ b _ h => Wa_inj w h, map_sum, Finsupp.coe_finsetSum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← img_eq, h2 a ha, hu2 a ha, map_smul, Finsupp.coe_smul]
  have sm' : ∀ q : ℂ → ℝ, ∑ a ∈ A, q (QU χ st m A z a) • yv a = ((∑ a ∈ A, q (QU χ st m A z a) • u a : V) : B → ℝ) := fun q => by
    rw [Finsupp.coe_finsetSum]
    exact Finset.sum_congr rfl fun a ha => by rw [hu1 a ha, Finsupp.coe_smul]
  have ew : ∀ w' : B → ℂ, EVEN.wC cs w w' = CLHREAL.wC cs w w' := fun w' => by
    unfold EVEN.wC CLHREAL.wC
    rw [sum_apply]; rfl
  have k1 := b1.trans (sm Complex.re)
  have k2 := b2.trans (sm Complex.im)
  have k3 := a1.trans (sm' Complex.re)
  have k4 := a2.trans (sm' Complex.im)
  rw [ri_eq (DD χ st m (FUSSRAY.wL cs w z)), ri_eq (DD χ st m z), k1, k2, k3, k4, ew, map_add, map_smul]
  exact (congrArg₂ (fun a b => a + Complex.I • b) (CLHREAL.wC_cv cs w _) (CLHREAL.wC_cv cs w _)).symm

include hM hst hm2 in
theorem DD_cj (he : Even m) (z : V × V) : DD χ st m (cjL B z) = fun j => (starRingEnd ℂ) (DD χ st m z j) := by
  have hm : 1 ≤ m := by omega
  obtain ⟨A, hA, hz⟩ := Stc_cover hM χ hm2 hst z
  obtain ⟨-, -, -, F⟩ := flat5 hM χ hm2 hst
  obtain ⟨h1, h2⟩ := F z A hz
  obtain ⟨a1, a2⟩ := DD_St hM χ hm2 hst he hz
  obtain ⟨b1, b2⟩ := DD_St hM χ hm2 hst he h1
  have ey : ∀ a ∈ A, yv (S1 a) = yv a := fun a ha => by
    obtain ⟨x, g, -, rfl⟩ := fcs_vtx χ hA (Finset.mem_coe.2 ha)
    rw [S1_cl, yv_cl χ he, yv_cl χ he]
  have sm : ∀ q : ℂ → ℝ, ∑ a ∈ img S1 A, q (QU χ st m (img S1 A) (cjL B z) a) • yv a = ∑ a ∈ A, q ((starRingEnd ℂ) (QU χ st m A z a)) • yv a := fun q => by
    rw [img_eq]
    rw [Finset.sum_image fun a ha b hb h => by have := congrArg S1 h; rwa [S1_S1 χ (fcs_vtx χ hA ha), S1_S1 χ (fcs_vtx χ hA hb)] at this]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← img_eq, h2 a ha, ey a ha]
  refine ext_ri ?_ ?_
  · refine (b1.trans (sm Complex.re)).trans ?_
    have : Rp (fun j => (starRingEnd ℂ) (DD χ st m z j)) = Rp (DD χ st m z) := by funext j; simp [Rp]
    rw [this, a1]; exact Finset.sum_congr rfl fun a _ => by rw [Complex.conj_re]
  · refine (b2.trans (sm Complex.im)).trans ?_
    have : Ip (fun j => (starRingEnd ℂ) (DD χ st m z j)) = -Ip (DD χ st m z) := by funext j; simp [Ip]
    rw [this, a2, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ => by rw [Complex.conj_im, neg_smul]

include hM hst hm2 in
theorem DD_ze (he : Even m) (z : V × V) : DD χ st m (ze χ m z) = Complex.I • DD χ st m z := by
  have hm : 1 ≤ m := by omega
  obtain ⟨A₀, A, h⟩ := (MP hM χ hm2 hst).at_ex z
  have hz : z ∈ Std χ st m A := by rw [Std_eq hM χ hm2 hst]; exact ⟨A₀, (PM.At_dual _).2 h⟩
  have hA : (A : Set Cl) ∈ Fcs χ st m := h.1.2.1
  obtain ⟨-, -, F, -⟩ := flat5 hM χ hm2 hst
  obtain ⟨h1, h2⟩ := F z A hz
  obtain ⟨a1, a2⟩ := DD_Sd hM χ hm2 hst he hz
  obtain ⟨b1, b2⟩ := DD_St hM χ hm2 hst he h1
  have ey : ∀ a ∈ A, yv (Rm χ st a) = -yv a := fun a ha => by
    obtain ⟨x, g, -, rfl⟩ := fcs_vtx χ hA (Finset.mem_coe.2 ha)
    obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := (unitProof_VIII11M cs hM χ m hm2).2 st hst
    rw [(h9.1 _ _).1, yv_cl χ he, yv_cl χ he, Finsupp.coe_neg]
  have sm : ∀ q : ℂ → ℝ, ∑ a ∈ img (Rm χ st) A, q (QU χ st m (img (Rm χ st) A) (ze χ m z) a) • yv a = ∑ a ∈ A, (-q (-Complex.I * QL χ st m A z a)) • yv a := fun q => by
    rw [img_eq]
    rw [Finset.sum_image fun a ha b hb h => Rm_inj hM χ hst (fcs_vtx χ hA ha) (fcs_vtx χ hA hb) h]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← img_eq, h2 a ha, ey a ha, smul_neg, neg_smul]
  refine ext_ri ?_ ?_
  · refine (b1.trans (sm Complex.re)).trans ?_
    rw [Rp_smul, Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_sub, a2, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [← neg_smul]; congr 1; simp
  · refine (b2.trans (sm Complex.im)).trans ?_
    rw [Ip_smul, Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_add, a1]
    exact Finset.sum_congr rfl fun a _ => by congr 1; simp

include hM hst hm2 in
/-- the path from `z` to `ζ z` for a point `z` with `φ(z) = 0` -/
theorem DD_path {A : Finset Cl} (hA : (A : Set Cl) ∈ Fcs χ st m) {z : V × V} (h1 : ∀ v, v ∉ A → psiV χ st m z v = 0) (h2 : ∀ v, phiV χ st m z v = 0) {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi / 2)) :
    Real.cos t • z + Real.sin t • ze χ m z ∈ Stc χ st m A ∧ DD χ st m (Real.cos t • z + Real.sin t • ze χ m z) = Complex.exp (t * Complex.I) • DD χ st m z := by
  have hl : LK χ st m A A := (MP hM χ hm2 hst).self ((mem_Fs hM χ (by omega) hst).2 hA)
  have hz : (MP hM χ hm2 hst).At z A A := ⟨hl, h1, fun v _ => h2 v⟩
  have hc : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
  have e0 : z = ∑ a ∈ A, psiV χ st m z a • rv χ m false a := by
    have : z = ∑ a ∈ A, psiV χ st m z a • rv χ m false a + ∑ b ∈ A, phiV χ st m z b • rv χ m true b := hz.eq
    have k0 : ∑ b ∈ A, phiV χ st m z b • rv χ m true b = 0 := Finset.sum_eq_zero fun b _ => by rw [h2, zero_smul]
    rwa [k0, add_zero] at this
  have e1 : ze χ m z = ∑ a ∈ A, psiV χ st m z a • rv χ m true a := by
    conv_lhs => rw [e0]
    rw [map_sum]
    obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := (unitProof_VIII11M cs hM χ m hm2).2 st hst
    obtain ⟨-, -, -, -, -, -, h10, -⟩ := h9
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, (h10 a (fcs_vtx χ hA ha)).1]
  obtain ⟨u1, u2⟩ := (MP hM χ hm2 hst).uni hl (fun i => Real.cos t * psiV χ st m z i) (fun i => Real.sin t * psiV χ st m z i) (fun i => mul_nonneg hc ((MP hM χ hm2 hst).psi0 z i))
    (fun i => mul_nonneg hs ((MP hM χ hm2 hst).psi0 z i)) (fun i hi => by rw [h1 i hi, mul_zero]) (fun i hi => by rw [h1 i hi, mul_zero]) (Real.cos t • z + Real.sin t • ze χ m z) (by
      conv_lhs => rw [e1]
      conv_lhs => enter [1, 2]; rw [e0]
      rw [Finset.smul_sum, Finset.smul_sum]
      simp only [smul_smul]; rfl)
  have u1' : ∀ i, psiV χ st m (Real.cos t • z + Real.sin t • ze χ m z) i = Real.cos t * psiV χ st m z i := fun i => congrFun u1 i
  have u2' : ∀ i, phiV χ st m (Real.cos t • z + Real.sin t • ze χ m z) i = Real.sin t * psiV χ st m z i := fun i => congrFun u2 i
  have o1 : ∀ i, i ∉ A → psiV χ st m (Real.cos t • z + Real.sin t • ze χ m z) i = 0 := fun i hi => by rw [u1', h1 i hi, mul_zero]
  have o2 : ∀ i, i ∉ A → phiV χ st m (Real.cos t • z + Real.sin t • ze χ m z) i = 0 := fun i hi => by rw [u2', h1 i hi, mul_zero]
  refine ⟨by rw [Stc_eq hM χ hm2 hst]; exact ⟨A, hl, o1, o2⟩, ?_⟩
  have er : (Complex.exp (t * Complex.I)).re = Real.cos t := Complex.exp_ofReal_mul_I_re t
  have ei : (Complex.exp (t * Complex.I)).im = Real.sin t := Complex.exp_ofReal_mul_I_im t
  have i0 : Ip (DD χ st m z) = 0 := by rw [Ip_at χ (A := A) fun v _ => h2 v]; exact Finset.sum_eq_zero fun a _ => by rw [h2, zero_smul]
  refine ext_ri ?_ ?_
  · rw [Rp_smul, i0, smul_zero, sub_zero, er, Rp_at χ o1, Rp_at χ h1, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [u1', smul_smul]
  · rw [Ip_smul, i0, smul_zero, zero_add, ei, Ip_at χ o2, Rp_at χ h1, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [u2', smul_smul]

end Dev

end GLU

namespace GLU

open Topology Filter

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC TUBE FLATCHARTS

open EVEN (rc TK IsQ Rg Xr IsCell Kc Cn Fc Half CELLS CHAMBER FACECELL Cham)

section Reg

open F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ}

theorem wC_eq (w : W) (z : B → ℂ) : EVEN.wC cs w z = CLHREAL.wC cs w z := by
  unfold EVEN.wC CLHREAL.wC
  rw [sum_apply]; rfl

theorem Rg_iff (e : VC cs) : vc cs e ∈ Rg cs ↔ e ∈ Reg cs := LINEZ.regC_iff cs e

theorem Rg_open : IsOpen (Rg cs) := by
  have e : Rg cs = ⋂ u : Lbl cs, {z | IsNonneg u.1 → pr M u.1 z ≠ 0} := by ext z; simp [EVEN.Rg]
  rw [e]
  refine isOpen_iInter_of_finite fun u => ?_
  by_cases hu : IsNonneg u.1
  · simp only [hu, true_implies]; exact isOpen_ne_fun (pr M u.1).continuous continuous_const
  · simp only [hu, false_implies]; exact isOpen_univ

theorem Rg_smul {c : ℂ} (hc : c ≠ 0) {z : B → ℂ} (hz : z ∈ Rg cs) : c • z ∈ Rg cs := fun u hu => by
  rw [map_smul, smul_eq_mul]; exact mul_ne_zero hc (hz u hu)

theorem Rg_W (w : W) {z : B → ℂ} (hz : z ∈ Rg cs) : CLHREAL.wC cs w z ∈ Rg cs := by
  obtain ⟨e, rfl⟩ := (vcH cs).surjective z
  rw [vcH_apply] at hz ⊢
  rw [CLHREAL.wC_vc, Rg_iff]; exact reg_smul cs w ((Rg_iff e).1 hz)

/-- complex conjugation on `V_ℂ` -/
def cjC (z : B → ℂ) : B → ℂ := fun j => (starRingEnd ℂ) (z j)

theorem cjC_cont : Continuous (cjC : (B → ℂ) → B → ℂ) := continuous_pi fun j => Complex.continuous_conj.comp (continuous_apply j)

theorem cjC_cjC (z : B → ℂ) : cjC (cjC z) = z := by funext j; simp [cjC]

theorem pr_cjC (u : B →₀ ℝ) (z : B → ℂ) : pr M u (cjC z) = (starRingEnd ℂ) (pr M u z) := by
  unfold CLFOLDOPP.pr; rw [sum_apply, sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [cjC]

theorem Rg_cj {z : B → ℂ} (hz : z ∈ Rg cs) : cjC z ∈ Rg cs := fun u hu => by
  rw [pr_cjC]; exact fun h => hz u hu ((map_eq_zero _).1 h)

theorem Q_cont (hQ : IsQ cs χ m Q) : Continuous Q := continuous_iff_continuousAt.2 fun z => (hQ.ana z).continuousAt

theorem Q_inj (hQ : IsQ cs χ m Q) : ∀ z ∈ Rg cs, ∃ N ∈ 𝓝 z, Set.InjOn Q N := fun z hz => by
  obtain ⟨e, he⟩ := (hQ.inv z).2 hz
  have h : HasStrictFDerivAt Q (e : (B → ℂ) →L[ℂ] B → ℂ) z := by rw [he]; exact (hQ.ana z).hasStrictFDerivAt
  exact ⟨_, (h.toOpenPartialHomeomorph Q).open_source.mem_nhds h.mem_toOpenPartialHomeomorph_source, (h.toOpenPartialHomeomorph Q).injOn⟩

theorem deg_ne : EVEN.deg χ m ≠ 0 := by unfold EVEN.deg; omega

theorem Q_zero (hQ : IsQ cs χ m Q) {z : B → ℂ} (h : Q z = 0) : z = 0 := by
  obtain ⟨δ, hδ, h1⟩ := hQ.grow
  have h2 := h1 z
  rw [h, norm_zero] at h2
  by_contra hz
  exact absurd h2 (not_le.2 (mul_pos hδ (pow_pos (norm_pos_iff.2 hz) _)))

theorem cell_sub {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) : Z ⊆ Xr cs Q := by obtain ⟨z, -, rfl⟩ := hZ; exact connectedComponentIn_subset _ _

theorem cell_ext {Z S : Set (B → ℂ)} (hZ : IsCell cs Q Z) (hS : IsPreconnected S) (hSX : S ⊆ Xr cs Q) {y : B → ℂ} (h1 : y ∈ S) (h2 : y ∈ Z) : S ⊆ Z := by
  obtain ⟨z, hz, rfl⟩ := hZ
  rw [connectedComponentIn_eq h2]; exact hS.subset_connectedComponentIn h1 hSX

theorem cell_con {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) : IsPreconnected Z := by obtain ⟨z, -, rfl⟩ := hZ; exact isPreconnected_connectedComponentIn

theorem cell_eq {Z Z' : Set (B → ℂ)} (hZ : IsCell cs Q Z) (hZ' : IsCell cs Q Z') {y : B → ℂ} (h1 : y ∈ Z) (h2 : y ∈ Z') : Z = Z' :=
  (cell_ext hZ' (cell_con hZ) (cell_sub hZ) h1 h2).antisymm (cell_ext hZ (cell_con hZ') (cell_sub hZ') h2 h1)

theorem cell_smul (hQ : IsQ cs χ m Q) {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) {r : ℝ} (hr : 0 < r) {z : B → ℂ} (hz : z ∈ Z) : (r : ℂ) • z ∈ Z := by
  have hc : Continuous fun t : ℝ => (t : ℂ) • z := by fun_prop
  have h := cell_ext hZ ((convex_Ioi (0 : ℝ)).isPreconnected.image _ hc.continuousOn) (by
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < t from ht).ne'
    obtain ⟨h1, h2⟩ := cell_sub hZ hz
    refine ⟨Rg_smul ht0 h1, fun i => ?_⟩
    show (Q ((t : ℂ) • z) i).im = 0
    rw [hQ.hom, ← Complex.ofReal_pow, Pi.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, h2 i, mul_zero]) (y := z) ⟨1, Set.mem_Ioi.2 one_pos, by simp⟩ hz
  exact h ⟨r, hr, rfl⟩

theorem cell_img {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) (T : (B → ℂ) ≃ₜ (B → ℂ)) (hT : T '' Xr cs Q = Xr cs Q) : IsCell cs Q (T '' Z) := by
  obtain ⟨z, hz, rfl⟩ := hZ
  exact ⟨T z, hT ▸ ⟨z, hz, rfl⟩, by rw [T.image_connectedComponentIn hz, hT]⟩

theorem Kc_ex {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) {z : B → ℂ} (hz : z ∈ Z) : ∃ v ∈ Kc Q Z, Q z = rc v := by
  have h : Q z = rc (Rp (Q z)) := by
    funext i; exact Complex.ext rfl ((cell_sub hZ hz).2 i)
  exact ⟨_, ⟨z, hz, h⟩, h⟩

/-- the section over the cone of a cell -/
theorem sec_ex (hC : CELLS cs Q) {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) :
    ∃ G, Sec (Rg cs) Q (Kc Q Z) G ∧ (∀ z ∈ Z, G (Q z) = z) ∧ ∀ v ∈ frontier (Kc Q Z), G (rc v) ∉ Rg cs := by
  obtain ⟨h1, h2, h3, h4, -, G, g1, g2, g3, g4⟩ := hC Z hZ
  exact ⟨G, ⟨h1, h2, h3, h4, g1, fun w hw => (g2 w hw).1, fun w hw => (g2 w hw).2.1, fun w hw => (g2 w hw).2.2⟩, g3, g4⟩

theorem sec_hom (hQ : IsQ cs χ m Q) {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) {G : (B → ℂ) → B → ℂ} (S : Sec (Rg cs) Q (Kc Q Z) G) (h : ∀ z ∈ Z, G (Q z) = z) {r : ℝ} (hr : 0 < r) :
    ∀ w ∈ closure (TK (Kc Q Z)), G (((r ^ EVEN.deg χ m : ℝ) : ℂ) • w) = (r : ℂ) • G w := by
  obtain ⟨v, z, hz, hv⟩ := S.n
  refine S.hom (Q_inj hQ) hQ.hom hr (v := v) ⟨z, hz, hv⟩ ?_
  rw [← hv, h z hz, Complex.ofReal_pow, ← hQ.hom, h _ (cell_smul hQ hZ hr hz)]

/-- **the section under a symmetry** `T` of the cells, `Q T = U Q` -/
theorem sec_sym (hQ : IsQ cs χ m Q) {Z Z' : Set (B → ℂ)} (hZ : IsCell cs Q Z) {G G' : (B → ℂ) → B → ℂ} (S : Sec (Rg cs) Q (Kc Q Z) G) (S' : Sec (Rg cs) Q (Kc Q Z') G') (h : ∀ z ∈ Z, G (Q z) = z)
    (h' : ∀ z ∈ Z', G' (Q z) = z) {T U U' : (B → ℂ) → B → ℂ} (hT : Continuous T) (hU' : Continuous U') (hTZ : Z' = T '' Z) (hq : ∀ z, Q (T z) = U (Q z)) (u1 : ∀ w, U' (U w) = w) (u2 : ∀ w, U (U' w) = w)
    (hR : ∀ w, Rp (U' w) = Rp (U' (rc (Rp w)))) : ∀ w ∈ closure (TK (Kc Q Z')), G' w = T (G (U' w)) := by
  have m1 : ∀ v ∈ Kc Q Z', ∃ v₁ ∈ Kc Q Z, U' (rc v) = rc v₁ := by
    rintro v ⟨z', hz', hv⟩
    rw [hTZ] at hz'
    obtain ⟨z, hz, rfl⟩ := hz'
    obtain ⟨v₁, h1, h2⟩ := Kc_ex hZ hz
    exact ⟨v₁, h1, by rw [← hv, hq, u1, h2]⟩
  have m2 : Set.MapsTo U' (TK (Kc Q Z')) (TK (Kc Q Z)) := fun w hw => by
    obtain ⟨v₁, h1, h2⟩ := m1 _ hw
    rw [mem_TK, hR]
    show Rp (U' (rc (Rp w))) ∈ _
    rw [show U' (rc (Rp w)) = rc v₁ from h2, Rp_rc]; exact h1
  obtain ⟨v', z', hz', hv'⟩ := S'.n
  have hz'' := hz'
  rw [hTZ] at hz''
  obtain ⟨z, hz, rfl⟩ := hz''
  refine S'.uniq (Q_inj hQ) (hT.comp_continuousOn (S.ct.comp hU'.continuousOn (m2.closure hU'))) (fun w hw => ?_) (w₀ := rc v') (by rw [mem_TK, Rp_rc]; exact ⟨_, hz', hv'⟩) ?_
  · show Q (T (G (U' w))) = w
    rw [hq, S.q _ (m2 hw), u2]
  · show G' (rc v') = T (G (U' (rc v')))
    rw [← hv', h' _ hz', hq, u1, h z hz]

end Reg

section Cone

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

theorem eqF {ι : Type} [Fintype ι] (Y : Module.Basis ι ℝ (B → ℝ)) (p : ι → ℝ) : Y.equivFun (∑ a, p a • Y a) = p := by
  rw [← Y.equivFun_symm_apply, LinearEquiv.apply_symm_apply]

theorem cl_pos {ι : Type} [Fintype ι] (Y : Module.Basis ι ℝ (B → ℝ)) : closure {u | ∀ a, 0 < Y.equivFun u a} = {u | ∀ a, 0 ≤ Y.equivFun u a} := by
  let e : (B → ℝ) ≃L[ℝ] (ι → ℝ) := Y.equivFun.toContinuousLinearEquiv
  have h1 : {u | ∀ a, 0 < Y.equivFun u a} = e.toHomeomorph ⁻¹' Set.univ.pi fun _ => Set.Ioi 0 := by ext u; simp [Set.mem_pi, e]
  have h2 : {u | ∀ a, 0 ≤ Y.equivFun u a} = e.toHomeomorph ⁻¹' Set.univ.pi fun _ => Set.Ici 0 := by ext u; exact ⟨fun h a _ => h a, fun h a => h a trivial⟩
  rw [h1, h2, ← Homeomorph.preimage_closure, closure_pi_set]
  simp only [closure_Ioi]

theorem cof {A : Finset Cl} {Y : Module.Basis A ℝ (B → ℝ)} (hY : ∀ a : A, Y a = yv a.1) (p : Cl → ℝ) : Y.equivFun (∑ a ∈ A, p a • yv a) = fun a : A => p a := by
  have : ∑ a ∈ A, p a • yv a = ∑ a : A, (fun a : A => p a) a • Y a := by
    rw [← Finset.sum_coe_sort A]; exact Finset.sum_congr rfl fun a _ => by rw [hY]
  rw [this, eqF]

theorem coe_ex {A : Finset Cl} {Y : Module.Basis A ℝ (B → ℝ)} (hY : ∀ a : A, Y a = yv a.1) (u : B → ℝ) : ∃ p : Cl → ℝ, u = ∑ a ∈ A, p a • yv a := by
  refine ⟨fun e => if h : e ∈ A then Y.equivFun u ⟨e, h⟩ else 0, ?_⟩
  conv_lhs => rw [← Y.sum_equivFun u]
  rw [← Finset.sum_coe_sort A]
  exact Finset.sum_congr rfl fun a _ => by dsimp only; rw [dite_eq_left a.2, hY]

include hM hst in
/-- the cone of FACECELL is the open cone of the basis -/
theorem cone_eq {A : Finset Cl} {Y : Module.Basis A ℝ (B → ℝ)} (he : Even m) (hY : ∀ a : A, Y a = yv a.1) {C : Set (ℤ × B)} {y : ℤ × B → V} {f : ℤ → W} (hA : Fct χ st m C y f (A : Set Cl)) {x : B → ℤ × B} (hx : Enu χ st m C x) :
    ∃ e : B ≃ A, (∀ i, (e i).1 = cl χ st m (x i) (y (x i))) ∧ (∀ i, Y (e i) = (y (x i) : B → ℝ)) ∧ ∀ c : B → ℝ, (fun j => ∑ i, c i * y (x i) j) = ∑ a, c (e.symm a) • Y a := by
  have hr := vert_rng hM χ hst hA hx
  have hi := vert_inj hM χ hst hA hx
  let e : B ≃ A := Equiv.ofBijective (fun i => ⟨cl χ st m (x i) (y (x i)), Finset.mem_coe.1 (by rw [hr]; exact ⟨i, rfl⟩)⟩)
    ⟨fun i j h => hi (congrArg Subtype.val h), fun a => by
      have := Finset.mem_coe.2 a.2
      rw [hr] at this
      obtain ⟨i, h⟩ := this; exact ⟨i, Subtype.ext h⟩⟩
  have h1 : ∀ i, (e i).1 = cl χ st m (x i) (y (x i)) := fun i => rfl
  have h2 : ∀ i, Y (e i) = (y (x i) : B → ℝ) := fun i => by rw [hY, h1, yv_cl χ he]
  refine ⟨e, h1, h2, fun c => ?_⟩
  rw [← Equiv.sum_comp e]
  funext j
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [Equiv.symm_apply_apply, h2]; rfl

/-- **the data of the cells**: a cell and a section for each facet -/
structure CD (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Q : (B → ℂ) → B → ℂ) (cel : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Set (B → ℂ)) (Gs : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → (B → ℂ) → B → ℂ) : Prop where
  cell : ∀ A : Finset Cl, (A : Set Cl) ∈ Fcs χ st m → IsCell cs Q (cel A)
  sec : ∀ A : Finset Cl, (A : Set Cl) ∈ Fcs χ st m → Sec (Rg cs) Q (Kc Q (cel A)) (Gs A)
  li : ∀ A : Finset Cl, (A : Set Cl) ∈ Fcs χ st m → ∀ z ∈ cel A, Gs A (Q z) = z
  fr : ∀ A : Finset Cl, (A : Set Cl) ∈ Fcs χ st m → ∀ v ∈ frontier (Kc Q (cel A)), Gs A (rc v) ∉ Rg cs
  inj : ∀ A A' : Finset Cl, (A : Set Cl) ∈ Fcs χ st m → (A' : Set Cl) ∈ Fcs χ st m → cel A = cel A' → A = A'
  surj : ∀ Z, IsCell cs Q Z → ∃ A : Finset Cl, (A : Set Cl) ∈ Fcs χ st m ∧ cel A = Z
  cone : ∀ A : Finset Cl, (A : Set Cl) ∈ Fcs χ st m → ∀ Y : Module.Basis A ℝ (B → ℝ), (∀ a : A, Y a = yv a.1) → Kc Q (cel A) = {u | ∀ a, 0 < Y.equivFun u a}
  ray : ∀ A : Finset Cl, (A : Set Cl) ∈ Fcs χ st m → ∀ v ∈ Vtx χ st m, EVEN.r1 cs χ m v ∈ closure (cel A) ↔ v ∈ A
  half : ∀ A A' : Finset Cl, (A : Set Cl) ∈ Fcs χ st m → ∀ (v v' : Cl) (c : Cl → ℝ), WallF χ st m (A : Set Cl) (A' : Set Cl) v v' c → ∀ Y : Module.Basis A ℝ (B → ℝ), (∀ a : A, Y a = yv a.1) →
    ∀ η : B → ℝ, (∀ a : A, a.1 = v → Y.equivFun η a = 0) → (∀ a : A, a.1 ≠ v → 0 < Y.equivFun η a) → Half cs Q (cel A) (cel A') η (yv v)

include hM hst hm2 in
theorem cd_ex (he : Even m) {Q : (B → ℂ) → B → ℂ} (hC : CELLS cs Q) (hF : FACECELL cs χ st m Q) : ∃ cel Gs, CD cs χ st m Q cel Gs := by
  have hm : 1 ≤ m := by omega
  obtain ⟨cel, h1, h2, h3, -, h5⟩ := hF
  have c1 : ∀ A : Finset Cl, (A : Set Cl) ∈ Fcs χ st m → IsCell cs Q (cel A) := fun A hA => h1.mapsTo hA
  have h6 : ∀ A : Finset Cl, ∃ G, (A : Set Cl) ∈ Fcs χ st m → Sec (Rg cs) Q (Kc Q (cel A)) G ∧ (∀ z ∈ cel A, G (Q z) = z) ∧ ∀ v ∈ frontier (Kc Q (cel A)), G (rc v) ∉ Rg cs := fun A => by
    by_cases hA : (A : Set Cl) ∈ Fcs χ st m
    · obtain ⟨G, hG⟩ := sec_ex hC (c1 A hA); exact ⟨G, fun _ => hG⟩
    · exact ⟨id, fun h => absurd h hA⟩
  choose Gs hG using h6
  obtain ⟨F1, -⟩ := flat1 hM χ hm2 hst
  refine ⟨fun A => cel A, Gs, c1, fun A hA => (hG A hA).1, fun A hA => (hG A hA).2.1, fun A hA => (hG A hA).2.2, fun A A' hA hA' h => Finset.coe_injective (h1.injOn hA hA' h), fun Z hZ => ?_, fun A hA Y hY => ?_, fun A hA => h3 A hA, fun A A' hA v v' c hw Y hY η e1 e2 => ?_⟩
  · obtain ⟨A, hA, rfl⟩ := h1.surjOn hZ
    exact ⟨(F1 A hA).1.toFinset, by rw [Set.Finite.coe_toFinset]; exact hA, by rw [Set.Finite.coe_toFinset]⟩
  · obtain ⟨C, y, f, hf⟩ := fcs_ex hM χ hm hst hA
    obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hf.clu
    obtain ⟨e, -, -, k3⟩ := cone_eq hM χ hst he hY hf hx
    rw [h2 C y f A x hf hx]
    ext u; constructor
    · rintro ⟨c, hc, rfl⟩ a
      rw [k3, eqF]; exact hc _
    · intro hu
      refine ⟨fun i => Y.equivFun u (e i), fun i => hu _, ?_⟩
      rw [k3]; simp only [Equiv.apply_symm_apply]; exact (Y.sum_equivFun u).symm
  · obtain ⟨C, y, f, hf⟩ := fcs_ex hM χ hm hst hA
    obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hf.clu
    obtain ⟨e, k1, k2, k3⟩ := cone_eq hM χ hst he hY hf hx
    have hv := (wall1 hM χ hm hst hw).1
    obtain ⟨k, hk⟩ := enu_vtx hM χ hst hf hx hv
    rw [hk] at hw
    have := h5 C y f A x hf hx k A' v' c hw η ⟨fun i => Y.equivFun η (e i), fun i hi => e2 _ fun h => hi (e.injective (Subtype.ext (h.trans (hk.trans (k1 k).symm)))), e1 _ ((k1 k).trans hk.symm), by
      rw [k3]; simp only [Equiv.apply_symm_apply]; exact (Y.sum_equivFun η).symm⟩
    rw [hk, yv_cl χ he]; exact this

end Cone

end GLU

namespace GLU

open Topology Filter

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC TUBE FLATCHARTS

open EVEN (rc TK IsQ Rg Xr IsCell Kc Cn Fc Half CELLS CHAMBER FACECELL Cham)

section Wal

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

/-- the coordinates after a wall -/
theorem cof_wall {A A' : Finset Cl} {Y' : Module.Basis A' ℝ (B → ℝ)} (hY' : ∀ a : A', Y' a = yv a.1) {v v' : Cl} (h1 : v' ∈ A') (h2 : A.erase v = A'.erase v') (q : Cl → ℝ) (s : ℝ) (a : A') :
    Y'.equivFun (∑ e ∈ A.erase v, q e • yv e + s • yv v') a = if a.1 = v' then s else q a.1 := by
  have e : ∑ e ∈ A.erase v, q e • yv e + s • yv v' = ∑ e ∈ A', (if e = v' then s else q e) • yv e := by
    rw [h2, ← Finset.sum_erase_add A' _ h1, ite_eq_left rfl]
    congr 1
    exact Finset.sum_congr rfl fun e he => by rw [ite_eq_right (Finset.ne_of_mem_erase he)]
  rw [e, cof hY']

theorem cof_same {A : Finset Cl} {Y : Module.Basis A ℝ (B → ℝ)} (hY : ∀ a : A, Y a = yv a.1) {v : Cl} (h1 : v ∈ A) (q : Cl → ℝ) (s : ℝ) (a : A) :
    Y.equivFun (∑ e ∈ A.erase v, q e • yv e + s • yv v) a = if a.1 = v then s else q a.1 := cof_wall hY h1 rfl q s a

variable {Q : (B → ℂ) → B → ℂ} {cel : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Set (B → ℂ)} {Gs : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → (B → ℂ) → B → ℂ}

theorem Kc_cl (H : CD cs χ st m Q cel Gs) {A : Finset Cl} (hA : (A : Set Cl) ∈ Fcs χ st m) {Y : Module.Basis A ℝ (B → ℝ)} (hY : ∀ a : A, Y a = yv a.1) : closure (Kc Q (cel A)) = {u | ∀ a, 0 ≤ Y.equivFun u a} := by
  rw [H.cone A hA Y hY, cl_pos]

include hM hst hm2 in
/-- **the sections of two neighbouring facets are equal over the wall** -/
theorem wall_G (he : Even m) (hQ : IsQ cs χ m Q) (H : CD cs χ st m Q cel Gs) {A A' : Finset Cl} (hA : (A : Set Cl) ∈ Fcs χ st m) (hA' : (A' : Set Cl) ∈ Fcs χ st m) {v v' : Cl} {c : Cl → ℝ}
    (hw : WallF χ st m (A : Set Cl) (A' : Set Cl) v v' c) {Y : Module.Basis A ℝ (B → ℝ)} (hY : ∀ a : A, Y a = yv a.1) (hv : v ∈ A) {w : B → ℂ} (h1 : Y.equivFun (Rp w) ⟨v, hv⟩ = 0) (h2 : ∀ a, 0 ≤ Y.equivFun (Rp w) a)
    (h3 : Y.equivFun (Ip w) ⟨v, hv⟩ ≤ 0) : Gs A w = Gs A' w := by
  have hm : 1 ≤ m := by omega
  obtain ⟨Y', hY'⟩ := yv_basis hM χ hm2 hst he hA'
  obtain ⟨w1, w2, w3, w4, w5⟩ := wall1 hM χ hm hst hw
  rw [Finset.mem_coe] at w2
  have er : A.erase v = A'.erase v' := by
    ext e; rw [Finset.mem_erase, Finset.mem_erase, and_comm, and_comm (a := e ≠ v')]; exact w5 e
  obtain ⟨vec, cn⟩ := wall_vec hM χ hm hst he hw
  have S := H.sec A hA
  have S' := H.sec A' hA'
  let I := {a : A // a ≠ ⟨v, hv⟩}
  have ev : ∀ (a : A), a.1 = v ↔ a = ⟨v, hv⟩ := fun a => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have dec : ∀ u : B → ℝ, Y.equivFun u ⟨v, hv⟩ = 0 → (∀ i : I, 0 < Y.equivFun u i.1) → u ∈ closure (Kc Q (cel A)) ∧ u ∈ closure (Kc Q (cel A')) := fun u u1 u2 => by
    constructor
    · rw [Kc_cl χ H hA hY]
      intro a
      by_cases h : a = ⟨v, hv⟩
      · rw [h, u1]
      · exact (u2 ⟨a, h⟩).le
    · rw [Kc_cl χ H hA' hY']
      obtain ⟨p, rfl⟩ := coe_ex hY u
      have k := cof hY p
      rw [k] at u1
      have u3 : ∑ a ∈ A, p a • yv a = ∑ e ∈ A.erase v, p e • yv e + (0 : ℝ) • yv v' := by
        rw [← Finset.sum_erase_add A _ hv, show p v = 0 from u1, zero_smul, zero_smul]
      intro a
      rw [u3, cof_wall hY' w2 er]
      split_ifs with h
      · exact le_rfl
      · have m1 : a.1 ∈ A.erase v := by rw [er]; exact Finset.mem_erase.2 ⟨h, a.2⟩
        have := u2 ⟨⟨a.1, Finset.mem_of_mem_erase m1⟩, fun h' => Finset.ne_of_mem_erase m1 (congrArg Subtype.val h')⟩
        rw [k] at this; exact this.le
  let η : B → ℝ := ∑ e ∈ A.erase v, (1 : ℝ) • yv e
  have hη : ∀ a : A, Y.equivFun η a = if a.1 = v then 0 else 1 := fun a => by
    have := cof_same hY hv (fun _ => 1) 0 a
    rwa [zero_smul, add_zero] at this
  obtain ⟨a₀, l, ha₀, hl, hl2⟩ := H.half A A' hA v v' c hw Y hY η (fun a h => by rw [hη, ite_eq_left h]) (fun a h => by rw [hη, ite_eq_right h]; exact one_pos)
  have c0 : 0 ≤ ∑ e ∈ A.erase v, c e := Finset.sum_nonneg cn
  obtain ⟨a, a1, a2, a3⟩ : ∃ a : ℝ, 0 < a ∧ a < a₀ ∧ a * (1 + ∑ e ∈ A.erase v, c e) ≤ 1 := by
    refine ⟨min (a₀ / 2) (1 / (1 + ∑ e ∈ A.erase v, c e)), lt_min (by linarith) (by positivity), (min_le_left _ _).trans_lt (by linarith), ?_⟩
    calc _ ≤ 1 / (1 + ∑ e ∈ A.erase v, c e) * (1 + ∑ e ∈ A.erase v, c e) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      _ = 1 := by field_simp
  obtain ⟨b1, b2, b3⟩ := hl2 a ⟨a1, a2⟩
  have hla : ContinuousOn (l a) (Set.Icc 0 Real.pi) := by
    have k1 : Continuous fun θ : ℝ => (a, θ) := by fun_prop
    exact ContinuousOn.comp (g := fun p : ℝ × ℝ => l p.1 p.2) (f := fun θ : ℝ => (a, θ)) hl k1.continuousOn fun θ hθ => ⟨⟨a1, a2⟩, hθ⟩
  have hb := half_base S S' (Q_cont hQ) (Q_inj hQ) (η := η) (y := yv v) a1 (fun s hs => by
      rw [H.cone A hA Y hY]
      intro b
      rw [cof_same hY hv]
      split_ifs; exacts [hs.1, one_pos]) (fun s hs => by
      rw [H.cone A' hA' Y' hY']
      intro b
      have e1 : η - s • yv v = ∑ e ∈ A.erase v, (1 - s * c e) • yv e + s • yv v' := by
        rw [vec, smul_sub, Finset.smul_sum]
        simp only [sub_smul, Finset.sum_sub_distrib, smul_smul]
        show ∑ e ∈ A.erase v, (1 : ℝ) • yv e - _ = _
        abel
      rw [e1, cof_wall hY' w2 er]
      split_ifs with h
      · exact hs.1
      · have m1 : b.1 ∈ A.erase v := by rw [er]; exact Finset.mem_erase.2 ⟨h, b.2⟩
        have m2 := Finset.single_le_sum cn m1
        have m3 := cn _ m1
        have m4 : s * c b.1 ≤ a * ∑ e ∈ A.erase v, c e := mul_le_mul hs.2 m2 m3 a1.le
        nlinarith) (l := l a) hla b3 (H.li A hA _ b1) (H.li A' hA' _ b2)
  have cη := dec η (by rw [hη, ite_eq_left rfl]) fun i => by rw [hη, ite_eq_right (fun h => i.2 ((ev _).1 h))]; exact one_pos
  refine wall_eq S S' (Q_cont hQ) (Q_inj hQ) (I := I) (Y.coord ⟨v, hv⟩) (fun i => Y.coord i.1) (y := yv v) ?_ dec (fun q hq => ?_) w h1 (fun i => h2 i.1) h3
  · have : Y.coord ⟨v, hv⟩ (Y ⟨v, hv⟩) = 1 := by rw [Module.Basis.coord_apply, Y.repr_self, Finsupp.single_eq_same]
    rwa [hY] at this
  · obtain ⟨s, s1, s2, s3⟩ := base_all S S' (fun r hr z hz => Rg_smul (by exact_mod_cast hr.ne') hz) (deg_ne (χ := χ) (m := m)) (fun r hr => sec_hom hQ (H.cell A hA) S (H.li A hA) hr)
      (fun r hr => sec_hom hQ (H.cell A' hA') S' (H.li A' hA') hr) a1 cη.1 cη.2 hb.1 hb.2 hq
    have e1 : ∀ b : A, Y.coord b (s • η) = s * if b.1 = v then 0 else 1 := fun b => by rw [map_smul, smul_eq_mul]; congr 1; exact hη b
    exact ⟨s • η, by rw [e1, ite_eq_left rfl, mul_zero], fun i => by rw [e1, ite_eq_right (fun h => i.2 ((ev _).1 h)), mul_one]; exact s1, s2, s3⟩

theorem QU_re (A : Finset Cl) (z : V × V) (a : Cl) : (QU χ st m A z a).re = psiV χ st m z a := by unfold QU; simp

include hM hst hm2 in
/-- two sections at a point of two stars -/
theorem ws_eq (he : Even m) (hQ : IsQ cs χ m Q) (H : CD cs χ st m Q cel Gs) {z : V × V} {S T : Finset Cl} (h : WS χ st m z S T) : Gs S (DD χ st m z) = Gs T (DD χ st m z) := by
  have hm : 1 ≤ m := by omega
  obtain ⟨h1, h2, v, v', c, hw, h3, h4⟩ := h
  have hv := Finset.mem_coe.1 (wall1 hM χ hm hst hw).1
  obtain ⟨Y, hY⟩ := yv_basis hM χ hm2 hst he (Stc_fcs χ h1)
  refine wall_G hM χ hm2 hst he hQ H (Stc_fcs χ h1) (Stc_fcs χ h2) hw hY hv ?_ (fun a => ?_) ?_
  · rw [← cH_re, DD_cH hM χ hm2 hst he hY h1, QU_re]; exact h3
  · rw [← cH_re, DD_cH hM χ hm2 hst he hY h1, QU_re]; exact (MP hM χ hm2 hst).psi0 z a
  · rw [← cH_im, DD_cH hM χ hm2 hst he hY h1]; exact h4

include hM hst hm2 in
/-- **the map `Psi`**: `Psi = G_A D` on the star of each facet `A` -/
theorem psi_ex (he : Even m) (hQ : IsQ cs χ m Q) (H : CD cs χ st m Q cel Gs) : ∃ P : V × V → B → ℂ, ∀ A z, z ∈ Stc χ st m A → P z = Gs A (DD χ st m z) := by
  choose ch h1 h2 using Stc_cover hM χ hm2 hst
  refine ⟨fun z => Gs (ch z) (DD χ st m z), fun A z hz => ?_⟩
  have := chain_ws hM χ hm2 hst (h2 z) hz
  show Gs (ch z) _ = _
  induction this with
  | refl => rfl
  | tail _ h ih =>
    rw [ih (by rcases h with h | h; exacts [h.1, h.2.1])]
    rcases h with h | h
    · exact ws_eq hM χ hm2 hst he hQ H h
    · exact (ws_eq hM χ hm2 hst he hQ H h).symm

end Wal

end GLU

namespace GLU

open Topology Filter

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC TUBE FLATCHARTS

open EVEN (rc TK IsQ Rg Xr IsCell Kc Cn Fc Half CELLS CHAMBER FACECELL Cham)

section Prp

variable {B : Type} [Fintype B]

/-- a homogeneous map without zeros off `0` has a lower bound -/
theorem low_bd {D : (B → ℂ) → B → ℂ} (hD : Continuous D) (h1 : ∀ r : ℝ, 0 ≤ r → ∀ x, D ((r : ℂ) • x) = (r : ℂ) • D x) (h0 : ∀ x, D x = 0 → x = 0) : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ * ‖x‖ ≤ ‖D x‖ := by
  have key : ∀ x : B → ℂ, x ≠ 0 → ((‖x‖⁻¹ : ℝ) : ℂ) • x ∈ Metric.sphere (0 : B → ℂ) 1 := fun x hx => by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  by_cases hs : (Metric.sphere (0 : B → ℂ) 1).Nonempty
  · obtain ⟨x₁, hx₁, hm⟩ := (isCompact_sphere (0 : B → ℂ) 1).exists_isMinOn hs hD.norm.continuousOn
    have hx0 : x₁ ≠ 0 := by rintro rfl; simp at hx₁
    refine ⟨‖D x₁‖, norm_pos_iff.2 fun h => hx0 (h0 _ h), fun x => ?_⟩
    by_cases hx : x = 0
    · rw [hx, norm_zero, mul_zero]; exact norm_nonneg _
    · have h2 : ‖D x₁‖ ≤ ‖D (((‖x‖⁻¹ : ℝ) : ℂ) • x)‖ := hm (key x hx)
      rw [h1 _ (inv_nonneg.2 (norm_nonneg _)), norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))] at h2
      have h3 := norm_pos_iff.2 hx
      calc ‖D x₁‖ * ‖x‖ ≤ ‖x‖⁻¹ * ‖D x‖ * ‖x‖ := mul_le_mul_of_nonneg_right h2 h3.le
        _ = ‖D x‖ := by field_simp
  · refine ⟨1, one_pos, fun x => ?_⟩
    have hx : x = 0 := by by_contra hx; exact hs ⟨_, key x hx⟩
    rw [hx, norm_zero, mul_zero]; exact norm_nonneg _

theorem closed_of {D P Q : (B → ℂ) → B → ℂ} (hD : Continuous D) (h1 : ∀ r : ℝ, 0 ≤ r → ∀ x, D ((r : ℂ) • x) = (r : ℂ) • D x) (h0 : ∀ x, D x = 0 → x = 0) (hP : Continuous P) (hQ : Continuous Q) (h : ∀ x, Q (P x) = D x) : IsClosedMap P := by
  obtain ⟨δ, hδ, hb⟩ := low_bd hD h1 h0
  refine (isProperMap_iff_isCompact_preimage.2 ⟨hP, fun K hK => ?_⟩).isClosedMap
  obtain ⟨R, hR⟩ := (hK.image hQ).isBounded.exists_norm_le
  refine (isCompact_closedBall (0 : B → ℂ) (R / δ)).of_isClosed_subset (hK.isClosed.preimage hP) fun x hx => ?_
  rw [mem_closedBall_zero_iff, le_div_iff₀ hδ, mul_comm]
  exact (hb x).trans (by rw [← h]; exact hR _ ⟨_, hx, rfl⟩)

end Prp

section JJ

variable {B : Type} [Fintype B]

attribute [local instance] vtop vtop_grp vtop_smul vtop_t2

/-- a pair of real vectors as a complex vector -/
noncomputable def JJ : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ (B → ℂ) where
  toFun z j := (z.1 j : ℂ) + (z.2 j : ℂ) * Complex.I
  invFun w := (Finsupp.equivFunOnFinite.symm (Rp w), Finsupp.equivFunOnFinite.symm (Ip w))
  left_inv z := by
    refine Prod.ext (Finsupp.ext fun j => ?_) (Finsupp.ext fun j => ?_)
    · show ((z.1 j : ℂ) + (z.2 j : ℂ) * Complex.I).re = _; simp
    · show ((z.1 j : ℂ) + (z.2 j : ℂ) * Complex.I).im = _; simp
  right_inv w := by funext j; exact Complex.re_add_im (w j)
  continuous_toFun := by
    have h : ∀ j, Continuous fun v : B →₀ ℝ => v j := fun j => (continuous_apply j).comp continuous_induced_dom
    exact continuous_pi fun j => (Complex.continuous_ofReal.comp ((h j).comp continuous_fst)).add ((Complex.continuous_ofReal.comp ((h j).comp continuous_snd)).mul continuous_const)
  continuous_invFun := by
    have h1 : Continuous fun w : B → ℂ => (Finsupp.equivFunOnFinite.symm (Rp w) : B →₀ ℝ) := continuous_induced_rng.2 (by exact Rp_cont)
    have h2 : Continuous fun w : B → ℂ => (Finsupp.equivFunOnFinite.symm (Ip w) : B →₀ ℝ) := continuous_induced_rng.2 (by exact Ip_cont)
    exact h1.prodMk h2

theorem JJ_apply (z : (B →₀ ℝ) × (B →₀ ℝ)) (j : B) : JJ z j = (z.1 j : ℂ) + (z.2 j : ℂ) * Complex.I := rfl

theorem JJ_add (z z' : (B →₀ ℝ) × (B →₀ ℝ)) : JJ (z + z') = JJ z + JJ z' := by
  funext j; rw [Pi.add_apply, JJ_apply, JJ_apply, JJ_apply, Prod.fst_add, Prod.snd_add, Finsupp.add_apply, Finsupp.add_apply]; push_cast; ring

theorem JJ_smul (r : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : JJ (r • z) = (r : ℂ) • JJ z := by
  funext j; rw [Pi.smul_apply, JJ_apply, JJ_apply, Prod.smul_fst, Prod.smul_snd, Finsupp.smul_apply, Finsupp.smul_apply]; push_cast [smul_eq_mul]; ring

theorem JJ_cj (z : (B →₀ ℝ) × (B →₀ ℝ)) : JJ (cjL B z) = cjC (JJ z) := by
  funext j; show ((z.1 j : ℝ) : ℂ) + (((-z.2) j : ℝ) : ℂ) * Complex.I = (starRingEnd ℂ) ((z.1 j : ℂ) + (z.2 j : ℂ) * Complex.I)
  rw [Finsupp.neg_apply]; simp

theorem JJ_rot (θ : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : JJ (ROTCM.rotL B θ z) = Complex.exp (θ * Complex.I) • JJ z := by
  funext j
  rw [ROTCM.rotL_apply, Pi.smul_apply, JJ_apply, JJ_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul]
  linear_combination (-(Real.sin θ : ℂ) * (z.2 j : ℂ)) * Complex.I_sq

end JJ

section Hom

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Q : (B → ℂ) → B → ℂ} {cel : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Set (B → ℂ)} {Gs : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → (B → ℂ) → B → ℂ} {P : (B →₀ ℝ) × (B →₀ ℝ) → B → ℂ}

theorem JJ_vc (z : V × V) : JJ z = CLFOLDOPP.vc cs (CLCHART.toVC cs z) := rfl

theorem JJ_W (w : W) (z : V × V) : JJ (FUSSRAY.wL cs w z) = CLHREAL.wC cs w (JJ z) := by
  rw [JJ_vc (cs := cs), JJ_vc (cs := cs), CLHREAL.wC_vc, CLCHART.smul_toVC]; rfl

theorem r1_eq (v : Cl) : EVEN.r1 cs χ m v = JJ (rv χ m false v) := rfl

include hM hst hm2 in
theorem DD_smul (he : Even m) {r : ℝ} (hr : 0 ≤ r) (z : V × V) : DD χ st m (r • z) = (r : ℂ) • DD χ st m z := by
  obtain ⟨A, hA, hz⟩ := Stc_cover hM χ hm2 hst z
  obtain ⟨-, F, -⟩ := flat5 hM χ hm2 hst
  obtain ⟨h1, h2⟩ := F r hr z A hz
  obtain ⟨a1, a2⟩ := DD_St hM χ hm2 hst he hz
  obtain ⟨b1, b2⟩ := DD_St hM χ hm2 hst he h1
  refine ext_ri ?_ ?_
  · rw [b1, Rp_smul, Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero, a1, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [h2 a ha, Complex.re_ofReal_mul, smul_smul]
  · rw [b2, Ip_smul, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero, a2, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [h2 a ha, Complex.im_ofReal_mul, smul_smul]

include hM hst hm2 in
theorem DD_zero (he : Even m) {z : V × V} (h : DD χ st m z = 0) : z = 0 := by
  obtain ⟨A, hA, hz⟩ := Stc_cover hM χ hm2 hst z
  obtain ⟨Y, hY⟩ := yv_basis hM χ hm2 hst he hA
  obtain ⟨i, -, -, hi⟩ := chartD hM χ hm2 hst he hA hY
  obtain ⟨-, F, -⟩ := flat5 hM χ hm2 hst
  have h1 := (F 0 le_rfl z A hz).1
  have h2 := DD_smul hM χ hm2 hst he le_rfl z
  rw [Complex.ofReal_zero, zero_smul] at h2
  rw [zero_smul] at h1 h2
  obtain ⟨k1, k2⟩ := hi z hz
  obtain ⟨k3, k4⟩ := hi 0 h1
  rw [← k2, ← k4]; congr 1; exact Subtype.ext (h.trans h2.symm)

include hM hst hm2 in
/-- two points of a star with the same `D` are equal -/
theorem DD_inj (he : Even m) {A : Finset Cl} {z z' : V × V} (hz : z ∈ Stc χ st m A) (hz' : z' ∈ Stc χ st m A) (h : DD χ st m z = DD χ st m z') : z = z' := by
  obtain ⟨Y, hY⟩ := yv_basis hM χ hm2 hst he (Stc_fcs χ hz)
  obtain ⟨i, -, -, hi⟩ := chartD hM χ hm2 hst he (Stc_fcs χ hz) hY
  obtain ⟨k1, k2⟩ := hi z hz
  obtain ⟨k3, k4⟩ := hi z' hz'
  rw [← k2, ← k4]; congr 1; exact Subtype.ext h

include hM hst hm2 in
theorem DD_cl (he : Even m) (H : CD cs χ st m Q cel Gs) {A : Finset Cl} {z : V × V} (hz : z ∈ Stc χ st m A) : DD χ st m z ∈ closure (TK (Kc Q (cel A))) := by
  obtain ⟨Y, hY⟩ := yv_basis hM χ hm2 hst he (Stc_fcs χ hz)
  rw [cl_TK]
  show Rp (DD χ st m z) ∈ closure (Kc Q (cel A))
  rw [Kc_cl χ H (Stc_fcs χ hz) hY]
  intro a
  rw [← cH_re, DD_cH hM χ hm2 hst he hY hz, QU_re]; exact (MP hM χ hm2 hst).psi0 z a

include hM hst hm2 in
theorem P_cont (he : Even m) (H : CD cs χ st m Q cel Gs) (hP : ∀ A z, z ∈ Stc χ st m A → P z = Gs A (DD χ st m z)) : Continuous P := by
  have hm : 1 ≤ m := by omega
  refine LocallyFinite.continuous (f := fun A : Fs χ st m => Stc χ st m A.1) (locallyFinite_of_finite _) ?_ (fun A => Stc_closed hM χ hm2 hst A.1) fun A => ?_
  · refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨A, hA, hz⟩ := Stc_cover hM χ hm2 hst z
    exact Set.mem_iUnion.2 ⟨⟨A, (mem_Fs hM χ hm hst).2 hA⟩, hz⟩
  · exact ((H.sec A.1 ((mem_Fs hM χ hm hst).1 A.2)).ct.comp (DD_cont hM χ hm2 hst).continuousOn fun z hz => DD_cl hM χ hm2 hst he H hz).congr fun z hz => hP A.1 z hz

include hM hst hm2 in
theorem QP (he : Even m) (hQ : IsQ cs χ m Q) (H : CD cs χ st m Q cel Gs) (hP : ∀ A z, z ∈ Stc χ st m A → P z = Gs A (DD χ st m z)) (z : V × V) : Q (P z) = DD χ st m z := by
  obtain ⟨A, hA, hz⟩ := Stc_cover hM χ hm2 hst z
  rw [hP A z hz]; exact (H.sec A hA).q' (Q_cont hQ) (DD_cl hM χ hm2 hst he H hz)

theorem cel_sym (H : CD cs χ st m Q cel Gs) (T : (B → ℂ) ≃ₜ (B → ℂ)) (hT : T '' Xr cs Q = Xr cs Q) {τ : Cl → Cl} {A : Finset Cl} (hA : (A : Set Cl) ∈ Fcs χ st m) (hA₁ : (img τ A : Set Cl) ∈ Fcs χ st m)
    (h1 : ∀ v ∈ Vtx χ st m, EVEN.r1 cs χ m (τ v) = T (EVEN.r1 cs χ m v)) (h2 : ∀ v ∈ Vtx χ st m, ∃ u ∈ Vtx χ st m, τ u = v) : cel (img τ A) = T '' cel A := by
  obtain ⟨A₂, hA₂, e⟩ := H.surj _ (cell_img (H.cell A hA) T hT)
  have key : ∀ u ∈ Vtx χ st m, EVEN.r1 cs χ m (τ u) ∈ closure (cel A₂) ↔ u ∈ A := fun u hu => by
    rw [e, h1 u hu, ← T.image_closure, T.injective.mem_set_image]; exact H.ray A hA u hu
  have : A₂ = img τ A := by
    ext v
    rw [img_eq, Finset.mem_image]
    constructor
    · intro hv
      have hv' := fcs_vtx χ hA₂ (Finset.mem_coe.2 hv)
      obtain ⟨u, hu, rfl⟩ := h2 v hv'
      exact ⟨u, (key u hu).1 ((H.ray A₂ hA₂ _ hv').2 hv), rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have hv' : τ u ∈ Vtx χ st m := fcs_vtx χ hA₁ (by rw [img_eq]; exact Finset.mem_coe.2 (Finset.mem_image_of_mem τ hu))
      exact (H.ray A₂ hA₂ _ hv').1 ((key u (fcs_vtx χ hA (Finset.mem_coe.2 hu))).2 hu)
  rw [← this, e]

/-- the action of `w` as a homeomorphism -/
noncomputable def wH (cs : CoxeterSystem M W) (w : W) : (B → ℂ) ≃ₜ (B → ℂ) where
  toFun := CLHREAL.wC cs w
  invFun := CLHREAL.wC cs w⁻¹
  left_inv z := CLHREAL.wC_inv cs w z
  right_inv z := CLHREAL.wC_inv' cs w z
  continuous_toFun := (CLHREAL.wC cs w).continuous
  continuous_invFun := (CLHREAL.wC cs w⁻¹).continuous

/-- the conjugation as a homeomorphism -/
def cH' : (B → ℂ) ≃ₜ (B → ℂ) where
  toFun := cjC
  invFun := cjC
  left_inv := cjC_cjC
  right_inv := cjC_cjC
  continuous_toFun := cjC_cont
  continuous_invFun := cjC_cont

theorem wC_rc (w : W) (v : B → ℝ) : CLHREAL.wC cs w (rc v) = rc (ρ cs w (Finsupp.equivFunOnFinite.symm v)) := CLHREAL.wC_cv cs w (Finsupp.equivFunOnFinite.symm v)

theorem Rp_wC (w : W) (u : B → ℂ) : Rp (CLHREAL.wC cs w u) = Rp (CLHREAL.wC cs w (rc (Rp u))) := by
  conv_lhs => rw [ri_eq u]
  rw [map_add, map_smul, wC_rc, wC_rc, Rp_add, Rp_smul, Rp_rc, Rp_rc, Ip_rc]; simp

theorem Xr_rc {z : B → ℂ} : z ∈ Xr cs Q ↔ z ∈ Rg cs ∧ ∃ v, Q z = rc v := by
  refine and_congr_right fun _ => ⟨fun h => ⟨Rp (Q z), funext fun i => Complex.ext rfl (h i)⟩, ?_⟩
  rintro ⟨v, hv⟩ i; rw [hv]; exact Complex.ofReal_im _

theorem Xr_W (hQ : IsQ cs χ m Q) (w : W) : wH cs w '' Xr cs Q = Xr cs Q := by
  have key : ∀ (w : W) z, z ∈ Xr cs Q → CLHREAL.wC cs w z ∈ Xr cs Q := fun w z hz => by
    obtain ⟨h1, v, h2⟩ := Xr_rc.1 hz
    exact Xr_rc.2 ⟨Rg_W w h1, _, by rw [← wC_eq, hQ.equi, wC_eq, h2, wC_rc]⟩
  refine Set.Subset.antisymm ?_ fun z hz => ⟨_, key w⁻¹ z hz, CLHREAL.wC_inv' cs w z⟩
  rintro _ ⟨z, hz, rfl⟩; exact key w z hz

theorem Xr_cj (hQ : IsQ cs χ m Q) : cH' '' Xr cs Q = Xr cs Q := by
  have key : ∀ z, z ∈ Xr cs Q → cjC z ∈ Xr cs Q := fun z hz => by
    obtain ⟨h1, v, h2⟩ := Xr_rc.1 hz
    refine Xr_rc.2 ⟨Rg_cj h1, v, (hQ.real z).trans ?_⟩
    rw [h2]; funext i; exact Complex.conj_ofReal _
  refine Set.Subset.antisymm ?_ fun z hz => ⟨_, key z hz, cjC_cjC z⟩
  rintro _ ⟨z, hz, rfl⟩; exact key z hz

include hM hst hm2 in
theorem P_W (he : Even m) (hQ : IsQ cs χ m Q) (H : CD cs χ st m Q cel Gs) (hP : ∀ A z, z ∈ Stc χ st m A → P z = Gs A (DD χ st m z)) (w : W) (z : V × V) : P (FUSSRAY.wL cs w z) = CLHREAL.wC cs w (P z) := by
  obtain ⟨A, hA, hz⟩ := Stc_cover hM χ hm2 hst z
  obtain ⟨F, -⟩ := flat5 hM χ hm2 hst
  obtain ⟨h1, -⟩ := F w z A hz
  have hA₁ := Stc_fcs χ h1
  have vW : ∀ (w : W), ∀ v ∈ Vtx χ st m, Wa cs w v ∈ Vtx χ st m := by
    rintro w _ ⟨x, g, hx, rfl⟩; exact ⟨x, w * g, hx, by rw [Wa_cl, F16.Glue.geometricRepresentation_mul_apply]⟩
  have hc := cel_sym χ H (wH cs w) (Xr_W χ hQ w) (τ := Wa cs w) hA hA₁ (fun v hv => by rw [r1_eq, r1_eq, ← W_rv χ w false hv, JJ_W]; rfl) fun v hv => ⟨Wa cs w⁻¹ v, vW _ v hv, Wa_inv w v⟩
  rw [hP _ _ h1, hP _ _ hz, DD_W hM χ hm2 hst he, wC_eq]
  have := sec_sym hQ (H.cell A hA) (H.sec A hA) (H.sec _ hA₁) (H.li A hA) (H.li _ hA₁) (T := CLHREAL.wC cs w) (U := CLHREAL.wC cs w) (U' := CLHREAL.wC cs w⁻¹) (CLHREAL.wC cs w).continuous (CLHREAL.wC cs w⁻¹).continuous hc
    (fun z => by rw [← wC_eq, hQ.equi, wC_eq]) (CLHREAL.wC_inv cs w) (CLHREAL.wC_inv' cs w) (Rp_wC w⁻¹) (CLHREAL.wC cs w (DD χ st m z)) (by
      have := DD_cl hM χ hm2 hst he H h1; rwa [DD_W hM χ hm2 hst he, wC_eq] at this)
  rw [this, CLHREAL.wC_inv]

include hM hst hm2 in
theorem P_cj (he : Even m) (hQ : IsQ cs χ m Q) (H : CD cs χ st m Q cel Gs) (hP : ∀ A z, z ∈ Stc χ st m A → P z = Gs A (DD χ st m z)) (z : V × V) : P (cjL B z) = cjC (P z) := by
  obtain ⟨A, hA, hz⟩ := Stc_cover hM χ hm2 hst z
  obtain ⟨-, -, -, F⟩ := flat5 hM χ hm2 hst
  obtain ⟨h1, -⟩ := F z A hz
  have hA₁ := Stc_fcs χ h1
  have vS : ∀ v ∈ Vtx χ st m, S1 v ∈ Vtx χ st m := by
    rintro _ ⟨x, g, hx, rfl⟩
    exact ⟨br x, g * (χ.prod true)⁻¹, br_pl χ hx, by rw [S1_cl, lv_br hM χ hx, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply]⟩
  have hc := cel_sym χ H cH' (Xr_cj χ hQ) (τ := S1) hA hA₁ (fun v hv => by rw [r1_eq, r1_eq, ← cj_1 χ hv, JJ_cj]; rfl) fun v hv => ⟨S1 v, vS v hv, S1_S1 χ hv⟩
  have e : DD χ st m (cjL B z) = cjC (DD χ st m z) := DD_cj hM χ hm2 hst he z
  rw [hP _ _ h1, hP _ _ hz, e]
  have := sec_sym hQ (H.cell A hA) (H.sec A hA) (H.sec _ hA₁) (H.li A hA) (H.li _ hA₁) (T := cjC) (U := cjC) (U' := cjC) cjC_cont cjC_cont hc
    hQ.real cjC_cjC cjC_cjC (fun w => by funext j; simp [Rp, cjC, rc]) (cjC (DD χ st m z)) (by
      have := DD_cl hM χ hm2 hst he H h1; rwa [e] at this)
  rw [this, cjC_cjC]

end Hom

end GLU

namespace GLU

open Topology Filter

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC TUBE FLATCHARTS

open EVEN (rc TK IsQ Rg Xr IsCell Kc Cn Fc Half CELLS CHAMBER FACECELL Cham)

section Hm

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Q : (B → ℂ) → B → ℂ} {cel : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Set (B → ℂ)} {Gs : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → (B → ℂ) → B → ℂ} {P : (B →₀ ℝ) × (B →₀ ℝ) → B → ℂ}

/-- a point of the complex space is regular if and only if no reflection fixes it -/
theorem Rg_iff' (z : V × V) : JJ z ∈ Rg cs ↔ ¬ OnMir cs z := by
  rw [JJ_vc (cs := cs), Rg_iff]
  have e : ∀ w : W, w • CLCHART.toVC cs z = CLCHART.toVC cs z ↔ FUSSRAY.wL cs w z = z := fun w => by
    rw [CLCHART.smul_toVC]; exact (CLCHART.toVC cs).injective.eq_iff
  constructor
  · rintro h ⟨w, hw, h1⟩
    exact h w hw ((e w).2 ((mir_wL w z).2 h1))
  · intro h w hw h1
    exact h ⟨w, hw, (mir_wL w z).1 ((e w).1 h1)⟩

/-- `Psi(z)` regular gives `z` off the mirrors -/
theorem off_of (hW : ∀ (w : W) z, P (FUSSRAY.wL cs w z) = CLHREAL.wC cs w (P z)) {z : V × V} (h : P z ∈ Rg cs) : ¬ OnMir cs z := by
  rintro ⟨w, hw, h1⟩
  have h2 := hW w z
  rw [(mir_wL w z).2 h1] at h2
  have h3 : ¬ OnMir cs (JJ.symm (P z)) := (Rg_iff' _).1 (by rwa [JJ.apply_symm_apply])
  refine h3 ⟨w, hw, (mir_wL w _).1 (JJ.injective ?_)⟩
  rw [JJ_W, JJ.apply_symm_apply]; exact h2.symm

include hM hst hm2 in
/-- **the fibre over one point of the chamber is one point** -/
theorem base_pt (he : Even m) (hQ : IsQ cs χ m Q) (H : CD cs χ st m Q cel Gs) (hP : ∀ A z, z ∈ Stc χ st m A → P z = Gs A (DD χ st m z)) (hCh : CHAMBER cs χ m Q) :
    ∃ (A₀ : Finset Cl) (z₀ : V × V) (v₀ : B → ℝ), (A₀ : Set Cl) ∈ Fcs χ st m ∧ cel A₀ = Cham M ∧ z₀ ∈ Stc χ st m A₀ ∧ P z₀ ∈ Cham M ∧ DD χ st m z₀ = rc v₀ ∧ ∀ z, P z = P z₀ → z = z₀ := by
  obtain ⟨A₀, hA₀, e₀⟩ := H.surj _ hCh.1
  obtain ⟨v₀, x₀, hx₀, hv₀⟩ := (H.sec A₀ hA₀).n
  obtain ⟨Y, hY⟩ := yv_basis hM χ hm2 hst he hA₀
  obtain ⟨i, -, hi, -⟩ := chartD hM χ hm2 hst he hA₀ hY
  have hv : v₀ ∈ Kc Q (cel A₀) := ⟨x₀, hx₀, hv₀⟩
  obtain ⟨h1, h2⟩ := hi ⟨rc v₀, fun a => by
    rw [Rp_rc]; rw [H.cone A₀ hA₀ Y hY] at hv; exact (hv a).le⟩
  set z₀ := i ⟨rc v₀, _⟩ with hz₀
  have h2' : DD χ st m z₀ = rc v₀ := h2
  have h3 : P z₀ = x₀ := by rw [hP _ _ h1, h2', ← hv₀, H.li A₀ hA₀ _ hx₀]
  refine ⟨A₀, z₀, v₀, hA₀, e₀, h1, by rw [h3, ← e₀]; exact hx₀, h2', fun z hz => ?_⟩
  obtain ⟨A, hA, hzA⟩ := Stc_cover hM χ hm2 hst z
  have k1 : DD χ st m z = rc v₀ := by rw [← QP hM χ hm2 hst he hQ H hP, hz, h3, hv₀]
  have k2 : v₀ ∈ closure (Kc Q (cel A)) := by
    have := DD_cl hM χ hm2 hst he H hzA
    rw [k1, cl_TK] at this
    have : Rp (rc v₀) ∈ closure (Kc Q (cel A)) := this
    rwa [Rp_rc] at this
  have k3 : v₀ ∈ Kc Q (cel A) := by
    by_contra hn
    refine H.fr A hA v₀ ⟨k2, fun h => hn (interior_subset h)⟩ ?_
    rw [← k1, ← hP _ _ hzA, hz, h3]; exact (cell_sub (H.cell A₀ hA₀) hx₀).1
  obtain ⟨x, hx, hxv⟩ := k3
  have k4 : x = x₀ := by rw [← h3, ← hz, hP _ _ hzA, k1, ← hxv, H.li A hA _ hx]
  have k5 : A = A₀ := H.inj A A₀ hA hA₀ (cell_eq (H.cell A hA) (H.cell A₀ hA₀) (k4 ▸ hx) hx₀)
  subst k5
  exact DD_inj hM χ hm2 hst he hzA h1 (k1.trans h2'.symm)

include hM hst hm2 in
/-- **`Psi` is a homeomorphism** -/
theorem P_homeo (he : Even m) (hQ : IsQ cs χ m Q) (H : CD cs χ st m Q cel Gs) (hP : ∀ A z, z ∈ Stc χ st m A → P z = Gs A (DD χ st m z)) (hCh : CHAMBER cs χ m Q) : IsHomeomorph (P ∘ JJ.symm) := by
  have hm : 1 ≤ m := by omega
  have Pc := P_cont hM χ hm2 hst he H hP
  have Dc := DD_cont hM χ hm2 hst
  have hqp := QP hM χ hm2 hst he hQ H hP
  have hW := P_W hM χ hm2 hst he hQ H hP
  obtain ⟨A₀, z₀, v₀, hA₀, e₀, h1, h2, h3, h4⟩ := base_pt hM χ hm2 hst he hQ H hP hCh
  have hR0 : P z₀ ∈ Rg cs := (cell_sub hCh.1 h2).1
  have c1 : Continuous (P ∘ JJ.symm) := Pc.comp JJ.symm.continuous
  have c2 : Continuous (DD χ st m ∘ JJ.symm) := Dc.comp JJ.symm.continuous
  let I := {u : VIII10A.Lbl cs // IsNonneg u.1}
  let L : I → (B → ℂ) →L[ℂ] ℂ := fun u => CLFOLDOPP.pr M u.1.1
  have eR : Rg cs = {z | ∀ i, L i z ≠ 0} := by ext z; exact ⟨fun h i => h i.1 i.2, fun h u hu => h ⟨u, hu⟩⟩
  have Lne : ∀ i, L i ≠ 0 := fun i h => by have := hR0 i.1 i.2; exact this (by show L i (P z₀) = 0; rw [h]; rfl)
  have hcl : IsClosedMap (P ∘ JJ.symm) := by
    refine closed_of (D := DD χ st m ∘ JJ.symm) (Q := Q) c2 (fun r hr x => ?_) (fun x hx => ?_) c1 (Q_cont hQ) fun x => hqp _
    · show DD χ st m (JJ.symm ((r : ℂ) • x)) = _
      have : JJ.symm ((r : ℂ) • x) = r • JJ.symm x := JJ.injective (by rw [JJ_smul, JJ.apply_symm_apply, JJ.apply_symm_apply])
      rw [this]; exact DD_smul hM χ hm2 hst he hr _
    · have := DD_zero hM χ hm2 hst he hx
      have h0 : JJ (0 : V × V) = 0 := by funext j; rw [JJ_apply]; simp
      rw [← JJ.apply_symm_apply x, this, h0]
  have hloc : ∀ x : B → ℂ, (P ∘ JJ.symm) x ∈ Rg cs → (∃ U ∈ 𝓝 x, Set.InjOn (P ∘ JJ.symm) U) ∧ ∀ U ∈ 𝓝 x, (P ∘ JJ.symm) '' U ∈ 𝓝 ((P ∘ JJ.symm) x) := fun x hx => by
    obtain ⟨⟨U, hU, hUi⟩, k2⟩ := DD_loc hM χ hm2 hst he (off_of hW hx)
    refine loc_of (Q := Q) (D := DD χ st m ∘ JJ.symm) c1 (Q_cont hQ) (fun x => hqp _) (Q_inj hQ _ hx) ⟨JJ.symm ⁻¹' U, JJ.symm.continuous.continuousAt.preimage_mem_nhds hU, fun a ha b hb h => JJ.symm.injective (hUi ha hb h)⟩ fun U' hU' => ?_
    rw [Set.image_comp]; exact k2 _ (JJ.symm.isOpenMap.image_mem_nhds hU')
  refine homeo_of c1 hcl (R := Rg cs) Rg_open (by rw [eR]; exact hyp_dense L Lne) (by
      have := hyp_conn L (convex_univ : Convex ℝ (Set.univ : Set (B → ℂ))) isOpen_univ
      rwa [Set.univ_inter, ← eR] at this) (fun y U hU => ?_) (fun x => ?_) (fun x hx => (hloc x hx).1) (fun x hx => (hloc x hx).2) (fun y => ?_) (x₀ := JJ z₀) ?_ ?_
  · obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hU
    exact ⟨Metric.ball y ε, hb, Metric.isOpen_ball, Metric.mem_ball_self hε, by rw [eR]; exact hyp_conn L (convex_ball y ε) Metric.isOpen_ball⟩
  · obtain ⟨A, g, g1, g2, g3⟩ := inner_dense hM χ hm2 hst (JJ.symm x)
    have ht : Tendsto (fun ε => JJ (g ε)) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have := (JJ.continuous.comp g1).tendsto 0
      simp only [Function.comp_apply, g2, JJ.apply_symm_apply] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨k1, k2⟩ := g3 ε hε
    show P (JJ.symm (JJ (g ε))) ∈ Rg cs
    rw [JJ.symm_apply_apply, hP _ _ k1]
    obtain ⟨Y, hY⟩ := yv_basis hM χ hm2 hst he (Stc_fcs χ k1)
    refine (H.sec A (Stc_fcs χ k1)).rg _ ?_
    rw [mem_TK, H.cone A (Stc_fcs χ k1) Y hY]
    intro a
    rw [← cH_re, DD_cH hM χ hm2 hst he hY k1, QU_re]; exact k2 a a.2
  · have hf : (⋃ A ∈ Fs χ st m, {z | z ∈ Stc χ st m A ∧ DD χ st m z = Q y}).Finite :=
      (Fs χ st m).finite_toSet.biUnion fun A _ => Set.Subsingleton.finite fun z hz z' hz' => DD_inj hM χ hm2 hst he hz.1 hz'.1 (hz.2.trans hz'.2.symm)
    refine (hf.image JJ).subset fun x hx => ⟨JJ.symm x, ?_, JJ.apply_symm_apply x⟩
    obtain ⟨A, hA, hz⟩ := Stc_cover hM χ hm2 hst (JJ.symm x)
    exact Set.mem_iUnion₂.2 ⟨A, (mem_Fs hM χ hm hst).2 hA, hz, by rw [← hqp, show P (JJ.symm x) = y from hx]⟩
  · show P (JJ.symm (JJ z₀)) ∈ _; rw [JJ.symm_apply_apply]; exact hR0
  · intro x hx
    have : P (JJ.symm x) = P (JJ.symm (JJ z₀)) := hx
    rw [JJ.symm_apply_apply] at this
    rw [← h4 _ this, JJ.apply_symm_apply]

/-- `ζ = e^(iπ/(mh+2))`, `ζ^d = i` -/
theorem ze_pow (he : Even m) (t : ℝ) : Complex.exp ((t / (EVEN.deg χ m : ℝ) : ℝ) * Complex.I) ^ EVEN.deg χ m = Complex.exp (t * Complex.I) := by
  have hd : (EVEN.deg χ m : ℂ) ≠ 0 := by exact_mod_cast deg_ne (χ := χ) (m := m)
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; field_simp

theorem ze_ang (he : Even m) : Real.pi / 2 / (EVEN.deg χ m : ℝ) = Real.pi / ((m : ℝ) * χ.order + 2) := by
  obtain ⟨k, rfl⟩ := he
  have : ((EVEN.deg χ (k + k) : ℕ) : ℝ) = (k : ℝ) * χ.order + 1 := by unfold EVEN.deg; rw [show (k + k) / 2 = k by omega]; push_cast; ring
  rw [this, div_div]; congr 1; push_cast; ring

include hM hst hm2 in
/-- a point of a star with a real value of `D` has `φ = 0` -/
theorem phi0_of (he : Even m) {A : Finset Cl} {z : V × V} (h1 : z ∈ Stc χ st m A) {v₀ : B → ℝ} (h3 : DD χ st m z = rc v₀) : (∀ v, v ∉ A → psiV χ st m z v = 0) ∧ ∀ v, phiV χ st m z v = 0 := by
  obtain ⟨A', hl, hz'⟩ := h1
  obtain ⟨-, -, F, -⟩ := flat2 hM χ hm2 hst
  obtain ⟨k1, k2, -⟩ := F A A' hl z hz'
  refine ⟨k1, fun v => ?_⟩
  by_cases hv : v ∈ A'
  · obtain ⟨Y, hY⟩ := yv_basis hM χ hm2 hst he hl.2.1
    have k3 := Ip_at χ (z := z) k2
    have k4 := congrFun (cof hY (phiV χ st m z)) ⟨v, hv⟩
    rw [← k3, h3, Ip_rc, map_zero] at k4
    exact k4.symm
  · exact k2 v hv

include hM hst hm2 in
/-- **`Psi` commutes with `ζ`** -/
theorem P_ze (he : Even m) (hQ : IsQ cs χ m Q) (H : CD cs χ st m Q cel Gs) (hP : ∀ A z, z ∈ Stc χ st m A → P z = Gs A (DD χ st m z)) (hCh : CHAMBER cs χ m Q) (z : V × V) :
    P (ze χ m z) = Complex.exp ((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) * Complex.I) • P z := by
  have hm : 1 ≤ m := by omega
  have hh := P_homeo hM χ hm2 hst he hQ H hP hCh
  have Pc := P_cont hM χ hm2 hst he H hP
  have Dc := DD_cont hM χ hm2 hst
  have hqp := QP hM χ hm2 hst he hQ H hP
  obtain ⟨A₀, z₀, v₀, hA₀, e₀, h1, h2, h3, h4⟩ := base_pt hM χ hm2 hst he hQ H hP hCh
  have hR0 : P z₀ ∈ Rg cs := (cell_sub hCh.1 h2).1
  rw [← ze_ang χ he]
  set ζ := Complex.exp ((Real.pi / 2 / (EVEN.deg χ m : ℝ) : ℝ) * Complex.I) with hζ
  have ζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have ζd : ζ ^ EVEN.deg χ m = Complex.I := by rw [hζ, ze_pow χ he]; push_cast; exact Complex.exp_pi_div_two_mul_I
  have zc : Continuous (ze χ m : V × V → V × V) := (ze χ m).continuous_of_finiteDimensional
  have base : P (ze χ m z₀) = ζ • P z₀ := by
    obtain ⟨ψ0, φ0⟩ := phi0_of hM χ hm2 hst he h1 h3
    have path := fun t ht => DD_path hM χ hm2 hst hA₀ ψ0 φ0 (t := t) ht
    have hπ := Real.pi_pos
    have k := lift_eq (Q := Q) (S := Set.Icc 0 (Real.pi / 2)) (f := fun t : ℝ => Complex.exp ((t / (EVEN.deg χ m : ℝ) : ℝ) * Complex.I) • P z₀) (g := fun t : ℝ => P (Real.cos t • z₀ + Real.sin t • ze χ m z₀)) isPreconnected_Icc
      (Continuous.continuousOn (by fun_prop)) (Pc.comp ((Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const))).continuousOn
      (fun t _ => Q_inj hQ _ (Rg_smul (Complex.exp_ne_zero _) hR0)) (fun t ht => by
        rw [hQ.hom, ze_pow χ he, hqp, hqp, (path t ht).2]) (t₀ := 0) ⟨le_rfl, by linarith⟩ (by simp) (show Real.pi / 2 ∈ Set.Icc 0 (Real.pi / 2) from ⟨by linarith, le_rfl⟩)
    have k' : ζ • P z₀ = P (Real.cos (Real.pi / 2) • z₀ + Real.sin (Real.pi / 2) • ze χ m z₀) := k
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add] at k'
    exact k'.symm
  let I := {u : VIII10A.Lbl cs // IsNonneg u.1}
  let L : I → (B → ℂ) →L[ℂ] ℂ := fun u => CLFOLDOPP.pr M u.1.1
  have eR : Rg cs = {z | ∀ i, L i z ≠ 0} := by ext z; exact ⟨fun h i => h i.1 i.2, fun h u hu => h ⟨u, hu⟩⟩
  have hRc : IsPreconnected (Rg cs) := by
    have := hyp_conn L (convex_univ : Convex ℝ (Set.univ : Set (B → ℂ))) isOpen_univ
    rwa [Set.univ_inter, ← eR] at this
  have hRd : Dense (Rg cs) := by
    rw [eR]; exact hyp_dense L fun i h => hR0 i.1 i.2 (by show L i (P z₀) = 0; rw [h]; rfl)
  let e := hh.homeomorph
  have e1 : ∀ x, P (JJ.symm (e.symm x)) = x := fun x => e.apply_symm_apply x
  have k := lift_eq (Q := Q) hRc (f := fun x => ζ • x) (g := fun x => P (ze χ m (JJ.symm (e.symm x)))) (Continuous.continuousOn (continuous_const_smul ζ))
    (Pc.comp (zc.comp (JJ.symm.continuous.comp e.symm.continuous))).continuousOn (fun x hx => Q_inj hQ _ (Rg_smul ζ0 hx)) (fun x _ => by
      rw [hQ.hom, ζd, hqp, DD_ze hM χ hm2 hst he, ← hqp, e1]) (t₀ := P z₀) hR0 (by
      have : JJ.symm (e.symm (P z₀)) = z₀ := h4 _ (e1 _)
      rw [this, base])
  have k' : ∀ x, ζ • x = P (ze χ m (JJ.symm (e.symm x))) := fun x =>
    congrFun (Continuous.ext_on hRd (continuous_const_smul ζ) (Pc.comp (zc.comp (JJ.symm.continuous.comp e.symm.continuous))) k) x
  have h5 : JJ.symm (e.symm (P z)) = z := by
    have : e (JJ z) = P z := by show P (JJ.symm (JJ z)) = _; rw [JJ.symm_apply_apply]
    rw [← this, e.symm_apply_apply, JJ.symm_apply_apply]
  have := k' (P z)
  rw [h5] at this; exact this.symm

end Hm

end GLU

namespace GLU

open Topology Filter

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC TUBE FLATCHARTS

open EVEN (rc TK IsQ Rg Xr IsCell Kc Cn Fc Half CELLS CHAMBER FACECELL Cham)

section CLin

variable {B ι : Type} [Fintype B] [Fintype ι]

/-- the complex coordinates for a real basis, as a complex linear map -/
noncomputable def cL (Y : Module.Basis ι ℝ (B → ℝ)) : (B → ℂ) ≃L[ℂ] (ι → ℂ) where
  toFun := cH Y
  invFun := (cH Y).symm
  left_inv := (cH Y).symm_apply_apply
  right_inv := (cH Y).apply_symm_apply
  map_add' w v := by
    funext a
    rw [Pi.add_apply, cH_apply, cH_apply, cH_apply, Rp_add, Ip_add, map_add, map_add, Pi.add_apply, Pi.add_apply]; push_cast; ring
  map_smul' t w := by
    funext a
    rw [RingHom.id_apply, Pi.smul_apply, cH_apply, cH_apply, Rp_smul, Ip_smul, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    conv_rhs => rw [← Complex.re_add_im t]
    linear_combination (-(t.im : ℂ) * (Y.equivFun (Ip w) a : ℂ)) * Complex.I_sq
  continuous_toFun := (cH Y).continuous
  continuous_invFun := (cH Y).symm.continuous

theorem cL_apply (Y : Module.Basis ι ℝ (B → ℝ)) (w : B → ℂ) (a : ι) : cL Y w a = (Y.equivFun (Rp w) a : ℂ) + Complex.I * (Y.equivFun (Ip w) a : ℂ) := rfl

end CLin

section Fin

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Q : (B → ℂ) → B → ℂ} {cel : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Set (B → ℂ)} {Gs : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → (B → ℂ) → B → ℂ} {P : (B →₀ ℝ) × (B →₀ ℝ) → B → ℂ}

theorem real_im {x : B → ℂ} (h : cjC x = x) (u : V) : (CLFOLDOPP.pr M u x).im = 0 := by
  have := pr_cjC (M := M) u x
  rw [h] at this; exact Complex.conj_eq_iff_im.1 this.symm

theorem Cham_iff {x : B → ℂ} : x ∈ Cham M ↔ cjC x = x ∧ ∀ j, 0 < (CLFOLDOPP.pr M (simpleRoot j) x).re := by
  constructor
  · rintro ⟨v, rfl, h⟩; exact ⟨by funext i; exact Complex.conj_ofReal _, h⟩
  · rintro ⟨h1, h2⟩
    have e : x = rc (Rp x) := by funext i; exact Complex.ext rfl (Complex.conj_eq_iff_im.1 (congrFun h1 i))
    exact ⟨Rp x, e, by rw [← e]; exact h2⟩

/-- a connected set of real regular points that meets the chamber is in the chamber -/
theorem in_Cham {S : Set (B → ℂ)} (hS : IsPreconnected S) (h : ∀ x ∈ S, x ∈ Rg cs ∧ cjC x = x) {x₀ : B → ℂ} (h0 : x₀ ∈ S) (h1 : x₀ ∈ Cham M) : S ⊆ Cham M := by
  have key : ∀ j, S ⊆ {x | 0 < (CLFOLDOPP.pr M (simpleRoot j) x).re} := fun j => by
    have hc : Continuous fun x => (CLFOLDOPP.pr M (simpleRoot j) x).re := Complex.continuous_re.comp (CLFOLDOPP.pr M (simpleRoot j)).continuous
    refine hS.subset_left_of_subset_union (isOpen_lt continuous_const hc) (v := {x | (CLFOLDOPP.pr M (simpleRoot j) x).re < 0}) (isOpen_lt hc continuous_const) (Set.disjoint_left.2 fun x h1 h2 => lt_asymm (show 0 < (CLFOLDOPP.pr M (simpleRoot j) x).re from h1) h2) (fun x hx => ?_) ⟨x₀, h0, (Cham_iff.1 h1).2 j⟩
    obtain ⟨h2, h3⟩ := h x hx
    have h4 : CLFOLDOPP.pr M (simpleRoot j) x ≠ 0 := LINEZ.regC_root cs h2 ⟨1, j, by rw [F16.Glue.geometricRepresentation_one_apply]⟩
    have h5 : (CLFOLDOPP.pr M (simpleRoot j) x).re ≠ 0 := fun h => h4 (Complex.ext h (real_im h3 _))
    exact (lt_or_gt_of_ne h5).symm
  exact fun x hx => Cham_iff.2 ⟨(h x hx).2, fun j => key j hx⟩

include hM hst hm2 in
/-- **`Psi` carries the chamber to the chamber** -/
theorem P_cham (he : Even m) (hQ : IsQ cs χ m Q) (H : CD cs χ st m Q cel Gs) (hP : ∀ A z, z ∈ Stc χ st m A → P z = Gs A (DD χ st m z)) (hCh : CHAMBER cs χ m Q) (z : V × V) : JJ z ∈ Cham M ↔ P z ∈ Cham M := by
  have hh := P_homeo hM χ hm2 hst he hQ H hP hCh
  have hW := P_W hM χ hm2 hst he hQ H hP
  have hcj := P_cj hM χ hm2 hst he hQ H hP
  obtain ⟨A₀, z₀, v₀, hA₀, e₀, h1, h2, h3, h4⟩ := base_pt hM χ hm2 hst he hQ H hP hCh
  let e := hh.homeomorph
  have e1 : ∀ z, e (JJ z) = P z := fun z => by show P (JJ.symm (JJ z)) = _; rw [JJ.symm_apply_apply]
  have e2 : ∀ z, e.symm (P z) = JJ z := fun z => by rw [← e1, e.symm_apply_apply]
  have inj : ∀ z z', P z = P z' → z = z' := fun z z' h => JJ.injective (by rw [← e2, h, e2])
  have reg : ∀ z, JJ z ∈ Rg cs ↔ P z ∈ Rg cs := fun z => by
    refine ⟨fun h => ?_, fun h => (Rg_iff' z).2 (off_of hW h)⟩
    by_contra hn
    rw [← JJ.apply_symm_apply (P z), Rg_iff', not_not] at hn
    obtain ⟨w, hw, k⟩ := hn
    have k1 := congrArg JJ ((mir_wL w _).2 k)
    rw [JJ_W, JJ.apply_symm_apply, ← hW] at k1
    exact (Rg_iff' z).1 h ⟨w, hw, (mir_wL w z).1 (inj _ _ k1)⟩
  have rea : ∀ z, cjC (JJ z) = JJ z ↔ cjC (P z) = P z := fun z => by
    rw [← JJ_cj, ← hcj]; exact ⟨fun h => by rw [JJ.injective h], fun h => by rw [inj _ _ h]⟩
  have cR : ∀ x ∈ Cham M, x ∈ Rg cs ∧ cjC x = x := fun x hx => ⟨(cell_sub hCh.1 hx).1, (Cham_iff.1 hx).1⟩
  have b0 : JJ z₀ ∈ Cham M := by
    obtain ⟨ψ0, φ0⟩ := phi0_of hM χ hm2 hst he h1 h3
    have hz : (MP hM χ hm2 hst).At z₀ A₀ A₀ := ⟨(MP hM χ hm2 hst).self ((mem_Fs hM χ (by omega) hst).2 hA₀), ψ0, fun v _ => φ0 v⟩
    have ez : z₀ = ∑ a ∈ A₀, psiV χ st m z₀ a • rv χ m false a := by
      have : z₀ = ∑ a ∈ A₀, psiV χ st m z₀ a • rv χ m false a + ∑ b ∈ A₀, phiV χ st m z₀ b • rv χ m true b := hz.eq
      have k0 : ∑ b ∈ A₀, phiV χ st m z₀ b • rv χ m true b = 0 := Finset.sum_eq_zero fun b _ => by rw [φ0, zero_smul]
      rwa [k0, add_zero] at this
    let Cc : Set (B → ℂ) := {x | cjC x = x ∧ ∀ j, 0 ≤ (CLFOLDOPP.pr M (simpleRoot j) x).re}
    have Ccl : IsClosed Cc := by
      show IsClosed ({x : B → ℂ | cjC x = x} ∩ {x | ∀ j, 0 ≤ (CLFOLDOPP.pr M (simpleRoot j) x).re})
      refine (isClosed_eq (cjC_cont (B := B)) continuous_id).inter ?_
      have : {x : B → ℂ | ∀ j, 0 ≤ (CLFOLDOPP.pr M (simpleRoot j) x).re} = ⋂ j, {x | 0 ≤ (CLFOLDOPP.pr M (simpleRoot j) x).re} := by ext x; simp
      show IsClosed {x : B → ℂ | ∀ j, 0 ≤ (CLFOLDOPP.pr M (simpleRoot j) x).re}
      rw [this]
      exact isClosed_iInter fun j => isClosed_le continuous_const (Complex.continuous_re.comp (CLFOLDOPP.pr M (simpleRoot j)).continuous)
    have k1 : ∀ a ∈ A₀, JJ (rv χ m false a) ∈ Cc := fun a ha => by
      have := (H.ray A₀ hA₀ a (fcs_vtx χ hA₀ (Finset.mem_coe.2 ha))).2 ha
      rw [e₀] at this
      exact closure_minimal (show Cham M ⊆ Cc from fun x hx => ⟨(Cham_iff.1 hx).1, fun j => ((Cham_iff.1 hx).2 j).le⟩) Ccl this
    have k2 : ∀ S : Finset Cl, S ⊆ A₀ → JJ (∑ a ∈ S, psiV χ st m z₀ a • rv χ m false a) ∈ Cc := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        have h0 : JJ (0 : V × V) = 0 := by funext j; rw [JJ_apply]; simp
        rw [Finset.sum_empty, h0]; exact ⟨by funext i; simp [cjC], fun j => by rw [map_zero]; exact le_rfl⟩
      | insert a S ha ih =>
        intro hS
        obtain ⟨i1, i2⟩ := ih fun x hx => hS (Finset.mem_insert_of_mem hx)
        obtain ⟨i3, i4⟩ := k1 a (hS (Finset.mem_insert_self a S))
        have p0 : 0 ≤ psiV χ st m z₀ a := (MP hM χ hm2 hst).psi0 z₀ a
        rw [Finset.sum_insert ha, JJ_add, JJ_smul]
        refine ⟨?_, fun j => ?_⟩
        · funext i
          have t1 := congrFun i1 i
          have t3 := congrFun i3 i
          simp only [cjC] at t1 t3 ⊢
          rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, Complex.conj_ofReal, t1, t3]
        · rw [map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
          exact add_nonneg (mul_nonneg p0 (i4 j)) (i2 j)
    obtain ⟨k3, k4⟩ := k2 A₀ (Finset.Subset.refl _)
    rw [← ez] at k3 k4
    have k5 : JJ z₀ ∈ Rg cs := (reg z₀).2 (cell_sub hCh.1 h2).1
    refine Cham_iff.2 ⟨k3, fun j => lt_of_le_of_ne (k4 j) fun h => ?_⟩
    have h4 : CLFOLDOPP.pr M (simpleRoot j) (JJ z₀) ≠ 0 := LINEZ.regC_root cs k5 ⟨1, j, by rw [F16.Glue.geometricRepresentation_one_apply]⟩
    exact h4 (Complex.ext h.symm (real_im k3 _))
  have cc := cell_con hCh.1
  constructor
  · intro hz
    have := in_Cham (cs := cs) (cc.image e e.continuous.continuousOn) (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, rfl⟩ := JJ.surjective x
      rw [e1]; obtain ⟨k1, k2⟩ := cR _ hx
      exact ⟨(reg z).1 k1, (rea z).1 k2⟩) (x₀ := P z₀) ⟨_, b0, e1 z₀⟩ h2
    exact this ⟨_, hz, e1 z⟩
  · intro hz
    have := in_Cham (cs := cs) (cc.image e.symm e.symm.continuous.continuousOn) (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, rfl⟩ : ∃ z, P z = x := ⟨JJ.symm (e.symm x), e.apply_symm_apply x⟩
      rw [e2]; obtain ⟨k1, k2⟩ := cR _ hx
      exact ⟨(reg z).2 k1, (rea z).2 k2⟩) (x₀ := JJ z₀) ⟨_, h2, e2 z₀⟩ b0
    exact this ⟨_, hz, e2 z⟩

include hM hst hm2 in
/-- **the flat coordinates of a point are the coordinates of `D`** in the basis of the facet -/
theorem flat_D (he : Even m) {C D : Set (ℤ × B)} {y y' : ℤ × B → V} {f f' : ℤ → W} {A A' : Finset Cl} (hA : Fct χ st m C y f (A : Set Cl)) (hA' : Fct χ st m D y' f' (A' : Set Cl)) (hl : Linked χ st m (A : Set Cl) (A' : Set Cl)) {x x' : B → ℤ × B}
    (hx : Enu χ st m C x) (hx' : Enu χ st m D x') {G : ℤ × B → ℤ × B → ℝ} (hG : IsG χ m C D G) {lam mu : B → ℝ} (h1 : ∀ i, 0 ≤ lam i) (h2 : ∀ j, 0 ≤ mu j) {z : V × V}
    (hz : z = ∑ i, lam i • rf χ st m x x' y y' (Sum.inl i) + ∑ j, mu j • rf χ st m x x' y y' (Sum.inr j)) :
    Rp (DD χ st m z) = ∑ i, lam i • (y (x i) : B → ℝ) ∧ Ip (DD χ st m z) = ∑ i, (Gm χ st m G x x').mulVec mu i • (y (x i) : B → ℝ) := by
  have hm : 1 ≤ m := by omega
  have fA : (A : Set Cl) ∈ Fcs χ st m := by rw [fct_fac hM χ hm hst hA 0]; exact fac_mem hM χ hm hst hA.clu _ _
  have fA' : (A' : Set Cl) ∈ Fcs χ st m := by rw [fct_fac hM χ hm hst hA' 0]; exact fac_mem hM χ hm hst hA'.clu _ _
  have hL : LK χ st m A A' := ⟨fA, fA', hl⟩
  obtain ⟨Y, hY⟩ := yv_basis hM χ hm2 hst he fA
  obtain ⟨Y', hY'⟩ := yv_basis hM χ hm2 hst he fA'
  obtain ⟨e, a1, a2, -⟩ := cone_eq hM χ hst he hY hA hx
  obtain ⟨e', b1, b2, -⟩ := cone_eq hM χ hst he hY' hA' hx'
  let p : Cl → ℝ := fun v => if h : v ∈ A then lam (e.symm ⟨v, h⟩) else 0
  let q : Cl → ℝ := fun v => if h : v ∈ A' then mu (e'.symm ⟨v, h⟩) else 0
  have pe : ∀ i, p (e i).1 = lam i := fun i => by
    show (if h : (e i).1 ∈ A then lam (e.symm ⟨_, h⟩) else 0) = _
    rw [dite_eq_left (e i).2]; exact congrArg lam (e.symm_apply_apply i)
  have qe : ∀ i, q (e' i).1 = mu i := fun i => by
    show (if h : (e' i).1 ∈ A' then mu (e'.symm ⟨_, h⟩) else 0) = _
    rw [dite_eq_left (e' i).2]; exact congrArg mu (e'.symm_apply_apply i)
  have sA : ∀ {N : Type} [AddCommMonoid N] (F : Cl → N), ∑ a ∈ A, F a = ∑ i, F (e i).1 := fun F => by rw [← Finset.sum_coe_sort A]; exact (Equiv.sum_comp e fun a : A => F a.1).symm
  have sA' : ∀ {N : Type} [AddCommMonoid N] (F : Cl → N), ∑ a ∈ A', F a = ∑ i, F (e' i).1 := fun F => by rw [← Finset.sum_coe_sort A']; exact (Equiv.sum_comp e' fun a : A' => F a.1).symm
  have hp0 : ∀ v, v ∉ A → p v = 0 := fun v hv => dite_eq_right hv
  have hq0 : ∀ v, v ∉ A' → q v = 0 := fun v hv => dite_eq_right hv
  obtain ⟨u1, u2⟩ := (MP hM χ hm2 hst).uni hL p q (fun v => by by_cases h : v ∈ A; exacts [by show 0 ≤ dite _ _ _; rw [dite_eq_left h]; exact h1 _, (hp0 v h).ge]) (fun v => by by_cases h : v ∈ A'; exacts [by show 0 ≤ dite _ _ _; rw [dite_eq_left h]; exact h2 _, (hq0 v h).ge]) hp0 hq0 z (by
    show z = ∑ a ∈ A, p a • rv χ m false a + ∑ b ∈ A', q b • rv χ m true b
    rw [hz, sA, sA']
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [pe, a1]; rfl
    · exact Finset.sum_congr rfl fun i _ => by rw [qe, b1]; rfl)
  have u1' : psiV χ st m z = p := u1
  have u2' : phiV χ st m z = q := u2
  constructor
  · rw [Rp_at χ (A := A) (by rw [u1']; exact hp0), u1', sA]
    exact Finset.sum_congr rfl fun i _ => by rw [pe, ← a2, hY]
  · rw [Ip_at χ (A := A') (by rw [u2']; exact hq0), u2', sA']
    have k : ∀ j, yv (e' j).1 = ∑ i, Gm χ st m G x x' i j • (y (x i) : B → ℝ) := fun j => by
      rw [← gV_vec hM χ hm2 hst he hL (e' j).2, sA]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hY (e i), a2, a1, b1]
      congr 1
      have m1 := lif_mem hM χ hA.clu.1 ((x' j).1 - Lp χ m + 1) (hx.1 i)
      obtain ⟨k, hk⟩ := lif_SL (st := st) (m := m) χ ((x' j).1 - Lp χ m + 1) (x i)
      have m2 := gV_eq hM χ hm hst hA hG hA'.clu.1.pl (hx'.1 j) m1 (y' (x' j))
      rw [hk, vtx_sh hM χ hst hA (hx.1 i)] at m2
      rw [m2, ← hk]; rfl
    calc ∑ j, q (e' j).1 • yv (e' j).1 = ∑ j, ∑ i, (Gm χ st m G x x' i j * mu j) • (y (x i) : B → ℝ) :=
          Finset.sum_congr rfl fun j _ => by rw [qe, k, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_smul]; rfl

include hM hst hm2 in
/-- **the inverse of `Psi` is a period map** -/
theorem perm_of (he : Even m) (hQ : IsQ cs χ m Q) (Φ : CLCHART.VC cs ≃ₜ CLCHART.VC cs) (hΦ : ∀ e, Q (CLFOLDOPP.vc cs e) = DD χ st m ((CLCHART.toVC cs).symm (Φ e))) : HOLM.IsPerm cs χ st m Φ := by
  have hm : 1 ≤ m := by omega
  intro e₁ he₁ C y f A x hA hx _
  obtain ⟨F1, -⟩ := flat1 hM χ hm2 hst
  have fin : ∀ {C : Set (ℤ × B)} {y f} {A : Set Cl}, Fct χ st m C y f A → ∃ A' : Finset Cl, (A' : Set Cl) = A := fun {C y f A} h => by
    have hA : A ∈ Fcs χ st m := by rw [fct_fac hM χ hm hst h 0]; exact fac_mem hM χ hm hst h.clu _ _
    have := (F1 A hA).1
    exact ⟨this.toFinset, Set.Finite.coe_toFinset _⟩
  obtain ⟨A, rfl⟩ := fin hA
  have fA : (A : Set Cl) ∈ Fcs χ st m := by rw [fct_fac hM χ hm hst hA 0]; exact fac_mem hM χ hm hst hA.clu _ _
  obtain ⟨Y, hY⟩ := yv_basis hM χ hm2 hst he fA
  obtain ⟨e, -, a2, -⟩ := cone_eq hM χ hst he hY hA hx
  let Y₁ : Module.Basis B ℝ (B → ℝ) := Y.reindex e.symm
  have hY₁ : ∀ i, Y₁ i = (y (x i) : B → ℝ) := fun i => by rw [Module.Basis.reindex_apply, Equiv.symm_symm, a2]
  let L := cL Y₁
  have hz : CLFOLDOPP.vc cs e₁ ∈ Rg cs := (Rg_iff e₁).2 he₁
  refine ⟨fun z => L (Q z), Eventually.of_forall fun e' w => ?_, fun i => ?_, ?_, fun f' hf' => ?_⟩
  · rintro ⟨D, y', f', A', x', G, lam, mu, g1, g2, g3, g4, g5, g6, g7, rfl⟩
    obtain ⟨A', rfl⟩ := fin g1
    obtain ⟨k1, k2⟩ := flat_D hM χ hm2 hst he hA g1 g2 hx g3 g4 g5 g6 g7
    simp only [← hY₁] at k1 k2
    show _ = L (Q (CLFOLDOPP.vc cs e'))
    rw [hΦ]
    funext i
    rw [cL_apply, k1, k2, eqF, eqF, mul_comm]; rfl
  · refine (hQ.sol _ hz _).2 ⟨fun k => L (fun j => if k = j then 1 else 0) i, Eventually.of_forall fun z => ?_⟩
    have := congrFun (LinearMap.pi_apply_eq_sum_univ L.toLinearEquiv.toLinearMap (Q z)) i
    refine this.trans ?_
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
  · obtain ⟨g, hg⟩ := (hQ.inv _).2 hz
    refine ⟨g.trans L, ?_⟩
    have := L.comp_fderiv (f := Q) (x := CLFOLDOPP.vc cs e₁)
    refine Eq.trans ?_ this.symm
    rw [← hg]; rfl
  · obtain ⟨c, hc⟩ := (hQ.sol _ hz _).1 hf'
    let l : (B → ℂ) →ₗ[ℂ] ℂ := (∑ k, c k • LinearMap.proj k) ∘ₗ L.symm.toLinearEquiv.toLinearMap
    refine ⟨fun i => l fun j => if i = j then 1 else 0, hc.mono fun z hz => ?_⟩
    have k1 : l (L (Q z)) = ∑ k, c k * Q z k := by
      show (∑ k, c k • LinearMap.proj k : (B → ℂ) →ₗ[ℂ] ℂ) (L.symm (L (Q z))) = _
      rw [L.symm_apply_apply, LinearMap.sum_apply]; rfl
    rw [hz, ← k1, LinearMap.pi_apply_eq_sum_univ l]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_eq_mul, mul_comm]

end Fin

end GLU

namespace EVEN

open GLU Topology

open F1 F16 FUSSPL VIII11M FLATCHARTS

/-- **E11, UNIT_GLUE.** -/
theorem unitProof_GLUE : UNIT_GLUE := by
  intro B W _ _ M _ _ cs hM χ m hm he st hst Q hQ hC hCh hF
  have hm2 : 2 ≤ m := by obtain ⟨k, rfl⟩ := he; omega
  letI := vtop B
  haveI := vtop_grp B
  haveI := vtop_smul B
  haveI := vtop_t2 B
  obtain ⟨cel, Gs, H⟩ := cd_ex hM χ hm2 hst he hC hF
  obtain ⟨P, hP⟩ := psi_ex hM χ hm2 hst he hQ H
  have hh := P_homeo hM χ hm2 hst he hQ H hP hCh
  have hqp := QP hM χ hm2 hst he hQ H hP
  let e := hh.homeomorph
  let Φ : CLCHART.VC cs ≃ₜ CLCHART.VC cs := ((CLFOLDOPP.vcH cs).trans e.symm).trans (CLFOLDOPP.vcH cs).symm
  have eP : ∀ z, e (JJ z) = P z := fun z => by show P (JJ.symm (JJ z)) = _; rw [JJ.symm_apply_apply]
  have v1 : ∀ y : CLCHART.VC cs, CLFOLDOPP.vc cs y = JJ ((CLCHART.toVC cs).symm y) := fun y => by rw [JJ_vc (cs := cs), LinearEquiv.apply_symm_apply]
  have v2 : ∀ x, CLFOLDOPP.vc cs (Φ x) = e.symm (CLFOLDOPP.vc cs x) := fun x => (CLFOLDOPP.vcH cs).apply_symm_apply _
  have K : ∀ x, P ((CLCHART.toVC cs).symm (Φ x)) = CLFOLDOPP.vc cs x := fun x => by rw [← eP, ← v1, v2, e.apply_symm_apply]
  have K' : ∀ z x, P z = CLFOLDOPP.vc cs x → Φ x = CLCHART.toVC cs z := fun z x h => by
    apply CLFOLDOPP.vc_inj cs
    rw [v2, ← h, ← eP, e.symm_apply_apply, JJ_vc (cs := cs)]
  refine ⟨Φ, K' _ _ ?_, fun g x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, perm_of hM χ hm2 hst he hQ Φ fun x => by rw [← hqp, K]⟩
  · have h0 : JJ (0 : (B →₀ ℝ) × (B →₀ ℝ)) = 0 := by funext j; rw [JJ_apply]; simp
    rw [← JJ_vc (cs := cs), h0]
    refine Q_zero hQ ?_
    have := DD_smul hM χ hm2 hst he le_rfl (0 : (B →₀ ℝ) × (B →₀ ℝ))
    rw [Complex.ofReal_zero, zero_smul, zero_smul] at this
    rw [hqp, this]
  · rw [K' (FUSSRAY.wL cs g ((CLCHART.toVC cs).symm (Φ x))) (g • x) (by rw [P_W hM χ hm2 hst he hQ H hP, K, CLHREAL.wC_vc])]
    conv_rhs => rw [← (CLCHART.toVC cs).apply_symm_apply (Φ x), CLCHART.smul_toVC]
    rfl
  · rw [K' (cjL B ((CLCHART.toVC cs).symm (Φ x))) (CLHALF.cj cs x) (by
      rw [P_cj hM χ hm2 hst he hQ H hP, K, v1 (CLHALF.cj cs x), v1 x, ← JJ_cj]; unfold CLHALF.cj; rw [LinearEquiv.symm_apply_apply]; rfl)]
    rfl
  · rw [K' (ze χ m ((CLCHART.toVC cs).symm (Φ x))) _ (by
      rw [P_ze hM χ hm2 hst he hQ H hP hCh, K, v1 (CLHALF.zc cs _ x), v1 x, ← JJ_rot]; unfold CLHALF.zc; rw [LinearEquiv.symm_apply_apply])]
    rfl
  · have k1 : ∀ x : CLCHART.VC cs, (x.2 = 0 ∧ ∀ j, 0 < (CLFOLDOPP.pr M (simpleRoot j) (CLFOLDOPP.vc cs x)).re) ↔ CLFOLDOPP.vc cs x ∈ Cham M := fun x => by
      rw [Cham_iff]
      refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
      · funext i
        show (starRingEnd ℂ) ((x.1 i : ℂ) + (x.2 i : ℂ) * Complex.I) = (x.1 i : ℂ) + (x.2 i : ℂ) * Complex.I
        rw [h]; simp
      · funext i
        have h1 : (starRingEnd ℂ) ((x.1 i : ℂ) + (x.2 i : ℂ) * Complex.I) = (x.1 i : ℂ) + (x.2 i : ℂ) * Complex.I := congrFun h i
        have h2 := Complex.conj_eq_iff_im.1 h1
        simpa using h2
    rw [k1, k1, v1 (Φ x), P_cham hM χ hm2 hst he hQ H hP hCh, K]

end EVEN
