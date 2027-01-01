/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step58.Basic
public import Library.ParkingComplex.Step58.BaseApi
public import Library.ParkingComplex.Step58.LinkJ0Api
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step49.MainOpt

@[expose] public section

/-!
# The link of a face of negative simple roots of one colour

HAND PROOF. Let `σ` be the face with the vertices `(-α_i, x_(-α_i))`, `i ∈ J_0`, all of one colour. The theorem `link_faces` says that the faces of
its link are the sets of vertices `(e_* a, z q z⁻¹ x_(e_* a))`, `a ∈ f'`, with `f'` a compatible set of the smaller system and `q` in the smaller
group. (⇒) A face `t ∪ σ` is given by a compatible set `f` and one group element `u`. The vertices of `σ` have the roots `-α_i`, so `u` fixes the
vertices of `σ`, and `u = z q z⁻¹` by `stab_sigma_iff`. The other roots of `f` are compatible with each `-α_i`, so their coordinates at `J_0` are `0`,
and they come from a compatible set of the smaller system by `link_restrict_J0`. (⇐) The set `f'` together with the `-α_i` is compatible, and `z q
z⁻¹` fixes `σ`; so the union is a face, and it is disjoint from `σ` because the coordinates at `J_0` are different. The theorem `link_verts` is the
case of one vertex.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F58

namespace LinkDescApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_verts_iff' {V : Type} [LinearOrder V] (X : Finset (Finset V)) (v : V) :
    v ∈ verts X ↔ ({v} : Finset V) ∈ X := by
  unfold verts
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨Finset.mem_biUnion.2 ⟨{v}, h, Finset.mem_singleton_self v⟩, h⟩

/-- The coordinates of `-α_j`: `0` off `j`. -/
theorem negSimple_apply_ne (i j : B) (h : i ≠ j) : (-simpleRoot j : B →₀ ℝ) i = 0 := by
  classical
  rw [Finsupp.neg_apply]
  unfold simpleRoot
  rw [Finsupp.single_apply]
  split_ifs with h'
  · exact absurd h'.symm h
  · exact neg_zero

/-- The coordinates of `-α_i`: `-1` at `i`. -/
theorem negSimple_apply_self (i : B) : (-simpleRoot i : B →₀ ℝ) i = -1 := by
  rw [Finsupp.neg_apply, F16.Glue.simpleRoot_apply_self]

/-- `e(a')` vanishes on `J0` when `e(B') = S - J0`. -/
theorem mapDomain_J0 (J0 : Finset B) {B' : Type} (e : B' → B) (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k)
    (a' : B' →₀ ℝ) (i : B) (hi : i ∈ J0) : (Finsupp.mapDomain e a') i = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨k, hk⟩
  exact (hrange i).2 ⟨k, hk⟩ hi

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem link_faces [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) (b : Bool)
    (hJ0 : ∀ i ∈ J0, χ.colour i = b) {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
    (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e)
    (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) (ι : W' →* W) (hι : ∀ k, ι (cs'.simple k) = cs.simple (e k)) (t : Finset (CPFVtx B)) :
    t ∈ link (cpf cs χ) (J0.image fun i => (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B)) ↔
      ∃ f' ∈ gammaC χ', ∃ q' : W', t = f'.image (fun a' => (⟨Finsupp.mapDomain e a',
        F16.CoxeterSystem.geometricRepresentation cs ((if b then (1 : W) else (J0.toList.map cs.simple).prod) * ι q' * (if b then (1 : W) else (J0.toList.map cs.simple).prod)⁻¹)
          (xv χ (Finsupp.mapDomain e a'))⟩ : CPFVtx B)) := by
  classical
  have hσcpf := BaseApi.sigma_mem_cpf cs χ J0
  have hneg_apos : ∀ i, (-simpleRoot i : B →₀ ℝ) ∈ aPos cs := fun i => (F16.mem_aPos cs _).2 (Or.inr ⟨i, rfl⟩)
  have hL := LinkJ0Api.link_restrict_J0 cs χ J0 cs' χ' e he hrange hM hc
  have hev : ∀ (a' : B' →₀ ℝ), ∀ i ∈ J0, (Finsupp.mapDomain e a') i = 0 :=
    fun a' i hi => mapDomain_J0 J0 e hrange a' i hi
  have hfix : ∀ q' : W', ∀ v ∈ (J0.image fun i => (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B)),
      act cs ((if b then (1 : W) else (J0.toList.map cs.simple).prod) * ι q' *
        (if b then (1 : W) else (J0.toList.map cs.simple).prod)⁻¹) v = v := by
    intro q' v hv
    exact (F18.mem_stabF_iff cs χ _ hσcpf _).1
      ((BaseApi.stab_sigma_iff cs χ J0 b hJ0 cs' e hrange ι hι _).2 ⟨q', rfl⟩) v hv
  unfold F1.link
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, hdisj, hun⟩
    obtain ⟨f, hf, u, hfu⟩ := (F16.CpfApi.mem_cpf_iff cs χ _).1 hun
    have hfg := (F16.CpfApi.mem_gammaC_iff χ f).1 hf
    have hσf : ∀ i ∈ J0, (-simpleRoot i : B →₀ ℝ) ∈ f ∧
        F16.CoxeterSystem.geometricRepresentation cs u (xv χ (-simpleRoot i)) = xv χ (-simpleRoot i) := by
      intro i hi
      have hv : (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B) ∈
          t ∪ (J0.image fun i => (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B)) :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
      obtain ⟨a, ha, hav⟩ := (hfu _).1 hv
      rw [F16.CPFVtx.mk.injEq] at hav
      obtain ⟨rfl, h2⟩ := hav
      exact ⟨ha, h2⟩
    have hu : u ∈ stabF cs (J0.image fun i => (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B)) := by
      rw [F18.mem_stabF_iff cs χ _ hσcpf]
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      show (⟨-simpleRoot i, F16.CoxeterSystem.geometricRepresentation cs u (xv χ (-simpleRoot i))⟩ : CPFVtx B) = _
      rw [(hσf i hi).2]
    obtain ⟨q', rfl⟩ := (BaseApi.stab_sigma_iff cs χ J0 b hJ0 cs' e hrange ι hι u).1 hu
    have ht_root : ∀ v ∈ t, ∃ a' ∈ aPos cs', v = (⟨Finsupp.mapDomain e a',
        F16.CoxeterSystem.geometricRepresentation cs ((if b then (1 : W) else (J0.toList.map cs.simple).prod) * ι q' *
          (if b then (1 : W) else (J0.toList.map cs.simple).prod)⁻¹) (xv χ (Finsupp.mapDomain e a'))⟩ : CPFVtx B) := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := (hfu v).1 (Finset.mem_union_left _ hv)
      have haP : a ∈ aPos cs := hfg.1 ha
      have hai : ∀ i ∈ J0, a i = 0 := by
        intro i hi
        have hne : a ≠ -simpleRoot i := by
          rintro rfl
          apply Finset.disjoint_left.1 hdisj hv
          rw [(hσf i hi).2]
          exact Finset.mem_image_of_mem _ hi
        have h1 : Compat χ a (-simpleRoot i) := hfg.2 a ha _ (hσf i hi).1 hne
        have h2 := ((F49.C1Api.compat_c1 cs χ).1 a haP _ (hneg_apos i)).1 h1
        exact (F49.C1Api.compat_neg_simple cs χ i a haP).1 h2
      obtain ⟨a', ha', rfl⟩ := (hL.1 a haP).1 hai
      exact ⟨a', ha', rfl⟩
    have hmem : ∀ c' : B' →₀ ℝ, (⟨Finsupp.mapDomain e c',
        F16.CoxeterSystem.geometricRepresentation cs ((if b then (1 : W) else (J0.toList.map cs.simple).prod) * ι q' *
          (if b then (1 : W) else (J0.toList.map cs.simple).prod)⁻¹) (xv χ (Finsupp.mapDomain e c'))⟩ : CPFVtx B) ∈ t →
        Finsupp.mapDomain e c' ∈ f := by
      intro c' hc'
      obtain ⟨a, ha, hav⟩ := (hfu _).1 (Finset.mem_union_left _ hc')
      have h := congrArg CPFVtx.root hav
      dsimp only at h
      rw [← h]
      exact ha
    refine ⟨(aPos cs').filter (fun a' => (⟨Finsupp.mapDomain e a',
        F16.CoxeterSystem.geometricRepresentation cs ((if b then (1 : W) else (J0.toList.map cs.simple).prod) * ι q' *
          (if b then (1 : W) else (J0.toList.map cs.simple).prod)⁻¹) (xv χ (Finsupp.mapDomain e a'))⟩ : CPFVtx B) ∈ t),
      ?_, q', ?_⟩
    · rw [F16.CpfApi.mem_gammaC_iff]
      refine ⟨Finset.filter_subset _ _, fun a' ha' c' hc' hac => ?_⟩
      obtain ⟨ha'P, ha't⟩ := Finset.mem_filter.1 ha'
      obtain ⟨hc'P, hc't⟩ := Finset.mem_filter.1 hc'
      have hne : Finsupp.mapDomain e a' ≠ Finsupp.mapDomain e c' :=
        fun h => hac (Finsupp.mapDomain_injective he h)
      exact (hL.2.2 a' ha'P c' hc'P).1 (hfg.2 _ (hmem a' ha't) _ (hmem c' hc't) hne)
    · ext v
      rw [Finset.mem_image]
      constructor
      · intro hv
        obtain ⟨a', ha', rfl⟩ := ht_root v hv
        exact ⟨a', Finset.mem_filter.2 ⟨ha', hv⟩, rfl⟩
      · rintro ⟨a', ha', rfl⟩
        exact (Finset.mem_filter.1 ha').2
  · rintro ⟨f', hf', q', rfl⟩
    have hf'g := (F16.CpfApi.mem_gammaC_iff χ' f').1 hf'
    have hun : (f'.image (fun a' => (⟨Finsupp.mapDomain e a',
        F16.CoxeterSystem.geometricRepresentation cs ((if b then (1 : W) else (J0.toList.map cs.simple).prod) * ι q' *
          (if b then (1 : W) else (J0.toList.map cs.simple).prod)⁻¹) (xv χ (Finsupp.mapDomain e a'))⟩ : CPFVtx B)) ∪
        (J0.image fun i => (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B))) ∈ cpf cs χ := by
      rw [F16.CpfApi.mem_cpf_iff]
      refine ⟨f'.image (Finsupp.mapDomain e) ∪ J0.image (fun i => (-simpleRoot i : B →₀ ℝ)), ?_,
        (if b then (1 : W) else (J0.toList.map cs.simple).prod) * ι q' *
          (if b then (1 : W) else (J0.toList.map cs.simple).prod)⁻¹, fun v => ?_⟩
      · rw [F16.CpfApi.mem_gammaC_iff]
        refine ⟨?_, ?_⟩
        · intro a ha
          rcases Finset.mem_union.1 ha with ha | ha
          · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
            exact hL.2.1 a' (hf'g.1 ha')
          · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
            exact hneg_apos i
        · intro a ha c hc' hac
          rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hc' with hc' | hc'
          · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
            obtain ⟨c', hc'', rfl⟩ := Finset.mem_image.1 hc'
            have hne : a' ≠ c' := fun h => hac (by rw [h])
            exact (hL.2.2 a' (hf'g.1 ha') c' (hf'g.1 hc'')).2 (hf'g.2 a' ha' c' hc'' hne)
          · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc'
            have haP := hL.2.1 a' (hf'g.1 ha')
            exact ((F49.C1Api.compat_c1 cs χ).1 _ (hneg_apos i) _ haP).1
              ((F49.C1Api.compat_neg_simple cs χ i _ haP).2 (hev a' i hi))
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
            obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hc'
            exact (F49.C1Api.compat_neg_simple cs χ i _ (hL.2.1 a' (hf'g.1 ha'))).2 (hev a' i hi)
          · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc'
            have hij : i ≠ j := fun h => hac (by rw [h])
            exact (F49.C1Api.compat_neg_simple cs χ i _ (hneg_apos j)).2 (negSimple_apply_ne i j hij)
      · rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
        constructor
        · rintro (⟨a', ha', rfl⟩ | ⟨i, hi, rfl⟩)
          · exact ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha'), rfl⟩
          · exact ⟨-simpleRoot i, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi),
              hfix q' _ (Finset.mem_image_of_mem _ hi)⟩
        · rintro ⟨a, ha, rfl⟩
          rcases Finset.mem_union.1 ha with ha | ha
          · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
            exact Or.inl ⟨a', ha', rfl⟩
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
            exact Or.inr ⟨i, hi, (hfix q' _ (Finset.mem_image_of_mem _ hi)).symm⟩
    have hdisj : Disjoint (f'.image (fun a' => (⟨Finsupp.mapDomain e a',
        F16.CoxeterSystem.geometricRepresentation cs ((if b then (1 : W) else (J0.toList.map cs.simple).prod) * ι q' *
          (if b then (1 : W) else (J0.toList.map cs.simple).prod)⁻¹) (xv χ (Finsupp.mapDomain e a'))⟩ : CPFVtx B)))
        (J0.image fun i => (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B)) := by
      rw [Finset.disjoint_left]
      intro v hv hv2
      obtain ⟨a', -, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨i, hi, h⟩ := Finset.mem_image.1 hv2
      have h1 := congrArg (fun r : CPFVtx B => r.root i) h
      dsimp only at h1
      rw [negSimple_apply_self, hev a' i hi] at h1
      norm_num at h1
    exact ⟨(F16.cpf_isComplex cs χ).2 _ hun _ Finset.subset_union_left, hdisj, hun⟩

theorem link_verts [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) (b : Bool)
    (hJ0 : ∀ i ∈ J0, χ.colour i = b) {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
    (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e)
    (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) (ι : W' →* W) (hι : ∀ k, ι (cs'.simple k) = cs.simple (e k)) (v : CPFVtx B) :
    v ∈ verts (link (cpf cs χ) (J0.image fun i => (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B))) ↔
      ∃ b' ∈ aPos cs', ∃ q' : W', v = ⟨Finsupp.mapDomain e b',
        F16.CoxeterSystem.geometricRepresentation cs ((if b then (1 : W) else (J0.toList.map cs.simple).prod) * ι q' * (if b then (1 : W) else (J0.toList.map cs.simple).prod)⁻¹) (xv χ (Finsupp.mapDomain e b'))⟩ := by
  classical
  rw [mem_verts_iff', link_faces cs χ J0 b hJ0 cs' χ' e he hrange hM hc ι hι]
  constructor
  · rintro ⟨f', hf', q', h⟩
    have hv : v ∈ f'.image (fun a' => (⟨Finsupp.mapDomain e a',
        F16.CoxeterSystem.geometricRepresentation cs ((if b then (1 : W) else (J0.toList.map cs.simple).prod) * ι q' *
          (if b then (1 : W) else (J0.toList.map cs.simple).prod)⁻¹) (xv χ (Finsupp.mapDomain e a'))⟩ : CPFVtx B)) := by
      rw [← h]
      exact Finset.mem_singleton_self v
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hv
    exact ⟨b', ((F16.CpfApi.mem_gammaC_iff χ' f').1 hf').1 hb', q', rfl⟩
  · rintro ⟨b', hb', q', rfl⟩
    refine ⟨{b'}, ?_, q', ?_⟩
    · rw [F16.CpfApi.mem_gammaC_iff]
      refine ⟨Finset.singleton_subset_iff.2 hb', fun a ha c hc' hac => ?_⟩
      rw [Finset.mem_singleton] at ha hc'
      exact absurd (ha.trans hc'.symm) hac
    · rw [Finset.image_singleton]

end Exports

end LinkDescApi

end F58
