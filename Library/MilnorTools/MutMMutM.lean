/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RegSmulIff
public import Library.ParkingComplex.Step78.PointedGlue

@[expose] public section

/-!
# The tropical cluster space, its charts, and the regular orbit space

HAND PROOF. (1) `mutM_mutM`, `mutT_mutT`: the mutation of a matrix at `k`, and the tropical change of coordinates, are involutions. The proof goes by the signs of the entries of the row and of the column `k`. The change of coordinates is continuous (`mutT_cont`).
(2) `atlasOf`: the pairs (matrix, change of coordinates) that can be reached from a matrix `v₀` are the vertices of an exchange graph; by (1) each step can be reversed, so the graph is connected and all the changes of coordinates are bijections. So each matrix has a tropical atlas.
(3) `chartH`: a point of the tropical space `X` is a compatible family of coordinates. The change of coordinates between two charts is a finite composition of maps as in (1), so it is continuous, and each chart is a homeomorphism.
(4) `orbH`: if `f` is a quotient map whose fibres are the orbits of a group, the orbit space is homeomorphic to the target.
(5) `unitProof_CLSPACE`: the earlier theorem `unitProof_CLCHART` gives a quotient map `p` from `V_ℂ` to pairs of real vectors. Its fibres are the orbits of `W`, and the regular points are the preimage of a set `S`. Composition with the chart of (3) gives a map to `X × X`, and (4) gives the homeomorphism of `V_ℂ / W` with `X × X` that takes the regular orbits to the set `𝒮`. The regular set is open, as a finite intersection of the sets
`{t u ≠ u}`, and it is path connected. So `𝒮` is open and path connected, and the regular set covers it with the group `W`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace CLCHART

open F1 F16 F74 CLJUMP CLSTAB

/-- the topology of the tropical cluster space: a point is the family of its coordinates in all charts, with the topology of the product -/
instance (A : TropAtlas) : TopologicalSpace A.X := inferInstanceAs (TopologicalSpace {w : ∀ s, A.I s → ℝ // ∀ s t, w t = A.φ s t (w s)})

def UNIT_CLSPACE : Prop :=
  (∀ (I : Type) [DecidableEq I] (v₀ : Matrix I I ℝ), ∃ (A : TropAtlas) (s₀ : A.V) (e : I ≃ A.I s₀), ∀ i j, A.v s₀ (e i) (e j) = v₀ i j) ∧
  (∀ (A : TropAtlas) (s : A.V), IsHomeomorph fun x : A.X => x.1 s) ∧
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs)
    (A : TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀), (∀ i j, A.v s₀ (e i) (e j) = v0 χ i j) →
    (∃ Ψ : MulAction.orbitRel.Quotient W (VC cs) ≃ₜ A.X × A.X, ∀ u : VC cs, Ψ (Quotient.mk _ u) ∈ A.S ↔ u ∈ Reg cs) ∧
    Nonempty (MulAction.orbitRel.Quotient W (Reg cs) ≃ₜ A.S) ∧ IsOpen A.S ∧ IsPathConnected A.S ∧ IsPathConnected (Reg cs) ∧
    ∃ q : Reg cs → A.S, IsQuotientCoveringMap q W ∧ IsCoveringMap q

end CLCHART

namespace CLCHART

open F1 F16 F74 CLJUMP CLSTAB

theorem mutM_mutM {I : Type} [DecidableEq I] (v : Matrix I I ℝ) (k : I) : mutM (mutM v k) k = v := by
  funext i j
  by_cases h : i = k ∨ j = k
  · simp only [mutM, ite_eq_left h, neg_neg]
  · have h1 : mutM v k i k = -v i k := by simp [mutM]
    have h2 : mutM v k k j = -v k j := by simp [mutM]
    have h3 : mutM (mutM v k) k i j = if 0 ≤ -v i k ∧ 0 ≤ -v k j then mutM v k i j + -v i k * -v k j else if -v i k ≤ 0 ∧ -v k j ≤ 0 then mutM v k i j - -v i k * -v k j else mutM v k i j := by
      conv_lhs => unfold mutM
      rw [ite_eq_right h]
      have h1' := h1; have h2' := h2
      unfold mutM at h1' h2'
      rw [h1', h2']; rfl
    rw [h3]
    have h4 : mutM v k i j = if 0 ≤ v i k ∧ 0 ≤ v k j then v i j + v i k * v k j else if v i k ≤ 0 ∧ v k j ≤ 0 then v i j - v i k * v k j else v i j := by
      unfold mutM; rw [ite_eq_right h]
    rw [h4]
    have key : ∀ p q c : ℝ, (if 0 ≤ -p ∧ 0 ≤ -q then (if 0 ≤ p ∧ 0 ≤ q then c + p * q else if p ≤ 0 ∧ q ≤ 0 then c - p * q else c) + -p * -q
        else if -p ≤ 0 ∧ -q ≤ 0 then (if 0 ≤ p ∧ 0 ≤ q then c + p * q else if p ≤ 0 ∧ q ≤ 0 then c - p * q else c) - -p * -q
        else (if 0 ≤ p ∧ 0 ≤ q then c + p * q else if p ≤ 0 ∧ q ≤ 0 then c - p * q else c)) = c := fun p q c => by
      simp only [Left.nonneg_neg_iff, Left.neg_nonpos_iff, neg_mul_neg]
      by_cases h1 : 0 ≤ p ∧ 0 ≤ q <;> by_cases h2 : p ≤ 0 ∧ q ≤ 0
      · have : p = 0 := le_antisymm h2.1 h1.1
        subst this; simp
      · rw [ite_eq_right h2, ite_eq_left h1, ite_eq_left h1]; ring
      · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]; ring
      · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2]
    exact key _ _ _

theorem mutT_mutT {I : Type} [DecidableEq I] (v : Matrix I I ℝ) (k : I) (w : I → ℝ) : mutT (mutM v k) k (mutT v k w) = w := by
  funext j
  have h0 : mutT v k w k = -w k := by simp [mutT]
  by_cases h : j = k
  · subst h; simp [mutT]
  · have h2 : mutM v k k j = -v k j := by simp [mutM]
    have h3 : mutT v k w j = if 0 ≤ v k j then w j + v k j * max 0 (w k) else w j + v k j * max 0 (-w k) := by unfold mutT; rw [ite_eq_right h]
    have h4 : mutT (mutM v k) k (mutT v k w) j = if 0 ≤ -v k j then mutT v k w j + -v k j * max 0 (-w k) else mutT v k w j + -v k j * max 0 (w k) := by
      conv_lhs => unfold mutT
      rw [ite_eq_right h, h2]
      have h0' := h0; have h3' := h3
      unfold mutT at h0' h3'
      rw [h0', neg_neg, h3']
      rw [← h3]
    rw [h4, h3]
    rcases lt_trichotomy (v k j) 0 with b | b | b
    · simp [b.le, not_le.2 b]
    · simp [b]
    · simp [b.le, not_le.2 b]

theorem mutT_cont {I : Type} [DecidableEq I] (v : Matrix I I ℝ) (k : I) : Continuous (mutT v k) := by
  refine continuous_pi fun j => ?_
  unfold mutT
  split_ifs
  · fun_prop
  · fun_prop
  · fun_prop

/-- the states of the labelled mutation: matrix and coordinate change -/
def St {I : Type} [DecidableEq I] (v₀ : Matrix I I ℝ) : Type := {p : Matrix I I ℝ × ((I → ℝ) → (I → ℝ)) // Reach v₀ p.1 p.2}

noncomputable def St.next {I : Type} [DecidableEq I] {v₀ : Matrix I I ℝ} (s : St v₀) (k : I) : St v₀ := ⟨(mutM s.1.1 k, mutT s.1.1 k ∘ s.1.2), .step k s.2⟩

theorem next_next {I : Type} [DecidableEq I] {v₀ : Matrix I I ℝ} (s : St v₀) (k : I) : (s.next k).next k = s :=
  Subtype.ext (Prod.ext (mutM_mutM _ _) (funext fun _ => mutT_mutT _ _ _))

theorem reach_bij {I : Type} [DecidableEq I] {v₀ v : Matrix I I ℝ} {f : (I → ℝ) → (I → ℝ)} (h : Reach v₀ v f) : Function.Bijective f := by
  induction h with
  | base => exact Function.bijective_id
  | @step u f k _ ih => exact (Function.bijective_iff_has_inverse.2 ⟨mutT (mutM u k) k, fun w => mutT_mutT _ _ w, fun w => by
      have := mutT_mutT (mutM u k) k w
      rwa [mutM_mutM] at this⟩).comp ih

theorem from_base {I : Type} [DecidableEq I] {v₀ v : Matrix I I ℝ} {f : (I → ℝ) → (I → ℝ)} (h : Reach v₀ v f) :
    Relation.ReflTransGen (fun a b : St v₀ => ∃ i, a.next i = b) ⟨(v₀, id), .base⟩ ⟨(v, f), h⟩ ∧ Relation.ReflTransGen (fun a b : St v₀ => ∃ i, a.next i = b) ⟨(v, f), h⟩ ⟨(v₀, id), .base⟩ := by
  induction h with
  | base => exact ⟨.refl, .refl⟩
  | @step u f k h ih =>
    have h1 : (St.next (v₀ := v₀) ⟨(u, f), h⟩ k).next k = ⟨(u, f), h⟩ := next_next _ k
    exact ⟨ih.1.tail ⟨k, rfl⟩, .head ⟨k, h1⟩ ih.2⟩

/-- the exchange graph of the labelled seeds of a matrix -/
noncomputable def atlasOf {I : Type} [DecidableEq I] (v₀ : Matrix I I ℝ) : TropAtlas where
  V := St v₀
  I _ := I
  dec _ := inferInstance
  v s := s.1.1
  tgt := St.next
  ρ _ _ := Equiv.refl I
  φ s t := t.1.2 ∘ (Equiv.ofBijective _ (reach_bij s.2)).symm
  φ_self s w := (Equiv.ofBijective _ (reach_bij s.2)).apply_symm_apply w
  φ_comp s t u w := by
    exact congrArg u.1.2 ((Equiv.ofBijective _ (reach_bij t.2)).symm_apply_apply _)
  mut_v _ _ _ _ := rfl
  mut_φ s i w j := congrFun (congrArg (mutT s.1.1 i) ((Equiv.ofBijective _ (reach_bij s.2)).apply_symm_apply w)) j
  conn s t := (from_base s.2).2.trans (from_base t.2).1

theorem φ_cont (A : TropAtlas) (s t : A.V) : Continuous (A.φ s t) := by
  induction A.conn s t with
  | refl => exact (continuous_id).congr fun w => (A.φ_self s w).symm
  | @tail b c _ h ih =>
    obtain ⟨i, rfl⟩ := h
    let _ := A.dec b
    have h1 : Continuous (A.φ b (A.tgt b i)) := continuous_pi fun j => by
      obtain ⟨j, rfl⟩ := (A.ρ b i).surjective j
      have h2 : (fun w => A.φ b (A.tgt b i) w (A.ρ b i j)) = fun w => mutT (A.v b) i w j := funext fun w => A.mut_φ b i w j
      rw [h2]; exact (continuous_apply j).comp (mutT_cont _ _)
    exact (h1.comp ih).congr fun w => A.φ_comp _ _ _ w

/-- each chart is a homeomorphism -/
def chartH (A : TropAtlas) (s : A.V) : A.X ≃ₜ (A.I s → ℝ) where
  toFun x := x.1 s
  invFun w := ⟨fun t => A.φ s t w, fun t u => (A.φ_comp s t u w).symm⟩
  left_inv x := Subtype.ext (funext fun t => (x.2 s t).symm)
  right_inv w := A.φ_self s w
  continuous_toFun := (continuous_apply s).comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun t => φ_cont A s t) _

theorem orbH {G X Y : Type} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Topology.IsQuotientMap f) (h : ∀ u v, f u = f v ↔ MulAction.orbitRel G X u v) :
    ∃ Φ : MulAction.orbitRel.Quotient G X ≃ₜ Y, ∀ u, Φ (Quotient.mk _ u) = f u := by
  have h1 : ∀ s : Setoid X, s = Setoid.ker f → ∃ Φ : Quotient s ≃ₜ Y, ∀ u, Φ (Quotient.mk _ u) = f u := by
    rintro _ rfl
    refine ⟨(Equiv.ofBijective (Quotient.lift f fun _ _ h => h) ⟨?_, ?_⟩).toHomeomorphOfIsInducing ?_, fun _ => rfl⟩
    · rintro ⟨u⟩ ⟨v⟩ h; exact Quotient.sound h
    · intro y; obtain ⟨u, rfl⟩ := hf.surjective y; exact ⟨Quotient.mk _ u, rfl⟩
    · refine ⟨le_antisymm (continuous_iff_le_induced.1 (hf.continuous.quotient_lift _)) fun U hU => ?_⟩
      have h2 : IsOpen (Quotient.lift f (fun _ _ h => h : ∀ a b, (Setoid.ker f) a b → f a = f b) '' U) := by
        rw [← hf.isOpen_preimage]
        convert hU.preimage (continuous_quotient_mk' (s := Setoid.ker f)) using 1
        ext u
        constructor
        · rintro ⟨⟨v⟩, hv, hvu⟩
          show Quotient.mk (Setoid.ker f) u ∈ U
          rw [← show Quotient.mk (Setoid.ker f) v = Quotient.mk (Setoid.ker f) u from Quotient.sound hvu]; exact hv
        · intro hu; exact ⟨_, hu, rfl⟩
      refine ⟨_, h2, Set.preimage_image_eq _ ?_⟩
      rintro ⟨u⟩ ⟨v⟩ h; exact Quotient.sound h
  exact h1 _ (Setoid.ext fun u v => (h u v).symm)

theorem unitProof_CLSPACE : UNIT_CLSPACE := by
  refine ⟨fun I _ v₀ => ⟨atlasOf v₀, ⟨(v₀, id), .base⟩, Equiv.refl I, fun _ _ => rfl⟩, fun A s => (chartH A s).isHomeomorph, ?_⟩
  intro B W _ _ M _ _ cs hM χ A s₀ e he
  obtain ⟨ω, hω⟩ := F20.Glue.exists_isFundamentalWeights cs
  obtain ⟨k, hk⟩ := F78.PointedGlue.decorationExists_glue B W M cs hM χ
  obtain ⟨h1, h2, -⟩ := unitProof_CLCHART.2 B W M cs hM χ ω hω k hk
  obtain ⟨p, hp, -⟩ := h1
  obtain ⟨hq, hpr, hf, hpre, -, hpc, hm, hcov, hcov'⟩ := h2 p hp
  have hA := (atlas_S A e he).2
  let c : A.X ≃ₜ (B → ℝ) := (chartH A s₀).trans (Homeomorph.piCongrLeft (Y := fun _ : B => ℝ) e.symm)
  have hc : ∀ x i, c x i = x.1 s₀ (e i) := fun x i => by
    show (Homeomorph.piCongrLeft (Y := fun _ : B => ℝ) e.symm) (x.1 s₀) i = _
    have := Equiv.piCongrLeft_apply_apply (P := fun _ : B => ℝ) e.symm (x.1 s₀) (e i)
    rw [Equiv.symm_apply_apply] at this
    exact this
  let C : A.X × A.X ≃ₜ (B → ℝ) × (B → ℝ) := c.prodCongr c
  have hC : ∀ z, C z ∈ S (v0 χ) ↔ z ∈ A.S := fun z => by
    rw [hA z]
    have : C z = ((fun i => z.1.1 s₀ (e i), fun i => z.2.1 s₀ (e i)) : (B → ℝ) × (B → ℝ)) := Prod.ext (funext fun i => hc z.1 i) (funext fun i => hc z.2 i)
    rw [this]
  let p' : VC cs → A.X × A.X := C.symm ∘ p
  have hq' : Topology.IsQuotientMap p' := C.symm.isQuotientMap.comp hq
  have hmem : ∀ u, p' u ∈ A.S ↔ u ∈ Reg cs := fun u => by
    rw [← hC, ← hpre]; show C (C.symm (p u)) ∈ S (v0 χ) ↔ p u ∈ S (v0 χ); rw [Homeomorph.apply_symm_apply]
  have hf' : ∀ u v, p' u = p' v ↔ (MulAction.orbitRel W (VC cs)) u v := fun u v => (C.symm.injective.eq_iff.trans (hf u v)).trans Iff.rfl
  have hopen : IsOpen (Reg cs) := by
    have : Reg cs = ⋂ t : {t : W // cs.IsReflection t}, {e | t.1 • e ≠ e} := by ext u; simp [Reg]
    rw [this]
    have : T2Space (VC cs) := inferInstanceAs (T2Space ((B → ℝ) × (B → ℝ)))
    exact isOpen_iInter_of_finite fun t => isOpen_ne_fun (cont_smul cs t.1) continuous_id
  have hSo : IsOpen A.S := by
    rw [← hq'.isOpen_preimage, show p' ⁻¹' A.S = Reg cs from Set.ext hmem]; exact hopen
  have hm' : Set.MapsTo p' (Reg cs) A.S := fun u hu => (hmem u).2 hu
  let D : S (v0 χ) ≃ₜ A.S := C.symm.subtype fun z => by rw [← hC, Homeomorph.apply_symm_apply]
  let q : Reg cs → A.S := D ∘ hm.restrict p (Reg cs) (S (v0 χ))
  have hqc : IsQuotientCoveringMap q W := by
    refine { toIsQuotientMap := D.isQuotientMap.comp hcov.toIsQuotientMap, continuous_const_smul := hcov.continuous_const_smul, apply_eq_iff_mem_orbit := fun {u v} => ?_, disjoint := hcov.disjoint }
    exact D.injective.eq_iff.trans hcov.apply_eq_iff_mem_orbit
  obtain ⟨Ψ, hΨ⟩ := orbH hq' hf'
  obtain ⟨Θ, -⟩ := orbH hqc.toIsQuotientMap fun u v => hqc.apply_eq_iff_mem_orbit
  refine ⟨⟨Ψ, fun u => by rw [hΨ]; exact hmem u⟩, ⟨Θ⟩, hSo, ?_, hpc, q, hqc, hqc.isCoveringMap⟩
  have : p' '' Reg cs = A.S := by rw [← show p' ⁻¹' A.S = Reg cs from Set.ext hmem]; exact Set.image_preimage_eq _ hq'.surjective
  rw [← this]
  exact hpc.image hq'.continuous

end CLCHART
