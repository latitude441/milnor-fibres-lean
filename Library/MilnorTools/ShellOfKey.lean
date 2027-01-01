/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.BrOfLe
public import Library.MilnorTools.TauImageLabels
public import Library.MilnorTools.MapMemFacesPush

@[expose] public section

/-!
# The parking complex at level one and its positive part are shellable

HAND PROOF. (1) `unitProof_TCON`: for each face `f` of the cluster complex there is a facet `C ⊇ f` such that the wall roots of `C ∖ f` are the simple roots of the positive roots orthogonal to `f`, all with the sign `+`, and one with the sign `-`. The proof (`cones`) is by induction on the number of labels that `f` needs to be a facet. If a simple root `α_i` of the colour of the sign is orthogonal
to `f`, then `f` with the label `-α_i` is a larger face, and a facet for it is one for `f` (`grow`). Otherwise the product of one colour class carries `f` to a face with the other sign (`turn`). The number of these turns is finite: take a label `b` that can be added to `f`; after finitely many turns it is a negative simple root (`hit_exists`), and then the first case holds.
(2) `shell_of_key`: let the facets of a complex have keys in a linear order and restriction faces such that a face of `F_i` that does not contain the restriction face is in a facet with a smaller key, and a face that contains it is only in facets with larger keys. Then the facets, sorted by the key, are a shelling.
(3) `sheets`: a facet of the parking complex is a cluster `C` with an element `z` of `W`. Order the facets by the length of `z`, and then by the value of a linear form at a point `p_C` of the cluster, from large to small. The element `z` is the shortest one of its coset for `f` exactly if it keeps the positive roots orthogonal to `f` positive (`coset_min`): if it does not, a reflection
makes it shorter (`shorter`). With (1) the clusters over `f` have one with the largest value (`value_lt`). So (2) applies.
(4) `whole` uses points in the cones of the clusters (`HXORDFAux.support_points`) and gives the shelling of the complex, with facets of `n` vertices. `positive` is the same for the positive part. `unitProof_CPFS` is the pair.

FIDELITY. This is a support file. It states no printed result of the paper. It is the level `m = 1`.
-/

namespace CPFS

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder

section Pos

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
noncomputable def cpfPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Finset (Finset (CPFVtx B)) :=
  letI : Fintype W := Fintype.ofFinite W
  (((gammaC χ).filter fun f => ∀ a ∈ f, a ∈ positiveRoots cs) ×ˢ (Finset.univ : Finset W)).image fun p =>
    p.1.image fun a => (⟨a, CoxeterSystem.geometricRepresentation cs p.2 (xv χ a)⟩ : CPFVtx B)

end Pos

/-- **THE WHOLE COMPLEX**: for every finite irreducible Coxeter system (one node and non-crystallographic ones included) and every colouring `χ` of the nodes by two classes of
pairwise commuting simple reflections, the complex `CPF(W)` of cluster parking functions (`m = 1`) is pure and shellable, and its facets have as many vertices as there are nodes. -/
def CPFS_A : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ χ : Bicolouring cs, SHL.Shellable (cpf cs χ) ∧ dim (cpf cs χ) + 1 = (Fintype.card B : ℤ)

/-- **THE POSITIVE PART**: the same for the positive part of `CPF(W)`. -/
def CPFS_B : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ χ : Bicolouring cs, SHL.Shellable (cpfPos cs χ) ∧ dim (cpfPos cs χ) + 1 = (Fintype.card B : ℤ)

def UNIT_CPFS : Prop := CPFS_A ∧ CPFS_B

end CPFS

namespace TCON

open F1 F16 F18 HXRF DIMC

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `Π_f`: the simple roots of the positive roots that are orthogonal to all vectors `y_a`, `a ∈ f`. -/
def Pif (Q : CoxFactor) (y : (Q.B →₀ ℝ) → (Q.B →₀ ℝ)) (f : Finset (Q.B →₀ ℝ)) : Set (Q.B →₀ ℝ) :=
  Smp Q (PS Q 1 (RP Q (y '' (↑f : Set (Q.B →₀ ℝ)))))

/-- `g` is, with the sign `σ`, the wall root of the set `C` opposite to its element `k`: `σ (g, y_k) > 0` and `(g, y_a) = 0` for the other `a ∈ C`. -/
def WallAt (Q : CoxFactor) (y : (Q.B →₀ ℝ) → (Q.B →₀ ℝ)) (σ : ℝ) (C : Finset (Q.B →₀ ℝ)) (g k : Q.B →₀ ℝ) : Prop :=
  0 < σ * bf Q g (y k) ∧ ∀ a ∈ C, a ≠ k → bf Q g (y a) = 0

/-- `C / f = σ D_f`: `C` is a face with `n` labels that contains `f`, the wall root of every `k ∈ C - f` is in `Π_f` with the sign `σ`, and every root of `Π_f` is such a wall root. -/
def ConeAt (Q : CoxFactor) (G : Finset (Finset (Q.B →₀ ℝ))) (y : (Q.B →₀ ℝ) → (Q.B →₀ ℝ)) (σ : ℝ) (f C : Finset (Q.B →₀ ℝ)) : Prop :=
  C ∈ G ∧ f ⊆ C ∧ C.card = Fintype.card Q.B ∧ (∀ k ∈ C, k ∉ f → ∃ g ∈ Pif Q y f, WallAt Q y σ C g k) ∧
    ∀ g ∈ Pif Q y f, ∃ k ∈ C, k ∉ f ∧ WallAt Q y σ C g k

/-- **TWO CONES**: for every face `f` of the cluster complex there is a facet `C` with `C / f = D_f` and a facet `C` with `C / f = -D_f` (vectors `λ_a`). -/
def UNIT_TCON : Prop :=
  ∀ (Q : CoxFactor), ∀ f ∈ gammaC Q.chi, (∃ C, ConeAt Q (gammaC Q.chi) (lam Q) 1 f C) ∧ ∃ C, ConeAt Q (gammaC Q.chi) (lam Q) (-1) f C

end TCON

namespace HXTCONAux

open F1 F16 F18 HXRF DIMC TCON F16.Glue

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable (Q : CoxFactor)

/-- The sign of the weight `λ` of the negative simple roots of the colour `d`. -/
def sg (d : Bool) : ℝ := if d = true then -1 else 1

theorem sg_not (d : Bool) : sg (!d) = -sg d := by cases d <;> simp [sg]

theorem sg_sq (d : Bool) : sg d * sg d = 1 := by cases d <;> simp [sg]

theorem pair_simple (i : Q.B) (a : Q.B →₀ ℝ) :
    bf Q (simpleRoot i) (lam Q a) = -(sg (Q.chi.colour i) * a i) / 2 := by
  rw [U09b2Aux.pair_comm, LD4Aux.U09b2Aux.lam_pair]
  unfold sg
  split <;> ring

theorem pair_neg (i : Q.B) (g : Q.B →₀ ℝ) :
    bf Q g (lam Q (-simpleRoot i)) = sg (Q.chi.colour i) * g i / 2 := by
  rw [LD3AAux.lam_negative_simple]
  change F16.CoxeterMatrix.geometricForm Q.M g (_ • _) = _
  rw [map_smul, smul_eq_mul]
  change _ * bf Q g (omegaV Q i) = _
  rw [U09b2Aux.omega_pair]
  unfold sg
  ring

theorem bf_grp (w : Q.G) (x y : Q.B →₀ ℝ) : bf Q (grp Q w x) (grp Q w y) = bf Q x y :=
  geometricForm_geometricRepresentation Q.cs w x y

theorem neg_label (i : Q.B) : (-simpleRoot i : Q.B →₀ ℝ) ∈ aPos Q.cs :=
  (mem_aPos Q.cs _).2 (Or.inr ⟨i, rfl⟩)

theorem labels {C : Finset (Q.B →₀ ℝ)} (hC : C ∈ gammaC Q.chi) : C ⊆ aPos Q.cs :=
  ((CpfApi.mem_gammaC_iff Q.chi C).1 hC).1

theorem coord_zero {C : Finset (Q.B →₀ ℝ)} (hC : C ∈ gammaC Q.chi) {i : Q.B} (hi : -simpleRoot i ∈ C)
    {a : Q.B →₀ ℝ} (ha : a ∈ C) (hne : a ≠ -simpleRoot i) : a i = 0 := by
  obtain ⟨hl, hc⟩ := (CpfApi.mem_gammaC_iff Q.chi C).1 hC
  exact (F49.C1Api.compat_neg_simple Q.cs Q.chi i a (hl ha)).1 (hc _ hi _ ha hne.symm)

theorem insert_neg {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi) {i : Q.B} (h0 : ∀ a ∈ f, a i = 0) :
    insert (-simpleRoot i) f ∈ gammaC Q.chi := by
  classical
  obtain ⟨hl, hc⟩ := (CpfApi.mem_gammaC_iff Q.chi f).1 hf
  have key (a) (ha : a ∈ f) : Compat Q.chi (-simpleRoot i) a :=
    (F49.C1Api.compat_neg_simple Q.cs Q.chi i a (hl ha)).2 (h0 a ha)
  refine (CpfApi.mem_gammaC_iff Q.chi _).2 ⟨Finset.insert_subset (neg_label Q i) hl, ?_⟩
  intro a ha b hb hab
  rcases Finset.mem_insert.1 ha with rfl | ha <;> rcases Finset.mem_insert.1 hb with rfl | hb
  · exact (hab rfl).elim
  · exact key b hb
  · exact (F44.Bridge.compat_symm Q.cs Q.irr Q.chi (neg_label Q i) (hl ha) hab.symm).1 (key a ha)
  · exact hc a ha b hb hab

theorem pif_pos {y : (Q.B →₀ ℝ) → (Q.B →₀ ℝ)} {f : Finset (Q.B →₀ ℝ)} {g : Q.B →₀ ℝ} (hg : g ∈ Pif Q y f) :
    IsPosRoot Q g := by
  have h := hg.1.2
  simpa only [inv_one, U09b3Aux.one_apply] using h

theorem pif_perp {y : (Q.B →₀ ℝ) → (Q.B →₀ ℝ)} {f : Finset (Q.B →₀ ℝ)} {g : Q.B →₀ ℝ} (hg : g ∈ Pif Q y f)
    {a : Q.B →₀ ℝ} (ha : a ∈ f) : bf Q g (y a) = 0 := hg.1.1.2 _ ⟨a, ha, rfl⟩

theorem zero_coord : DZER.DZER_A := by
  classical
  intro Q S hS i hi y hy hne
  have systems := DSYS.unitProof_DSYS
  let X := HXRF.lam Q '' (↑S : Set (Q.B →₀ ℝ))
  have hs := HXDZERAux.simple_mem systems.2.2.1 Q X i hi
  obtain ⟨q, _, hq⟩ := (systems.2.2.2.1 Q X 1).1 (fun z => if z = F16.simpleRoot i then (1 : ℝ) else 0)
  have hd := HXDZERAux.dominant_of_simple systems.1 Q X q (by
    intro z hz
    rw [hq z hz]
    split <;> norm_num)
  have hcoord (a) (ha : a ∈ S) : a i = 0 := by
    have h := hi.2 _ ⟨a, ha, rfl⟩
    rw [HXRF.LD4Aux.U09b2Aux.pair_comm, HXRF.LD4Aux.U09b2Aux.lam_pair] at h
    split at h <;> linarith
  apply (HXRF.LD4Aux.faceWall_of_clusterFlat HXRF.LD4Aux.cluster_flat) Q S i q hS hcoord
  · intro r hr hperp
    apply hd
    refine ⟨⟨hr.1, ?_⟩, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact hperp a ha
    · rw [inv_one, HXRF.U09pAux.grp_one]
      exact hr
  · rw [HXRF.LD4Aux.U09b2Aux.pair_comm, hq _ hs, ite_eq_left rfl]
    norm_num
  · exact hy.1.1.1
  · exact fun a ha => hy.1.1.2 _ ⟨a, ha, rfl⟩
  · simpa [hne] using hq y hy

/-- The simple roots after `-α_i` has been added to the face: those without `α_i`-coefficient. -/
theorem pif_insert (f : Finset (Q.B →₀ ℝ)) (i : Q.B) :
    Pif Q (lam Q) (insert (-simpleRoot i) f) = {g | g ∈ Pif Q (lam Q) f ∧ g i = 0} := by
  classical
  let X := lam Q '' (↑f : Set (Q.B →₀ ℝ))
  have cut : RP Q (lam Q '' (↑(insert (-simpleRoot i) f) : Set (Q.B →₀ ℝ))) = RP Q (insert (omegaV Q i) X) := by
    rw [Finset.coe_insert, Set.image_insert_eq, LD3AAux.lam_negative_simple]
    ext a
    change (_ ∧ ∀ v ∈ insert _ X, bf Q a v = 0) ↔ (_ ∧ ∀ v ∈ insert _ X, bf Q a v = 0)
    simp only [Set.forall_mem_insert]
    have hc : ((if Q.chi.colour i then -1 else 1 : ℝ)/2) ≠ 0 := by split <;> norm_num
    simp [bf, map_smul, smul_eq_mul, hc]
  have dom : ∀ a ∈ Smp Q (PS Q 1 (RP Q X)), 0 ≤ bf Q a (omegaV Q i) := by
    intro a ha
    rw [U09b2Aux.omega_pair]
    exact (pif_pos Q (y := lam Q) (f := f) ha).2 i
  unfold Pif
  rw [cut, DSYS.unitProof_DSYS.2.1 Q X 1 (omegaV Q i) dom]
  ext g
  simp only [Set.mem_ofPred_eq, U09b2Aux.omega_pair]
  rfl

/-- Step 1: from the face with `-α_i` back to the face without it. -/
theorem grow {f C : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi) (i : Q.B)
    (hi : simpleRoot i ∈ RP Q (lam Q '' (↑f : Set (Q.B →₀ ℝ))))
    (h : ConeAt Q (gammaC Q.chi) (lam Q) (sg (Q.chi.colour i)) (insert (-simpleRoot i) f) C) :
    ConeAt Q (gammaC Q.chi) (lam Q) (sg (Q.chi.colour i)) f C := by
  classical
  obtain ⟨hC, hsub, hcard, h1, h2⟩ := h
  have hiC : -simpleRoot i ∈ C := hsub (Finset.mem_insert_self _ _)
  have hif : -simpleRoot i ∉ f := by
    intro h
    have h0 := hi.2 _ ⟨_, h, rfl⟩
    rw [pair_neg] at h0
    cases hc : Q.chi.colour i <;> simp [sg, hc, simpleRoot] at h0
  have hsimple : simpleRoot i ∈ Pif Q (lam Q) f := HXDZERAux.simple_mem DSYS.unitProof_DSYS.2.2.1 Q _ i hi
  have hwall : WallAt Q (lam Q) (sg (Q.chi.colour i)) C (simpleRoot i) (-simpleRoot i) := by
    refine ⟨?_, fun a ha hne => ?_⟩
    · rw [pair_neg]
      cases hc : Q.chi.colour i <;> (simp [sg, simpleRoot]; try norm_num)
    · rw [pair_simple, coord_zero Q hC hiC ha hne]
      simp
  refine ⟨hC, fun a ha => hsub (Finset.mem_insert_of_mem ha), hcard, ?_, ?_⟩
  · intro k hk hkf
    by_cases hki : k = -simpleRoot i
    · exact ⟨_, hsimple, hki ▸ hwall⟩
    · obtain ⟨g, hg, hw⟩ := h1 k hk (by simp [hki, hkf])
      rw [pif_insert] at hg
      exact ⟨g, hg.1, hw⟩
  · intro g hg
    by_cases hgi : g = simpleRoot i
    · exact ⟨_, hiC, hif, hgi ▸ hwall⟩
    · obtain ⟨k, hk, hkf, hw⟩ := h2 g (by
        rw [pif_insert]
        exact ⟨hg, zero_coord Q f hf i hi g hg hgi⟩)
      exact ⟨k, hk, fun h => hkf (Finset.mem_insert_of_mem h), hw⟩

/-- The rotation of the class `e` on the labels. -/
noncomputable abbrev tau (e : Bool) := F49.tauC Q.chi e

theorem tau_mem (e : Bool) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) : tau Q e a ∈ aPos Q.cs :=
  (F49.BaseApi.tau_aPos16 Q.cs Q.chi).1 e a ha

theorem tau_tau (e : Bool) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) : tau Q e (tau Q e a) = a :=
  (F49.BaseApi.tau_eq16 Q.cs Q.chi).2.2.2 e a ha

theorem tau_inj (e : Bool) {a b : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (hb : b ∈ aPos Q.cs) (h : tau Q e a = tau Q e b) : a = b := by
  rw [← tau_tau Q e ha, h, tau_tau Q e hb]

theorem tau_fix {e : Bool} {i : Q.B} (hi : Q.chi.colour i ≠ e) : tau Q e (-simpleRoot i) = -simpleRoot i :=
  ite_eq_left ⟨i, hi, rfl⟩

theorem tau_lin {e : Bool} {a : Q.B →₀ ℝ} (h : ∀ i, Q.chi.colour i ≠ e → a ≠ -simpleRoot i) :
    tau Q e a = grp Q (Q.chi.prod e) a := by
  apply ite_eq_right
  rintro ⟨i, hi, he⟩
  exact h i hi he

theorem tau_face (e : Bool) {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi) : f.image (tau Q e) ∈ gammaC Q.chi := by
  classical
  obtain ⟨hl, hc⟩ := (CpfApi.mem_gammaC_iff Q.chi f).1 hf
  refine (CpfApi.mem_gammaC_iff Q.chi _).2 ⟨HXORDFAux.tau_image_labels Q e hl, ?_⟩
  intro a' ha' b' hb' hab
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
  exact HXU06.U06rAux.tau_compat Q e ⟨a, hl ha⟩ ⟨b, hl hb⟩ (hc a ha b hb (fun h => hab (h ▸ rfl)))

theorem tau_card (e : Bool) {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi) : (f.image (tau Q e)).card = f.card :=
  Finset.card_image_of_injOn fun _ ha _ hb h => tau_inj Q e (labels Q hf ha) (labels Q hf hb) h

theorem tau_back (e : Bool) {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) :
    tau Q e a ∈ f.image (tau Q e) ↔ a ∈ f := by
  classical
  refine ⟨fun h => ?_, Finset.mem_image_of_mem _⟩
  obtain ⟨b, hb, he⟩ := Finset.mem_image.1 h
  exact tau_inj Q e (labels Q hf hb) ha he ▸ hb

theorem smp_map (w : Q.G) (hw : ∀ x, grp Q w (grp Q w x) = x) {P R : Set (Q.B →₀ ℝ)}
    (h1 : ∀ x ∈ P, grp Q w x ∈ R) (h2 : ∀ x ∈ R, grp Q w x ∈ P) {a : Q.B →₀ ℝ} (ha : a ∈ Smp Q P) :
    grp Q w a ∈ Smp Q R := by
  refine ⟨h1 _ ha.1, fun hs => ha.2 ?_⟩
  have key : ∀ x ∈ Submodule.span NNReal (R \ {grp Q w a}), grp Q w x ∈ Submodule.span NNReal (P \ {a}) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      refine Submodule.subset_span ⟨h2 _ hx.1, fun he => hx.2 ?_⟩
      have he' : grp Q w x = a := he
      change x = grp Q w a
      rw [← he', hw]
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      change grp Q w ((c : ℝ) • x) ∈ _
      rw [map_smul]
      exact Submodule.smul_mem _ c hx
  have h := key _ hs
  rwa [hw] at h

/-- Step 2: the rotation. `d` is the colour of the sign, `f` contains `-α_i` or has `α_i ∉ Φ_f` for all `i` of the colour `d`; then `C / f = σ D_f` for the rotated facet of `C' / f' = -σ D_f'`. -/
theorem turn {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi) (d : Bool)
    (sat : ∀ i, Q.chi.colour i = d → simpleRoot i ∉ RP Q (lam Q '' (↑f : Set (Q.B →₀ ℝ))))
    {C' : Finset (Q.B →₀ ℝ)} (h : ConeAt Q (gammaC Q.chi) (lam Q) (-sg d) (f.image (tau Q (!d))) C') :
    ConeAt Q (gammaC Q.chi) (lam Q) (sg d) f (C'.image (tau Q (!d))) := by
  classical
  obtain ⟨hC, hsub, hcard, h1, h2⟩ := h
  set f' := f.image (tau Q (!d)) with hf'd
  have hf' : f' ∈ gammaC Q.chi := tau_face Q _ hf
  have hcol (i : Q.B) : Q.chi.colour i ≠ !d ↔ Q.chi.colour i = d := by cases Q.chi.colour i <;> cases d <;> simp
  let I := Finset.univ.filter fun i : Q.B => Q.chi.colour i = d ∧ -simpleRoot i ∉ f
  have hI (i : Q.B) (hi : i ∈ I) : Q.chi.colour i = d := (Finset.mem_filter.1 hi).2.1
  have comm : (↑I : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
    fun i hi j hj _ => Q.chi.comm i j ((hI i hi).trans (hI j hj).symm)
  let w := I.noncommProd Q.cs.simple comm
  have act (x : Q.B →₀ ℝ) : grp Q w x = x - ∑ i ∈ I, (2 * bf Q x (simpleRoot i)) • simpleRoot i :=
    U09b2Aux.colour_sum Q d I hI comm x
  have orth (i j : Q.B) (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) : bf Q (simpleRoot i) (simpleRoot j) = 0 :=
    geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hij ((hI i hi).trans (hI j hj).symm)
  have flip (x : Q.B →₀ ℝ) (j : Q.B) (hj : j ∈ I) : bf Q (grp Q w x) (simpleRoot j) = -bf Q x (simpleRoot j) := by
    rw [act]
    unfold bf
    rw [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply, Finset.sum_eq_single j]
    · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, geometricForm_simpleRoot_self]
      ring
    · intro i hi hij
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_eq_zero_of_right _ (orth i j hi hj hij)
    · exact fun h => (h hj).elim
  have invol (x : Q.B →₀ ℝ) : grp Q w (grp Q w x) = x := by
    rw [act (grp Q w x), Finset.sum_congr rfl (fun j hj => by rw [flip x j hj]), act x]
    simp
  have neg_iff (i : Q.B) (hi : Q.chi.colour i = d) : -simpleRoot i ∈ f' ↔ -simpleRoot i ∈ f := by
    have h := tau_back Q (!d) hf (neg_label Q i)
    rwa [tau_fix Q ((hcol i).2 hi)] at h
  have negC (i : Q.B) (hi : Q.chi.colour i = d) (hin : -simpleRoot i ∈ C') : -simpleRoot i ∈ f := by
    by_contra hn
    obtain ⟨g, hg, hw, _⟩ := h1 _ hin (fun h => hn ((neg_iff i hi).1 h))
    rw [pair_neg, hi] at hw
    have hp := (pif_pos Q hg).2 i
    have hs := sg_sq d
    nlinarith
  have key {D : Finset (Q.B →₀ ℝ)} (hD : D ∈ gammaC Q.chi) (hn : ∀ i, Q.chi.colour i = d → (-simpleRoot i ∈ D ↔ -simpleRoot i ∈ f))
      {a : Q.B →₀ ℝ} (ha : a ∈ D) :
      ((∀ i, Q.chi.colour i = d → a ≠ -simpleRoot i) → lam Q (tau Q (!d) a) = -grp Q w (lam Q a)) ∧
        (lam Q (tau Q (!d) a) = -grp Q w (lam Q a) ∨ lam Q (tau Q (!d) a) = grp Q w (lam Q a)) := by
    by_cases hneg : ∃ i, Q.chi.colour i = d ∧ a = -simpleRoot i
    · obtain ⟨i, hi, rfl⟩ := hneg
      have hif := (hn i hi).1 ha
      refine ⟨fun h => (h i hi rfl).elim, Or.inr ?_⟩
      rw [tau_fix Q ((hcol i).2 hi), act, Finset.sum_eq_zero, sub_zero]
      intro j hj
      have hij : j ≠ i := fun h => (Finset.mem_filter.1 hj).2.2 (h ▸ hif)
      rw [U09b2Aux.pair_comm, pair_neg]
      simp [simpleRoot, hij]
    · have hl : lam Q (tau Q (!d) a) = -grp Q w (lam Q a) := by
        rw [tau_lin Q (fun i hi he => hneg ⟨i, (hcol i).1 hi, he⟩)]
        have hc := HXDSORAux.lam_col Q (!d) a
        rw [Bool.not_not] at hc
        refine hc.trans (congrArg Neg.neg ?_)
        have hp : grp Q (Q.chi.prod d) (lam Q a) = lam Q a -
            ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = d), (2 * bf Q (lam Q a) (simpleRoot i)) • simpleRoot i :=
          U09b2Aux.colour_sum Q d _ (fun i hi => (Finset.mem_filter.1 hi).2) _ _
        change grp Q (Q.chi.prod d) (lam Q a) = _
        rw [hp, act]
        congr 1
        symm
        apply Finset.sum_subset
        · exact fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, hI i hi⟩
        · intro i hi hiI
          have hid := (Finset.mem_filter.1 hi).2
          have hif : -simpleRoot i ∈ f := by
            by_contra hn'
            exact hiI (Finset.mem_filter.2 ⟨Finset.mem_univ _, hid, hn'⟩)
          rw [U09b2Aux.pair_comm, pair_simple, coord_zero Q hD ((hn i hid).2 hif) ha (fun he => hneg ⟨i, hid, he⟩)]
          simp
      exact ⟨fun _ => hl, Or.inl hl⟩
  have perp_move {D : Finset (Q.B →₀ ℝ)} (hD : D ∈ gammaC Q.chi) (hn : ∀ i, Q.chi.colour i = d → (-simpleRoot i ∈ D ↔ -simpleRoot i ∈ f))
      {a r : Q.B →₀ ℝ} (ha : a ∈ D) (hr : bf Q r (lam Q a) = 0) : bf Q (grp Q w r) (lam Q (tau Q (!d) a)) = 0 := by
    have hz : bf Q (grp Q w r) (grp Q w (lam Q a)) = 0 := by rw [bf_grp, hr]
    rcases (key hD hn ha).2 with h | h
    · rw [h]
      unfold bf at hz ⊢
      rw [map_neg, hz, neg_zero]
    · rw [h, hz]
  have nCC' : ∀ i, Q.chi.colour i = d → (-simpleRoot i ∈ C' ↔ -simpleRoot i ∈ f) :=
    fun i hi => ⟨negC i hi, fun h => hsub ((neg_iff i hi).2 h)⟩
  have rp1 : ∀ r ∈ RP Q (lam Q '' (↑f' : Set (Q.B →₀ ℝ))), grp Q w r ∈ RP Q (lam Q '' (↑f : Set (Q.B →₀ ℝ))) := by
    rintro r ⟨hr, hp⟩
    refine ⟨geometricRepresentation_mem_roots Q.cs w hr, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have haf : a ∈ f := ha
    have h := perp_move hf' neg_iff (Finset.mem_image_of_mem (tau Q (!d)) haf) (hp _ ⟨_, Finset.mem_image_of_mem (tau Q (!d)) haf, rfl⟩)
    rwa [tau_tau Q _ (labels Q hf haf)] at h
  have rp2 : ∀ r ∈ RP Q (lam Q '' (↑f : Set (Q.B →₀ ℝ))), grp Q w r ∈ RP Q (lam Q '' (↑f' : Set (Q.B →₀ ℝ))) := by
    rintro r ⟨hr, hp⟩
    refine ⟨geometricRepresentation_mem_roots Q.cs w hr, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (show b ∈ f' from hb)
    exact perp_move hf (fun _ _ => Iff.rfl) ha (hp _ ⟨a, ha, rfl⟩)
  have cross {r : Q.B →₀ ℝ} (hr : IsPosRoot Q r) (hn : ∀ i ∈ I, r ≠ simpleRoot i) : IsPosRoot Q (grp Q w r) := by
    refine ⟨geometricRepresentation_mem_roots Q.cs w hr.1, ?_⟩
    by_contra hneg
    obtain ⟨i, hi, he⟩ := U09b2Aux.product_cross Q d I hI comm r hr hneg
    exact hn i hi he
  have mem_ps (S : Finset (Q.B →₀ ℝ)) (r : Q.B →₀ ℝ) : r ∈ PS Q 1 (RP Q (lam Q '' (↑S : Set (Q.B →₀ ℝ)))) ↔
      r ∈ RP Q (lam Q '' (↑S : Set (Q.B →₀ ℝ))) ∧ IsPosRoot Q r := by
    change _ ∧ IsPosRoot Q (grp Q (1 : Q.G)⁻¹ r) ↔ _
    rw [inv_one, U09b3Aux.one_apply]
  have simple_flip (i : Q.B) (hi : i ∈ I) : grp Q w (simpleRoot i) = -simpleRoot i := by
    rw [act, Finset.sum_eq_single i]
    · rw [show bf Q (simpleRoot i) (simpleRoot i) = 1 from geometricForm_simpleRoot_self _]
      module
    · intro j hj hji
      rw [orth i j hi hj hji.symm]
      simp
    · exact fun h => (h hi).elim
  have ps1 : ∀ r ∈ PS Q 1 (RP Q (lam Q '' (↑f' : Set (Q.B →₀ ℝ)))), grp Q w r ∈ PS Q 1 (RP Q (lam Q '' (↑f : Set (Q.B →₀ ℝ)))) := by
    intro r hr
    rw [mem_ps] at hr ⊢
    refine ⟨rp1 r hr.1, cross hr.2 ?_⟩
    rintro i hi rfl
    have h := rp1 _ hr.1
    rw [simple_flip i hi] at h
    refine sat i (hI i hi) ⟨simpleRoot_mem_roots Q.cs i, fun x hx => ?_⟩
    have := h.2 x hx
    unfold bf at this ⊢
    rwa [map_neg, LinearMap.neg_apply, neg_eq_zero] at this
  have ps2 : ∀ r ∈ PS Q 1 (RP Q (lam Q '' (↑f : Set (Q.B →₀ ℝ)))), grp Q w r ∈ PS Q 1 (RP Q (lam Q '' (↑f' : Set (Q.B →₀ ℝ)))) := by
    intro r hr
    rw [mem_ps] at hr ⊢
    refine ⟨rp2 r hr.1, cross hr.2 ?_⟩
    rintro i hi rfl
    exact sat i (hI i hi) hr.1
  have wall {g k : Q.B →₀ ℝ} (hk : k ∈ C') (hkf : k ∉ f') (hw : WallAt Q (lam Q) (-sg d) C' g k) :
      WallAt Q (lam Q) (sg d) (C'.image (tau Q (!d))) (grp Q w g) (tau Q (!d) k) := by
    refine ⟨?_, ?_⟩
    · have hlk : lam Q (tau Q (!d) k) = -grp Q w (lam Q k) := by
        refine (key hC nCC' hk).1 ?_
        rintro i hi rfl
        exact hkf ((neg_iff i hi).2 (negC i hi hk))
      have hb : bf Q (grp Q w g) (lam Q (tau Q (!d) k)) = -bf Q g (lam Q k) := by
        rw [hlk, ← bf_grp Q w g]
        unfold bf
        rw [map_neg]
      rw [hb]
      linarith [hw.1]
    · intro b hb hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      exact perp_move hC nCC' ha (hw.2 a ha (fun h => hne (h ▸ rfl)))
  refine ⟨tau_face Q _ hC, ?_, (tau_card Q _ hC).trans hcard, ?_, ?_⟩
  · intro a ha
    exact Finset.mem_image.2 ⟨_, hsub (Finset.mem_image_of_mem _ ha), tau_tau Q _ (labels Q hf ha)⟩
  · intro k' hk' hkf
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hk'
    have hkf' : k ∉ f' := by
      intro h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      rw [tau_tau Q _ (labels Q hf ha)] at hkf
      exact hkf ha
    obtain ⟨g, hg, hw⟩ := h1 k hk hkf'
    exact ⟨_, smp_map Q w invol ps1 ps2 hg, wall hk hkf' hw⟩
  · intro g hg
    obtain ⟨k, hk, hkf, hw⟩ := h2 _ (smp_map Q w invol ps2 ps1 hg)
    refine ⟨tau Q (!d) k, Finset.mem_image_of_mem _ hk, fun h => hkf ?_, ?_⟩
    · exact Finset.mem_image.2 ⟨_, h, tau_tau Q _ (labels Q hC hk)⟩
    · have := wall hk hkf hw
      rwa [invol] at this

/-- After `m` rotations, the classes `!d, d, !d, ...` in turn, the label `b` is the negative simple root of a node of the colour that has the sign then. -/
def Hit : Bool → ℕ → (Q.B →₀ ℝ) → Prop
  | d, 0, b => ∃ i, Q.chi.colour i = d ∧ b = -simpleRoot i
  | d, m + 1, b => Hit (!d) m (tau Q (!d) b)

theorem hit_rot (k : ℕ) : ∀ b ∈ aPos Q.cs, ∀ i, (Rphi Q.chi)^[k + 1] b = -simpleRoot i → ∃ m, Hit Q true m b := by
  induction k with
  | zero =>
    intro b hb i h
    have hR : tau Q true (tau Q false b) = -simpleRoot i :=
      ((F49.BaseApi.tau_eq16 Q.cs Q.chi).2.1 b).symm.trans (by simpa using h)
    cases hc : Q.chi.colour i
    · refine ⟨1, i, hc, ?_⟩
      change tau Q false b = _
      rw [← tau_tau Q true (tau_mem Q false hb), hR]
      exact tau_fix Q (by simp [hc])
    · exact ⟨2, i, hc, hR⟩
  | succ k ih =>
    intro b hb i h
    have hR := (F49.BaseApi.tau_eq16 Q.cs Q.chi).2.1 b
    obtain ⟨m, hm⟩ := ih (Rphi Q.chi b) (by rw [hR]; exact tau_mem Q _ (tau_mem Q _ hb)) i (by
      rwa [Function.iterate_succ_apply] at h)
    rw [hR] at hm
    exact ⟨m + 2, hm⟩

theorem hit_exists (d : Bool) {b : Q.B →₀ ℝ} (hb : b ∈ aPos Q.cs) : ∃ m, Hit Q d m b := by
  have ht (b : Q.B →₀ ℝ) (hb : b ∈ aPos Q.cs) : ∃ m, Hit Q true m b := by
    have hR := (F49.BaseApi.tau_eq16 Q.cs Q.chi).2.1 b
    obtain ⟨k, i, h⟩ := (F49.rot_neg Q.cs Q.chi).1 (Rphi Q.chi b) (by rw [hR]; exact tau_mem Q _ (tau_mem Q _ hb))
    exact hit_rot Q k b hb i (by rwa [Function.iterate_succ_apply])
  cases d
  · obtain ⟨m, hm⟩ := ht _ (tau_mem Q true hb)
    exact ⟨m + 1, hm⟩
  · exact ht b hb

/-- A vector orthogonal to the vectors of a facet is zero. -/
theorem perp_full {C : Finset (Q.B →₀ ℝ)} (hC : C ∈ gammaC Q.chi) (hcard : C.card = Fintype.card Q.B) {x : Q.B →₀ ℝ}
    (h : ∀ a ∈ C, bf Q x (lam Q a) = 0) : x = 0 := by
  have hne : C.Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact Fintype.card_pos_iff.2 Q.irr.1
  obtain ⟨b, hb⟩ := U07Aux.cluster_basis Q C (U07Aux.cluster_of_card Q hC hcard) hne
  have hz : F16.CoxeterMatrix.geometricForm Q.M x = 0 := b.ext fun j => by
    rw [hb]
    exact h _ j.2
  by_contra hx
  have hp := geometricForm_pos Q.cs x hx
  rw [hz] at hp
  simp at hp

theorem cones (N : ℕ) : ∀ f ∈ gammaC Q.chi, Fintype.card Q.B - f.card ≤ N → ∀ d, ∃ C, ConeAt Q (gammaC Q.chi) (lam Q) (sg d) f C := by
  classical
  induction N with
  | zero =>
    intro f hf hN d
    have hcard : f.card = Fintype.card Q.B := le_antisymm (F60.gamma_pure Q.cs Q.chi f hf).1 (by omega)
    refine ⟨f, hf, Finset.Subset.rfl, hcard, fun k hk hkf => (hkf hk).elim, fun g hg => ?_⟩
    exact (root_ne_zero Q.cs (pif_pos Q hg).1 (perp_full Q hf hcard fun a ha => pif_perp Q hg ha)).elim
  | succ N ih =>
    intro f0 hf0 hN0 d0
    by_cases hfull : f0.card = Fintype.card Q.B
    · exact ih f0 hf0 (by omega) d0
    have hlt : f0.card < Fintype.card Q.B := lt_of_le_of_ne (F60.gamma_pure Q.cs Q.chi f0 hf0).1 hfull
    obtain ⟨g, hg, hfg, hgc⟩ := (F60.gamma_pure Q.cs Q.chi f0 hf0).2
    obtain ⟨b0, hb0, hbf0⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := f0) (t := g) (by omega)
    obtain ⟨m, hm⟩ := hit_exists Q d0 (labels Q hg hb0)
    have main (m : ℕ) : ∀ (d : Bool) (f : Finset (Q.B →₀ ℝ)) (b : Q.B →₀ ℝ), insert b f ∈ gammaC Q.chi → b ∉ f →
        f.card = f0.card → Hit Q d m b → ∃ C, ConeAt Q (gammaC Q.chi) (lam Q) (sg d) f C := by
      induction m with
      | zero =>
        rintro d f _ hbf hn hc ⟨i, hi, rfl⟩
        have hf := (gammaC_isComplex Q.cs Q.chi).2 _ hbf f (Finset.subset_insert _ _)
        have hz : simpleRoot i ∈ RP Q (lam Q '' (↑f : Set (Q.B →₀ ℝ))) := by
          refine ⟨simpleRoot_mem_roots Q.cs i, ?_⟩
          rintro _ ⟨a, ha, rfl⟩
          have ha' : a ∈ f := ha
          rw [pair_simple, coord_zero Q hbf (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem ha') (fun h => hn (h ▸ ha'))]
          simp
        obtain ⟨C, hC⟩ := ih _ hbf (by rw [Finset.card_insert_of_notMem hn]; omega) d
        subst hi
        exact ⟨C, grow Q hf i hz hC⟩
      | succ m ihm =>
        intro d f b hbf hn hc hm
        have hf := (gammaC_isComplex Q.cs Q.chi).2 _ hbf f (Finset.subset_insert _ _)
        by_cases hsat : ∀ i, Q.chi.colour i = d → simpleRoot i ∉ RP Q (lam Q '' (↑f : Set (Q.B →₀ ℝ)))
        · have hbl := labels Q hbf (Finset.mem_insert_self _ _)
          obtain ⟨C, hC⟩ := ihm (!d) (f.image (tau Q (!d))) (tau Q (!d) b)
            (by rw [← Finset.image_insert]; exact tau_face Q _ hbf)
            (fun h => hn ((tau_back Q _ hf hbl).1 h)) ((tau_card Q _ hf).trans hc) hm
          rw [sg_not] at hC
          exact ⟨_, turn Q hf d hsat hC⟩
        · push Not at hsat
          obtain ⟨i, hi, hz⟩ := hsat
          have hcoord (a) (ha : a ∈ f) : a i = 0 := by
            have h := hz.2 _ ⟨a, ha, rfl⟩
            rw [pair_simple] at h
            cases hc : Q.chi.colour i <;> simp [sg, hc] at h <;> exact h
          have hnf : -simpleRoot i ∉ f := by
            intro h
            have := hcoord _ h
            simp [simpleRoot] at this
          obtain ⟨C, hC⟩ := ih _ (insert_neg Q hf hcoord) (by rw [Finset.card_insert_of_notMem hnf]; omega) d
          subst hi
          exact ⟨C, grow Q hf i hz hC⟩
    exact main m d0 f0 b0 ((gammaC_isComplex Q.cs Q.chi).2 g hg _ (Finset.insert_subset hb0 hfg)) hbf0 rfl hm

end HXTCONAux

theorem TCON.unitProof_TCON : TCON.UNIT_TCON := by
  intro Q f hf
  have h := HXTCONAux.cones Q _ f hf le_rfl
  exact ⟨by simpa [HXTCONAux.sg] using h false, by simpa [HXTCONAux.sg] using h true⟩

namespace HXSHTAAux

open F1 F16 F18 HXRF DIMC TCON F16.Glue SHL

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- A finite family of sets with `m` elements, with a key in a linear order and restriction sets, gives an interval shelling: (a) a subset that does not contain the restriction
set lies in a set with a smaller key; (b) a subset that contains it lies only in sets with a larger key. Equal keys may come in any order. -/
theorem shell_of_key {V : Type*} [LinearOrder V] {ι L : Type*} [Fintype ι] [LinearOrder L] (K : Finset (Finset V)) (hK : IsComplex K) (m : ℕ)
    (F R : ι → Finset V) (key : ι → L) (hm : ∀ i, (F i).card = m) (hF : ∀ i, F i ∈ K) (hR : ∀ i, R i ⊆ F i) (cov : ∀ s ∈ K, ∃ i, s ⊆ F i)
    (ha : ∀ i s, s ⊆ F i → ¬ R i ⊆ s → ∃ j, key j < key i ∧ s ⊆ F j)
    (hb : ∀ i s, s ⊆ F i → R i ⊆ s → ∀ j, s ⊆ F j → j = i ∨ key i < key j) : IvShell K m := by
  classical
  let e0 := (Fintype.equivFin ι).symm
  let e : Fin (Fintype.card ι) ≃ ι := (Tuple.sort (key ∘ e0)).trans e0
  have mono : Monotone (key ∘ e) := Tuple.monotone_sort (key ∘ e0)
  refine ⟨Fintype.card ι, fun n => if h : n < Fintype.card ι then F (e ⟨n, h⟩) else ∅, fun n => if h : n < Fintype.card ι then R (e ⟨n, h⟩) else ∅, ?_, ?_⟩
  · intro n hn
    simp only [hn, dite_true]
    refine ⟨hm _, hR _, fun s hs => ⟨?_, ?_⟩⟩
    · rintro ⟨_, hnew⟩
      by_contra hr
      obtain ⟨j, hj, hsj⟩ := ha _ s hs hr
      have hlt : (e.symm j) < ⟨n, hn⟩ := by
        by_contra! hle
        have := mono hle
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
        exact absurd hj (not_lt.2 this)
      refine hnew (e.symm j).1 hlt ?_
      simp only [(e.symm j).2, dite_true, Fin.eta, Equiv.apply_symm_apply]
      exact hsj
    · intro hr
      refine ⟨hK.2 _ (hF _) _ hs, fun j hj hsj => ?_⟩
      have hjn := hj.trans hn
      simp only [hjn, dite_true] at hsj
      rcases hb _ s hs hr _ hsj with h | h
      · have := congrArg Fin.val (e.injective h)
        simp only at this
        omega
      · exact absurd h (not_lt.2 (mono (show (⟨j, hjn⟩ : Fin _) ≤ ⟨n, hn⟩ from hj.le)))
  · intro s hs
    obtain ⟨i, hi⟩ := cov s hs
    refine ⟨(e.symm i).1, (e.symm i).2, ?_⟩
    simp only [(e.symm i).2, dite_true, Fin.eta, Equiv.apply_symm_apply]
    exact hi

variable (Q : CoxFactor)

open Classical in
/-- The face `{(a, z y_a) : a ∈ f}`. -/
noncomputable def sheetFace (y : (Q.B →₀ ℝ) → (Q.B →₀ ℝ)) (z : Q.G) (f : Finset (Q.B →₀ ℝ)) : Finset (CPFVtx Q.B) :=
  f.image fun a => ⟨a, grp Q z (y a)⟩

theorem mem_sheet {y : (Q.B →₀ ℝ) → (Q.B →₀ ℝ)} {z : Q.G} {f : Finset (Q.B →₀ ℝ)} {v : CPFVtx Q.B} :
    v ∈ sheetFace Q y z f ↔ v.root ∈ f ∧ v.pt = grp Q z (y v.root) := by
  classical
  unfold sheetFace
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ha, rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨v.root, h1, by cases v; simp_all⟩

theorem sheet_sub {y : (Q.B →₀ ℝ) → (Q.B →₀ ℝ)} {z z' : Q.G} {f f' : Finset (Q.B →₀ ℝ)} :
    sheetFace Q y z f ⊆ sheetFace Q y z' f' ↔ f ⊆ f' ∧ ∀ a ∈ f, grp Q z (y a) = grp Q z' (y a) := by
  constructor
  · intro h
    have h' (a) (ha : a ∈ f) := (mem_sheet Q).1 (h ((mem_sheet Q (v := ⟨a, grp Q z (y a)⟩)).2 ⟨ha, rfl⟩))
    exact ⟨fun a ha => (h' a ha).1, fun a ha => (h' a ha).2⟩
  · rintro ⟨h1, h2⟩ v hv
    rw [mem_sheet] at hv ⊢
    exact ⟨h1 hv.1, hv.2.trans (h2 _ hv.1)⟩

theorem sheet_card (y : (Q.B →₀ ℝ) → (Q.B →₀ ℝ)) (z : Q.G) (f : Finset (Q.B →₀ ℝ)) : (sheetFace Q y z f).card = f.card := by
  classical
  exact Finset.card_image_of_injective _ fun a b h => congrArg CPFVtx.root h

/-- Every subset of a sheet face is the sheet face of its labels. -/
theorem sheet_of_sub {y : (Q.B →₀ ℝ) → (Q.B →₀ ℝ)} {z : Q.G} {f : Finset (Q.B →₀ ℝ)} {s : Finset (CPFVtx Q.B)} (h : s ⊆ sheetFace Q y z f) :
    ∃ t ⊆ f, s = sheetFace Q y z t := by
  classical
  refine ⟨s.image CPFVtx.root, ?_, ?_⟩
  · intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
    exact ((mem_sheet Q).1 (h hv)).1
  · ext v
    rw [mem_sheet, Finset.mem_image]
    constructor
    · exact fun hv => ⟨⟨v, hv, rfl⟩, ((mem_sheet Q).1 (h hv)).2⟩
    · rintro ⟨⟨u, hu, he⟩, hp⟩
      have hu2 := ((mem_sheet Q).1 (h hu)).2
      have : u = v := by
        cases u; cases v
        simp_all
      exact this ▸ hu

/-- `v_0`, the sum of the fundamental weights: positive on every positive root. -/
noncomputable def v0 : Q.B →₀ ℝ := ∑ i, omegaV Q i

theorem v0_pos {r : Q.B →₀ ℝ} (hr : IsPosRoot Q r) : 0 < bf Q r (v0 Q) := by
  classical
  unfold v0 bf
  rw [map_sum]
  have h (i : Q.B) : F16.CoxeterMatrix.geometricForm Q.M r (omegaV Q i) = r i := U09b2Aux.omega_pair Q i r
  simp only [h]
  apply lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hr.2 i)
  intro h0
  apply root_ne_zero Q.cs hr.1
  ext i
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hr.2 i)).1 h0.symm i (Finset.mem_univ i)

theorem sign_root {r : Q.B →₀ ℝ} (hr : r ∈ roots Q.cs) : IsPosRoot Q r ∨ IsPosRoot Q (-r) := by
  rcases (F8.root_nonneg_or_nonpos Q.cs r hr).1 with h | h
  · exact Or.inl ⟨hr, h⟩
  · exact Or.inr ⟨(F8.neg_mem_roots_iff Q.cs _).2 hr, fun i => neg_nonneg.2 (h i)⟩

/-- The reflection of a positive root that `z` makes negative shortens `z`. -/
theorem shorter (z : Q.G) {r : Q.B →₀ ℝ} (hr : IsPosRoot Q r) (hz : ¬ IsPosRoot Q (grp Q z r)) :
    Q.cs.length (z * rootRefl Q.cs r) < Q.cs.length z := by
  obtain ⟨w, i, he, hw⟩ : ∃ w i, grp Q w (simpleRoot i) = r ∧ rootRefl Q.cs r = w * Q.cs.simple i * w⁻¹ := by
    obtain ⟨w₀, i₀, he₀⟩ := hr.1
    have hex : ∃ t : Q.G, IsRootReflection Q.cs r t := ⟨w₀ * Q.cs.simple i₀ * w₀⁻¹, w₀, i₀, he₀, rfl⟩
    obtain ⟨w, i, h1, h2⟩ := Classical.epsilon_spec hex
    exact ⟨w, i, h1, h2⟩
  have hroot := geometricRepresentation_mem_roots Q.cs z hr.1
  have hn : F8.IsNonpos (grp Q z r) :=
    ((F8.root_nonneg_or_nonpos Q.cs _ hroot).1).resolve_left fun h => hz ⟨hroot, h⟩
  rw [hw]
  exact LD4Aux.U04Aux.reflection_shortens Q z w i (he ▸ hr.2) (he ▸ hn)

theorem grp_mul (v w : Q.G) (x : Q.B →₀ ℝ) : grp Q (v * w) x = grp Q v (grp Q w x) := U09b2Aux.group_mul Q v w x

theorem refl_fix {r x : Q.B →₀ ℝ} (hr : IsPosRoot Q r) (hx : bf Q r x = 0) : grp Q (rootRefl Q.cs r) x = x := by
  have h := F44.Vert.rootRefl_apply Q.cs hr.1 x
  change grp Q _ x = x - (2 * bf Q r x) • r at h
  rw [h, hx]
  simp

/-- Only `1` fixes `v_0`. -/
theorem fix_v0 {g : Q.G} (h : grp Q g (v0 Q) = v0 Q) : g = 1 := by
  have hs (i : Q.B) : 0 < bf Q (simpleRoot i) (v0 Q) := v0_pos Q (F8.Inv.simpleRoot_mem_positiveRoots Q.cs i)
  have hp := (F9.Glue.fix_iff_mem_parabolic Q.cs (fun i => (hs i).le) g).1 h
  have he : F9.wallIndices Q.M (v0 Q) = (∅ : Set Q.B) := by
    ext j
    change bf Q (simpleRoot j) (v0 Q) = 0 ↔ False
    exact ⟨fun h => (hs j).ne' h, False.elim⟩
  rw [he] at hp
  unfold F9.parabolic at hp
  rwa [Set.image_empty, Subgroup.closure_empty, Subgroup.mem_bot] at hp

/-- Newness between the sheets: if `z` keeps the positive roots orthogonal to the set `X` positive, then `z` is the only element of least length among the `z'` that
agree with `z` on `X`. -/
theorem coset_min (X : Set (Q.B →₀ ℝ)) (z : Q.G) (hz : ∀ r ∈ RP Q X, IsPosRoot Q r → IsPosRoot Q (grp Q z r)) :
    ∀ z' : Q.G, (∀ x ∈ X, grp Q z' x = grp Q z x) → z' = z ∨ Q.cs.length z < Q.cs.length z' := by
  classical
  have uniq (u : Q.G) (hu : ∀ r ∈ RP Q X, IsPosRoot Q r → IsPosRoot Q (grp Q u r)) (huz : ∀ x ∈ X, grp Q u x = grp Q z x) : u = z := by
    have hg (x) (hx : x ∈ X) : grp Q (z⁻¹ * u) x = x := by
      rw [grp_mul, huz x hx]
      exact geometricRepresentation_inv_apply_apply Q.cs z x
    have hinv (x) (hx : x ∈ X) : grp Q (z⁻¹ * u)⁻¹ x = x := by
      conv_lhs => rw [← hg x hx]
      exact geometricRepresentation_inv_apply_apply Q.cs _ x
    have hzg (r) : grp Q z (grp Q (z⁻¹ * u) r) = grp Q u r := by
      rw [← grp_mul]
      simp
    have pres (r) (hr : r ∈ RP Q X) (hp : IsPosRoot Q r) : grp Q (z⁻¹ * u) r ∈ RP Q X ∧ IsPosRoot Q (grp Q (z⁻¹ * u) r) := by
      have hm : grp Q (z⁻¹ * u) r ∈ RP Q X := by
        refine ⟨geometricRepresentation_mem_roots Q.cs _ hr.1, fun x hx => ?_⟩
        rw [← hg x hx, HXTCONAux.bf_grp]
        exact hr.2 x hx
      refine ⟨hm, (sign_root Q hm.1).resolve_right fun hn => ?_⟩
      have hm' : -grp Q (z⁻¹ * u) r ∈ RP Q X := ⟨hn.1, fun x hx => by
        have := hm.2 x hx
        unfold bf at this ⊢
        rw [map_neg, LinearMap.neg_apply, this, neg_zero]⟩
      have h1 := (hz _ hm' hn).2
      rw [map_neg, hzg] at h1
      have h2 := hu r hr hp
      apply root_ne_zero Q.cs h2.1
      ext i
      exact le_antisymm (by simpa using h1 i) (h2.2 i)
    have hE := (DSYS.unitProof_DSYS.2.2.2.2 Q X 1 (z⁻¹ * u)⁻¹ hinv).1 (v0 Q) (fun a ha => ?_) (fun a ha => ?_)
    ·
      have hone := fix_v0 Q hE
      rw [inv_eq_one] at hone
      exact (inv_mul_eq_one.1 hone).symm
    · have hp : IsPosRoot Q a := by simpa only [inv_one, U09b3Aux.one_apply] using ha.1.2
      exact (v0_pos Q hp).le
    · have hp : IsPosRoot Q a := by simpa only [inv_one, U09b3Aux.one_apply] using ha.1.2
      have h := (pres a ha.1.1 hp).2
      have hb : bf Q a (grp Q (z⁻¹ * u)⁻¹ (v0 Q)) = bf Q (grp Q (z⁻¹ * u) a) (v0 Q) := by
        rw [← LD3AAux.pair_inv, inv_inv]
      rw [hb]
      exact (v0_pos Q h).le
  obtain ⟨u, hu, hmin⟩ := Set.exists_min_image {u : Q.G | ∀ x ∈ X, grp Q u x = grp Q z x} (fun u => Q.cs.length u) (Set.toFinite _) ⟨z, fun _ _ => rfl⟩
  have keep {u : Q.G} (hu : ∀ x ∈ X, grp Q u x = grp Q z x) (hmin : ∀ u', (∀ x ∈ X, grp Q u' x = grp Q z x) → Q.cs.length u ≤ Q.cs.length u') :
      u = z := by
    refine uniq u (fun r hr hp => ?_) hu
    by_contra hn
    have h := hmin (u * rootRefl Q.cs r) (fun x hx => by rw [grp_mul, refl_fix Q hp (hr.2 x hx)]; exact hu x hx)
    exact absurd (shorter Q u hp hn) (not_lt.2 h)
  have hzu : u = z := keep hu hmin
  subst hzu
  intro z' hz'
  rcases (hmin z' hz').lt_or_eq with h | h
  · exact Or.inr h
  · exact Or.inl (keep hz' fun u' hu' => h ▸ hmin u' hu')

/-- The value that orders the facets of one sheet: if the vectors of the facet `C` outside `f` lie on the positive side of positive wall roots, `C` has the largest value among the
facets that contain `f`. -/
theorem value_lt {y : (Q.B →₀ ℝ) → (Q.B →₀ ℝ)} {p : Finset (Q.B →₀ ℝ) → (Q.B →₀ ℝ)} {v : (Q.B →₀ ℝ) → ℝ} {f C C' : Finset (Q.B →₀ ℝ)}
    (hC : C.card = Fintype.card Q.B) (hC' : C'.card = Fintype.card Q.B) (hne : C' ≠ C)
    (hspan : ∃ s : (Q.B →₀ ℝ) → ℝ, v0 Q = ∑ a ∈ C, s a • y a)
    (heq : ∀ a ∈ C, bf Q (p C) (y a) = v a) (heq' : ∀ a ∈ C, a ∈ C' → bf Q (p C') (y a) = v a)
    (hlt : ∀ a ∈ C, a ∉ C' → bf Q (p C') (y a) < v a) (hf' : f ⊆ C')
    (hw : ∀ k ∈ C, k ∉ f → ∃ g, IsPosRoot Q g ∧ WallAt Q y 1 C g k) : bf Q (p C') (v0 Q) < bf Q (p C) (v0 Q) := by
  classical
  obtain ⟨s, hs⟩ := hspan
  have expand (z : Q.B →₀ ℝ) : bf Q z (v0 Q) = ∑ a ∈ C, s a * bf Q z (y a) := by
    rw [hs]
    simp [bf, smul_eq_mul]
  have spos (k) (hk : k ∈ C) (hkf : k ∉ f) : 0 < s k := by
    obtain ⟨g, hg, h1, h2⟩ := hw k hk hkf
    have hv := v0_pos Q hg
    rw [expand, Finset.sum_eq_single_of_mem k hk (fun a ha hak => by rw [h2 a ha hak, mul_zero])] at hv
    rw [one_mul] at h1
    exact (pos_iff_pos_of_mul_pos hv).2 h1
  obtain ⟨k, hk, hk'⟩ : ∃ k ∈ C, k ∉ C' := by
    by_contra! h
    exact hne (Finset.eq_of_subset_of_card_le h (by omega)).symm
  rw [expand, expand]
  apply Finset.sum_lt_sum
  · intro a ha
    by_cases haC : a ∈ C'
    · rw [heq a ha, heq' a ha haC]
    · rw [heq a ha]
      exact mul_le_mul_of_nonneg_left (hlt a ha haC).le (spos a ha (fun h => haC (hf' h))).le
  · refine ⟨k, hk, ?_⟩
    rw [heq k hk]
    exact mul_lt_mul_of_pos_left (hlt k hk hk') (spos k hk (fun h => hk' (hf' h)))

/-- **THE SHEETS.** `G` a complex of label sets, `y` a vector for every label. If every face `f` of `G` has a facet `C` with `C / f = D_f`, and the cones of the facets are the cones of
linearity of a convex function (`p`, `v`), then the faces `{(a, z y_a) : a ∈ f}`, `f ∈ G`, `z ∈ W`, have an interval shelling by facets with `n` vertices: by the length of `z`, then by
falling value of `C`. -/
theorem sheets (G : Finset (Finset (Q.B →₀ ℝ))) (hG0 : ∅ ∈ G) (hG : ∀ s ∈ G, ∀ t, t ⊆ s → t ∈ G) (y : (Q.B →₀ ℝ) → (Q.B →₀ ℝ))
    (hcone : ∀ f ∈ G, ∃ C, ConeAt Q G y 1 f C)
    (hspan : ∀ C ∈ G, C.card = Fintype.card Q.B → ∀ x, ∃ s : (Q.B →₀ ℝ) → ℝ, x = ∑ a ∈ C, s a • y a)
    (hval : ∃ (p : Finset (Q.B →₀ ℝ) → (Q.B →₀ ℝ)) (v : (Q.B →₀ ℝ) → ℝ), ∀ C ∈ G, ∀ D ∈ G, ∀ a ∈ D,
      (a ∈ C → bf Q (p C) (y a) = v a) ∧ (a ∉ C → bf Q (p C) (y a) < v a))
    (K : Finset (Finset (CPFVtx Q.B))) (hK : ∀ s, s ∈ K ↔ ∃ f ∈ G, ∃ z, s = sheetFace Q y z f) :
    IsComplex K ∧ IvShell K (Fintype.card Q.B) := by
  classical
  let : Fintype Q.G := Fintype.ofFinite Q.G
  obtain ⟨p, v, hpv⟩ := hval
  have hcx : IsComplex K := by
    refine ⟨(hK _).2 ⟨∅, hG0, 1, by simp [sheetFace]⟩, fun s hs t hts => ?_⟩
    obtain ⟨f, hf, z, rfl⟩ := (hK s).1 hs
    obtain ⟨g, hg, rfl⟩ := sheet_of_sub Q hts
    exact (hK _).2 ⟨g, hG f hf g hg, z, rfl⟩
  refine ⟨hcx, ?_⟩
  let ι := {i : Finset (Q.B →₀ ℝ) × Q.G // i.1 ∈ G ∧ i.1.card = Fintype.card Q.B}
  have : Finite ι := by
    have : Finite {C : Finset (Q.B →₀ ℝ) // C ∈ G} := inferInstance
    refine Finite.of_injective (fun i : ι => ((⟨i.1.1, i.2.1⟩, i.1.2) : {C : Finset (Q.B →₀ ℝ) // C ∈ G} × Q.G)) ?_
    rintro ⟨⟨C, z⟩, h⟩ ⟨⟨C', z'⟩, h'⟩ he
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at he
    exact Subtype.ext (Prod.ext he.1 he.2)
  let : Fintype ι := Fintype.ofFinite ι
  let F (i : ι) := sheetFace Q y i.1.2 i.1.1
  let val (C : Finset (Q.B →₀ ℝ)) : ℝ := bf Q (p C) (v0 Q)
  let key (i : ι) : ℕ ×ₗ ℝ := toLex (Q.cs.length i.1.2, -val i.1.1)
  let R (i : ι) : Finset (CPFVtx Q.B) := (F i).filter fun x => ∃ j, key j < key i ∧ (F i).erase x ⊆ F j
  have klen {i j : ι} (h : Q.cs.length j.1.2 < Q.cs.length i.1.2) : key j < key i := Prod.Lex.toLex_lt_toLex.2 (Or.inl h)
  have kval {i j : ι} (hz : j.1.2 = i.1.2) (h : val i.1.1 < val j.1.1) : key j < key i :=
    Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨by rw [hz], neg_lt_neg h⟩)
  have vlt {f C C' : Finset (Q.B →₀ ℝ)} (hC : C ∈ G) (hCc : C.card = Fintype.card Q.B) (hC' : C' ∈ G) (hCc' : C'.card = Fintype.card Q.B)
      (hne : C' ≠ C) (hf' : f ⊆ C') (hw : ∀ k ∈ C, k ∉ f → ∃ g, IsPosRoot Q g ∧ WallAt Q y 1 C g k) : val C' < val C :=
    value_lt Q hCc hCc' hne (hspan C hC hCc _) (fun a ha => (hpv C hC C hC a ha).1 ha) (fun a ha => (hpv C' hC' C hC a ha).1)
      (fun a ha => (hpv C' hC' C hC a ha).2) hf' hw
  refine shell_of_key K hcx _ F R key (fun i => (sheet_card Q _ _ _).trans i.2.2) (fun i => (hK _).2 ⟨_, i.2.1, _, rfl⟩)
    (fun i => Finset.filter_subset _ _) ?_ ?_ ?_
  · intro s hs
    obtain ⟨f, hf, z, rfl⟩ := (hK s).1 hs
    obtain ⟨C, hC, hfC, hc, _⟩ := hcone f hf
    exact ⟨⟨(C, z), hC, hc⟩, (sheet_sub Q).2 ⟨hfC, fun _ _ => rfl⟩⟩
  · intro i s hs hr
    obtain ⟨x, hx, hxs⟩ := Finset.not_subset.1 hr
    obtain ⟨_, j, hj, hsub⟩ := Finset.mem_filter.1 hx
    exact ⟨j, hj, fun u hu => hsub (Finset.mem_erase.2 ⟨fun h => hxs (h ▸ hu), hs hu⟩)⟩
  · rintro ⟨⟨C, z⟩, hC, hCc⟩ s hs hr
    obtain ⟨f, hfC, rfl⟩ := sheet_of_sub Q hs
    have hf := hG C hC f hfC
    have ridge (k) (hk : k ∈ C) (hkf : k ∉ f) (C' : Finset (Q.B →₀ ℝ)) (z' : Q.G) (hC' : C' ∈ G) (hCc' : C'.card = Fintype.card Q.B)
        (hsub : C.erase k ⊆ C') (hz : ∀ a ∈ C.erase k, grp Q z (y a) = grp Q z' (y a)) :
        ¬ key ⟨(C', z'), hC', hCc'⟩ < key ⟨(C, z), hC, hCc⟩ := by
      intro hlt
      have hx : (⟨k, grp Q z (y k)⟩ : CPFVtx Q.B) ∈ R ⟨(C, z), hC, hCc⟩ := by
        refine Finset.mem_filter.2 ⟨(mem_sheet Q).2 ⟨hk, rfl⟩, ⟨(C', z'), hC', hCc'⟩, hlt, ?_⟩
        intro u hu
        obtain ⟨hu1, hu2⟩ := Finset.mem_erase.1 hu
        have hu3 := (mem_sheet Q).1 hu2
        have hue : u.root ∈ C.erase k := Finset.mem_erase.2 ⟨fun h => hu1 (by cases u; simp_all), hu3.1⟩
        exact (mem_sheet Q).2 ⟨hsub hue, hu3.2.trans (hz _ hue)⟩
      exact hkf ((mem_sheet Q).1 (hr hx)).1
    have hwall : ∀ k ∈ C, k ∉ f → ∃ g, IsPosRoot Q g ∧ WallAt Q y 1 C g k := by
      intro k hk hkf
      obtain ⟨D, hD, hsub, hDc, hDw, _⟩ := hcone _ (hG C hC _ (Finset.erase_subset k C))
      have hDC : D = C := by
        by_contra hne
        refine ridge k hk hkf D z hD hDc hsub (fun _ _ => rfl) (kval rfl ?_)
        exact vlt hD hDc hC hCc (Ne.symm hne) (Finset.erase_subset _ _) fun l hl hlf => by
          obtain ⟨g, hg, hw⟩ := hDw l hl hlf
          exact ⟨g, HXTCONAux.pif_pos Q hg, hw⟩
      subst hDC
      obtain ⟨g, hg, hw⟩ := hDw k hk (Finset.notMem_erase _ _)
      exact ⟨g, HXTCONAux.pif_pos Q hg, hw⟩
    obtain ⟨D, hD, hfD, hDc, hDw, hDs⟩ := hcone f hf
    have hDC : D = C := by
      by_contra hne
      have h1 := vlt hC hCc hD hDc hne hfD hwall
      have h2 := vlt hD hDc hC hCc (Ne.symm hne) hfC fun l hl hlf => by
        obtain ⟨g, hg, hw⟩ := hDw l hl hlf
        exact ⟨g, HXTCONAux.pif_pos Q hg, hw⟩
      exact lt_asymm h1 h2
    subst hDC
    have hsimple : ∀ g ∈ Pif Q y f, IsPosRoot Q (grp Q z g) := by
      intro g hg
      by_contra hn
      obtain ⟨k, hk, hkf, hw⟩ := hDs g hg
      have hp := HXTCONAux.pif_pos Q hg
      refine ridge k hk hkf D (z * rootRefl Q.cs g) hD hDc (Finset.erase_subset _ _) (fun a ha => ?_) (klen (shorter Q z hp hn))
      obtain ⟨hak, haD⟩ := Finset.mem_erase.1 ha
      rw [grp_mul, refl_fix Q hp (hw.2 a haD hak)]
    have hpos : ∀ r ∈ RP Q (y '' (↑f : Set (Q.B →₀ ℝ))), IsPosRoot Q r → IsPosRoot Q (grp Q z r) := by
      intro r hr hp
      refine ⟨geometricRepresentation_mem_roots Q.cs z hp.1, ?_⟩
      obtain ⟨g, I, hI, hexp⟩ := DSYS.unitProof_DSYS.1 Q (y '' (↑f : Set (Q.B →₀ ℝ))) 1
      obtain ⟨c, hc, he⟩ := hexp r ⟨hr, by rw [inv_one, U09b3Aux.one_apply]; exact hp⟩
      intro i
      rw [he, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_nonneg fun j hj => ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      refine mul_nonneg (hc j) ((hsimple _ ?_).2 i)
      change _ ∈ Smp Q _
      rw [hI]
      exact ⟨j, hj, rfl⟩
    rintro ⟨⟨C', z'⟩, hC', hCc'⟩ hs'
    obtain ⟨hfC', hz⟩ := (sheet_sub Q).1 hs'
    rcases coset_min Q _ z hpos z' (by rintro _ ⟨a, ha, rfl⟩; exact (hz a ha).symm) with rfl | hlen
    · by_cases hne : C' = D
      · subst hne
        exact Or.inl rfl
      · exact Or.inr (kval rfl (vlt hD hDc hC' hCc' hne hfC' hwall))
    · exact Or.inr (klen hlen)

end HXSHTAAux

namespace HXCPFSAux

open F1 F16 F18 HXRF DIMC TCON F16.Glue SHL HXTCONAux HXSHTAAux

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable (Q : CoxFactor)

theorem span_lam {C : Finset (Q.B →₀ ℝ)} (hC : C ∈ gammaC Q.chi) (hcard : C.card = Fintype.card Q.B) (x : Q.B →₀ ℝ) :
    ∃ s : (Q.B →₀ ℝ) → ℝ, x = ∑ a ∈ C, s a • lam Q a := by
  classical
  have hne : C.Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact Fintype.card_pos_iff.2 Q.irr.1
  obtain ⟨b, hb⟩ := U07Aux.cluster_basis Q C (U07Aux.cluster_of_card Q hC hcard) hne
  refine ⟨fun a => if h : a ∈ C then b.repr x ⟨a, h⟩ else 0, ?_⟩
  rw [← Finset.sum_coe_sort C]
  conv_lhs => rw [← b.sum_repr x]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hb]
  simp

theorem whole : Shellable (cpf Q.cs Q.chi) ∧ (Fintype.card Q.B : ℤ) = dim (cpf Q.cs Q.chi) + 1 := by
  classical
  obtain ⟨p, v, hpv⟩ := HXORDFAux.support_points Q
  obtain ⟨h1, h2⟩ := sheets Q (gammaC Q.chi) (gammaC_isComplex Q.cs Q.chi).1 (gammaC_isComplex Q.cs Q.chi).2 (lam Q)
    (fun f hf => (TCON.unitProof_TCON Q f hf).1) (fun C hC hc x => span_lam Q hC hc x)
    ⟨fun C => if h : C ∈ gammaC Q.chi then p ⟨C, h⟩ else 0, v, fun C hC D hD a ha => by
      simp only [hC, dite_true]
      exact hpv ⟨C, hC⟩ a (labels Q hD ha)⟩ (cpf Q.cs Q.chi) (fun s => by
      let : Fintype Q.G := Fintype.ofFinite Q.G
      unfold cpf
      rw [Finset.mem_image]
      constructor
      · rintro ⟨⟨f, u⟩, hf, rfl⟩
        refine ⟨f, (Finset.mem_product.1 hf).1, u * (cw Q)⁻¹, Finset.image_congr fun a _ => ?_⟩
        refine congrArg (CPFVtx.mk a) ?_
        rw [HXSHTAAux.grp_mul]
        exact congrArg (grp Q u) (geometricRepresentation_inv_apply_apply Q.cs (cw Q) _).symm
      · rintro ⟨f, hf, z, rfl⟩
        refine ⟨(f, z * cw Q), Finset.mem_product.2 ⟨hf, Finset.mem_univ _⟩, Finset.image_congr fun a _ => ?_⟩
        refine congrArg (CPFVtx.mk a) ?_
        exact HXSHTAAux.grp_mul Q z (cw Q) _)
  exact HXSHCMAux.interval_shellable _ _ _ h1 h2

/-- `x_a = -λ_(c_b a)`. -/
theorem xv_eq (a : Q.B →₀ ℝ) : xv Q.chi a = -lam Q (grp Q (Q.chi.prod true) a) := by
  have h := HXDSORAux.lam_col Q true a
  rw [h, neg_neg]
  exact (U09b3Aux.col_col Q false (xv Q.chi a)).symm

theorem pos_ne {a : Q.B →₀ ℝ} (ha : a ∈ positiveRoots Q.cs) (i : Q.B) : a ≠ -simpleRoot i := by
  rintro rfl
  have := ha.2 i
  norm_num [simpleRoot] at this

theorem xv_tau {a : Q.B →₀ ℝ} (ha : a ∈ positiveRoots Q.cs) : xv Q.chi a = -lam Q (tau Q true a) := by
  rw [xv_eq, tau_lin Q fun i _ => pos_ne Q ha i]

theorem bf_neg (x y : Q.B →₀ ℝ) : bf Q x (-y) = -bf Q x y := by
  unfold bf
  rw [map_neg]

theorem neg_bf (x y : Q.B →₀ ℝ) : bf Q (-x) y = -bf Q x y := by
  unfold bf
  rw [map_neg, LinearMap.neg_apply]

/-- The label sets of the positive part. -/
noncomputable def gPos : Finset (Finset (Q.B →₀ ℝ)) := by
  classical
  exact (gammaC Q.chi).filter fun f => ∀ a ∈ f, a ∈ positiveRoots Q.cs

theorem mem_gPos {f : Finset (Q.B →₀ ℝ)} : f ∈ gPos Q ↔ f ∈ gammaC Q.chi ∧ ∀ a ∈ f, a ∈ positiveRoots Q.cs := by
  classical
  exact Finset.mem_filter

theorem pif_tau {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gPos Q) : Pif Q (xv Q.chi) f = Pif Q (lam Q) (f.image (tau Q true)) := by
  classical
  have h : RP Q (xv Q.chi '' (↑f : Set (Q.B →₀ ℝ))) = RP Q (lam Q '' (↑(f.image (tau Q true)) : Set (Q.B →₀ ℝ))) := by
    ext r
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
      have h0 := h _ ⟨a, ha, rfl⟩
      rwa [xv_tau Q (((mem_gPos Q).1 hf).2 a ha), bf_neg, neg_eq_zero] at h0
    · rintro _ ⟨a, ha, rfl⟩
      have ha' : a ∈ f := ha
      rw [xv_tau Q (((mem_gPos Q).1 hf).2 a ha'), bf_neg, neg_eq_zero]
      exact h _ ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _ ha'), rfl⟩
  unfold Pif
  rw [h]

/-- A negative simple label `k` has a rotated label with `(g, λ) ≥ 0` for every positive root `g`. -/
theorem neg_side (i : Q.B) {g : Q.B →₀ ℝ} (hg : IsPosRoot Q g) : 0 ≤ bf Q g (lam Q (tau Q true (-simpleRoot i))) := by
  have hgi := hg.2 i
  by_cases hi : Q.chi.colour i = true
  · have hs : grp Q (Q.chi.prod true) (simpleRoot i) = -simpleRoot i := by
      classical
      have h : grp Q (Q.chi.prod true) (simpleRoot i) = simpleRoot i -
          ∑ j ∈ Finset.univ.filter (fun j => Q.chi.colour j = true), (2 * bf Q (simpleRoot i) (simpleRoot j)) • simpleRoot j :=
        U09b2Aux.colour_sum Q true _ (fun i hi => (Finset.mem_filter.1 hi).2) _ _
      rw [h, Finset.sum_eq_single i]
      · rw [show bf Q (simpleRoot i) (simpleRoot i) = 1 from geometricForm_simpleRoot_self _]
        module
      · intro j hj hji
        rw [show bf Q (simpleRoot i) (simpleRoot j) = 0 from
          geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hji.symm (hi.trans (Finset.mem_filter.1 hj).2.symm)]
        simp
      · exact fun h => (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)).elim
    have ht : tau Q true (-simpleRoot i) = simpleRoot i := by
      rw [tau_lin Q (fun j hj he => hj ((Finsupp.single_left_injective one_ne_zero (neg_injective he)) ▸ hi)), map_neg, hs, neg_neg]
    have hl : lam Q (simpleRoot i) = -lam Q (-simpleRoot i) := by
      have := (HXU06.U06dAux.lamE Q).map_neg (simpleRoot i)
      change lam Q (-simpleRoot i) = -lam Q (simpleRoot i) at this
      rw [this, neg_neg]
    rw [ht, hl, bf_neg, pair_neg, hi]
    simp only [sg, ite_true]
    linarith
  · rw [tau_fix Q hi, pair_neg, Bool.eq_false_of_not_eq_true hi]
    simp only [sg, Bool.false_eq_true, ite_false]
    linarith

/-- The cone of a face in the positive part: the rotated facet of `C' / f' = -D_f'`; it has no negative simple root. -/
theorem cone_pos {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gPos Q) : ∃ C, ConeAt Q (gPos Q) (xv Q.chi) 1 f C := by
  classical
  obtain ⟨hfG, hfp⟩ := (mem_gPos Q).1 hf
  obtain ⟨D, hD, hsub, hcard, h1, h2⟩ := (TCON.unitProof_TCON Q _ (tau_face Q true hfG)).2
  have out {k : Q.B →₀ ℝ} (hk : k ∈ D) (hkf : tau Q true k ∉ f) : k ∉ f.image (tau Q true) := by
    intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    rw [tau_tau Q _ (labels Q hfG ha)] at hkf
    exact hkf ha
  have hpos : ∀ a ∈ D.image (tau Q true), a ∈ positiveRoots Q.cs := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
    by_cases hkf : tau Q true k ∈ f
    · exact hfp _ hkf
    rcases (mem_aPos Q.cs _).1 (tau_mem Q true (labels Q hD hk)) with hp | ⟨i, hi⟩
    · exact hp
    · exfalso
      obtain ⟨g, hg, hw, _⟩ := h1 k hk (out hk hkf)
      have hs := neg_side Q i (pif_pos Q hg)
      rw [← hi, tau_tau Q _ (labels Q hD hk)] at hs
      linarith
  have wall {g k : Q.B →₀ ℝ} (hk : k ∈ D) (hw : WallAt Q (lam Q) (-1) D g k) : WallAt Q (xv Q.chi) 1 (D.image (tau Q true)) g (tau Q true k) := by
    have hx (a) (ha : a ∈ D) : bf Q g (xv Q.chi (tau Q true a)) = -bf Q g (lam Q a) := by
      rw [xv_tau Q (hpos _ (Finset.mem_image_of_mem _ ha)), tau_tau Q _ (labels Q hD ha), bf_neg]
    refine ⟨?_, ?_⟩
    · rw [hx k hk]
      linarith [hw.1]
    · intro b hb hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      rw [hx a ha, hw.2 a ha (fun h => hne (h ▸ rfl)), neg_zero]
  refine ⟨D.image (tau Q true), (mem_gPos Q).2 ⟨tau_face Q _ hD, hpos⟩, ?_, (tau_card Q _ hD).trans hcard, ?_, ?_⟩
  · intro a ha
    exact Finset.mem_image.2 ⟨_, hsub (Finset.mem_image_of_mem _ ha), tau_tau Q _ (labels Q hfG ha)⟩
  · intro k' hk' hkf
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hk'
    obtain ⟨g, hg, hw⟩ := h1 k hk (out hk hkf)
    exact ⟨g, by rw [pif_tau Q hf]; exact hg, wall hk hw⟩
  · intro g hg
    rw [pif_tau Q hf] at hg
    obtain ⟨k, hk, hkf, hw⟩ := h2 g hg
    exact ⟨_, Finset.mem_image_of_mem _ hk, fun h => hkf (Finset.mem_image.2 ⟨_, h, tau_tau Q _ (labels Q hD hk)⟩), wall hk hw⟩

theorem positive : Shellable (CPFS.cpfPos Q.cs Q.chi) ∧ (Fintype.card Q.B : ℤ) = dim (CPFS.cpfPos Q.cs Q.chi) + 1 := by
  classical
  obtain ⟨p, v, hpv⟩ := HXORDFAux.support_points Q
  obtain ⟨h1, h2⟩ := sheets Q (gPos Q) ((mem_gPos Q).2 ⟨(gammaC_isComplex Q.cs Q.chi).1, by simp⟩)
    (fun s hs t ht => (mem_gPos Q).2 ⟨(gammaC_isComplex Q.cs Q.chi).2 s ((mem_gPos Q).1 hs).1 t ht, fun a ha => ((mem_gPos Q).1 hs).2 a (ht ha)⟩)
    (xv Q.chi) (fun f hf => cone_pos Q hf) (fun C hC hc x => by
      obtain ⟨hCG, hCp⟩ := (mem_gPos Q).1 hC
      obtain ⟨s, hs⟩ := span_lam Q (tau_face Q true hCG) ((tau_card Q true hCG).trans hc) x
      refine ⟨fun a => -s (tau Q true a), ?_⟩
      rw [hs, Finset.sum_image fun a ha b hb h => tau_inj Q true (labels Q hCG ha) (labels Q hCG hb) h]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [xv_tau Q (hCp a ha)]
      simp)
    ⟨fun C => if h : C.image (tau Q true) ∈ gammaC Q.chi then -p ⟨C.image (tau Q true), h⟩ else 0, fun a => v (tau Q true a), fun C hC D hD a ha => by
      obtain ⟨hCG, _⟩ := (mem_gPos Q).1 hC
      obtain ⟨hDG, hDp⟩ := (mem_gPos Q).1 hD
      have hT := tau_face Q true hCG
      simp only [hT, dite_true]
      have hal := labels Q hDG ha
      have h := hpv ⟨_, hT⟩ (tau Q true a) (tau_mem Q true hal)
      rw [xv_tau Q (hDp a ha), bf_neg, neg_bf, neg_neg]
      exact ⟨fun h' => h.1 ((tau_back Q true hCG hal).2 h'), fun h' => h.2 fun h'' => h' ((tau_back Q true hCG hal).1 h'')⟩⟩
    (CPFS.cpfPos Q.cs Q.chi) (fun s => by
      let : Fintype Q.G := Fintype.ofFinite Q.G
      unfold CPFS.cpfPos
      rw [Finset.mem_image]
      constructor
      · rintro ⟨⟨f, u⟩, hf, rfl⟩
        obtain ⟨hf1, hf2⟩ := Finset.mem_filter.1 (Finset.mem_product.1 hf).1
        exact ⟨f, (mem_gPos Q).2 ⟨hf1, hf2⟩, u, Finset.image_congr fun a _ => rfl⟩
      · rintro ⟨f, hf, u, rfl⟩
        exact ⟨(f, u), Finset.mem_product.2 ⟨Finset.mem_filter.2 ((mem_gPos Q).1 hf), Finset.mem_univ _⟩, Finset.image_congr fun a _ => rfl⟩)
  exact HXSHCMAux.interval_shellable _ _ _ h1 h2

end HXCPFSAux

theorem CPFS.unitProof_CPFS : CPFS.UNIT_CPFS := by
  refine ⟨?_, ?_⟩
  · intro B W _ _ M _ _ cs hM χ
    obtain ⟨h1, h2⟩ := HXCPFSAux.whole ⟨B, M, W, cs, χ, hM⟩
    exact ⟨h1, h2.symm⟩
  · intro B W _ _ M _ _ cs hM χ
    obtain ⟨h1, h2⟩ := HXCPFSAux.positive ⟨B, M, W, cs, χ, hM⟩
    exact ⟨h1, h2.symm⟩
