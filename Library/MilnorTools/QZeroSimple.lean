/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PureMinusOne

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The block vector is orthogonal to the simple roots of the reflecting colour

Setting. `Q` is a finite irreducible Coxeter system with a two-colouring, `F` is one of the two reflections, `J` is the colour class of `F`, `u` is in normal form for the set `L`, and `z` is the minimal element of a block that has no fixed atom and no descent of the excluded kind (`IsCoreBlock`) and has a new face. `q = z⁻¹ e_L`, where `e_L` is the sum of the fundamental weights outside `L`.

HAND PROOF.
1. (`new_B_face`) The block has a new face `σ` without an atom of the excluded type.
2. (`signs`) For `j ∈ J` the root `z α_j` is positive, because `z` has no descent there. So `(q, α_j) ≥ 0`. An element `t` conjugate to `u` fixes `q` and acts on the weight vector `λ_a` of each label `a` of `σ` as the product of the reflections of the colour `J`. The form is invariant, so `∑_(j ∈ J) a_j (q, α_j) = 0`, up to a factor that is not `0`. All terms are `≥ 0`. So `a_j = 0` for each label `a` when `(q, α_j) > 0`.
3. (`transverse_stabilizer`) Let `j ∈ J` with `(q, α_j) > 0`. Let `d` be the product of the simple reflections `s_i`, `i ∈ J`, `(q, α_i) = 0`. Then `d` fixes `q` and `ω_j`. By step 2, `d` and the whole product of the colour `J` act in the same way on each `λ_a`. So `d⁻¹t` fixes `q` and all `λ_a`.
4. (`pairing_zero`) Suppose `(q, α_j) > 0`. As `σ` is new, `q` is on the positive side of each positive root that is orthogonal to all `λ_a` (`new_chamber`). The labels are a cluster face with `a_j = 0`. By the flatness of the cluster fan, each root orthogonal to `q` and to all `λ_a` is orthogonal to `ω_j` too. So `d⁻¹t` fixes `ω_j`, and so does `t`. A block without a fixed atom excludes this. So `(q, α_j) = 0`.
5. (`q_zero_simple`) `z α_j` is a positive root and its pairing with `e_L` is `0`, so its support is in `L`. By the minimality of `z` in its block it is a simple root `α_k`, `k ∈ L`. This gives the parts (A), (B) and (C) of `UNIT_S1REG`.

FIDELITY. This is a support file. It states no printed result.
-/

namespace S1REG

open F1 F16 F18 HXRF

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- (A) at every CORE block with a new face, `z α_j ∈ Φ_L` for every `j ∈ J` (`J_out` is empty). -/
def S1_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 →
    ∀ tb, IsBlockOrder Q L tb → ∀ b z, IsBlockMin Q L b z → IsCoreBlock Q F u 1 L b z → NewFace Q F u 1 L tb b →
      ∀ j, InJ Q F j → grp Q z (simpleRoot j) ∈ PhiL Q L

/-- (B) there, `z α_j` is a simple root `α_k` with `k ∈ L`. -/
def S1_B : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 →
    ∀ tb, IsBlockOrder Q L tb → ∀ b z, IsBlockMin Q L b z → IsCoreBlock Q F u 1 L b z → NewFace Q F u 1 L tb b →
      ∀ j, InJ Q F j → ∃ k ∈ L, grp Q z (simpleRoot j) = simpleRoot k

/-- (C) there, `(q, α_j) = 0` for the block vector `q = z⁻¹ e_L`. -/
def S1_C : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 →
    ∀ tb, IsBlockOrder Q L tb → ∀ b z, IsBlockMin Q L b z → IsCoreBlock Q F u 1 L b z → NewFace Q F u 1 L tb b →
      ∀ j, InJ Q F j → bf Q (qv Q L z) (simpleRoot j) = 0

def UNIT_S1REG : Prop := S1_A ∧ S1_B ∧ S1_C

end S1REG

namespace HXS1REGAux

open F1 F16 F18 HXRF HXRF.LD4Aux

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def Scope (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G) : Prop :=
  IsNF Q L u 1 ∧ IsBlockOrder Q L tb ∧ IsBlockMin Q L b z ∧ IsCoreBlock Q F u 1 L b z ∧ NewFace Q F u 1 L tb b

section Base

open HXRF.LD4Aux.U04Aux

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B)
  (tb : Q.G → ℕ) (b z : Q.G)

private noncomputable abbrev underlying (σ : Finset (AtomOf (CPFVtx Q.B))) := σ.biUnion AtomOf.val

private theorem cpf_union {σ : Finset (AtomOf (CPFVtx Q.B))} (hk : σ ∈ piece Q (some F) u 1) :
    underlying Q σ ∈ cpf Q.cs Q.chi := by
  classical
  exact (Finset.mem_filter.mp hk).2

private noncomputable abbrev form := F16.CoxeterMatrix.geometricForm Q.M

private noncomputable abbrev vec (g : Q.G) (x : Q.B →₀ ℝ) := grp Q g x

private theorem form_nonneg {a x : Q.B →₀ ℝ} (ha : F8.IsNonneg a)
    (hx : x ∈ F8.closedChamber Q.M) : 0 ≤ form Q a x := by
  change 0 ≤ F8.CoxeterMatrix.geometricForm Q.M a x
  rw [F8.CH.form_eq_sum]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (ha k) (hx k))

private theorem form_move (g : Q.G) (a b : Q.B →₀ ℝ) :
    form Q (vec Q g⁻¹ a) b = form Q a (vec Q g b) := by
  have h := F16.Glue.geometricForm_geometricRepresentation Q.cs g (vec Q g⁻¹ a) b
  change form Q (F16.CoxeterSystem.geometricRepresentation Q.cs g
    (F16.CoxeterSystem.geometricRepresentation Q.cs g⁻¹ a)) (vec Q g b) = _ at h
  rw [F16.Glue.geometricRepresentation_apply_inv_apply] at h
  exact h.symm

private noncomputable def labelSpan (σ : Finset (AtomOf (CPFVtx Q.B))) : Submodule ℝ (Q.B →₀ ℝ) :=
  Submodule.span ℝ {y | ∃ a ∈ σ, ∃ x ∈ a.val, lam Q x.root = y}

private def chamberOn (U : Submodule ℝ (Q.B →₀ ℝ)) (q : Q.B →₀ ℝ) : Prop :=
  ∀ r ∈ positiveRoots Q.cs, (∀ x ∈ U, form Q r x = 0) → 0 ≤ form Q r q

private theorem new_chamber (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hu : σ ∈ Ublk Q F u 1 L b) (hnew : σ ∉ Kbefore Q F u 1 L tb b)
    (E : Q.B →₀ ℝ) (hc : E ∈ F8.closedChamber Q.M) : chamberOn Q (labelSpan Q σ) (vec Q z⁻¹ E) := by
  intro r hr horth
  obtain ⟨w,i,he⟩ := hr.1
  have hzr := F16.Glue.geometricRepresentation_mem_roots Q.cs z hr.1
  rcases (F8.root_nonneg_or_nonpos Q.cs _ hzr).1 with hp | hn
  · have he' := form_move Q z⁻¹ r E
    rw [inv_inv] at he'
    exact he' ▸ form_nonneg Q hp hc
  · apply False.elim
    apply hnew
    apply old_of_orthogonal_inversion Q F u L tb b z hu ho hz w i
    · change F8.IsNonneg (F16.CoxeterSystem.geometricRepresentation Q.cs w (simpleRoot i))
      rw [he]
      exact hr.2
    · change F8.IsNonpos (grp Q z (F16.CoxeterSystem.geometricRepresentation Q.cs w (simpleRoot i)))
      rwa [he]
    · intro a ha x hx
      change form Q (F16.CoxeterSystem.geometricRepresentation Q.cs w (simpleRoot i)) _ = 0
      rw [he]
      exact horth _ (Submodule.subset_span (show lam Q x.root ∈ {y | ∃ a ∈ σ, ∃ v ∈ a.val, lam Q v.root = y}
        from ⟨a,ha,x,hx,rfl⟩))

end Base

open HXRF.LD4Aux.U04Aux HXRF.LD4Aux.U09b2Aux

variable (Q : CoxFactor)

theorem new_B_face (F : Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G)
    (hs : Scope Q F u L tb b z) :
    ∃ σ ∈ Mblk Q F u 1 L b, σ ∉ Kbefore Q F u 1 L tb b := by
  classical
  obtain ⟨_,_,_,hcore,σ,hU,hn⟩ := hs
  refine ⟨σ, Finset.mem_filter.mpr ⟨hU, ?_⟩, fun h => hn (Finset.mem_filter.mpr ⟨hU,h⟩)⟩
  intro A hA hN
  have h : A ∈ Ablk Q F u 1 L b :=
    Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨σ,hU,hA⟩,hN⟩
  simpa [hcore.1] using h

theorem q_zero_simple (L : Finset Q.B) (b z : Q.G) (hz : IsBlockMin Q L b z)
    (j : Q.B) (hp : F8.IsNonneg (grp Q z (simpleRoot j)))
    (hzero : bf Q (qv Q L z) (simpleRoot j) = 0) : ∃ k ∈ L, grp Q z (simpleRoot j) = simpleRoot k := by
  classical
  let r := grp Q z (simpleRoot j)
  have hr : r ∈ roots Q.cs := ⟨z,j,rfl⟩
  rw [q_simple] at hzero
  have hsupp (k : Q.B) (hk : k ∉ L) : r k = 0 := by
    have H := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ (Finset.univ : Finset Q.B)) =>
      mul_nonneg (hp i) (show 0 ≤ (if i ∈ L then (0:ℝ) else 1) by split <;> norm_num))).mp hzero k (Finset.mem_univ _)
    simpa [hk] using H
  obtain ⟨k,hk⟩ : ∃ k, r k ≠ 0 := by
    by_contra! he
    exact F16.Glue.root_ne_zero Q.cs hr (Finsupp.ext fun i => he i)
  have hkL : k ∈ L := by_contra fun h => hk (hsupp _ h)
  let v := grp Q z⁻¹ (simpleRoot k)
  have hvpos := minimum_left_pos Q L b z hz hkL
  have hvroot : v ∈ roots Q.cs := ⟨z⁻¹,k,rfl⟩
  have hsum : ∑ i, r i • grp Q z⁻¹ (simpleRoot i) = simpleRoot j := by
    rw [← show grp Q z⁻¹ (∑ i, r i • simpleRoot i) =
        ∑ i, r i • grp Q z⁻¹ (simpleRoot i) by simp]
    have hre : ∑ i, r i • simpleRoot i = r :=
      (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).sum_repr r
    rw [hre]
    exact F16.Glue.geometricRepresentation_inv_apply_apply Q.cs z _
  have hvcoord (l : Q.B) (hl : l ≠ j) : v l = 0 := by
    have he := congrArg (fun x : Q.B →₀ ℝ => x l) hsum
    have he' : ∑ i, r i * grp Q z⁻¹ (simpleRoot i) l = 0 := by
      simpa [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
        simpleRoot, Finsupp.single_apply, Ne.symm hl,hl] using he
    have hnn (i) (_ : i ∈ (Finset.univ : Finset Q.B)) :
        0 ≤ r i * grp Q z⁻¹ (simpleRoot i) l := by
      by_cases hi : i ∈ L
      · exact mul_nonneg (hp i) (minimum_left_pos Q L b z hz hi l)
      · simp [hsupp i hi]
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp he' k (Finset.mem_univ k))).resolve_left hk
  have hv : v = simpleRoot j := by
    exact F73.RootApi.eq_simpleRoot_of_support Q.cs ⟨hvroot,hvpos⟩ j hvcoord
  have he := congrArg (grp Q z) hv
  change grp Q z (grp Q z⁻¹ (simpleRoot k)) = r at he
  rw [grp_inv_apply] at he
  exact ⟨k,hkL,he.symm⟩

theorem signs (F : Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G)
    (hs : Scope Q F u L tb b z) {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hσ : σ ∈ Mblk Q F u 1 L b) :
    (∀ j, InJ Q F j → 0 ≤ bf Q (qv Q L z) (simpleRoot j)) ∧
    ∀ A ∈ σ, ∀ x ∈ A.val, ∀ j, InJ Q F j →
      0 < bf Q (qv Q L z) (simpleRoot j) → x.root j = 0 := by
  classical
  obtain ⟨hnf,_,hz,hcore,_⟩ := hs
  have hq (j) (hj : InJ Q F j) : 0 ≤ bf Q (qv Q L z) (simpleRoot j) := by
    rw [q_simple]
    have hp := no_descent_pos Q z j (fun h => hcore.2 ⟨j,hj,h,h⟩)
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (by split <;> norm_num)
  refine ⟨hq,?_⟩
  have hE (g) (hg : g ∈ parabolic Q.cs ↑L) : grp Q g (eL Q L) = eL Q L := by
    apply parabolic_fixes Q L _ hg
    intro i hi
    exact (simple_fix Q i _).2 (by rw [eL_pair Q L (omega_exists Q),if_pos hi])
  obtain ⟨g,hg,ht,htq⟩ := frame_equations Q F u L b z hnf hz hσ (eL Q L) hE
  let t := (g*b*cw Q)⁻¹*u*(g*b*cw Q)
  change grp Q t (qv Q L z) = qv Q L z at htq
  intro A hA x hx
  have hact := ht A hA x hx
  change grp Q t (lam Q x.root) = grp Q (jWord Q F) (lam Q x.root) at hact
  have he := F16.Glue.geometricForm_geometricRepresentation Q.cs t (qv Q L z) (lam Q x.root)
  change bf Q (grp Q t _) (grp Q t _) = _ at he
  rw [htq,hact] at he
  have hc : lam Q (cKb Q F x.root) = -(grp Q (jWord Q F) (lam Q x.root)) := by
    cases F <;> exact HXRF.LD4Aux.U09b3Aux.lam_cKb Q _ _
  have hM : bf Q (qv Q L z) (Mv Q F x.root) = 0 := by
    unfold Mv bf
    rw [map_smul,map_add,hc,map_neg]
    rw [smul_eq_mul]
    change bf Q (qv Q L z) (grp Q (jWord Q F) (lam Q x.root)) = bf Q (qv Q L z) (lam Q x.root) at he
    unfold bf at he
    rw [he]; ring
  rw [HXRF.LD4Aux.U09b3Aux.Mv_eq, lamFix] at hM
  have hZ : bf Q (qv Q L z) (partJ Q F x.root) = 0 := by
    unfold bf at hM
    rw [map_smul,smul_eq_mul] at hM
    exact (mul_eq_zero.mp hM).resolve_left (epsJ_half_ne_zero F)
  rw [expand_pair] at hZ
  have hxu : x ∈ σ.biUnion AtomOf.val := Finset.mem_biUnion.mpr ⟨A,hA,hx⟩
  have hn := nfree_excludes_N_label Q F u L b hσ hxu
  have hm : x.root ∈ aPos Q.cs := ((F44.Vert.mem_verts_cpf Q.cs Q.chi x).mp
    (F16.cpf_face_subset_verts Q.cs Q.chi _ (cpf_union Q F u (Finset.mem_filter.mp
    (Finset.mem_filter.mp hσ).1).1) hxu)).1
  have ha (j) (hj : InJ Q F j) : 0 ≤ x.root j := by
    rcases (mem_aPos _ _).mp hm with hp | ⟨k,hk⟩
    · exact hp.2 j
    · have hne : j ≠ k := by rintro rfl; exact hn ⟨j,hj,hk⟩
      simp [hk,simpleRoot,Finsupp.single_apply,Ne.symm hne,hne]
  have hs' (i) (_ : i ∈ (Finset.univ : Finset Q.B)) :
      0 ≤ partJ Q F x.root i * bf Q (qv Q L z) (simpleRoot i) := by
    by_cases hi : InJ Q F i
    · simpa [partJ,hi] using mul_nonneg (ha i hi) (hq i hi)
    · simp [partJ,hi]
  intro j hj hjpos
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hs').mp hZ j (Finset.mem_univ _)
  simpa [partJ,hj,ne_of_gt hjpos] using h0

theorem transverse_stabilizer (F : Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G)
    (hs : Scope Q F u L tb b z) {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hσ : σ ∈ Mblk Q F u 1 L b) {j : Q.B}
    (hj : InJ Q F j) (hjp : 0 < bf Q (qv Q L z) (simpleRoot j)) :
    ∃ g ∈ parabolic Q.cs ↑L, ∃ d : Q.G, let p := g*b*cw Q
      let t := d⁻¹*(p⁻¹*u*p)
      grp Q d (omegaV Q j) = omegaV Q j ∧ grp Q t (qv Q L z) = qv Q L z ∧
      ∀ A ∈ σ, ∀ x ∈ A.val, grp Q t (lam Q x.root) = lam Q x.root := by
  classical
  obtain ⟨hn,hco⟩ := signs Q F u L tb b z hs hσ
  let q := qv Q L z
  have hE (g) (hg : g ∈ parabolic Q.cs ↑L) : grp Q g (eL Q L) = eL Q L := by
    apply parabolic_fixes Q L _ hg
    intro i hi
    exact (simple_fix Q i _).2 (by rw [eL_pair Q L (omega_exists Q),if_pos hi])
  obtain ⟨g,hg,ht,htq⟩ := frame_equations Q F u L b z hs.1 hs.2.2.1 hσ (eL Q L) hE
  let c := TWM.jcol F
  let J := Finset.univ.filter (fun i : Q.B => Q.chi.colour i = c)
  let D := J.filter (fun i => bf Q q (simpleRoot i) = 0)
  have hJ (i) : i ∈ J ↔ InJ Q F i := by cases F <;> simp [J,c,TWM.jcol,InJ]
  have hD (i) : i ∈ D ↔ InJ Q F i ∧ bf Q q (simpleRoot i) = 0 := by
    simp [D,hJ]
  have hdcol (i) (hi : i ∈ D) : Q.chi.colour i = c :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have hcomm : (↑D : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) := by
    intro i hi k hk hik
    exact Q.chi.comm i k ((hdcol i hi).trans (hdcol k hk).symm)
  let d := D.noncommProd Q.cs.simple hcomm
  have hformula (y : Q.B →₀ ℝ) : grp Q d y = y - ∑ i ∈ D, (2 * bf Q y (simpleRoot i)) • simpleRoot i :=
    colour_sum Q c D hdcol hcomm y
  have hfix (y : Q.B →₀ ℝ) (hy : ∀ i ∈ D, bf Q y (simpleRoot i) = 0) : grp Q d y = y := by
    rw [hformula,Finset.sum_eq_zero (fun i hi => by rw [hy i hi]; simp),sub_zero]
  have hq : grp Q d q = q := hfix q fun i hi => ((hD i).1 hi).2
  have hω : grp Q d (omegaV Q j) = omegaV Q j := by
    apply hfix
    intro i hi
    have hij : i ≠ j := by
      intro e
      exact hjp.ne' (e ▸ ((hD i).1 hi).2)
    rw [omegaV_spec Q j (omega_exists Q j) i,if_neg hij]
  let w := (g*b*cw Q)⁻¹*u*(g*b*cw Q)
  change grp Q w q = q at htq
  have hinv (y : Q.B →₀ ℝ) : grp Q d⁻¹ (grp Q d y) = y :=
    F16.Glue.geometricRepresentation_inv_apply_apply Q.cs d y
  refine ⟨g,hg,d,hω,?_,?_⟩
  · change grp Q (d⁻¹*w) q = q
    rw [group_mul,htq]
    simpa only [hq] using hinv q
  · intro A hA x hx
    let y := lam Q x.root
    have he : grp Q (jWord Q F) y = grp Q d y := by
      rw [show jWord Q F = Q.chi.prod c by cases F <;> rfl]
      rw [show grp Q (Q.chi.prod c) y = y - ∑ i ∈ J, (2 * bf Q y (simpleRoot i)) • simpleRoot i from
        colour_sum Q c J (fun i hi => (Finset.mem_filter.mp hi).2) _ y, hformula]
      congr 1
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hnot
      have hJi := (hJ i).1 hi
      have hne : bf Q q (simpleRoot i) ≠ 0 := fun h => hnot ((hD i).2 ⟨hJi,h⟩)
      have hx0 := hco A hA x hx i hJi (lt_of_le_of_ne (hn i hJi) hne.symm)
      have hz' : bf Q y (simpleRoot i) = 0 := by
        dsimp only [y]; rw [lam_pair,hx0]; ring
      simp [hz']
    change grp Q (d⁻¹*w) y = y
    rw [group_mul,show grp Q w y = grp Q (jWord Q F) y from ht A hA x hx,he,hinv]

theorem pairing_zero (F : Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G)
    (hs : Scope Q F u L tb b z) (j : Q.B) (hj : InJ Q F j) : bf Q (qv Q L z) (simpleRoot j) = 0 := by
  classical
  have hwall : FaceWall := faceWall_of_clusterFlat cluster_flat
  have hmin := hs.2.2.1
  have hcore := hs.2.2.2.1
  obtain ⟨σ,hσ,hnew⟩ := new_B_face Q F u L tb b z hs
  obtain ⟨hqn,hco⟩ := signs Q F u L tb b z hs hσ
  by_cases hq : bf Q (qv Q L z) (simpleRoot j) = 0
  · exact hq
  have hqp := lt_of_le_of_ne (hqn j hj) (Ne.symm hq)
  obtain ⟨g,hg,d,hω,htq,ht⟩ := transverse_stabilizer Q F u L tb b z hs hσ hj hqp
  let T := (σ.biUnion AtomOf.val).image CPFVtx.root
  have hU := (Finset.mem_filter.mp hσ).1
  have hT : T ∈ gammaC Q.chi := by
    have hcpf := cpf_union Q F u (Finset.mem_filter.mp hU).1
    obtain ⟨C,hC,w,hh⟩ := (F16.CpfApi.mem_cpf_iff Q.cs Q.chi _).1 hcpf
    suffices e : T = C by rwa [e]
    ext a
    constructor
    · intro ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨r,hr,he⟩ := (hh x).mp hx
      exact (congrArg CPFVtx.root he) ▸ hr
    · intro ha
      let x : CPFVtx Q.B := ⟨a,grp Q w (xv Q.chi a)⟩
      exact Finset.mem_image.mpr ⟨x,(hh x).mpr ⟨a,ha,rfl⟩,rfl⟩
  have hzero (a) (ha : a ∈ T) : a j = 0 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨A,hA,hx⟩ := Finset.mem_biUnion.mp hx
    exact hco A hA x hx j hj hqp
  let q := qv Q L z
  have hc : eL Q L ∈ F8.closedChamber Q.M := by
    intro i
    change 0 ≤ bf Q (simpleRoot i) (eL Q L)
    rw [pair_comm,eL_pair Q L (omega_exists Q)]; split <;> norm_num
  have hdom (r) (hr : r ∈ positiveRoots Q.cs) (h : ∀ a ∈ T, bf Q r (lam Q a) = 0) :
      0 ≤ bf Q r q := by
    apply new_chamber Q F u L tb b z hs.2.1 hmin hU hnew (eL Q L) hc r hr
    suffices labelSpan Q σ ≤ LinearMap.ker (F16.CoxeterMatrix.geometricForm Q.M r) from fun y hy => this hy
    apply Submodule.span_le.mpr
    rintro _ ⟨A,hA,x,hx,rfl⟩
    exact h _ (Finset.mem_image.mpr ⟨x,Finset.mem_biUnion.mpr ⟨A,hA,hx⟩,rfl⟩)
  let p := g*b*cw Q
  let w := p⁻¹*u*p
  let t := d⁻¹*w
  let U := LinearMap.ker (grp Q t - LinearMap.id)
  have htU (v) : v ∈ U ↔ grp Q t v = v := by simp [U,sub_eq_zero]
  have hf : grp Q t (omegaV Q j) = omegaV Q j := by
    apply fixer_of_root_condition Q U _ t (fun y hy => (htU _).mp hy)
    intro r hr hrow
    rw [omega_pair]
    apply hwall Q T j q hT hzero hdom hqp r hr
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨A,hA,hx⟩ := Finset.mem_biUnion.mp hx
      exact hrow _ ((htU _).mpr (ht A hA x hx))
    · exact hrow _ ((htU _).mpr htq)
  apply False.elim
  apply core_excludes_fixed_weight Q F u L b z hcore hj g hg
  change grp Q w (omegaV Q j) = omegaV Q j
  rw [show w = d*t by dsimp [t]; group,group_mul,hf,hω]

theorem partB : S1REG.S1_B := by
  intro Q F u L hn tb ho b z hz hc hnew j hj
  exact q_zero_simple Q L b z hz j (no_descent_pos Q z j (fun h => hc.2 ⟨j,hj,h,h⟩))
    (pairing_zero Q F u L tb b z ⟨hn,ho,hz,hc,hnew⟩ j hj)

theorem partA : S1REG.S1_A := by
  intro Q F u L hn tb ho b z hz hc hnew j hj
  obtain ⟨k,hk,he⟩ := partB Q F u L hn tb ho b z hz hc hnew j hj
  exact ⟨1, (F16.parabolic Q.cs ↑L).one_mem, k, hk, (F16.Glue.geometricRepresentation_one_apply Q.cs _).trans he.symm⟩

theorem partC : S1REG.S1_C := by
  intro Q F u L hn tb ho b z hz hc hnew j hj
  exact pairing_zero Q F u L tb b z ⟨hn,ho,hz,hc,hnew⟩ j hj

end HXS1REGAux

theorem S1REG.unitProof_S1REG : S1REG.UNIT_S1REG := by
  exact ⟨HXS1REGAux.partA, HXS1REGAux.partB, HXS1REGAux.partC⟩
