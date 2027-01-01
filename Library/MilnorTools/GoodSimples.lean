/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ChartHSymmAt
public import Library.MilnorTools.PosAgreeOf
public import Library.MilnorTools.NearOfBall
public import Library.MilnorTools.Nodes
public import Library.MilnorTools.AddIso
public import Library.MilnorTools.TwistStatement

@[expose] public section

/-!
# The stability space modulo the braid group for every finite simply laced group

HAND PROOF. The theorem for an irreducible group is known in the library. This file carries it to reducible groups, block by block.
1. Exchange graphs and their tropical charts split along the blocks of the diagram (`t3_blk`, `t3_vertex`, `t4_Pr`, `t5s_Pr`, `t5_of`, `t6_of`, `t7_of`, `glue_of`). So the chart theorem of the irreducible case (`trop_irr`) gives the one for each finite simply laced group (`trop_all`).
2. `DynR B` says that the quiver is an orientation of the diagram of a finite simply laced Coxeter group, irreducible or not. For such a quiver the steps of the argument hold one after the other: the table of the dimensions between the simple objects (`good_simples`), the statement on simple-minded collections in the interval (`g1`), finiteness of the intervals (`g4a`, `g4b`), and the topology and the cells of the stability space (`g6`, `g7`, `g8`, `g9a`, `g9b`). `nodes` collects them, from the one input that the spherical twist in each simple object exists.
3. `blk_inv`, `names_blk`, `varpi_dec`, `blk_iso`, `loc_all`: near each point the comparison map is the product of the comparison maps of the blocks. The irreducible theorem gives a frame of flat functions for each block.
4. `core`, `stabz_of` and `headline_red` put the blocks together: the quotient of the stability space by the braid group is isomorphic, as a complex manifold, to the space of regular orbits of `W`, and the isomorphism carries the central charges to the flat functions. `unitProof_STAB_RED` adds the clauses on the stability space itself (simply connected, free action, covering).
5. `inK8a` proves the one input of step 2 with the theorem on the existence of the twists. So `unitProof_REDUC` and `nodes_all` have no hypothesis.

FIDELITY. This is a support file and states no printed result by itself. `UNIT_STAB_RED` has one frame for each irreducible factor, not one frame for the whole group.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

namespace REDUC

open Topology Filter

open CLCHART (TropAtlas mutM mutT mutM_congr mutT_congr Reach reach_vertex vertex_reach)

open BRCHART STABZ TROPICAL TROPCONF CELLS PRODALL

/-- T5 from an inclusion: if `σ^s ⊆ σ^t`, the coordinates at `s` and `t` agree up to a bijection of the names -/
def T5s (A : TropAtlas) : Prop := ∀ s t : A.V, sig A s ⊆ sig A t → ∃ π : A.I s ≃ A.I t, ∀ (x : A.X) (i : A.I s), x.1 t (π i) = x.1 s i

theorem t5_of {A : TropAtlas} (h : T5s A) : T5 A := fun s t e => h s t e.subset

/-- T6 from T5 (the proof of TROPICAL.t6, for each exchange graph) -/
theorem t6_of {A : TropAtlas} (h5s : T5s A) : T6 A := by
  intro s t t' o hv h
  obtain ⟨s', o', -, h2⟩ := walk A o hv s
  have h3 : ∀ x ∈ sig A s, ∀ i, x.1 s i = x.1 s' (o' i) := fun x hx => (h2 x).1 (h x hx)
  obtain ⟨π, hπ⟩ := h5s s s' fun x hx i => by
    obtain ⟨i, rfl⟩ := o'.surjective i
    rw [← h3 x hx]; exact hx i
  have h4 : ∀ i, π i = o' i := fun i => by
    let _ := A.dec s
    obtain ⟨x, hx⟩ := (CLCHART.unitProof_CLSPACE.2.1 A s).surjective (Pi.single i (1 : ℝ))
    have hx' : x.1 s = Pi.single i 1 := hx
    have hs : x ∈ sig A s := fun j => by
      rw [hx']; by_cases hj : j = i
      · subst hj; rw [Pi.single_eq_same]; exact zero_le_one
      · rw [Pi.single_eq_of_ne hj]
    have h5 := h3 x hs (π.symm (o' i))
    by_contra hne
    have h6 : x.1 s' (π (π.symm (o' i))) = 1 := by rw [π.apply_symm_apply, ← h3 x hs i, hx', Pi.single_eq_same]
    rw [hπ, hx', Pi.single_eq_of_ne fun h7 => hne (π.symm_apply_eq.1 h7).symm] at h6
    exact zero_ne_one h6
  exact fun x => (h2 x).2 fun i => by rw [← h4, hπ]

/-- T7 from the clauses (1), (2) of BRCHART -/
theorem t7_of {B : Type} {A : TropAtlas} (h : Meaning A) (h' : Charts B A) : T7 A B := by
  obtain ⟨h1, -, h2⟩ := h
  refine ⟨h1, fun τ hτ s hs => ?_⟩
  obtain ⟨a1, a2, ⟨w, hw⟩, a3⟩ := h2 τ hτ s hs
  obtain ⟨n, h4⟩ := h'.2 τ hτ s hs
  refine ⟨a1, a2, a3, w, hw, hw.2, n, fun o => ?_⟩
  obtain ⟨e, w', c1, c2, c3, c4⟩ := h4 o
  exact ⟨e, c1, c3, fun p hp i => (c4 p hp i).trans (congrFun (a3 w' w c2 hw (by rw [c3] at hp; exact hp)) (o i))⟩

theorem glue_of {A : TropAtlas} (h : Meaning A) : Glue1 A := fun τ hτ a ha x x' hx => by
  obtain ⟨g, hg⟩ := h.2.1 τ hτ a ha
  exact g.injective (by rw [hg, hg]; exact (Submodule.Quotient.eq _).2 hx)

section Prod

variable {B K : Type} [DecidableEq B] [Fintype K] [DecidableEq K] {κ : B → K} {A : TropAtlas} {Ak : K → TropAtlas} (D : Dec κ A Ak)

include D in
theorem t5s_Pr (h : ∀ k, T5s (Ak k)) : T5s A := by
  intro s t hst
  obtain ⟨p, f, q, hs⟩ := D.l1 s
  obtain ⟨p', f', q', ht⟩ := D.l1 t
  rw [sig_Pr D hs, sig_Pr D ht, Pr_sub D fun k => z_sig (Ak k) (f k)] at hst
  choose π hπ using fun k => h k (f k) (f' k) (hst k)
  obtain ⟨p'', h''⟩ := ht.ren fun k => (q k).trans (π k)
  refine ⟨p.symm.trans p'', fun x i => ?_⟩
  obtain ⟨b, rfl⟩ := p.surjective i
  show x.1 t (p'' (p.symm (p b))) = _
  rw [p.symm_apply_apply, h'' x (κ b) ⟨b, rfl⟩, hs x (κ b) ⟨b, rfl⟩]
  exact hπ _ _ _

theorem Fcell_Pr {t : ∀ k, Set (Ak k).X} (ht : ∀ k, t k ∈ Sig (Ak k)) (ho : ∀ k, IsOpenMap (qt (Ak k) (t k))) {s : A.V} {p : B ≃ A.I s} {f : ∀ k, (Ak k).V} {q : ∀ k, Bl κ k ≃ (Ak k).I (f k)} (h : Lk D.P s p f q) (z : A.X × A.X) :
    z ∈ Fcell A (sig A s) (Pr D t) ↔ ∀ k, (D.P z.1 k, D.P z.2 k) ∈ Fcell (Ak k) (sig (Ak k) (f k)) (t k) := by
  show (_ ∧ _) ↔ ∀ k, (_ ∧ _)
  rw [int_Pr D ht ho h, rint_Pr D ht, forall_and]

theorem Pr_inj {t t' : ∀ k, Set (Ak k).X} (h0 : ∀ k, zX (Ak k) ∈ t k) (h0' : ∀ k, zX (Ak k) ∈ t' k) : Pr D t = Pr D t' ↔ ∀ k, t k = t' k := by
  rw [Set.Subset.antisymm_iff, Pr_sub D h0, Pr_sub D h0', ← forall_and]
  exact forall_congr' fun k => Set.Subset.antisymm_iff.symm

include D in
/-- **T4 for a product** -/
theorem t4_Pr (hm : ∀ k, Meaning (Ak k)) (h : ∀ k, T4 (Ak k)) : T4 A := by
  refine ⟨fun z hz => ?_, fun z s τ hτ hs' => ?_, fun z s s' τ hτ τ' hτ' h1 h2 h3 h4 => ?_⟩
  · choose f t h1 h2 h3 using fun k => (h k).1 _ ((S_Pr D z).1 hz k)
    obtain ⟨s, p, q, hs⟩ := D.l2 f
    exact ⟨s, Pr D t, (Sig_Pr D _).2 ⟨t, h1, rfl⟩, (sub_f D h1 hs).2 h2, (Fcell_Pr D h1 (open_of hm h1) hs z).2 h3⟩
  · obtain ⟨t, ht, rfl⟩ := (Sig_Pr D τ).1 hτ
    obtain ⟨p, f, q, hs⟩ := D.l1 s
    have h1 := (sub_f D ht hs).1 hs'
    rw [Fcell_Pr D ht (open_of hm ht) hs]
    let t' : ∀ k, Set (Ak k).X := fun k => {y | y ∈ sig (Ak k) (f k) ∧ ∀ i, (D.P z.2 k).1 (f k) i = 0 → y.1 (f k) i = 0}
    have e : {x | x ∈ sig A s ∧ ∀ i, z.2.1 s i = 0 → x.1 s i = 0} = Pr D t' := by
      ext x
      rw [sig_Pr D hs]
      constructor
      · rintro ⟨a, b⟩ k
        refine ⟨a k, fun i hi => ?_⟩
        obtain ⟨c, rfl⟩ := (q k).surjective i
        rw [← hs] at hi ⊢; exact b _ hi
      · intro a
        refine ⟨fun k => (a k).1, fun i hi => ?_⟩
        obtain ⟨c, rfl⟩ := p.surjective i
        rw [hs _ (κ c) ⟨c, rfl⟩] at hi ⊢; exact (a _).2 _ hi
    rw [e, Pr_inj D (fun k => z_Sig (ht k)) (fun k => show zX (Ak k) ∈ t' k from ⟨z_sig _ _, fun _ _ => rfl⟩)]
    rw [forall_congr' fun k => (h k).2.1 (D.P z.1 k, D.P z.2 k) (f k) (t k) (ht k) (h1 k), forall_and]
    refine and_congr_left fun _ => ⟨fun a i => ?_, fun a k i => ?_⟩
    · obtain ⟨c, rfl⟩ := p.surjective i
      rw [hs _ (κ c) ⟨c, rfl⟩, hs _ (κ c) ⟨c, rfl⟩]; exact a _ _
    · obtain ⟨c, rfl⟩ := (q k).surjective i
      have := a (p c.1)
      rwa [hs, hs] at this
  · obtain ⟨t, ht, rfl⟩ := (Sig_Pr D τ).1 hτ
    obtain ⟨t', ht', rfl⟩ := (Sig_Pr D τ').1 hτ'
    obtain ⟨p, f, q, hs⟩ := D.l1 s
    obtain ⟨p', f', q', hs'⟩ := D.l1 s'
    have h5 := fun k => (h k).2.2 (D.P z.1 k, D.P z.2 k) (f k) (f' k) (t k) (ht k) (t' k) (ht' k) ((sub_f D ht hs).1 h1 k) ((sub_f D ht' hs').1 h2 k) ((Fcell_Pr D ht (open_of hm ht) hs z).1 h3 k) ((Fcell_Pr D ht' (open_of hm ht') hs' z).1 h4 k)
    exact ⟨by rw [sig_Pr D hs, sig_Pr D hs']; exact congrArg _ (funext fun k => (h5 k).1), congrArg _ (funext fun k => (h5 k).2)⟩

end Prod

section T3

variable {B K : Type} [DecidableEq B] [Finite K] {κ : B → K}

theorem t3_dec {I : Type} (d d' : DecidableEq I) {v : Matrix I I ℝ} (h : @T3 I d v) : @T3 I d' v := by
  have e := Subsingleton.elim d d'
  subst e; exact h

/-- **T3 for a block matrix** -/
theorem t3_blk {v₀ : Matrix B B ℝ} (h0 : IsBlk κ v₀) (h : ∀ k, T3 (blk κ v₀ k)) : T3 v₀ := by
  classical
  let F : (∀ k, Matrix (Bl κ k) (Bl κ k) ℝ × ((Bl κ k → ℝ) → (Bl κ k → ℝ))) → Matrix B B ℝ × ((B → ℝ) → (B → ℝ)) := fun z =>
    (fun i j => if e : κ i = κ j then (z (κ j)).1 ⟨i, e⟩ ⟨j, rfl⟩ else 0, fun w i => (z (κ i)).2 (fun j => w j.1) ⟨i, rfl⟩)
  have key : {p : Matrix B B ℝ × ((B → ℝ) → (B → ℝ)) | Reach v₀ p.1 p.2}.Finite := by
    refine ((Set.Finite.pi' fun k => (h k).2).image F).subset ?_
    rintro ⟨v, φ⟩ hr
    obtain ⟨h1, h2⟩ := reach_blk h0 hr
    choose ψ h3 h4 using h2
    refine ⟨fun k => (blk κ v k, ψ k), h3, Prod.ext (funext fun i => funext fun j => ?_) (funext fun w => funext fun i => (h4 (κ i) w ⟨i, rfl⟩).symm)⟩
    show (if e : κ i = κ j then blk κ v (κ j) ⟨i, e⟩ ⟨j, rfl⟩ else 0) = v i j
    split_ifs with e
    · rfl
    · exact (h1 i j e).symm
  refine ⟨(key.image Prod.snd).subset ?_, key⟩
  rintro φ ⟨v, hr⟩
  exact ⟨(v, φ), hr, rfl⟩

theorem reach_trans {u v w : Matrix B B ℝ} {φ ψ : (B → ℝ) → (B → ℝ)} (h : Reach u v φ) (h' : Reach v w ψ) : Reach u w (ψ ∘ φ) := by
  induction h' with
  | base => exact h
  | step k _ ih => exact .step k ih

theorem reach_perm (ρ : B ≃ B) {u v w : Matrix B B ℝ} {ψ : (B → ℝ) → (B → ℝ)} (h : ∀ i j, v (ρ i) (ρ j) = u i j) (h' : Reach u w ψ) :
    ∃ w' ψ', Reach v w' ψ' ∧ (∀ i j, w' (ρ i) (ρ j) = w i j) ∧ ∀ x i, ψ' x (ρ i) = ψ (fun j => x (ρ j)) i := by
  induction h' with
  | base => exact ⟨v, id, .base, h, fun _ _ => rfl⟩
  | step k _ ih =>
    obtain ⟨w', ψ', h1, h2, h3⟩ := ih
    exact ⟨_, _, .step (ρ k) h1, mutM_congr ρ h2 k, fun x i => mutT_congr ρ h2 k (h3 x) i⟩

/-- T3 at one vertex of an exchange graph gives T3 at each vertex, with each numbering -/
theorem t3_vertex {A : TropAtlas} {v₀ : Matrix B B ℝ} (h : T3 v₀) {s₀ : A.V} (e₀ : B ≃ A.I s₀) (he : ∀ i j, A.v s₀ (e₀ i) (e₀ j) = v₀ i j) {s : A.V} (o : B ≃ A.I s) {u : Matrix B B ℝ} (hu : ∀ i j, u i j = A.v s (o i) (o j)) : T3 u := by
  classical
  obtain ⟨v, φ, f, h1, h2, h3⟩ := vertex_reach A e₀ he s
  let ρ : B ≃ B := o.trans f.symm
  have hρ : ∀ i, f (ρ i) = o i := fun i => f.apply_symm_apply _
  have hs : Function.Surjective φ := fun y => ⟨fun i => A.φ s s₀ (fun j => y (f.symm j)) (e₀ i), funext fun i => by
    rw [← h3, A.φ_comp, A.φ_self, f.symm_apply_apply]⟩
  let R : Matrix B B ℝ × ((B → ℝ) → (B → ℝ)) → Matrix B B ℝ × ((B → ℝ) → (B → ℝ)) := fun p =>
    (fun i j => p.1 (ρ i) (ρ j), fun x i => p.2 (Function.surjInv hs fun j => x (ρ.symm j)) (ρ i))
  have key : {p : Matrix B B ℝ × ((B → ℝ) → (B → ℝ)) | Reach u p.1 p.2}.Finite := by
    refine (h.2.image R).subset ?_
    rintro ⟨w, ψ⟩ hr
    obtain ⟨w', ψ', h4, h5, h6⟩ := reach_perm ρ (u := u) (v := v) (fun i j => by rw [← h2, hρ, hρ, hu]) hr
    have h7 : Reach v₀ w' (ψ' ∘ φ) := reach_trans h1 h4
    refine ⟨(w', ψ' ∘ φ), h7, Prod.ext (funext fun i => funext fun j => h5 i j) (funext fun x => funext fun i => ?_)⟩
    show ψ' (φ (Function.surjInv hs _)) (ρ i) = ψ x i
    rw [Function.surjInv_eq hs, h6]
    simp
  refine ⟨(key.image Prod.snd).subset ?_, key⟩
  rintro φ ⟨v, hr⟩
  exact ⟨(v, φ), hr, rfl⟩

end T3

section Quiv

open F1 F16 F18 F74 CLHALF VIII10A CLCHART

open VIII1STEP (Comp InC facC)

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- all facts on the exchange graph `A` that the nodes use -/
structure Trop (B : Type) [Fintype B] [DecidableEq B] (A : TropAtlas) : Prop where
  mean : Meaning A
  charts : Charts B A
  t4 : T4 A
  t5 : T5s A
  t3 : ∀ (s : A.V) (o : B ≃ A.I s) (u : Matrix B B ℝ), (∀ i j, u i j = A.v s (o i) (o j)) → T3 u

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

include cs in
/-- the irreducible case -/
theorem trop_irr (hM : IsIrreducible M) (hs : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (hQ : VIII10C.IsOrient M)
    (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀) (he : ∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j) : Trop B A := by
  obtain ⟨χ⟩ := VIII10C.colouring cs
  obtain ⟨t, f, hf⟩ := VIII10C.orient_belongs cs hM hs hQ χ A s₀ e₀ he
  obtain ⟨h1, h2, h3, -⟩ := unitProof_BRCHART B W M cs hM χ A t f hf
  obtain ⟨T, -, hG⟩ := good_ex cs χ hM A hf
  exact ⟨h1, ⟨h2, h3⟩, TROPICAL.t4 cs χ hM hG, fun s t h => t5_sub cs χ hM hG h, fun s o u hu => TROPICAL.t3 cs χ hM A (fun i j => (hu i j).symm) hf⟩

/-- the orientation of the diagram gives a block matrix -/
theorem quiv_blk [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (hQ : VIII10C.IsOrient M) : IsBlk (kp M) fun i j : B => (VIII10C.quivM B i j : ℝ) := fun i j h => by
  have h1 := hQ i j
  rw [m_two h] at h1
  show ((VIII10C.quivM B i j : ℤ) : ℝ) = 0
  unfold VIII10C.quivM
  simp at h1
  simp [h1]

include cs in
/-- **the facts for each finite simply laced `W`, reducible ones included, with the decomposition of `A`** -/
theorem trop_all (hs : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (hQ : VIII10C.IsOrient M)
    (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀) (he : ∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j) :
    Trop B A ∧ ∃ (Ak : Comp M → TropAtlas) (t : ∀ k, (Ak k).V) (q : ∀ k, Bl (kp M) k ≃ (Ak k).I (t k)) (D : Dec (kp M) A Ak),
      (∀ k i j, (Ak k).v (t k) (q k i) (q k j) = VIII10C.quivM B i.1 j.1) ∧ Lk D.P s₀ e₀ t q ∧ ∀ k, Meaning (Ak k) ∧ Charts (Bl (kp M) k) (Ak k) := by
  classical
  obtain ⟨χ⟩ := VIII10C.colouring cs
  choose Ak t q hq using fun k : Comp M => CLCHART.unitProof_CLSPACE.1 (Bl (kp M) k) (blk (kp M) (fun i j : B => (VIII10C.quivM B i j : ℝ)) k)
  have h0 := quiv_blk hQ
  obtain ⟨D, hD⟩ := dec_of (κ := kp M) (Ak := Ak) h0 e₀ he t q hq
  have hT : ∀ k : Comp M, @Trop (facC cs χ k).B _ _ (Ak k) := fun k => by
    let Qk : Quiver.{0} (facC cs χ k).B := ⟨fun i j => (nd cs χ k i ⟶ nd cs χ k j)⟩
    let Fk : ∀ i j : (facC cs χ k).B, Fintype (i ⟶ j) := fun i j => (inferInstance : Fintype (nd cs χ k i ⟶ nd cs χ k j))
    exact trop_irr (facC cs χ k).cs (facC cs χ k).irr (fun i j hij => hs (nd cs χ k i) (nd cs χ k j) fun h => hij (Subtype.ext h)) (fun i j => hQ (nd cs χ k i) (nd cs χ k j)) (Ak k) (t k) (q k) (hq k)
  have hm := fun k => (hT k).mean
  have hc : ∀ k, Charts (Bl (kp M) k) (Ak k) := fun k => (hT k).charts
  have h3 : T3 fun i j : B => (VIII10C.quivM B i j : ℝ) := t3_blk (κ := kp M) h0 fun k => by
    exact t3_dec _ _ ((hT k).t3 (t k) (q k) _ fun i j => (hq k i j).symm)
  exact ⟨⟨meaning_Pr D comp_ne hm, charts_Pr D comp_ne hm hc, t4_Pr D hm fun k => (hT k).t4, t5s_Pr D fun k => (hT k).t5, fun s o u hu => t3_vertex h3 e₀ he o hu⟩, Ak, t, q, D, hq, hD, fun k => ⟨hm k, hc k⟩⟩

theorem Trop.t7 {A : TropAtlas} (h : Trop B A) : T7 A B := t7_of h.mean h.charts

theorem Trop.t6 {A : TropAtlas} (h : Trop B A) : T6 A := t6_of h.t5

theorem Trop.posFin {A : TropAtlas} (h : Trop B A) : PosFin B A := fun v₀ q hq => by
  obtain ⟨s, o, -, h1⟩ := hq
  exact posFin_of (h.t3 s o v₀ h1)

theorem Trop.cells {A : TropAtlas} (h : Trop B A) : CellTrop B A := cells_trop h.t4 h.t7.1 (glue_of h.mean) h.posFin

end Quiv

end REDUC

end

section

namespace REDUC

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open VIII10C.DG (DQ IsSimpleAt Stab StabBr)

open SMCD KTWIST

open CLCHART (TropAtlas mutM mutT)

open BRCHART STABZ TROPICAL TROPCONF

open Topology Filter

/-- **The standing hypothesis `DynR`**: the quiver on `B` is an orientation of the diagram of a finite simply laced Coxeter group, irreducible or not. (`SKEL.Dyn` without its clause `IsIrreducible`.) -/
def DynR (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] : Prop :=
  ∃ (M : CoxeterMatrix B) (W : Type) (_ : Group W) (_ : Finite W) (_ : CoxeterSystem M W), (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) ∧ VIII10C.IsOrient M

section Nodes

variable {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

theorem dyn_trop (hB : DynR B) (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀) (he : ∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j) : Trop B A := by
  obtain ⟨M, W, _, _, cs, hs, hQ⟩ := hB
  exact (trop_all cs hs hQ A s₀ e₀ he).1

theorem dyn_t3 (hB : DynR B) : T3 fun i j : B => (VIII10C.quivM B i j : ℝ) := by
  obtain ⟨A, s₀, e₀, he⟩ := CLCHART.unitProof_CLSPACE.1 B fun i j => (VIII10C.quivM B i j : ℝ)
  exact (dyn_trop hB A s₀ e₀ he).t3 s₀ e₀ _ fun i j => (he i j).symm

theorem dyn_circ (hB : DynR B) : HEART.NoCirc B := fun i p => by
  obtain ⟨M, W, _, _, cs, -, hQ⟩ := hB
  exact SIMPLES.orient_no_circle cs hQ i p

/-- between two nodes there is at most one arrow, and there is no loop -/
theorem dyn_arrows (hB : DynR B) : (∀ i : B, Fintype.card (i ⟶ i) = 0) ∧ ∀ i j : B, Fintype.card (i ⟶ j) + Fintype.card (j ⟶ i) ≤ 1 := by
  obtain ⟨M, W, _, _, cs, -, hQ⟩ := hB
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · have := hQ i i
    rw [M.diagonal, ite_eq_right (by norm_num)] at this; omega
  · have := hQ i j
    split_ifs at this <;> omega

theorem dyn_noloop (hB : DynR B) (i : B) : IsEmpty (i ⟶ i) := Fintype.card_eq_zero_iff.1 ((dyn_arrows hB).1 i)

/-- **K9** -/
theorem k9 (hB : DynR B) : SKEL.K9 B := by
  obtain ⟨M, W, _, _, cs, hs, hQ⟩ := hB
  intro x hx
  have h := NONCYC.k9 cs hs hQ x hx
  unfold NONCYC.rf at h
  exact h

/-- the simple objects are `Good` -/
theorem good_simples (hB : DynR B) (hb : SKEL.K3b B) (h2 : SKEL.K2 B) (S : B → DQ B) (hS : ∀ i, IsSimpleAt i (S i)) : Good S := by
  obtain ⟨hf, -, hd⟩ := hb
  have hd := hd S hS
  obtain ⟨l0, l1⟩ := dyn_arrows hB
  have h00 : ∀ i j, Module.finrank ℂ (S i ⟶ S j) = if i = j then 1 else 0 := fun i j => by
    have := hd i j 0
    rwa [ite_eq_left rfl, NONCYC.fr_iso (Iso.refl _) (SMCD.sh0 (S j))] at this
  refine ⟨⟨fun i j m hm => (NONCYC.hz_iff hf).1 ?_, fun i j hij => (NONCYC.hz_iff hf).1 ?_, fun i => ?_, (h2.2 S hS).2.2⟩, fun i m => ?_, fun i j hij => ?_⟩
  · rw [hd, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [h00, ite_eq_right hij]
  · rw [h00, ite_eq_left rfl]
  · rw [hd]
    by_cases m0 : m = 0
    · subst m0; simp
    by_cases m1 : m = 1
    · subst m1; simpa using l0 i
    by_cases m2 : m = 2
    · subst m2; simpa using l0 i
    by_cases m3 : m = 3
    · subst m3; simp
    simp [m0, m1, m2, m3]
  · rw [hd, hd, ite_eq_right (by norm_num), ite_eq_left rfl, ite_eq_right (by norm_num), ite_eq_left rfl]
    exact l1 j i

/-- **G1** -/
theorem g1 (hB : DynR B) (h2 : SKEL.K2 B) (hb : SKEL.K3b B) (hc : SKEL.K3c B) (hd : SKEL.K3d B) (h4 : SKEL.K4 B) : SKEL.G1 B := by
  intro S hS Y hY hI hT
  have gS := good_simples hB hb h2 S hS
  have key : ∀ i, Sph3 (Y i) ∧ Perf (Y i) := fun i => by
    obtain ⟨Θ, a, m, hΘ, ⟨e⟩⟩ := hT i
    exact ⟨NONCYC.sph3_iso e.symm (NONCYC.aut_sph hΘ.aut ((NONCYC.sph3_shift m).2 (gS.2.1 a))), NONCYC.perf_iso e.symm (NONCYC.aut_perf hΘ.aut (NONCYC.perf_shift m (h4 a _ (hS a))))⟩
  have e0 : ∀ e f : B → ℤ, SKEL.eul e f = NONCYC.rf (fun i j => Fintype.card (i ⟶ j)) e f := fun e f => by unfold SKEL.eul NONCYC.rf; rfl
  have hc' : NONCYC.K3c (fun i j : B => Fintype.card (i ⟶ j)) S := fun E F e f hE hF he hf => by rw [← e0]; exact hc S hS E F hE hF e f he hf
  have hd' : NONCYC.K3d S := by
    have h := hd S hS
    unfold NONCYC.K3d
    with_reducible exact h
  have pos : ∀ x : B → ℤ, x ≠ 0 → 1 ≤ NONCYC.rf (fun i j => Fintype.card (i ⟶ j)) x x := fun x hx => by rw [← e0]; exact k9 hB x hx
  exact NONCYC.g1 gS.1 hb.1 hc' hd' pos hY hI (fun i => (key i).1) (fun i => (key i).2)

/-- the general form of G4 -/
theorem g4_gen (hB : DynR B) (h2 : SKEL.K2 B) (h3b : SKEL.K3b B) (h2a : SKEL.G2a B) (h3a : SKEL.G3a B) (S : B → DQ B) (hS : ∀ i, IsSimpleAt i (S i)) : INTERVAL.G4 S := by
  obtain ⟨b, -⟩ := (h2.2 S hS).2.1
  have hT : INTERVAL.T3 (INTERVAL.vR S) := by
    have h := (dyn_t3 hB).1
    rwa [show (fun i j => (VIII10C.quivM B i j : ℝ)) = INTERVAL.vR S from funext fun i => funext fun j => by rw [INTERVAL.vR, INTERVAL.vM_simple h3b S hS]] at h
  exact (INTERVAL.unitProof_INTERVAL (DQ B) B S h3b.1 ⟨b⟩ (fun Y hY => (h2a S hS Y hY).1) (fun Y Y' k hY hk => (h3a S hS Y Y' k hY).1 hk) hT).1

theorem g4a (hB : DynR B) (h2 : SKEL.K2 B) (h3b : SKEL.K3b B) (h2a : SKEL.G2a B) (h3a : SKEL.G3a B) : SKEL.G4a B := fun S hS Y hY =>
  (g4_gen hB h2 h3b h2a h3a S hS Y hY).1.subset fun _ ⟨Z, _, hZ, hU⟩ => ⟨Z, INTERVAL.chn_fch hZ, hU⟩

theorem g4b (hB : DynR B) (h2 : SKEL.K2 B) (h3b : SKEL.K3b B) (h2a : SKEL.G2a B) (h3a : SKEL.G3a B) : SKEL.G4b B := fun S hS Y hY U u1 u2 u3 => by
  obtain ⟨Z, hZ, h4⟩ := (g4_gen hB h2 h3b h2a h3a S hS Y hY).2 U u1 u2 u3
  obtain ⟨φ, hφ⟩ := INTERVAL.fch_chn hZ
  exact ⟨Z, φ, hφ, h4⟩

/-- **G6** -/
theorem g6 (hB : DynR B) (hK2 : SKEL.K2 B) (hK3 : SKEL.K3b B) (h2 : SKEL.G2a B) (h3 : SKEL.G3a B) (h4 : SKEL.G4b B) (h5 : SKEL.G5c B) : SKEL.G6 B :=
  CONF.skel_of fun S hS A s₀ e₀ hA => by
    obtain ⟨b, -⟩ := (hK2.2 S hS).2.1
    exact CONF.g6_gen (CONF.inp_dq hK3 h2 h3 h4 h5 hS) m1d m1e m5c b (posAgree_of (dyn_trop hB A s₀ e₀ hA).t6) s₀ e₀ fun i j => by rw [hA, CONF.vM_simple hK3 hS]

theorem homNum (hB : DynR B) (h3 : SKEL.K3b B) {S : B → DQ B} (hS : ∀ i, IsSimpleAt i (S i)) (a : B) : INVAR.HomNum S a := by
  obtain ⟨h1, -, h2⟩ := h3
  have h2 := h2 S hS
  have hc := (dyn_arrows hB).2
  have h0 : Fintype.card (a ⟶ a) = 0 := (dyn_arrows hB).1 a
  refine ⟨h1, fun m => ?_, fun j hj => ⟨fun m m1 m2 => ?_, ?_⟩⟩
  · rw [h2]
    by_cases m0 : m = 0
    · simp [m0]
    by_cases m1 : m = 1
    · subst m1; simp [h0]
    by_cases m2 : m = 2
    · subst m2; simp [h0]
    by_cases m3 : m = 3
    · subst m3; simp
    simp [m0, m1, m2, m3]
  · rw [h2]; simp [m1, m2, hj.symm]
  · have := hc j a
    rw [h2, h2]; simpa using this

/-- **G7** -/
theorem g7 (hB : DynR B) (hK2 : SKEL.K2 B) (hK3 : SKEL.K3b B) (hG2 : SKEL.G2a B) (hG3 : SKEL.G3a B) : SKEL.G7 B := by
  intro S hS A s₀ e₀ hA q hq Θ hΘ Y hY
  have := INVAR.tri_dq (B := B)
  have hq' : INVAR.QRule S q := ⟨hq.2.1, fun Y Y' h h' e => hq.2.2 Y Y' (Equiv.refl B) h h' e⟩
  have hs : ∀ T : DQ B, (∃ i : B, IsSimpleAt i T) → ∃ a, Nonempty (T ≅ S a) := by
    rintro T ⟨a, hT⟩
    have := (hK2.2 (Function.update S a T) fun i => by
      by_cases h : i = a
      · subst h; simpa using hT
      · simpa [h] using hS i).1 S hS a
    exact ⟨a, by simpa using this⟩
  obtain ⟨h1, h2⟩ := INVAR.inv_gen hq' (INVAR.rigid_of hK3 hG2 hS) (fun Y Y' k h h' => ((hG3 S hS Y Y' k h).1 h').2.2) (homNum hB hK3 hS) hs hΘ Y hY
  exact ⟨h1, funext h2⟩

/-- **G8** -/
theorem g8 (hB : DynR B) (hK2 : SKEL.K2 B) (hK3 : SKEL.K3b B) (hS1 : SKEL.S1 (DQ B) B) (hG2 : SKEL.G2a B) (hG3 : SKEL.G3a B) (hG4 : SKEL.G4b B) (hG5 : SKEL.G5b B)
    (hG6 : SKEL.G6 B) (hG7 : SKEL.G7 B) : SKEL.G8 B := fun S hS A s₀ e₀ he q hq => by
  have hT := dyn_trop hB A s₀ e₀ he
  obtain ⟨b, hb⟩ := (hK2.2 S hS).2.1
  obtain ⟨q₀, -, hu, hc⟩ := hG6 S hS A s₀ e₀ he
  exact (OMEGA.omega_nodes hK3.1 ⟨b, hb⟩ (fun i j => by rw [he, OMEGA.vM_simples hK3 hS]) (hS1 b)
    (fun Y hY => ⟨(hG2 S hS Y hY).1, by
      obtain ⟨Θ, Y₀, h1, -, h2, h3⟩ := (hG2 S hS Y hY).2.1
      exact ⟨Θ, Y₀, h1, h2, h3⟩⟩)
    (fun Y Y' k hY hF => (hG3 S hS Y Y' k hY).1 hF)
    (fun U h1 h2 h3 => by
      obtain ⟨Z, φ, h, h'⟩ := hG4 S hS S (OMEGA.rch_self S) U h1 h2 h3
      exact ⟨Z, OMEGA.chn_of (fun _ h => h.1) h, h'⟩)
    (hG5 S hS) ⟨hq.1, hq.2.1, fun Y Y' h h' π e => hq.2.2 Y Y' π h h' e, fun Y hY => by
      obtain ⟨a, o, h, -⟩ := hc Y hY
      exact ⟨a, o, by rw [hu q hq Y hY]; exact h⟩⟩
    (hG7 S hS A s₀ e₀ he q hq) hT.t4 (t5_of hT.t5)).exists

/-- **G9 (a)** -/
theorem g9a (hB : DynR B) (hK : SKEL.K2 B) (h3b : SKEL.K3b B) (h2 : SKEL.G2a B) (h3 : SKEL.G3a B) : SKEL.G9a B := by
  intro S hS A s₀ e₀ he q hq Ω hΩ σ Y hY hU s o h1 hv
  obtain ⟨b, -⟩ := (hK.2 S hS).2.1
  have := CELLS.cells_gen (S := S) ⟨b⟩ (fun Y hY => (h2 S hS Y hY).1) (fun Y Y' k hY hk => (h3 S hS Y Y' k hY).1 hk) (fun Y hY => (g4_gen hB hK h3b h2 h3 S hS Y hY).2) (dyn_trop hB A s₀ e₀ he).cells (q := q) hq.2.1
    (pt := fun σ => (Ω (cl σ)).1) hΩ σ Y hY hU s o h1 hv
  exact ⟨this.1, this.2.2⟩

/-- **G9 (b)** -/
theorem g9b (hB : DynR B) (h2 : SKEL.K2 B) (h5 : SKEL.S5 (DQ B) B) (h5b : SKEL.G5b B) (h2a : SKEL.G2a B) (h6 : SKEL.G6 B) (h9 : SKEL.G9a B) : SKEL.G9b B := fun S hS A s₀ e₀ he q hq Ω hΩ => by
  have hT := (dyn_trop hB A s₀ e₀ he).t7
  have hG9 := OMHOMEO.nodeG9loc_of h6 h9 hS he hq hΩ
  obtain ⟨Ω', h⟩ := OMHOMEO.homeo_of Ω fun σ => by
    obtain ⟨Y, hY, hσ⟩ := h5b S hS σ
    obtain ⟨s, o, -, hc, hf⟩ := hG9 σ Y hY hσ
    obtain ⟨e, -, h2'⟩ := OMHOMEO.chart_at hT hc hf
    exact ⟨Y, e, OMHOMEO.nodeS5_of h2 h5 Y σ (h2a S hS Y hY).1.1 hσ, h2'⟩
  have h' : (Ω : StabBr B → A.S) = Ω' := funext fun x => (h x).symm
  rw [h']
  exact Ω'.isHomeomorph

/-- **G10 for each exchange graph and each family** -/
theorem br94z (hB : DynR B) (h3b : SKEL.K3b B) (h3a : SKEL.G3a B) (h5b : SKEL.G5b B) (h6 : SKEL.G6 B) (h8 : SKEL.G8 B) (h9a : SKEL.G9a B) (h9b : SKEL.G9b B) {S : B → DQ B} (hS : ∀ i, IsSimpleAt i (S i))
    (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀) (he : ∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j) : BR94Z A S := by
  obtain ⟨q, hq, -, hch⟩ := h6 S hS A s₀ e₀ he
  obtain ⟨Ω, hΩ⟩ := h8 S hS A s₀ e₀ he q hq
  have hT7 : TROPICAL.T7 A B := (dyn_trop hB A s₀ e₀ he).t7
  refine ⟨(h9b S hS A s₀ e₀ he q hq Ω hΩ).homeomorph, fun σ => ?_⟩
  obtain ⟨Y, hY, hU⟩ := h5b S hS σ
  obtain ⟨s, o, hs, hv⟩ := hch Y hY
  obtain ⟨h1, h2, h3⟩ := h9a S hS A s₀ e₀ he q hq Ω hΩ σ Y hY hU s o hs hv
  obtain ⟨-, -, -, w, hw, -⟩ := hT7.2 _ h1 s fun x hx => hx.1
  obtain ⟨g, hg, hc, hm⟩ := SKEL.classes h3b h3a hS hY
  refine ⟨s, SKEL.face A s o Y σ, w, o, Y, g, h1, fun x hx => hx.1, hw, h2, hg, SKEL.isClass_of hc, fun i j => ?_, (h3 w hw).mono fun σ' h => h.2⟩
  rw [← hv i j, hm, Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  rfl

/-- **ALL NODES**, for each orientation of the diagram of a finite simply laced Coxeter group, irreducible or not, from the spherical twists (K8 (a)). The structure `SKEL.Nodes B` is that of the assembly for connected diagrams, word for word. -/
theorem nodes (hB : DynR B) (h8a : SKEL.K8a B) : SKEL.Nodes B := by
  have hQ : HEART.NoCirc B := dyn_circ hB
  have h2 : SKEL.K2 B := HEART.k2 hQ
  have h3b : SKEL.K3b B := HEART.k3b hQ
  have h4 : SKEL.K4 B := HEART.k4 hQ
  have h3c : SKEL.K3c B := RINGEL.k3c_of (dyn_noloop hB) h3b
  have h3d : SKEL.K3d B := RINGEL.k3d_of (dyn_noloop hB)
  have h1 := g1 hB h2 h3b h3c h3d h4
  obtain ⟨g2a, g2b, -⟩ := REACH.unitProof_REACH B h2 h3b h4 h8a h1
  have s1 := SCDISCH.s1 B
  have s4b := SCDISCH.s4b B
  have s5 := SCDISCH.s5 B
  have g3a := DICT.skel_G3a h3b h4 g2a
  have h4a := g4a hB h2 h3b g2a g3a
  have h4b := g4b hB h2 h3b g2a g3a
  have g5a := HEARTS.skel_G5a h3b g2a h4a h4b
  have g5b := HEARTS.skel_G5b h3b g2a h4a h4b
  have g5c := HEARTS.skel_G5c h3b g2a h4a h4b
  have h6 := g6 hB h2 h3b g2a g3a h4b g5c
  have h7 := g7 hB h2 h3b g2a g3a
  have h8 := g8 hB h2 h3b s1 g2a g3a h4b g5b h6 h7
  have h9a := g9a hB h2 h3b g2a g3a
  have h9b := g9b hB h2 s5 g5b g2a h6 h9a
  have h10 : STABFIN.BR94Q B := by
    obtain ⟨S, hS⟩ := h2.1
    obtain ⟨A, s₀, e₀, he⟩ := CLCHART.unitProof_CLSPACE.1 B fun i j => (VIII10C.quivM B i j : ℝ)
    exact ⟨A, s₀, e₀, S, he, hS, br94z hB h3b g3a g5b h6 h8 h9a h9b hS A s₀ e₀ he⟩
  exact ⟨h2, h3b, h3c, h3d, h4, k9 hB, s1, s4b, s5, h1, g2a, g2b, g3a, DICT.skel_G3b h3b h4 g2a, DICT.skel_G3c h3b h4 g2a, h4a, h4b, g5a, g5b, g5c, h6, h7, h8, h9a, h9b,
    INVAR.g11 h2 h3b g2a s1 s5 g5b, SIMPLY.stabSC B h2 s1 s4b s5 g2a g5a g5b g5c, h10⟩

end Nodes

end REDUC

end

section

namespace REDUC

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open VIII10C.DG (DQ IsSimpleAt Stab StabBr)

open SMCD

open CLCHART (TropAtlas mutM mutT mutT_mutT)

open BRCHART STABZ TROPICAL TROPCONF PRODALL

open Topology Filter

open scoped Manifold ContDiff

section Blk

variable {B K : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] {κ : B → K}

/-- a mutation of a block matrix keeps the dependence on one block -/
theorem mutT_dep {v : Matrix B B ℝ} (hv : IsBlk κ v) (k : B) {c : K} {w w' : B → ℝ} (h : ∀ i, κ i = c → w i = w' i) (i : B) (hi : κ i = c) : mutT v k w i = mutT v k w' i := by
  by_cases hk : κ k = c
  · unfold mutT; simp only [h i hi, h k hk]
  · rw [mutT_other hv k w (fun e => hk (e.trans hi)), mutT_other hv k w' (fun e => hk (e.trans hi)), h i hi]

/-- **the block invariant** of a reachable collection `Y`: its matrix is a block matrix, its classes are combinations of the simple objects of the same block, and its coordinates with names in one block depend only on the coordinates of the start with names in this block -/
theorem blk_inv (h3b : SKEL.K3b B) (h2a : SKEL.G2a B) (h3a : SKEL.G3a B) (hκ : IsBlk κ fun i j : B => (VIII10C.quivM B i j : ℝ)) {S : B → DQ B} (hS : ∀ i, IsSimpleAt i (S i))
    {A : TropAtlas} {s₀ : A.V} {e₀ : B ≃ A.I s₀} {q : (B → DQ B) → A.X → B → ℝ} (hq : SKEL.IsCoord S A s₀ e₀ q) {Y : B → DQ B} (hY : Rch S Y) :
    IsBlk κ (SKEL.vR Y) ∧ (∃ g : Matrix B B ℤ, IsUnit g ∧ (∀ i, cls (Y i) = ∑ j, g i j • cls (S j)) ∧ ∀ i j, κ i ≠ κ j → g i j = 0) ∧
      ∀ (x x' : A.X) (k : K), (∀ j, κ j = k → x.1 s₀ (e₀ j) = x'.1 s₀ (e₀ j)) → ∀ i, κ i = k → q Y x i = q Y x' i := by
  have key : ∀ (Y Y' : B → DQ B) (k : B) (p : B → ℤ), (∀ j, κ j ≠ κ k → p j = 0) → cls (Y' k) = -cls (Y k) → (∀ j ≠ k, cls (Y' j) = cls (Y j) + p j • cls (Y k)) →
      (∃ g : Matrix B B ℤ, IsUnit g ∧ (∀ i, cls (Y i) = ∑ j, g i j • cls (S j)) ∧ ∀ i j, κ i ≠ κ j → g i j = 0) →
      ∃ g : Matrix B B ℤ, IsUnit g ∧ (∀ i, cls (Y' i) = ∑ j, g i j • cls (S j)) ∧ ∀ i j, κ i ≠ κ j → g i j = 0 := by
    rintro Y Y' k p hp h1 h2 ⟨g, hg, hc, hb⟩
    refine ⟨SKEL.tl k p * g, (IsUnit.of_mul_eq_one _ (SKEL.tl_sq k p)).mul hg, fun i => ?_, fun i j hij => ?_⟩
    · by_cases h : i = k
      · subst h
        rw [h1, hc, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [SKEL.tl_mul, ite_eq_left rfl, neg_smul]
      · rw [h2 i h, hc i, hc k, Finset.smul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [SKEL.tl_mul, ite_eq_right h, add_smul, mul_smul]
    · rw [SKEL.tl_mul]
      split_ifs with h
      · subst h; rw [hb _ _ hij, neg_zero]
      · rw [hb _ _ hij, zero_add]
        by_cases h' : κ i = κ k
        · rw [hb k j (h' ▸ hij), mul_zero]
        · rw [hp i h', zero_mul]
  have cast0 : ∀ (Y : B → DQ B) (k j : B), SKEL.vR Y k j = 0 → vM Y k j = 0 := fun Y k j h => by unfold SKEL.vR at h; exact_mod_cast h
  induction hY with
  | base h =>
    rename_i Y
    have hi : ∀ i, Nonempty (Y i ≅ S i) := h
    refine ⟨fun i j hij => ?_, ⟨1, isUnit_one, fun i => ?_, fun i j hij => ?_⟩, fun x x' k hx i hik => ?_⟩
    · have h1 := hκ i j hij
      rw [show SKEL.vR Y = SKEL.vR S from SKEL.vM_iso hi]
      unfold SKEL.vR
      rw [SKEL.vM_simples h3b hS]; exact h1
    · rw [Addv.iso cls_add (hi i).some]; simp [Matrix.one_apply]
    · exact Matrix.one_apply_ne fun e => hij (by rw [e])
    · have e1 : ∀ x : A.X, q Y x i = x.1 s₀ (e₀ i) := fun x => (hq.2.2 Y S (Equiv.refl B) (.base h) (OMEGA.rch_self S) hi x i).trans (hq.1 x i)
      rw [e1, e1]; exact hx i hik
  | @fwd Y Y' k hY hF ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    obtain ⟨h1, h2, h3⟩ := (h3a S hS Y Y' k hY).1 hF
    refine ⟨h3 ▸ mutM_blk i1 k, key Y Y' k _ (fun j hj => ?_) h1 h2 i2, fun x x' c hx i hic => ?_⟩
    · rw [cast0 Y k j (i1 k j hj.symm), max_self]
    · rw [hq.2.1 Y Y' k hY hF x, hq.2.1 Y Y' k hY hF x']
      exact mutT_dep i1 k (i3 x x' c hx) i hic
  | @bwd Y Y' k hY hF ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    obtain ⟨h1, h2, h3⟩ := (h3a S hS Y Y' k hY).2 hF
    have hF' : Fwd Y' k Y := hF.fwd (h2a S hS Y hY).1.1
    have hY' : Rch S Y' := .bwd hY hF
    have h4 : SKEL.vR Y = mutM (SKEL.vR Y') k := ((h3a S hS Y' Y k hY').1 hF').2.2
    refine ⟨h3 ▸ mutM_blk i1 k, key Y Y' k _ (fun j hj => ?_) h1 h2 i2, fun x x' c hx i hic => ?_⟩
    · rw [cast0 Y k j (i1 k j hj.symm), neg_zero, max_self]
    · have e : ∀ x, q Y' x = mutT (SKEL.vR Y) k (q Y x) := fun x => by rw [hq.2.1 Y' Y k hY' hF' x, h4, mutT_mutT]
      rw [e, e]
      exact mutT_dep i1 k (i3 x x' c hx) i hic

variable [Fintype K] [DecidableEq K] {A : TropAtlas} {Ak : K → TropAtlas} (D : Dec κ A Ak)

/-- **the names of the coordinates of `Y` stay in their block** -/
theorem names_blk (h3b : SKEL.K3b B) (h2a : SKEL.G2a B) (h3a : SKEL.G3a B) (hκ : IsBlk κ fun i j : B => (VIII10C.quivM B i j : ℝ)) {S : B → DQ B} (hS : ∀ i, IsSimpleAt i (S i))
    {s₀ : A.V} {e₀ : B ≃ A.I s₀} {t : ∀ k, (Ak k).V} {r₀ : ∀ k, Bl κ k ≃ (Ak k).I (t k)} (h₀ : Lk D.P s₀ e₀ t r₀) {q : (B → DQ B) → A.X → B → ℝ} (hq : SKEL.IsCoord S A s₀ e₀ q) {Y : B → DQ B} (hY : Rch S Y)
    {s : A.V} {o : B ≃ A.I s} (ho : ∀ x i, q Y x i = x.1 s (o i)) {p : B ≃ A.I s} {f : ∀ k, (Ak k).V} {r : ∀ k, Bl κ k ≃ (Ak k).I (f k)} (hs : Lk D.P s p f r) (i : B) : κ (p.symm (o i)) = κ i := by
  classical
  by_contra hne
  obtain ⟨-, -, h1⟩ := blk_inv (κ := κ) h3b h2a h3a hκ hS hq hY
  set c := p.symm (o i) with hc
  let y : (Ak (κ c)).X := (CLCHART.chartH (Ak (κ c)) (f (κ c))).symm fun _ => 1
  have h2 := h1 (at1 D (κ c) y) (at1 D (κ c) (zX _)) (κ i) (fun j hj => by
    rw [h₀ _ (κ i) ⟨j, hj⟩, h₀ _ (κ i) ⟨j, hj⟩, at1_ne D (Ne.symm hne), at1_ne D (Ne.symm hne)]) i rfl
  have e : o i = p c := (p.apply_symm_apply _).symm
  rw [ho, ho, e, hs _ (κ c) ⟨c, rfl⟩, hs _ (κ c) ⟨c, rfl⟩, at1_same, at1_same] at h2
  have h3 : y.1 (f (κ c)) = fun _ => 1 := chartH_symm_at _ _ _
  rw [h3] at h2
  exact one_ne_zero h2

/-- a chart with given data is a product of charts, name by name -/
theorem varpi_dec (hne : ∀ k, Nonempty (Bl κ k)) (hk : ∀ k, Meaning (Ak k)) (hc : ∀ k, Charts (Bl κ k) (Ak k)) {s : A.V} {τ : Set A.X} (hτ : τ ∈ Sig A) (hs' : τ ⊆ sig A s) {p : B ≃ A.I s} {f : ∀ k, (Ak k).V} {r : ∀ k, Bl κ k ≃ (Ak k).I (f k)} (hs : Lk D.P s p f r)
    {w : A.X × A.X → A.I s → ℂ} (hw : IsVarpi A s τ w) : ∃ ek : ∀ k, OpenPartialHomeomorph (Ak k).S (Bl κ k → ℂ), (∀ k, IsChart (Ak k) (ek k)) ∧
      ∀ z : A.S, z.1 ∈ U A (sig A s) τ → ∀ k, PS D z k ∈ (ek k).source ∧ ∀ b : Bl κ k, w z.1 (p b.1) = ek k (PS D z k) b := by
  obtain ⟨t, ht, rfl⟩ := (Sig_Pr D τ).1 hτ
  have ho := open_of hk ht
  choose ek wk h3 h4 h5 h6 using fun k => ((hc k).2 (t k) (ht k) (f k) ((sub_f D ht hs).1 hs' k)).2 (r k)
  refine ⟨ek, h3, fun z hz k => ?_⟩
  have h1 : PS D z k ∈ (ek k).source := by rw [h5]; exact (U_Pr D ht ho hs z.1).1 hz k
  refine ⟨h1, fun b => ?_⟩
  rw [varpi_uniq (fun a => (mu_all D (fun k => (hk k).1) hne a s).exists) hw (varpi_Pr (fun k => (hk k).1) hne hs ht ho h4) hz, Wp_apply, h6 k _ h1]
  rfl

/-- the block of an invertible block matrix gives a linear isomorphism -/
theorem blk_iso {g : Matrix B B ℤ} (hg : IsUnit g) (hb : ∀ i j, κ i ≠ κ j → g i j = 0) (k : K) : ∃ L : (Bl κ k → ℂ) ≃L[ℂ] (Bl κ k → ℂ), ∀ (v : B → ℂ) (i : Bl κ k), L (fun b => v b.1) i = ∑ j, (g i.1 j : ℂ) * v j := by
  classical
  have sm : ∀ {R : Type} [CommRing R] (a : B → R), (∀ j, κ j ≠ k → a j = 0) → ∑ j, a j = ∑ j : Bl κ k, a j.1 := fun a ha => by
    rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun j => κ j = k) fun j _ h => by_contra fun h' => h (ha j h')]
    exact Finset.sum_subtype _ (fun x => by simp) a
  obtain ⟨g', hg'⟩ := hg.exists_right_inv
  let gk : Matrix (Bl κ k) (Bl κ k) ℤ := fun i j => g i.1 j.1
  have h1 : IsUnit gk := by
    refine IsUnit.of_mul_eq_one (fun i j => g' i.1 j.1 : Matrix (Bl κ k) (Bl κ k) ℤ) (Matrix.ext fun i j => ?_)
    have h2 := congrFun (congrFun hg' i.1) j.1
    rw [Matrix.mul_apply, sm _ fun l hl => by rw [hb i.1 l (by rw [i.2]; exact Ne.symm hl), zero_mul]] at h2
    show ∑ l : Bl κ k, g i.1 l.1 * g' l.1 j.1 = _
    refine h2.trans ?_
    simp [Matrix.one_apply, Subtype.ext_iff]
  obtain ⟨L, hL⟩ := mat_iso h1
  refine ⟨L, fun v i => ?_⟩
  rw [hL, sm _ fun j hj => by rw [hb i.1 j (by rw [i.2]; exact Ne.symm hj)]; simp]

/-- **the local form, block by block**: near each `σ` the charges of the simple objects of one block are a linear image of a chart of the exchange graph of this block -/
def LocB (S : B → DQ B) (Ω : StabBr B → A.S) : Prop :=
  ∀ σ : Stab B, ∃ (ek : ∀ k, OpenPartialHomeomorph (Ak k).S (Bl κ k → ℂ)) (L : ∀ k, (Bl κ k → ℂ) ≃L[ℂ] (Bl κ k → ℂ)), (∀ k, IsChart (Ak k) (ek k)) ∧
    ∀ᶠ σ' in 𝓝 σ, ∀ k, PS D (Ω (cl σ')) k ∈ (ek k).source ∧ (fun b : Bl κ k => Zc S σ' b.1) = L k (ek k (PS D (Ω (cl σ')) k))

/-- **the map `Ω` with its two local forms**, from the nodes -/
theorem loc_all (hB : DynR B) (h2 : SKEL.K2 B) (h3b : SKEL.K3b B) (h5 : SKEL.S5 (DQ B) B) (h2a : SKEL.G2a B) (h3a : SKEL.G3a B) (h5b : SKEL.G5b B) (h6 : SKEL.G6 B) (h8 : SKEL.G8 B) (h9a : SKEL.G9a B)
    (hκ : IsBlk κ fun i j : B => (VIII10C.quivM B i j : ℝ)) (hne : ∀ k, Nonempty (Bl κ k)) (hk : ∀ k, Meaning (Ak k)) (hc : ∀ k, Charts (Bl κ k) (Ak k))
    {S : B → DQ B} (hS : ∀ i, IsSimpleAt i (S i)) {s₀ : A.V} {e₀ : B ≃ A.I s₀} (he : ∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j) {t : ∀ k, (Ak k).V} {r₀ : ∀ k, Bl κ k ≃ (Ak k).I (t k)} (h₀ : Lk D.P s₀ e₀ t r₀) :
    ∃ Ω : StabBr B ≃ₜ A.S, Loc A S Ω ∧ LocB D S Ω := by
  classical
  have hT := (dyn_trop hB A s₀ e₀ he).t7
  obtain ⟨q, hq, hu, hch⟩ := h6 S hS A s₀ e₀ he
  obtain ⟨Ω₀, hΩ⟩ := h8 S hS A s₀ e₀ he q hq
  have hD : ∀ (σ : Stab B) (Y : B → DQ B), Rch S Y → OMHOMEO.HeartIs σ Y → ∃ (s : A.V) (o : B ≃ A.I s), (∀ x i, q Y x i = x.1 s (o i)) ∧ OMHOMEO.Cell9 A Ω₀ Y σ s o ∧ OMHOMEO.Formula9 A Ω₀ Y σ s o := fun σ Y hY hσ => by
    obtain ⟨s, o, a1, a2⟩ := hch Y hY
    obtain ⟨h4, h5, h7⟩ := h9a S hS A s₀ e₀ he q hq Ω₀ hΩ σ Y hY hσ s o a1 a2
    exact ⟨s, o, a1, ⟨h4, h5⟩, h7⟩
  obtain ⟨Ω, hΩ'⟩ := OMHOMEO.homeo_of Ω₀ fun σ => by
    obtain ⟨Y, hY, hσ⟩ := h5b S hS σ
    obtain ⟨s, o, -, hc, hf⟩ := hD σ Y hY hσ
    obtain ⟨e, -, h2'⟩ := OMHOMEO.chart_at hT hc hf
    exact ⟨Y, e, OMHOMEO.nodeS5_of h2 h5 Y σ (h2a S hS Y hY).1.1 hσ, h2'⟩
  have hfun : (Ω₀ : StabBr B → A.S) = Ω := funext fun x => (hΩ' x).symm
  rw [hfun] at hD
  refine ⟨Ω, fun σ => ?_, fun σ => ?_⟩
  · obtain ⟨Y, hY, hσ⟩ := h5b S hS σ
    obtain ⟨s, o, -, hc, hf⟩ := hD σ Y hY hσ
    obtain ⟨e, h1, h2'⟩ := OMHOMEO.chart_at hT hc hf
    obtain ⟨-, ⟨g, hg, hS', -⟩, -⟩ := blk_inv (κ := κ) h3b h2a h3a hκ hS hq hY
    obtain ⟨L, hL⟩ := mat_iso hg
    refine ⟨e, L.symm, h1, h2'.self_of_nhds.1, h2'.mono fun σ' h3 => ⟨h3.1, ?_⟩⟩
    rw [L.eq_symm_apply, h3.2]
    funext i
    exact (hL (Zc S σ') i).trans (SKEL.isClass_of hS' σ'.Z (isAdd_Z σ') i).symm
  · obtain ⟨Y, hY, hσ⟩ := h5b S hS σ
    obtain ⟨s, o, ho, hcell, hf⟩ := hD σ Y hY hσ
    obtain ⟨-, ⟨g, hg, hS', hgb⟩, -⟩ := blk_inv (κ := κ) h3b h2a h3a hκ hS hq hY
    obtain ⟨p, f, r, hs⟩ := D.l1 s
    have hnm := names_blk D h3b h2a h3a hκ hS h₀ hq hY ho hs
    obtain ⟨-, -, -, w, hw, -⟩ := hT.2 _ hcell.1 s fun x hx => hx.1
    obtain ⟨ek, a1, a2⟩ := varpi_dec D hne hk hc hcell.1 (fun x hx => hx.1) hs hw
    choose L hL using fun k => blk_iso hg hgb k
    let ρ : ∀ k, Bl κ k ≃ Bl κ k := fun k => (o.trans p.symm).subtypeEquiv fun b => by
      show κ b = k ↔ κ (p.symm (o b)) = k
      rw [hnm]
    let R : ∀ k, (Bl κ k → ℂ) ≃L[ℂ] (Bl κ k → ℂ) := fun k => (LinearEquiv.funCongrLeft ℂ ℂ (ρ k)).toContinuousLinearEquiv
    have hR : ∀ k v b, R k v b = v (ρ k b) := fun k v b => rfl
    refine ⟨ek, fun k => (R k).trans (L k).symm, a1, (hf w hw).mono fun σ' h k => ?_⟩
    obtain ⟨b1, b2⟩ := a2 _ h.1 k
    refine ⟨b1, ?_⟩
    show _ = (L k).symm (R k _)
    rw [(L k).eq_symm_apply]
    funext i
    rw [hL, hR, ← b2]
    refine (SKEL.isClass_of hS' σ'.Z (isAdd_Z σ') i.1).symm.trans ((h.2 i.1).symm.trans (congrArg _ ?_))
    exact (p.apply_symm_apply (o i.1)).symm

end Blk

end REDUC

end

section

open Topology Filter

open scoped Manifold ContDiff

namespace REDUC

open CLCHART (TropAtlas)

open BRCHART VIII10C.DG STABZ STABUC

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open VIII1STEP (Comp InC facC)

open PRODALL (nd rsV Meaning Charts)

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- a family `G` of maps, one for each irreducible factor `W_k` of `W`; `G k` is a map on `V_k,ℂ` with values in `ℂ^(B_k)`, `B_k` the nodes of `W_k` -/
abbrev Fam : Type := ∀ k : Comp M, ((facC cs χ k).B → ℂ) → (facC cs χ k).B → ℂ

/-- **a frame for `W`, reducible or not, near the regular point `e`**: for EACH irreducible factor `W_k` the map `G k` is a frame of solutions (`STABZ.IsFrame`) of the system of `W_k`, with the exponent `(h_k + 2)/2` of `W_k`, near the part `e_k` of `e`. -/
def FrameF (G : Fam cs χ) (e : Reg cs) : Prop := ∀ k : Comp M, IsFrame (facC cs χ k).cs (facC cs χ k).chi (G k) (vc (facC cs χ k).cs (rsV cs χ k e.1))

/-- `v = G(e)`: the coordinate of `v` at a node `b` of the factor `W_k` is `G k (e_k)` at `b` -/
def EqF (G : Fam cs χ) (v : B → ℂ) (e : Reg cs) : Prop := ∀ (k : Comp M) (b : (facC cs χ k).B), v (nd cs χ k b) = G k (vc (facC cs χ k).cs (rsV cs χ k e.1)) b

end Def

def HEADLINE_RED : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) → ∀ χ : Bicolouring cs,
    ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M →
      (∃ S : B → DQ B, IsSimples S) ∧ ∀ S : B → DQ B, IsSimples S → ∃ c : ChartedSpace (B → ℂ) (StabBr B), IsZAtlas S c ∧
        letI := c
        IsManifold 𝓘(ℂ, B → ℂ) ω (StabBr B) ∧ ∃ Ξ : StabBr B ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ Orb cs,
          ∀ (σ : Stab B) (e : Reg cs), Ξ (cl σ) = oc cs e → ∃ G, FrameF cs χ G e ∧ ∀ᶠ p in 𝓝 σ ×ˢ 𝓝 e, Ξ (cl p.1) = oc cs p.2 → EqF cs χ G (Zc S p.1) p.2

/-- **`Stab(D)`, `Stab(D)/Br(D)` and `V_ℂ^reg / W` for every finite simply laced `W`, reducible groups included.** The clauses are those of `FINAL.UNIT_STABZ`, `FINAL.UNIT_STABCOV` and `FINAL.UNIT_STABUC`, with one frame for each irreducible factor.
(0) `Stab(D)` is simply connected; the charts of the central charge exist on `Stab(D)/Br(D)`; for each such structure (1) it is a complex manifold and is isomorphic to the cluster stability space of EVERY exchange graph with the matrix of `Q`; (B') is the last clause of `FINAL.UNIT_STABCOV`, (C3) is clause (4) of `FINAL.UNIT_STABZ`; (A), (B), (C1), (C2), (D) are as in `FINAL.UNIT_STABUC`. -/
def UNIT_STAB_RED.{w} : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) → ∀ χ : Bicolouring cs,
    ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M →
      (∃ S : B → DQ B, IsSimples S) ∧ ∀ S : B → DQ B, IsSimples S →
        SimplyConnectedSpace (Stab B) ∧ (∃ c : ChartedSpace (B → ℂ) (StabBr B), IsZAtlas S c) ∧
        (∃ c : ChartedSpace (B → ℂ) (Stab B), IsSAtlas S c) ∧
        (∃ ρ : Gr B →* ((B → ℂ) ≃L[ℂ] (B → ℂ)), ∀ (g : Gr B) (σ : Stab B), Zc S (g • σ) = ρ g (Zc S σ)) ∧
        ((∀ (g : Gr B) (σ : Stab B), g • σ = σ → g = 1) ∧ IsQuotientCoveringMap (cl : Stab B → StabBr B) (Gr B)) ∧
        (∀ Ξ : StabBr B ≃ₜ Orb cs, IsCoveringMap (fun σ : Stab B => Ξ (cl σ)) ∧
          ∀ (e : C(unitInterval, Reg cs)) (σ₀ : Stab B), Ξ (cl σ₀) = oc cs (e 0) → ∃ σ : C(unitInterval, Stab B), σ 0 = σ₀ ∧ ∀ t, Ξ (cl (σ t)) = oc cs (e t)) ∧
        ∀ (c : ChartedSpace (B → ℂ) (Stab B)) (c' : ChartedSpace (B → ℂ) (StabBr B)), IsSAtlas S c → IsZAtlas S c' →
          letI := c
          letI := c'
          (IsManifold 𝓘(ℂ, B → ℂ) ω (StabBr B) ∧
            ∀ (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀), (∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j) → ∀ cA : ChartedSpace (B → ℂ) A.S, IsAtlas A cA → BridgelandRuddat94For A cA 𝓘(ℂ, B → ℂ) (StabBr B)) ∧
          (T2Space (Stab B) ∧ IsManifold 𝓘(ℂ, B → ℂ) ω (Stab B) ∧ (∀ g : Gr B, ContMDiff 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω fun σ : Stab B => g • σ) ∧
            IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω (cl : Stab B → StabBr B) ∧ IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω (Zc S)) ∧
          ∃ Ξ : StabBr B ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ Orb cs,
            (∀ (σ : Stab B) (e : Reg cs), pr Ξ σ = oc cs e → ∃ G, FrameF cs χ G e ∧ ∀ᶠ p in 𝓝 σ ×ˢ 𝓝 e, pr Ξ p.1 = oc cs p.2 → EqF cs χ G (Zc S p.1) p.2) ∧
            (IsCoveringMap (pr Ξ) ∧ Function.Surjective (pr Ξ) ∧ IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω (pr Ξ)) ∧
            (∀ (σ : C(unitInterval, Stab B)) (e : C(unitInterval, Reg cs)), (∀ t, pr Ξ (σ t) = oc cs (e t)) → ∀ t₀, ∃ G, FrameF cs χ G (e t₀) ∧ ∀ᶠ t in 𝓝 t₀, EqF cs χ G (Zc S (σ t)) (e t)) ∧
            (∀ (U : Type w) [TopologicalSpace U] (q : U → Orb cs), SimplyConnectedSpace U → IsCoveringMap q → ∀ (u₀ : U) (σ₀ : Stab B), q u₀ = pr Ξ σ₀ →
              ∃ Φ : U ≃ₜ Stab B, Φ u₀ = σ₀ ∧ (∀ x, pr Ξ (Φ x) = q x) ∧ ∃ δ : deck q ≃* Gr B, ∀ (d : deck q) (x : U), Φ (d • x) = δ d • Φ x) ∧
            (∀ σ₀ : Stab B, ∃ Θ : FundamentalGroup (Orb cs) (pr Ξ σ₀) ≃* (Gr B)ᵐᵒᵖ, ∀ (γ : Path (pr Ξ σ₀) (pr Ξ σ₀)) (Γ : C(unitInterval, Stab B)), Γ 0 = σ₀ → (∀ t, pr Ξ (Γ t) = γ t) →
              Γ 1 = (Θ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).unop • σ₀) ∧
            ∃ (P : Stab B → Reg cs) (κ : Gr B →* W),
              (∀ σ, oc cs (P σ) = pr Ξ σ) ∧ (∀ (g : Gr B) σ, P (g • σ) = κ g • P σ) ∧ Function.Surjective κ ∧ IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω P ∧ IsQuotientCoveringMap P κ.ker ∧
              (∀ σ, ∃ G, FrameF cs χ G (P σ) ∧ ∀ᶠ τ in 𝓝 σ, EqF cs χ G (Zc S τ) (P τ)) ∧
              ∀ (U : Type w) [TopologicalSpace U] (u : U → Reg cs), SimplyConnectedSpace U → IsCoveringMap u → ∀ (u₀ : U) (σ₀ : Stab B), u u₀ = P σ₀ →
                ∃ Φ : U ≃ₜ Stab B, Φ u₀ = σ₀ ∧ (∀ x, P (Φ x) = u x) ∧ (∃ δ : deck (fun x => oc cs (u x)) ≃* Gr B, ∀ (d : deck fun x => oc cs (u x)) (x : U), Φ (d • x) = δ d • Φ x) ∧
                  (∀ x, ∃ G, FrameF cs χ G (u x) ∧ ∀ᶠ y in 𝓝 x, EqF cs χ G (Zc S (Φ y)) (u y)) ∧
                  ∀ cU : ChartedSpace (B → ℂ) U, letI := cU; IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω u → ∃ Φ' : U ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ Stab B, ∀ x, Φ' x = Φ x

/-- **THE ONE NAMED HYPOTHESIS**, node K8 (a) for the quivers of the theorem: the spherical twist in each simple object exists. -/
def InK8a : Prop :=
  ∀ (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], DynR B → SKEL.K8a B

/-- the irreducible case, with one frame for each chart -/
theorem irrF {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (A : TropAtlas) (s₀ : A.V) (o₀ : B ≃ A.I s₀) (he : ∀ i j, A.v s₀ (o₀ i) (o₀ j) = v0 χ i j) :
    (∃ c : ChartedSpace (B → ℂ) A.S, IsAtlas A c) ∧ ∀ c : ChartedSpace (B → ℂ) A.S, IsAtlas A c → letI := c
      IsManifold 𝓘(ℂ, B → ℂ) ω A.S ∧ ∃ Ψ : Orb cs ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ A.S,
        ∀ (r : Reg cs) (e : OpenPartialHomeomorph A.S (B → ℂ)), IsChart A e → Ψ (oc cs r) ∈ e.source → ∃ G, IsFrame cs χ G (vc cs r.1) ∧ ∀ᶠ r' in 𝓝 r, e (Ψ (oc cs r')) = G (vc cs r'.1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := unitProof_BRCHART B W M cs hM χ A s₀ o₀ he
  refine ⟨h4, fun c hc => ?_⟩
  obtain ⟨g1, g2, -⟩ := h5 c hc
  let _ := c
  let _ := CLMFD.sCharted χ hM
  obtain ⟨-, ⟨Ψ, k1, -, -, k2⟩, -⟩ := HOLALL.unitProof_HOLALL B W M cs hM χ
  obtain ⟨T, hT, -⟩ := k2 A s₀ o₀ he
  obtain ⟨⟨Θ, hΘ⟩, g3⟩ := g2 T hT
  have hP : IsPer cs χ Ψ.toHomeomorph := CLMFD.per_of_hol hM (Φ := Ψ.toHomeomorph) Ψ.symm.contMDiff k1
  refine ⟨g1, Ψ.trans Θ, fun r e h6 h7 => ?_⟩
  obtain ⟨α, a1, a2⟩ := (g3 e).1 h6
  have b1 : ∀ m : CS χ, (T m.1.1, T m.1.2) ∈ A.S := fun m => hΘ m ▸ (Θ m).2
  have b2 : ∀ m : CS χ, Θ m = ⟨_, b1 m⟩ := fun m => Subtype.ext (hΘ m)
  have b3 : ∀ m : CS χ, Θ m ∈ e.source ↔ m.1 ∈ Ut χ α := fun m => by rw [b2]; exact a1 m.1 (b1 m)
  obtain ⟨G, f1, f2, f3, f4⟩ := hP r α ((b3 _).1 h7)
  refine ⟨G, ⟨f2, f3, f4⟩, ?_⟩
  have hcont : Continuous fun r' : Reg cs => Θ (Ψ (oc cs r')) := Θ.continuous.comp (Ψ.continuous.comp (oc_cont cs))
  filter_upwards [f1, hcont.continuousAt.eventually (e.open_source.mem_nhds h7)] with r' h8 h9
  refine Eq.trans ?_ h8
  show e (Θ (Ψ (oc cs r'))) = _
  rw [b2, a2 _ ((b3 _).1 h9)]
  rfl

section Main

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

variable [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

/-- **the comparison with one frame for each factor**, for one exchange graph `A` with the matrix of the quiver -/
theorem core (hs : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) (hQ : VIII10C.IsOrient M) (hN : SKEL.Nodes B) {S : B → DQ B} (hS : IsSimples S)
    (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀) (he : ∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j) :
    ∃ Ω : StabBr B ≃ₜ A.S, Loc A S Ω ∧ (∃ cA : ChartedSpace (B → ℂ) A.S, IsAtlas A cA) ∧ ∀ cA : ChartedSpace (B → ℂ) A.S, IsAtlas A cA → letI := cA
      IsManifold 𝓘(ℂ, B → ℂ) ω A.S ∧ ∃ Ψ : Orb cs ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ A.S,
        ∀ (σ : Stab B) (e : Reg cs), Ω (cl σ) = Ψ (oc cs e) → ∃ G, FrameF cs χ G e ∧ ∀ᶠ p in 𝓝 σ ×ˢ 𝓝 e, Ω (cl p.1) = Ψ (oc cs p.2) → EqF cs χ G (Zc S p.1) p.2 := by
  classical
  have hB : DynR B := ⟨M, W, ‹Group W›, ‹Finite W›, cs, hs, hQ⟩
  obtain ⟨hT, Ak, t, q, D, hq, hD, hmc⟩ := trop_all cs hs hQ A s₀ e₀ he
  have hk : ∀ k, Meaning (Ak k) := fun k => (hmc k).1
  have hc : ∀ k, Charts (PRODALL.Bl (PRODALL.kp M) k) (Ak k) := fun k => (hmc k).2
  obtain ⟨Ω, hL, hLB⟩ := loc_all D hB hN.k2 hN.k3b hN.s5 hN.g2a hN.g3a hN.g5b hN.g6 hN.g8 hN.g9a (quiv_blk hQ) PRODALL.comp_ne hk hc hS he hD
  refine ⟨Ω, hL, PRODALL.atlas_ex hT.charts, fun cA hA => ?_⟩
  have hI := fun k : Comp M => by
    let Qk : Quiver.{0} (facC cs χ k).B := ⟨fun i j => (nd cs χ k i ⟶ nd cs χ k j)⟩
    let Fk : ∀ i j : (facC cs χ k).B, Fintype (i ⟶ j) := fun i j => (inferInstance : Fintype (nd cs χ k i ⟶ nd cs χ k j))
    have h := VIII10C.orient_belongs (facC cs χ k).cs (facC cs χ k).irr (fun i j hij => hs (nd cs χ k i) (nd cs χ k j) fun h => hij (Subtype.ext h)) (fun i j => hQ (nd cs χ k i) (nd cs χ k j)) (facC cs χ k).chi (Ak k) (t k) (q k) (hq k)
    exact irrF (facC cs χ k).cs (facC cs χ k).irr (facC cs χ k).chi (Ak k) h.choose h.choose_spec.choose h.choose_spec.choose_spec
  choose ck hck using fun k => (hI k).1
  let _ := cA
  let _ := ck
  let ck' : ∀ k, ChartedSpace (PRODALL.Bl (PRODALL.kp M) k → ℂ) (Ak k).S := ck
  let iF : ∀ k, Fintype (PRODALL.Bl (PRODALL.kp M) k) := fun k => F18.CoxFactor.instFintype (facC cs χ k)
  have hm : ∀ k, IsManifold 𝓘(ℂ, PRODALL.Bl (PRODALL.kp M) k → ℂ) ω (Ak k).S := fun k => ((hI k).2 (ck k) (hck k)).1
  choose Ψk hΨk using fun k => ((hI k).2 (ck k) (hck k)).2
  have hΦ := PRODALL.prod_Pr (κ := PRODALL.kp M) PRODALL.comp_ne hk hc hA hck D
  obtain ⟨Ψ, hΨ⟩ := PRODALL.prod_diffeo (Bk := fun k => (facC cs χ k).B) hΦ (PRODALL.La_prod cs χ) Ψk
  refine ⟨PRODALL.mfd_Pr PRODALL.comp_ne hk hc hA hck D, Ψ, fun σ e h => ?_⟩
  have b1 : ∀ (r' : Reg cs) k, PRODALL.PS D (Ψ (oc cs r')) k = Ψk k (oc (facC cs χ k).cs (PRODALL.rR cs χ k r')) := fun r' k => hΨ _ k
  obtain ⟨ek, L, a1, a2⟩ := hLB σ
  have a3 : ∀ k, Ψk k (oc (facC cs χ k).cs (PRODALL.rR cs χ k e)) ∈ (ek k).source := fun k => by rw [← b1, ← h]; exact (a2.self_of_nhds k).1
  choose G g1 g2 using fun k => hΨk k (PRODALL.rR cs χ k e) (ek k) (a1 k) (a3 k)
  refine ⟨fun k z => L k (G k z), fun k => frame_lin _ _ (g1 k) (L k), ?_⟩
  have g3 : ∀ᶠ e' in 𝓝 e, ∀ k, ek k (Ψk k (oc (facC cs χ k).cs (PRODALL.rR cs χ k e'))) = G k (vc (facC cs χ k).cs (PRODALL.rR cs χ k e').1) :=
    eventually_all.2 fun k => (PRODALL.rR_hol cs χ k e).continuousAt.eventually (g2 k)
  filter_upwards [a2.prod_inl (𝓝 e), g3.prod_inr (𝓝 σ)] with p p1 p2 p3 k b
  refine (congrFun (p1 k).2 b).trans ?_
  rw [p3, b1, p2]
  rfl

/-- the quotient `Stab(D)/Br(D)`, from the nodes -/
theorem stabz_of (hs : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) (hQ : VIII10C.IsOrient M) (hN : SKEL.Nodes B) {S : B → DQ B} (hS : IsSimples S) :
    (∃ c : ChartedSpace (B → ℂ) (StabBr B), IsZAtlas S c) ∧ ∀ c : ChartedSpace (B → ℂ) (StabBr B), IsZAtlas S c → letI := c
      IsManifold 𝓘(ℂ, B → ℂ) ω (StabBr B) ∧
      (∀ (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀), (∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j) → ∀ cA : ChartedSpace (B → ℂ) A.S, IsAtlas A cA → BridgelandRuddat94For A cA 𝓘(ℂ, B → ℂ) (StabBr B)) ∧
      ∃ Ξ : StabBr B ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ Orb cs,
        ∀ (σ : Stab B) (e : Reg cs), Ξ (cl σ) = oc cs e → ∃ G, FrameF cs χ G e ∧ ∀ᶠ p in 𝓝 σ ×ˢ 𝓝 e, Ξ (cl p.1) = oc cs p.2 → EqF cs χ G (Zc S p.1) p.2 := by
  obtain ⟨A, s₀, e₀, he⟩ := CLCHART.unitProof_CLSPACE.1 B fun i j => (VIII10C.quivM B i j : ℝ)
  obtain ⟨Ω, hL, ⟨cA, hcA⟩, h1⟩ := core cs χ hs hQ hN hS A s₀ e₀ he
  refine ⟨⟨⟨{h | IsZChart S h}, fun x => (chart_ex hL x).choose, fun x => (chart_ex hL x).choose_spec.2, fun x => (chart_ex hL x).choose_spec.1⟩, rfl⟩, fun c hc => ?_⟩
  let _ := c
  have hch : ∀ h ∈ atlas (B → ℂ) (StabBr B), IsZChart S h := fun h hh => by have : h ∈ c.atlas := hh; rw [hc] at this; exact this
  let _ := cA
  obtain ⟨hmf, Ψ, h2⟩ := h1 cA hcA
  have hlin : ∀ h ∈ atlas (B → ℂ) (StabBr B), LinCh Ω h := fun h hh => lin_of hL hcA (hch h hh)
  refine ⟨lin_mfd hlin, fun A' s' e' he' cA' hcA' => ?_, (linDiffeo hlin).trans Ψ.symm, fun σ e h => ?_⟩
  · obtain ⟨Ω', hL', -, h3⟩ := core cs χ hs hQ hN hS A' s' e' he'
    let _ := cA'
    have := (h3 cA' hcA').1
    exact ⟨linDiffeo (Θ := Ω') fun h hh => lin_of hL' hcA' (hch h hh)⟩
  · have h4 : ∀ (τ : Stab B) (e : Reg cs), ((linDiffeo hlin).trans Ψ.symm) (cl τ) = oc cs e → Ω (cl τ) = Ψ (oc cs e) := fun τ e h => by
      rw [← h]; exact (Ψ.apply_symm_apply (Ω (cl τ))).symm
    obtain ⟨G, g1, g2⟩ := h2 σ e (h4 σ e h)
    exact ⟨G, g1, g2.mono fun p hp h' => hp (h4 p.1 p.2 h')⟩

end Main

/-- **The main theorem of this file for every finite simply laced `W`**, from the twists -/
theorem headline_red (h : InK8a) : HEADLINE_RED := by
  intro B W _ _ M _ _ cs hs χ _ _ hQ
  have hB : DynR B := ⟨M, W, ‹Group W›, ‹Finite W›, cs, hs, hQ⟩
  have hN := nodes hB (h B hB)
  refine ⟨hN.k2.1, fun S hS => ?_⟩
  obtain ⟨⟨c, hc⟩, h1⟩ := stabz_of cs χ hs hQ hN hS
  let _ := c
  obtain ⟨h2, -, h3⟩ := h1 c hc
  exact ⟨c, hc, h2, h3⟩

set_option maxHeartbeats 2000000 in
theorem unitProof_STAB_RED.{w} (h : InK8a) : UNIT_STAB_RED.{w} := by
  intro B W _ _ M _ _ cs hs χ _ _ hQ
  have hB : DynR B := ⟨M, W, ‹Group W›, ‹Finite W›, cs, hs, hQ⟩
  have hN := nodes hB (h B hB)
  refine ⟨hN.k2.1, fun S hS => ?_⟩
  obtain ⟨⟨c₀, hc₀⟩, hU⟩ := stabz_of cs χ hs hQ hN hS
  obtain ⟨A, s₀, e₀, he⟩ := CLCHART.unitProof_CLSPACE.1 B fun i j => (VIII10C.quivM B i j : ℝ)
  obtain ⟨Ω, hL, -⟩ := core cs χ hs hQ hN hS A s₀ e₀ he
  have hK : K0Gen S := STABFIN.k0gen cs hQ hS
  have hcov := cl_cov hL hK
  have hZ := Zc_loc hL hK
  have hsc : SimplyConnectedSpace (Stab B) := hN.sc
  have hne : Nonempty (Stab B) := inferInstance
  have hcon : ConnectedSpace (Stab B) := inferInstance
  obtain ⟨ρ, hρ⟩ := rho_ex hZ hK
  refine ⟨hsc, ⟨c₀, hc₀⟩, sAtlas_ex hZ, ⟨ρ, hρ⟩, ⟨fun g σ h => free hcov h, quo_cov hL hK⟩, fun Ξ => ?_, fun c c' hc hc' => ?_⟩
  · have h1 : IsCoveringMap (fun σ : Stab B => Ξ (cl σ)) := hcov.homeomorph_comp Ξ
    refine ⟨h1, fun e σ₀ h0 => ?_⟩
    obtain ⟨Γ, h2, h3⟩ := h1.exists_path_lifts ⟨fun t => oc cs (e t), (oc_cont cs).comp e.continuous⟩ σ₀ h0.symm
    exact ⟨Γ, h3, fun t => congrFun h2 t⟩
  let _ := c
  let _ := c'
  obtain ⟨m1, m2, Ξ, hF⟩ := hU c' hc'
  have hcl := cl_ld hc hρ hc'
  have hpc : IsCoveringMap (pr Ξ) := hcov.homeomorph_comp Ξ.toHomeomorph
  have hpl : IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω (pr Ξ) := fun σ => ld_comp (f := cl) (g := Ξ) (hcl σ) (Ξ.isLocalDiffeomorph (cl σ))
  have := CLMFD.orb_t2 cs
  have hq : IsQuotientCoveringMap (pr Ξ) (Gr B) := (quo_cov hL hK).homeomorph_comp Ξ.toHomeomorph
  have := reg_pc cs
  have : LocallyPathConnectedSpace (Reg cs) := ChartedSpace.locallyPathConnectedSpace (B → ℂ) (Reg cs)
  have : LocallyPathConnectedSpace (Orb cs) := ChartedSpace.locallyPathConnectedSpace (B → ℂ) (Orb cs)
  refine ⟨⟨m1, m2⟩, ⟨cov_t2 hpc, s_mfd hc, fun g => (act_ld hc hρ g).contMDiff, hcl, Zc_ld hc⟩, Ξ, hF, ⟨hpc, Ξ.surjective.comp cl_surj, hpl⟩, fun σ e h t₀ => ?_, fun U _ q hU hqc u₀ σ₀ h0 => ?_, fun σ₀ => ?_, ?_⟩
  · obtain ⟨G, g1, g2⟩ := hF (σ t₀) (e t₀) (h t₀)
    refine ⟨G, g1, ?_⟩
    have h5 : Tendsto (fun t => (σ t, e t)) (𝓝 t₀) (𝓝 (σ t₀) ×ˢ 𝓝 (e t₀)) := (σ.continuous.tendsto t₀).prodMk (e.continuous.tendsto t₀)
    filter_upwards [h5.eventually g2] with t ht using ht (h t)
  · obtain ⟨Φ, h1, h2⟩ := cov_iso hpc hqc h0
    exact ⟨Φ, h1, h2, deck_iso hq Φ h2⟩
  · refine ⟨hq.fundamentalGroupEquiv ⟨σ₀, rfl⟩, fun γ Γ h1 h2 => ?_⟩
    have h3 := hq.isCoveringMap.monodromy_eq_apply_one (γ := γ) (e := ⟨σ₀, rfl⟩) (Γ := Γ) (funext h2) h1
    have h4 := hq.unop_fundamentalGroupToMulOpposite_smul (e := ⟨σ₀, rfl⟩) (γ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
    exact h3.symm.trans h4.symm
  · obtain ⟨P, κ, hPc, hP, hκ, hκs, hPq⟩ := lift_quo hq (oc_qc cs)
    have hPl : IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω P := ld_lift hPc (CLMFD.oc_local cs) (by have : (fun σ => oc cs (P σ)) = pr Ξ := funext hP; rw [this]; exact hpl)
    have h4 : ∀ σ, ∃ G, FrameF cs χ G (P σ) ∧ ∀ᶠ τ in 𝓝 σ, EqF cs χ G (Zc S τ) (P τ) := fun σ => by
      obtain ⟨G, g1, g2⟩ := hF σ (P σ) (hP σ).symm
      refine ⟨G, g1, ?_⟩
      have h5 : Tendsto (fun τ => (τ, P τ)) (𝓝 σ) (𝓝 σ ×ˢ 𝓝 (P σ)) := tendsto_id.prodMk hPc.continuousAt
      filter_upwards [h5.eventually g2] with τ hτ using hτ (hP τ).symm
    refine ⟨P, κ, hP, hκ, hκs, hPl, hPq, h4, fun U _ u hU huc u₀ σ₀ h0 => ?_⟩
    obtain ⟨Φ, h1, h2⟩ := cov_iso hPq.isCoveringMap huc h0
    refine ⟨Φ, h1, h2, deck_iso hq Φ fun x => by rw [← hP, h2], fun x => ?_, fun cU hu => ?_⟩
    · obtain ⟨G, g1, g2⟩ := h4 (Φ x)
      rw [h2] at g1
      refine ⟨G, g1, ?_⟩
      filter_upwards [Φ.continuous.continuousAt.eventually g2] with y hy
      rw [h2] at hy
      exact hy
    · let _ := cU
      have h6 : IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω Φ := ld_lift Φ.continuous hPl (by have : (fun x => P (Φ x)) = u := funext h2; rw [this]; exact hu)
      have h7 : IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω Φ.symm := ld_lift Φ.symm.continuous h6 (by
        have : (fun x => Φ (Φ.symm x)) = id := funext Φ.apply_symm_apply
        rw [this]; exact (Diffeomorph.refl 𝓘(ℂ, B → ℂ) (Stab B) ω).isLocalDiffeomorph)
      exact ⟨⟨Φ.toEquiv, h6.contMDiff, h7.contMDiff⟩, fun x => rfl⟩

end REDUC

end

section

open Topology Filter

open scoped Manifold ContDiff

namespace REDUC

open CLCHART (TropAtlas)

open BRCHART VIII10C.DG STABZ STABUC

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open VIII1STEP (Comp InC facC)

open PRODALL (nd rsV Meaning Charts)

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

theorem inK8a : InK8a := fun B _ _ _ _ hB => by
  obtain ⟨M, W, _, _, cs, -, hO⟩ := hB
  exact fun i S hS => K8A.unitProof_TWIST.2 B W M cs hO i S hS

theorem unitProof_REDUC.{w} : HEADLINE_RED ∧ UNIT_STAB_RED.{w} := ⟨headline_red inK8a, unitProof_STAB_RED inK8a⟩

/-- all nodes of the plan for the same quivers -/
theorem nodes_all {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (hB : DynR B) : SKEL.Nodes B := nodes hB (inK8a B hB)

end REDUC

end
