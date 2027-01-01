/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.MutTNonlin

@[expose] public section

/-!
# A flat map with real frames is a covering map, and when it is injective

HAND PROOF. The group is irreducible of rank at least two. `G` is a flat map from the space of the fan (without the codimension two part) to the regular orbit space, and `R` is a real form in which `G` has real frames.
(1) A box. Near a regular point the real form gives a frame with coordinates in a convex open box `K₁ × K₂` (real parts, imaginary parts). In these coordinates `G` is, in the chart of each cluster, a real linear map, and the orbit map is locally injective, because `W` acts freely on the regular points (`BX`).
(2) No wall point lies over the box (`nobad`). At such a point the coordinate map would be linear, with one matrix, on both sides of the wall. Then the change of the two cluster charts would be linear near a point of the wall. This contradicts the jump of the charts at a wall in rank at least two (`walljump`).
(3) So a facet coordinate has one sign over the box, and a section that starts in one cluster can go on through each open facet (`facet`). The set of the good points of the box is open (go through the star of a point by flips, `star_ind`) and closed, hence it is the whole box (`allgood`, `allbox`). Thus there is a section over the box through each point of the fibre (`sec`), and two sections that meet are equal. This is an even covering (`ec`), so `G` is a covering map (`cover`). Its image is open and closed in a connected space, so `G` is onto (`cover_surj`).
(4) A covering of a connected space with one fibre that has exactly one point is injective (`cov_inj`); a covering that is onto on the fundamental groups at one point is injective (`cov_pi1`). An injective covering that is onto is a homeomorphism, and its inverse is the period map.
The main theorem `unitProof_CLCOVER` puts these facts together: `G` is a covering and is onto; it has an inverse period map if and only if some fibre has one point; it is injective if generators of the fundamental group lift to loops. It also gives the criterion for `HolForm` in terms of a real form and a flat map with a fibre of one point.

FIDELITY. This is a support file. It states no printed result of the paper. The criterion is a criterion only: the file does not prove that a fibre with one point exists.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace CLCOVER

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLMAXI

open FANCHAR (Lists mem_ap)

def UNIT_CLCOVER : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B → ∀ χ : Bicolouring cs,
    (∀ (R : Reg cs → Set ((B → ℂ) → ℂ)) (G : CS χ → Orb cs), IsRealForm cs χ R → IsFlat cs χ G → RealAt cs χ R G →
      (IsCoveringMap G ∧ Function.Surjective G) ∧
      ((∃ Φ : Orb cs ≃ₜ CS χ, (∀ s, Φ (G s) = s) ∧ IsPer cs χ Φ) ↔ ∃ u, ∃! s, G s = u) ∧
      (∀ (hG : Continuous G) (s₀ : CS χ) (T : Set (FundamentalGroup (Orb cs) (G s₀))), Subgroup.closure T = ⊤ →
        (∀ t ∈ T, ∃ l : FundamentalGroup (CS χ) s₀, FundamentalGroup.map ⟨G, hG⟩ s₀ l = t) → Function.Injective G)) ∧
    (HolForm cs χ ↔ ∃ (R : Reg cs → Set ((B → ℂ) → ℂ)) (G : CS χ → Orb cs), IsRealForm cs χ R ∧ IsFlat cs χ G ∧ RealAt cs χ R G ∧ ∃ u, ∃! s, G s = u)

end CLCOVER

namespace CLCOVER

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLMAXI

open FANCHAR (Lists mem_ap)

section Core

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

variable {O : Type} [TopologicalSpace O]

/-- The data of one box: `K1 × K2` is a convex open box, `P` its map to the target, `Ge` the map of `S`; `Ge` is locally injective, `P` is injective, and over the box `P⁻¹ ∘ Ge` is a real linear map in each chart. -/
structure BX (K1 K2 : Set (B → ℝ)) (Ge : TT χ × TT χ → O) (P : (B → ℝ) × (B → ℝ) → O) : Prop where
  o1 : IsOpen K1
  o2 : IsOpen K2
  c1 : Convex ℝ K1
  c2 : Convex ℝ K2
  gc : ContinuousOn Ge (CS χ)
  gl : ∀ z ∈ CS χ, ∃ V ∈ 𝓝 z, Set.InjOn Ge V
  pc : ContinuousOn P (K1 ×ˢ K2)
  pi : Set.InjOn P (K1 ×ˢ K2)
  fl : ∀ z ∈ CS χ, ∀ b ∈ K1 ×ˢ K2, ∀ (c : B → B →₀ ℝ) (hc : Lists χ c) (β : Finset B), z ∈ Ut χ (⟨c, hc⟩, β) → Ge z = P b →
    ∃ N : Matrix B B ℝ, IsUnit N ∧ Wc cs χ hM hc z = Na N b ∧ ∀ᶠ b' in 𝓝 b, Ge ((Wc cs χ hM hc).symm (Na N b')) = P b'

variable [T2Space O] {K1 K2 : Set (B → ℝ)} {Ge : TT χ × TT χ → O} {P : (B → ℝ) × (B → ℝ) → O}

/-- two lifts of one map that agree at a point agree near it -/
theorem near_eq (H : BX cs χ hM K1 K2 Ge P) {A : Type} [TopologicalSpace A] {a : A} {f g : A → TT χ × TT χ} (hf : ContinuousAt f a) (hg : ContinuousAt g a) (hfg : f a = g a) (hS : f a ∈ CS χ)
    {p : A → Prop} (h : ∀ᶠ a' in 𝓝 a, p a' → Ge (f a') = Ge (g a')) : ∀ᶠ a' in 𝓝 a, p a' → f a' = g a' := by
  obtain ⟨V, hV, hi⟩ := H.gl _ hS
  have h2 : ∀ᶠ a' in 𝓝 a, f a' ∈ V := hf.tendsto.eventually hV
  have h3 : ∀ᶠ a' in 𝓝 a, g a' ∈ V := hg.tendsto.eventually (by rw [← hfg]; exact hV)
  filter_upwards [h, h2, h3] with a' h1 h2 h3 hp
  exact hi h2 h3 (h1 hp)

theorem wsc {c : B → B →₀ ℝ} (hc : Lists χ c) (N : Matrix B B ℝ) : Continuous fun b => (Wc cs χ hM hc).symm (Na N b) := (Wc cs χ hM hc).symm.continuous.comp (Na_cont N)

/-- continuation along a connected set of the box; `Ge` need not be injective -/
theorem path1 (H : BX cs χ hM K1 K2 Ge P) {c : B → B →₀ ℝ} (hc : Lists χ c) (β : Finset B) {N : Matrix B B ℝ} {K : Set ((B → ℝ) × (B → ℝ))} (hK : IsPreconnected K) (hKb : K ⊆ K1 ×ˢ K2)
    {b0 : (B → ℝ) × (B → ℝ)} (hb0 : b0 ∈ K) (hU : ∀ b ∈ K, (Wc cs χ hM hc).symm (Na N b) ∈ Ut χ (⟨c, hc⟩, β))
    (h0 : ∀ᶠ b' in 𝓝 b0, Ge ((Wc cs χ hM hc).symm (Na N b')) = P b') : ∀ b ∈ K, ∀ᶠ b' in 𝓝 b, Ge ((Wc cs χ hM hc).symm (Na N b')) = P b' := by
  have hf := wsc cs χ hM hc
  have hSo := CS_open cs χ hM
  suffices h : K ⊆ {b | ∀ᶠ b' in 𝓝 b, Ge ((Wc cs χ hM hc).symm (Na N b')) = P b'} from fun b hb => h hb
  refine hK.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨b0, hb0, h0⟩ ?_
  rintro b ⟨hbc, hb⟩
  have hfr : ∃ᶠ b' in 𝓝 b, ∀ᶠ b'' in 𝓝 b', Ge ((Wc cs χ hM hc).symm (Na N b'')) = P b'' := mem_closure_iff_frequently.1 hbc
  have hz : (Wc cs χ hM hc).symm (Na N b) ∈ CS χ := Ut_CS cs χ hM (hU b hb)
  have e1 : Ge ((Wc cs χ hM hc).symm (Na N b)) = P b := by
    refine tendsto_nhds_unique_of_frequently_eq (l := 𝓝 b) (f := fun b' => Ge ((Wc cs χ hM hc).symm (Na N b'))) (g := P) ?_ ?_ (hfr.mono fun b' h => h.self_of_nhds)
    · exact ((H.gc.continuousAt (hSo.mem_nhds hz)).tendsto).comp ((hf N).tendsto b)
    · exact H.pc.continuousAt ((H.o1.prod H.o2).mem_nhds (hKb hb))
  obtain ⟨N', -, h2, h3⟩ := H.fl _ hz b (hKb hb) c hc β (hU b hb) e1
  have h2' : (Wc cs χ hM hc).symm (Na N b) = (Wc cs χ hM hc).symm (Na N' b) := by rw [← h2, Homeomorph.symm_apply_apply]
  have h4 := near_eq cs χ hM H (hf N).continuousAt (hf N').continuousAt h2' hz (p := fun b' => Ge ((Wc cs χ hM hc).symm (Na N b')) = P b') (h3.mono fun b' e3 e2 => e2.trans e3.symm)
  obtain ⟨b1, h6, h7⟩ := (hfr.and_eventually h4.eventually_nhds).exists
  have h8 : N = N' := by
    have h9 : ∀ᶠ b' in 𝓝 b1, Na N b' = Na N' b' := by
      filter_upwards [h6, h7] with b' e2 e3
      exact (Wc cs χ hM hc).symm.injective (e3 e2)
    have h10 : Tendsto (fun r : B → ℝ => (r, b1.2)) (𝓝 b1.1) (𝓝 b1) := (Continuous.prodMk_left b1.2).tendsto b1.1
    exact mat_ext ((h10.eventually h9).mono fun r hr => congrArg Prod.fst hr)
  show ∀ᶠ b' in 𝓝 b, _
  rw [h8]; exact h3

/-- the full slice `K1 × {s}` -/
theorem slH (H : BX cs χ hM K1 K2 Ge P) {c : B → B →₀ ℝ} (hc : Lists χ c) {x y : TT χ} (hy : y ∈ opn cs χ c) {b : (B → ℝ) × (B → ℝ)} (hb : b ∈ K1 ×ˢ K2) (h : Ge (x, y) = P b) :
    ∃ N : Matrix B B ℝ, IsUnit N ∧ (hq cs χ hM hc).symm (N.mulVec b.1) = x ∧ (hqb cs χ hM hc).symm (N.mulVec b.2) = y ∧ ∀ r ∈ K1, Ge ((hq cs χ hM hc).symm (N.mulVec r), y) = P (r, b.2) := by
  obtain ⟨N, h1, h2, h3⟩ := H.fl _ (Ut_CS cs χ hM (opn_snd cs χ hM hc hy x)) b hb c hc _ (opn_snd cs χ hM hc hy x) h
  have e1 : hq cs χ hM hc x = N.mulVec b.1 := congrArg Prod.fst h2
  have e2 : hqb cs χ hM hc y = N.mulVec b.2 := congrArg Prod.snd h2
  refine ⟨N, h1, by rw [← e1, Homeomorph.symm_apply_apply], by rw [← e2, Homeomorph.symm_apply_apply], fun r hr => ?_⟩
  have hW : ∀ r, (Wc cs χ hM hc).symm (Na N (r, b.2)) = ((hq cs χ hM hc).symm (N.mulVec r), y) := fun r => by
    show ((hq cs χ hM hc).symm (N.mulVec r), (hqb cs χ hM hc).symm (N.mulVec b.2)) = _
    rw [← e2, Homeomorph.symm_apply_apply]
  have := (path1 cs χ hM H hc Finset.univ (N := N) (K := K1 ×ˢ {b.2}) (H.c1.isPreconnected.prod isPreconnected_singleton)
    (Set.prod_mono le_rfl (Set.singleton_subset_iff.2 hb.2)) (b0 := b) ⟨hb.1, rfl⟩ (by
      rintro ⟨r', s'⟩ ⟨-, hs'⟩
      obtain rfl : s' = b.2 := hs'
      rw [hW]; exact opn_snd cs χ hM hc hy _) h3 (r, b.2) ⟨hr, rfl⟩).self_of_nhds
  rwa [hW] at this

/-- the full slice `{r} × K2` -/
theorem slV (H : BX cs χ hM K1 K2 Ge P) {c : B → B →₀ ℝ} (hc : Lists χ c) {x y : TT χ} (hx : x ∈ opn cs χ c) {b : (B → ℝ) × (B → ℝ)} (hb : b ∈ K1 ×ˢ K2) (h : Ge (x, y) = P b) :
    ∃ N : Matrix B B ℝ, IsUnit N ∧ (hqb cs χ hM hc).symm (N.mulVec b.2) = y ∧ ∀ s ∈ K2, Ge (x, (hqb cs χ hM hc).symm (N.mulVec s)) = P (b.1, s) := by
  obtain ⟨N, h1, h2, h3⟩ := H.fl _ (Ut_CS cs χ hM (opn_fst cs χ hc hx y)) b hb c hc _ (opn_fst cs χ hc hx y) h
  have e1 : hq cs χ hM hc x = N.mulVec b.1 := congrArg Prod.fst h2
  have e2 : hqb cs χ hM hc y = N.mulVec b.2 := congrArg Prod.snd h2
  refine ⟨N, h1, by rw [← e2, Homeomorph.symm_apply_apply], fun s hs => ?_⟩
  have hW : ∀ s, (Wc cs χ hM hc).symm (Na N (b.1, s)) = (x, (hqb cs χ hM hc).symm (N.mulVec s)) := fun s => by
    show ((hq cs χ hM hc).symm (N.mulVec b.1), (hqb cs χ hM hc).symm (N.mulVec s)) = _
    rw [← e1, Homeomorph.symm_apply_apply]
  have := (path1 cs χ hM H hc ∅ (N := N) (K := {b.1} ×ˢ K2) (isPreconnected_singleton.prod H.c2.isPreconnected)
    (Set.prod_mono (Set.singleton_subset_iff.2 hb.1) le_rfl) (b0 := b) ⟨rfl, hb.2⟩ (by
      rintro ⟨r', s'⟩ ⟨hr', -⟩
      obtain rfl : r' = b.1 := hr'
      rw [hW]; exact opn_fst cs χ hc hx _) h3 (b.1, s) ⟨rfl, hs⟩).self_of_nhds
  rwa [hW] at this

omit [T2Space O] [DecidableEq B] in
/-- continuation of a linear formula along a connected set -/
theorem lc [DecidableEq B] {J : Set (B → ℝ)} (hJ : IsPreconnected J) {f : (B → ℝ) → B → ℝ} (hf : ∀ s ∈ J, ∃ N' : Matrix B B ℝ, ∀ᶠ s' in 𝓝 s, f s' = N'.mulVec s') {N : Matrix B B ℝ} {s0 : B → ℝ} (h0 : s0 ∈ J)
    (h : ∀ᶠ s' in 𝓝 s0, f s' = N.mulVec s') : ∀ s ∈ J, ∀ᶠ s' in 𝓝 s, f s' = N.mulVec s' := by
  suffices h : J ⊆ {s | ∀ᶠ s' in 𝓝 s, f s' = N.mulVec s'} from fun s hs => h hs
  refine hJ.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨s0, h0, h⟩ ?_
  rintro s ⟨hsc, hs⟩
  have hfr : ∃ᶠ s' in 𝓝 s, ∀ᶠ s'' in 𝓝 s', f s'' = N.mulVec s'' := mem_closure_iff_frequently.1 hsc
  obtain ⟨N', hN'⟩ := hf s hs
  obtain ⟨s1, h1, h2⟩ := (hfr.and_eventually hN'.eventually_nhds).exists
  have : N = N' := mat_ext ((h1.and h2).mono fun s' h => h.1.symm.trans h.2)
  show ∀ᶠ s' in 𝓝 s, _
  rw [this]; exact hN'

variable (X Q : (B → ℝ) ≃ₜ TT χ)

/-- the point `(X r, Q s)` is in `S`, and `Ge` has the value `P(r, s)` there -/
def OK (Ge : TT χ × TT χ → O) (P : (B → ℝ) × (B → ℝ) → O) (b : (B → ℝ) × (B → ℝ)) : Prop := (X b.1, Q b.2) ∈ CS χ ∧ Ge (X b.1, Q b.2) = P b

/-- the linear form of `X` and of `Q` near a good point -/
theorem lz (H : BX cs χ hM K1 K2 Ge P) {b : (B → ℝ) × (B → ℝ)} (hb : b ∈ K1 ×ˢ K2) {c : B → B →₀ ℝ} (hc : Lists χ c) {β : Finset B} (hU : (X b.1, Q b.2) ∈ Ut χ (⟨c, hc⟩, β)) (h : Ge (X b.1, Q b.2) = P b) :
    ∃ N : Matrix B B ℝ, IsUnit N ∧ Wc cs χ hM hc (X b.1, Q b.2) = Na N b ∧ (∀ᶠ b' in 𝓝 b, Ge ((Wc cs χ hM hc).symm (Na N b')) = P b') ∧
      ((∀ᶠ r in 𝓝 b.1, OK cs χ X Q Ge P (r, b.2)) → ∀ᶠ r in 𝓝 b.1, hq cs χ hM hc (X r) = N.mulVec r) ∧
      ((∀ᶠ s in 𝓝 b.2, OK cs χ X Q Ge P (b.1, s)) → ∀ᶠ s in 𝓝 b.2, hqb cs χ hM hc (Q s) = N.mulVec s) := by
  have hS := Ut_CS cs χ hM hU
  obtain ⟨N, h1, h2, h3⟩ := H.fl _ hS b hb c hc β hU h
  have h2' : (X b.1, Q b.2) = (Wc cs χ hM hc).symm (Na N b) := by rw [← h2, Homeomorph.symm_apply_apply]
  refine ⟨N, h1, h2, h3, fun h4 => ?_, fun h4 => ?_⟩
  · have h5 : Tendsto (fun r : B → ℝ => (r, b.2)) (𝓝 b.1) (𝓝 b) := (Continuous.prodMk_left b.2).tendsto b.1
    have h6 := near_eq cs χ hM H (a := b.1) (f := fun r => (X r, Q b.2)) (g := fun r => (Wc cs χ hM hc).symm (Na N (r, b.2))) (X.continuous.prodMk continuous_const).continuousAt
      ((wsc cs χ hM hc N).comp (Continuous.prodMk_left b.2)).continuousAt h2' hS (p := fun _ => True) (by
        filter_upwards [h4, h5.eventually h3] with r e1 e2 _
        exact e1.2.trans e2.symm)
    filter_upwards [h6] with r e1
    have e2 : X r = (hq cs χ hM hc).symm (N.mulVec r) := congrArg Prod.fst (e1 trivial)
    rw [e2, Homeomorph.apply_symm_apply]
  · have h5 : Tendsto (fun s : B → ℝ => (b.1, s)) (𝓝 b.2) (𝓝 b) := (Continuous.prodMk_right b.1).tendsto b.2
    have h6 := near_eq cs χ hM H (a := b.2) (f := fun s => (X b.1, Q s)) (g := fun s => (Wc cs χ hM hc).symm (Na N (b.1, s))) (continuous_const.prodMk Q.continuous).continuousAt
      ((wsc cs χ hM hc N).comp (Continuous.prodMk_right b.1)).continuousAt h2' hS (p := fun _ => True) (by
        filter_upwards [h4, h5.eventually h3] with r e1 e2 _
        exact e1.2.trans e2.symm)
    filter_upwards [h6] with s e1
    have e2 : Q s = (hqb cs χ hM hc).symm (N.mulVec s) := congrArg Prod.snd (e1 trivial)
    rw [e2, Homeomorph.apply_symm_apply]

/-- **rows**: if one row `K1 × {s0}` and the column `{r2} × J` are good and one chart holds the whole of `K1 × J`, then `K1 × J` is good, and `X` and `Q` are linear in this chart -/
theorem row (H : BX cs χ hM K1 K2 Ge P) {r2 : B → ℝ} (hr2 : r2 ∈ K1) {J : Set (B → ℝ)} (hJo : IsOpen J) (hJ : IsPreconnected J) (hJK : J ⊆ K2) (hV : ∀ s ∈ J, OK cs χ X Q Ge P (r2, s))
    {s0 : B → ℝ} (hs0 : s0 ∈ J) (h0 : ∀ r ∈ K1, OK cs χ X Q Ge P (r, s0)) {c : B → B →₀ ℝ} (hc : Lists χ c) {β : Finset B} (hU : ∀ r ∈ K1, ∀ s ∈ J, (X r, Q s) ∈ Ut χ (⟨c, hc⟩, β)) :
    (∀ r ∈ K1, ∀ s ∈ J, OK cs χ X Q Ge P (r, s)) ∧ ∃ N : Matrix B B ℝ, IsUnit N ∧ (∀ r ∈ K1, hq cs χ hM hc (X r) = N.mulVec r) ∧ ∀ s ∈ J, hqb cs χ hM hc (Q s) = N.mulVec s := by
  have a1 : ∀ r ∈ K1, ∀ᶠ r' in 𝓝 r, OK cs χ X Q Ge P (r', s0) := fun r hr => Filter.mem_of_superset (H.o1.mem_nhds hr) fun r' h => h0 r' h
  have a2 : ∀ s ∈ J, ∀ᶠ s' in 𝓝 s, OK cs χ X Q Ge P (r2, s') := fun s hs => Filter.mem_of_superset (hJo.mem_nhds hs) fun s' h => hV s' h
  obtain ⟨N, h1, h2, h3, h4, h5⟩ := lz cs χ hM X Q H (b := (r2, s0)) ⟨hr2, hJK hs0⟩ hc (hU r2 hr2 s0 hs0) (h0 r2 hr2).2
  have h6 : ∀ r ∈ K1, hq cs χ hM hc (X r) = N.mulVec r := fun r hr => (lc H.c1.isPreconnected (f := fun r => hq cs χ hM hc (X r)) (fun r hr => by
    obtain ⟨N', -, -, -, h, -⟩ := lz cs χ hM X Q H (b := (r, s0)) ⟨hr, hJK hs0⟩ hc (hU r hr s0 hs0) (h0 r hr).2
    exact ⟨N', h (a1 r hr)⟩) hr2 (h4 (a1 r2 hr2)) r hr).self_of_nhds
  have h7 : ∀ s ∈ J, hqb cs χ hM hc (Q s) = N.mulVec s := fun s hs => (lc hJ (f := fun s => hqb cs χ hM hc (Q s)) (fun s hs => by
    obtain ⟨N', -, -, -, -, h⟩ := lz cs χ hM X Q H (b := (r2, s)) ⟨hr2, hJK hs⟩ hc (hU r2 hr2 s hs) (hV s hs).2
    exact ⟨N', h (a2 s hs)⟩) hs0 (h5 (a2 s0 hs0)) s hs).self_of_nhds
  have h8 : ∀ r ∈ K1, ∀ s ∈ J, (Wc cs χ hM hc).symm (Na N (r, s)) = (X r, Q s) := fun r hr s hs => by
    rw [Homeomorph.symm_apply_eq]
    exact (Prod.ext (h6 r hr) (h7 s hs)).symm
  refine ⟨fun r hr s hs => ⟨Ut_CS cs χ hM (hU r hr s hs), ?_⟩, N, h1, h6, h7⟩
  have := (path1 cs χ hM H hc β (N := N) (K := K1 ×ˢ J) (H.c1.isPreconnected.prod hJ) (Set.prod_mono le_rfl hJK) (b0 := (r2, s0)) ⟨hr2, hs0⟩ (by
    rintro ⟨r', s'⟩ ⟨hr', hs'⟩
    rw [h8 r' hr' s' hs']; exact hU r' hr' s' hs') h3 (r, s) ⟨hr, hs⟩).self_of_nhds
  rwa [h8 r hr s hs] at this

/-- a limit of good points in `S` is good -/
theorem cl (H : BX cs χ hM K1 K2 Ge P) {r s : B → ℝ} (hr : r ∈ K1) (hs : s ∈ K2) (hS : (X r, Q s) ∈ CS χ) (h : ∃ᶠ s' in 𝓝 s, OK cs χ X Q Ge P (r, s')) : OK cs χ X Q Ge P (r, s) := by
  refine ⟨hS, tendsto_nhds_unique_of_frequently_eq (l := 𝓝 s) (f := fun s' => Ge (X r, Q s')) (g := fun s' => P (r, s')) ?_ ?_ (h.mono fun s' h => h.2)⟩
  · exact ((H.gc.continuousAt ((CS_open cs χ hM).mem_nhds hS)).tendsto).comp ((continuous_const.prodMk Q.continuous).tendsto s)
  · exact ((H.pc.continuousAt ((H.o1.prod H.o2).mem_nhds ⟨hr, hs⟩)).tendsto).comp ((Continuous.prodMk_right r).tendsto s)

end Core

end CLCOVER

namespace CLCOVER

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLMAXI

open FANCHAR (Lists mem_ap)

section Core

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

variable {O : Type} [TopologicalSpace O]

variable [T2Space O] {K1 K2 : Set (B → ℝ)} {Ge : TT χ × TT χ → O} {P : (B → ℝ) × (B → ℝ) → O} (X Q : (B → ℝ) ≃ₜ TT χ)

include hM in
/-- the closed cone of `d` holds the limits of its open cone -/
theorem opn_lim {d : B → B →₀ ℝ} (hd : Lists χ d) {y : TT χ} (h : ∃ᶠ y' in 𝓝 y, y' ∈ opn cs χ d) : y.1 ∈ TTD χ d := by
  refine cone_of_nonneg cs χ hM hd fun i => ?_
  have h1 : Continuous fun y : TT χ => q χ d y.1 i := (continuous_apply i).comp (q_cont cs χ χ d)
  exact (isClosed_le continuous_const h1).mem_of_frequently_of_tendsto (h.mono fun y' hy => (hy i).le) tendsto_id

include hM in
theorem lab_nonneg {d : B → B →₀ ℝ} (hd : Lists χ d) {y : TT χ} (hy : y.1 ∈ TTD χ d) (i : B) : q χ d y.1 i = y.1 (lab hd i) := by rw [q_own cs χ hM hd hy]

include hM in
/-- the points of the open cone of `d` near a point of the closed cone are a connected set -/
theorem cone (o2 : IsOpen K2) {d : B → B →₀ ℝ} (hd : Lists χ d) {s : B → ℝ} (hs : s ∈ K2) :
    ∃ J : Set (B → ℝ), IsOpen J ∧ IsPreconnected J ∧ J ⊆ K2 ∧ (∀ s' ∈ J, Q s' ∈ opn cs χ d) ∧ ∀ᶠ s' in 𝓝 s, Q s' ∈ opn cs χ d → s' ∈ J := by
  let T : (B → ℝ) ≃ₜ (B → ℝ) := Q.trans (hq cs χ hM hd)
  have h1 : T.symm ⁻¹' K2 ∈ 𝓝 (T s) := (o2.preimage T.symm.continuous).mem_nhds (by show T.symm (T s) ∈ K2; rw [T.symm_apply_apply]; exact hs)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h1
  have hpos : Convex ℝ {v : B → ℝ | ∀ i, 0 < v i} := by
    have : {v : B → ℝ | ∀ i, 0 < v i} = ⋂ i, {v | 0 < v i} := by ext v; simp
    rw [this]
    exact convex_iInter fun i => convex_halfSpace_gt (LinearMap.isLinear (LinearMap.proj i : (B → ℝ) →ₗ[ℝ] ℝ)) 0
  have hposo : IsOpen {v : B → ℝ | ∀ i, 0 < v i} := by
    have : {v : B → ℝ | ∀ i, 0 < v i} = ⋂ i, {v | 0 < v i} := by ext v; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  refine ⟨T ⁻¹' (Metric.ball (T s) ε ∩ {v | ∀ i, 0 < v i}), (Metric.isOpen_ball.inter hposo).preimage T.continuous,
    T.isPreconnected_preimage.2 ((convex_ball _ _).inter hpos).isPreconnected, fun s' h => ?_, fun s' h => h.2, ?_⟩
  · have := hb h.1
    rwa [Set.mem_preimage, T.symm_apply_apply] at this
  · filter_upwards [(T.continuous.tendsto s).eventually (Metric.ball_mem_nhds (T s) hε)] with s' h1 h2
    exact ⟨h1, h2⟩

include hM in
/-- near a point of the closed cone of `d` with the coordinate `k` equal to 0 there is a point of the open facet `k` -/
theorem facet_near {d : B → B →₀ ℝ} (hd : Lists χ d) {k : B} {y : TT χ} (hy : y.1 ∈ TTD χ d) (h0 : y.1 (lab hd k) = 0) {U : Set (TT χ)} (hU : U ∈ 𝓝 y) :
    ∃ y' ∈ U, y'.1 ∈ TTD χ d ∧ y'.1 (lab hd k) = 0 ∧ ∀ i, i ≠ k → 0 < y'.1 (lab hd i) := by
  let v : B → ℝ := fun i => if i = k then 0 else 1
  have h1 : Continuous fun t : ℝ => (hq cs χ hM hd).symm (hq cs χ hM hd y + t • v) := (hq cs χ hM hd).symm.continuous.comp (by fun_prop)
  have h2 := h1.tendsto 0
  simp only [zero_smul, add_zero, Homeomorph.symm_apply_apply] at h2
  obtain ⟨t, h3, ht⟩ := (((h2.mono_left nhdsWithin_le_nhds).eventually hU).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  have ht' : (0 : ℝ) < t := ht
  set y' := (hq cs χ hM hd).symm (hq cs χ hM hd y + t • v)
  have h4 : ∀ i, q χ d y'.1 i = y.1 (lab hd i) + t * v i := fun i => by
    rw [← hq_apply cs χ hM hd, Homeomorph.apply_symm_apply, Pi.add_apply, hq_apply, lab_nonneg cs χ hM hd hy]; rfl
  have h5 : ∀ i, 0 ≤ t * v i := fun i => by
    simp only [v]; split_ifs <;> simp [ht'.le]
  have h6 : y'.1 ∈ TTD χ d := cone_of_nonneg cs χ hM hd fun i => by rw [h4]; exact add_nonneg (hy.1.1 _) (h5 i)
  refine ⟨y', h3, h6, ?_, fun i hi => ?_⟩
  · rw [← lab_nonneg cs χ hM hd h6, h4, h0]; simp [v]
  · rw [← lab_nonneg cs χ hM hd h6, h4]
    have : t * v i = t := by simp [v, hi]
    rw [this]; exact add_pos_of_nonneg_of_pos (hy.1.1 _) ht'

omit [T2Space O] in
/-- both signs of the coordinate `k` occur near a zero -/
theorem freq {N : Matrix B B ℝ} (hN : IsUnit N) {r : B → ℝ} {k : B} (h : N.mulVec r k = 0) {ε : ℝ} (hε : ε ≠ 0) : ∃ᶠ r' in 𝓝 r, 0 < ε * N.mulVec r' k := by
  have h1 : Continuous fun t : ℝ => N⁻¹.mulVec (N.mulVec r + (t * ε) • (Pi.single k 1 : B → ℝ)) := Continuous.matrix_mulVec continuous_const (by fun_prop)
  have h2 := h1.tendsto 0
  simp only [zero_mul, zero_smul, add_zero, (unit_inv hN r).2] at h2
  refine (h2.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).frequently (Filter.Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
  have ht' : (0 : ℝ) < t := ht
  rw [(unit_inv hN _).1, Pi.add_apply, h, Pi.smul_apply, Pi.single_eq_same]
  simp only [zero_add, smul_eq_mul, mul_one]
  have := mul_pos ht' (mul_self_pos.2 hε)
  nlinarith

/-- **crossing a wall along which one chart is good for all `x`** -/
theorem cross (H : BX cs χ hM K1 K2 Ge P) {r2 : B → ℝ} (hr2 : r2 ∈ K1) (hV : ∀ s ∈ K2, OK cs χ X Q Ge P (r2, s)) {s' : B → ℝ} (hs' : s' ∈ K2) {e : B → B →₀ ℝ} (he : Lists χ e) {k : B}
    (hqk : ∀ r ∈ K1, 0 < q χ e (X r).1 k) (hi : ∀ i, i ≠ k → 0 < (Q s').1 (lab he i)) (hF : ∃ᶠ s in 𝓝 s', ∀ r ∈ K1, OK cs χ X Q Ge P (r, s)) :
    ∀ᶠ s in 𝓝 s', ∀ r ∈ K1, OK cs χ X Q Ge P (r, s) := by
  have h1 : ∀ᶠ s in 𝓝 s', s ∈ K2 ∧ ∀ i, i ≠ k → 0 < (Q s).1 (lab he i) := by
    refine Filter.Eventually.and (H.o2.mem_nhds hs') (eventually_all.2 fun i => ?_)
    by_cases hik : i = k
    · exact Filter.Eventually.of_forall fun s h => absurd hik h
    · have : Continuous fun s => (Q s).1 (lab he i) := (cont_at cs χ _).comp Q.continuous
      exact ((this.tendsto s').eventually (lt_mem_nhds (hi i hik))).mono fun s h _ => h
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have hU : ∀ r ∈ K1, ∀ s ∈ Metric.ball s' ε, (X r, Q s) ∈ Ut χ (⟨e, he⟩, Finset.univ.erase k) := fun r hr s hs =>
    ⟨fun i hi => (hb s hs).2 i (Finset.ne_of_mem_erase hi), fun i hi => by
      have : i = k := by by_contra h; exact hi (Finset.mem_erase.2 ⟨h, Finset.mem_univ i⟩)
      rw [this]; exact hqk r hr⟩
  obtain ⟨s1, h2, h3⟩ := (hF.and_eventually (Metric.ball_mem_nhds s' hε)).exists
  obtain ⟨h4, -⟩ := row cs χ hM X Q H hr2 Metric.isOpen_ball (convex_ball _ _).isPreconnected (fun s hs => (hb s hs).1) (fun s hs => hV s (hb s hs).1) h3 h2 he hU
  filter_upwards [Metric.ball_mem_nhds s' hε] with s hs r hr
  exact h4 r hr s hs

/-- the section through a point `(X r0, y)`, `y` in the open cone of `d'`, seen from a wall point `(X r0, Q s')` of `S` -/
theorem side (H : BX cs χ hM K1 K2 Ge P) {d' : B → B →₀ ℝ} (hd' : Lists χ d') {r0 s' : B → ℝ} (hr0 : r0 ∈ K1) (hs' : s' ∈ K2) (hN : ∀ᶠ r in 𝓝 r0, OK cs χ X Q Ge P (r, s')) :
    ∀ᶠ y in 𝓝 (Q s'), y ∈ opn cs χ d' → ∃ N : Matrix B B ℝ, IsUnit N ∧ ∃ s'' ∈ K2, (∀ᶠ r in 𝓝 r0, hq cs χ hM hd' (X r) = N.mulVec r) ∧
      ∀ r ∈ K1, Ge ((hq cs χ hM hd').symm (N.mulVec r), y) = P (r, s'') := by
  have hS := hN.self_of_nhds.1
  obtain ⟨⟨⟨e, he⟩, β⟩, hα⟩ := (CS_iff cs χ hM _).1 hS
  obtain ⟨N, h1, h2, h3, h4, -⟩ := lz cs χ hM X Q H (b := (r0, s')) ⟨hr0, hs'⟩ he hα hN.self_of_nhds.2
  have h5 := h4 hN
  have e2 : hqb cs χ hM he (Q s') = N.mulVec s' := congrArg Prod.snd h2
  let t : TT χ → B → ℝ := fun y => N⁻¹.mulVec (hqb cs χ hM he y)
  have ht : Continuous t := Continuous.matrix_mulVec continuous_const (hqb cs χ hM he).continuous
  have ht0 : t (Q s') = s' := by show N⁻¹.mulVec _ = _; rw [e2, (unit_inv h1 _).2]
  have h6 : Tendsto (fun p : TT χ × (B → ℝ) => (p.2, t p.1)) (𝓝 (Q s', r0)) (𝓝 (r0, s')) := by
    have := (continuous_snd.prodMk (ht.comp continuous_fst)).tendsto (Q s', r0)
    simp only [Function.comp, ht0] at this
    exact this
  have h7 : ∀ᶠ p : TT χ × (B → ℝ) in 𝓝 (Q s', r0), Ge (X p.2, p.1) = P (p.2, t p.1) := by
    filter_upwards [h6.eventually h3, (continuous_snd.tendsto (Q s', r0)).eventually h5] with p e3 e4
    rw [← e3]
    congr 1
    rw [Homeomorph.eq_symm_apply]
    exact Prod.ext e4 (unit_inv h1 _).1.symm
  rw [nhds_prod_eq] at h7
  have h8 : ∀ᶠ y in 𝓝 (Q s'), (X r0, y) ∈ CS χ := ((Continuous.prodMk_right (X r0)).tendsto (Q s')).eventually ((CS_open cs χ hM).mem_nhds hS)
  have h9 : ∀ᶠ y in 𝓝 (Q s'), t y ∈ K2 := (ht.tendsto (Q s')).eventually (H.o2.mem_nhds (by rw [ht0]; exact hs'))
  filter_upwards [h7.curry, h8, h9] with y a1 a2 a3 hy
  obtain ⟨N', b1, b2, -, b3⟩ := slH cs χ hM H hd' hy (x := X r0) (b := (r0, t y)) ⟨hr0, a3⟩ a1.self_of_nhds
  refine ⟨N', b1, t y, a3, ?_, b3⟩
  have hc : Continuous fun r => (hq cs χ hM hd').symm (N'.mulVec r) := (hq cs χ hM hd').symm.continuous.comp (Continuous.matrix_mulVec continuous_const continuous_id)
  have b4 := near_eq cs χ hM H (a := r0) (f := fun r => (X r, y)) (g := fun r => ((hq cs χ hM hd').symm (N'.mulVec r), y)) (X.continuous.prodMk continuous_const).continuousAt
    (hc.prodMk continuous_const).continuousAt (by simp only [b2]) a2 (p := fun _ => True) (by
      filter_upwards [a1, H.o1.mem_nhds hr0] with r e1 e2 _
      exact e1.trans (b3 r e2).symm)
  filter_upwards [b4] with r e1
  have e3 : X r = (hq cs χ hM hd').symm (N'.mulVec r) := congrArg Prod.fst (e1 trivial)
  rw [e3, Homeomorph.apply_symm_apply]

end Core

end CLCOVER

namespace CLCOVER

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLMAXI

open FANCHAR (Lists mem_ap)

section Core

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

variable {O : Type} [TopologicalSpace O]

variable [T2Space O] {K1 K2 : Set (B → ℝ)} {Ge : TT χ × TT χ → O} {P : (B → ℝ) × (B → ℝ) → O} (X Q : (B → ℝ) ≃ₜ TT χ)

include hM in
/-- the label `k` of a flip changes the sign of the coordinate `k` -/
theorem flip_sign {d d' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ d d' k) (x : TT χ) : q χ d' x.1 k = -q χ d x.1 k := by
  rw [q_mut cs χ hM hf]; simp [mutT]

theorem flip_lab {d d' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ d d' k) {i : B} (hi : i ≠ k) : lab hf.2.1 i = lab hf.1 i := Subtype.ext (hf.2.2.1 i hi)

include hM in
/-- the points of `S` over an open facet -/
theorem facet_CS {d d' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ d d' k) {x y : TT χ} (hi : ∀ i, i ≠ k → 0 < y.1 (lab hf.1 i)) (hx : q χ d x.1 k ≠ 0) : (x, y) ∈ CS χ := by
  have aux : ∀ {e : B → B →₀ ℝ} (he : Lists χ e), (∀ i, i ≠ k → 0 < y.1 (lab he i)) → 0 < q χ e x.1 k → (x, y) ∈ CS χ := fun {e} he h1 h2 =>
    Ut_CS cs χ hM (α := (⟨e, he⟩, Finset.univ.erase k)) ⟨fun i hi => h1 i (Finset.ne_of_mem_erase hi), fun i hi => by
      have : i = k := by by_contra h; exact hi (Finset.mem_erase.2 ⟨h, Finset.mem_univ i⟩)
      rw [this]; exact h2⟩
  rcases lt_or_gt_of_ne hx with h | h
  · refine aux hf.2.1 (fun i hik => by rw [flip_lab cs χ hf hik]; exact hi i hik) ?_
    rw [flip_sign cs χ hM hf]; linarith
  · exact aux hf.1 hi h

/-- **a bad wall is not over the box**: no point `X r1`, `r1 ∈ K1`, has the coordinate `k` equal to 0 when `Q s'` is on the open facet `k` of `d` and the rows on the side of `d` are good -/
theorem nobad (H : BX cs χ hM K1 K2 Ge P) (hB : 2 ≤ Fintype.card B) {r2 : B → ℝ} (hr2 : r2 ∈ K1) (hV : ∀ s ∈ K2, OK cs χ X Q Ge P (r2, s)) {d d' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ d d' k)
    {s' : B → ℝ} (hs' : s' ∈ K2) (hy : (Q s').1 ∈ TTD χ d) (hk : (Q s').1 (lab hf.1 k) = 0) (hi : ∀ i, i ≠ k → 0 < (Q s').1 (lab hf.1 i))
    (hF : ∃ᶠ s in 𝓝 s', Q s ∈ opn cs χ d ∧ ∀ r ∈ K1, OK cs χ X Q Ge P (r, s)) {r1 : B → ℝ} (hr1 : r1 ∈ K1) (h0 : q χ d (X r1).1 k = 0) : False := by
  obtain ⟨J, j1, j2, j3, j4, j5⟩ := cone cs χ hM Q H.o2 hf.1 hs'
  obtain ⟨s0, ⟨a1, a2⟩, a3⟩ := (hF.and_eventually j5).exists
  obtain ⟨-, N, hN, hX, -⟩ := row cs χ hM X Q H hr2 j1 j2 j3 (fun s hs => hV s (j3 hs)) (a3 a1) a2 hf.1 (β := Finset.univ) fun r hr s hs => opn_snd cs χ hM hf.1 (j4 s hs) _
  have hX' : ∀ r ∈ K1, ∀ i, q χ d (X r).1 i = N.mulVec r i := fun r hr i => congrFun (hX r hr) i
  have hN1 : N.mulVec r1 k = 0 := by rw [← hX' r1 hr1, h0]
  have hNc : Continuous fun r : B → ℝ => N.mulVec r k := (continuous_apply k).comp (Continuous.matrix_mulVec continuous_const continuous_id)
  have hOK : ∀ r ∈ K1, N.mulVec r k ≠ 0 → OK cs χ X Q Ge P (r, s') := fun r hr hr' =>
    cl cs χ hM X Q H hr hs' (facet_CS cs χ hM hf hi (by rw [hX' r hr]; exact hr')) (hF.mono fun s h => h.2 r hr)
  have hOKe : ∀ r ∈ K1, N.mulVec r k ≠ 0 → ∀ᶠ r' in 𝓝 r, OK cs χ X Q Ge P (r', s') := fun r hr hr' => by
    filter_upwards [H.o1.mem_nhds hr, (hNc.tendsto r).eventually (isOpen_ne.mem_nhds hr')] with r' h1 h2 using hOK r' h1 h2
  have hS := fun r hr hr' => side cs χ hM X Q H hf.2.1 hr hs' (hOKe r hr hr')
  have hy' : (Q s').1 ∈ TTD χ d' := flip_TTD cs χ hf hy hk
  have hloc : ∀ r ∈ K1, N.mulVec r k ≠ 0 → ∃ N' : Matrix B B ℝ, ∀ᶠ r' in 𝓝 r, hq cs χ hM hf.2.1 (X r') = N'.mulVec r' := fun r hr hr' => by
    obtain ⟨y, h1, h2⟩ := opn_near cs χ hM hf.2.1 hy' (hS r hr hr')
    obtain ⟨N', -, -, -, h3, -⟩ := h1 h2
    exact ⟨N', h3⟩
  let Kp : ℝ → Set (B → ℝ) := fun ε => K1 ∩ {r | 0 < ε * N.mulVec r k}
  have hKc : ∀ ε, IsPreconnected (Kp ε) := fun ε => by
    refine (H.c1.inter ?_).isPreconnected
    have : {r : B → ℝ | 0 < ε * N.mulVec r k} = {r | 0 < (ε • (LinearMap.proj k : (B → ℝ) →ₗ[ℝ] ℝ).comp N.mulVecLin) r} := by ext r; simp
    rw [this]
    exact convex_halfSpace_gt (LinearMap.isLinear _) 0
  have hKn : ∀ {ε : ℝ} {r}, r ∈ Kp ε → N.mulVec r k ≠ 0 := fun {ε r} h h' => by
    have := h.2; simp only [Set.mem_ofPred_eq, h', mul_zero, lt_irrefl] at this
  have hfr : ∀ {ε : ℝ}, ε ≠ 0 → ∃ᶠ r in 𝓝 r1, r ∈ Kp ε := fun {ε} hε => ((freq hN hN1 hε).and_eventually (H.o1.mem_nhds hr1)).mono fun r h => ⟨h.2, h.1⟩
  obtain ⟨rp, hrp⟩ := (hfr one_ne_zero).exists
  obtain ⟨rm, hrm⟩ := (hfr (neg_ne_zero.2 (one_ne_zero (α := ℝ)))).exists
  obtain ⟨y, ⟨h1, h2⟩, h3⟩ := opn_near cs χ hM hf.2.1 hy' ((hS rp hrp.1 (hKn hrp)).and (hS rm hrm.1 (hKn hrm)))
  obtain ⟨Np, np1, sp, sp1, np2, np3⟩ := h1 h3
  obtain ⟨Nm, nm1, sm, sm1, nm2, nm3⟩ := h2 h3
  have hXc : Continuous fun r => hq cs χ hM hf.2.1 (X r) := (hq cs χ hM hf.2.1).continuous.comp X.continuous
  have hlin : ∀ {ε : ℝ} (hε : ε ≠ 0) {N' : Matrix B B ℝ} {r0} (hr0 : r0 ∈ Kp ε) (h : ∀ᶠ r in 𝓝 r0, hq cs χ hM hf.2.1 (X r) = N'.mulVec r),
      (∀ r ∈ Kp ε, hq cs χ hM hf.2.1 (X r) = N'.mulVec r) ∧ hq cs χ hM hf.2.1 (X r1) = N'.mulVec r1 := fun {ε} hε {N'} {r0} hr0 h => by
    have e1 := fun r hr => (lc (hKc ε) (f := fun r => hq cs χ hM hf.2.1 (X r)) (fun r hr => hloc r hr.1 (hKn hr)) hr0 h r hr).self_of_nhds
    exact ⟨e1, tendsto_nhds_unique_of_frequently_eq (hXc.tendsto r1) ((Continuous.matrix_mulVec continuous_const continuous_id).tendsto r1) ((hfr hε).mono fun r hr => e1 r hr)⟩
  obtain ⟨p1, p2⟩ := hlin one_ne_zero hrp np2
  obtain ⟨m1, m2⟩ := hlin (neg_ne_zero.2 (one_ne_zero (α := ℝ))) hrm nm2
  have hNN : Np⁻¹ = Nm⁻¹ := by
    refine mat_ext (r := hq cs χ hM hf.2.1 (X r1)) ?_
    have hc : ∀ {N' : Matrix B B ℝ}, IsUnit N' → hq cs χ hM hf.2.1 (X r1) = N'.mulVec r1 → ∀ᶠ ξ in 𝓝 (hq cs χ hM hf.2.1 (X r1)), N'⁻¹.mulVec ξ ∈ K1 := fun {N'} h h' => by
      have : Continuous fun ξ : B → ℝ => N'⁻¹.mulVec ξ := Continuous.matrix_mulVec continuous_const continuous_id
      exact (this.tendsto _).eventually (H.o1.mem_nhds (by rw [h', (unit_inv h _).2]; exact hr1))
    filter_upwards [hc np1 p2, hc nm1 m2] with ξ e1 e2
    have e3 := np3 _ e1
    have e4 := nm3 _ e2
    rw [(unit_inv np1 _).1] at e3
    rw [(unit_inv nm1 _).1] at e4
    exact congrArg Prod.fst (H.pi ⟨e1, sp1⟩ ⟨e2, sm1⟩ (e3.symm.trans e4))
  have hNe : Np = Nm := by
    have h1 := Matrix.nonsing_inv_nonsing_inv Np ((Matrix.isUnit_iff_isUnit_det Np).1 np1)
    have h2 := Matrix.nonsing_inv_nonsing_inv Nm ((Matrix.isUnit_iff_isUnit_det Nm).1 nm1)
    rw [← h1, hNN, h2]
  subst hNe
  have hall : ∀ r ∈ K1, N.mulVec r k ≠ 0 → hq cs χ hM hf.2.1 (X r) = Np.mulVec r := fun r hr h => by
    rcases lt_or_gt_of_ne h with h | h
    · exact m1 r ⟨hr, by show 0 < -1 * N.mulVec r k; linarith⟩
    · exact p1 r ⟨hr, by show 0 < 1 * N.mulVec r k; linarith⟩
  refine walljump cs χ hM hB hf (ξ := q χ d (X r1).1) h0 (Np * N⁻¹) ?_
  have hc1 : Continuous fun η : B → ℝ => N⁻¹.mulVec η := Continuous.matrix_mulVec continuous_const continuous_id
  have hc2 : ∀ᶠ η in 𝓝 (q χ d (X r1).1), N⁻¹.mulVec η ∈ K1 := (hc1.tendsto _).eventually (H.o1.mem_nhds (by
    have : q χ d (X r1).1 = N.mulVec r1 := hX r1 hr1
    rw [this, (unit_inv hN _).2]; exact hr1))
  filter_upwards [hc2.eventually_nhds] with η hη
  have hc3 : Continuous fun η => hq cs χ hM hf.2.1 ((hq cs χ hM hf.1).symm η) := (hq cs χ hM hf.2.1).continuous.comp (hq cs χ hM hf.1).symm.continuous
  have hc4 : Continuous fun η : B → ℝ => (Np * N⁻¹).mulVec η := Continuous.matrix_mulVec continuous_const continuous_id
  refine tendsto_nhds_unique_of_frequently_eq (hc3.tendsto η) (hc4.tendsto η) ?_
  have hne : ∃ᶠ η' : B → ℝ in 𝓝 η, η' k ≠ 0 := by
    by_cases h : η k = 0
    · refine (freq (N := (1 : Matrix B B ℝ)) isUnit_one (r := η) (k := k) (by rw [Matrix.one_mulVec]; exact h) one_ne_zero).mono fun η' h' => ?_
      rw [Matrix.one_mulVec, one_mul] at h'; exact h'.ne'
    · exact (((continuous_apply k).tendsto η).eventually (isOpen_ne.mem_nhds h)).frequently
  refine (hne.and_eventually hη).mono fun η' ⟨e1, e2⟩ => ?_
  have e3 : (hq cs χ hM hf.1).symm η' = X (N⁻¹.mulVec η') := by
    rw [Homeomorph.symm_apply_eq, hX _ e2, (unit_inv hN _).1]
  rw [e3, hall _ e2 (by rw [(unit_inv hN _).1]; exact e1), Matrix.mulVec_mulVec]

/-- **the step over an open facet** -/
theorem facet (H : BX cs χ hM K1 K2 Ge P) (hB : 2 ≤ Fintype.card B) {r2 : B → ℝ} (hr2 : r2 ∈ K1) (hV : ∀ s ∈ K2, OK cs χ X Q Ge P (r2, s)) {d d' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ d d' k)
    {s' : B → ℝ} (hs' : s' ∈ K2) (hy : (Q s').1 ∈ TTD χ d) (hk : (Q s').1 (lab hf.1 k) = 0) (hi : ∀ i, i ≠ k → 0 < (Q s').1 (lab hf.1 i))
    (hF : ∃ᶠ s in 𝓝 s', Q s ∈ opn cs χ d ∧ ∀ r ∈ K1, OK cs χ X Q Ge P (r, s)) : ∀ᶠ s in 𝓝 s', ∀ r ∈ K1, OK cs χ X Q Ge P (r, s) := by
  have h1 : ∀ r ∈ K1, q χ d (X r).1 k ≠ 0 := fun r hr h => nobad cs χ hM X Q H hB hr2 hV hf hs' hy hk hi hF hr h
  have hc : Continuous fun r => q χ d (X r).1 k := ((continuous_apply k).comp (q_cont cs χ χ d)).comp X.continuous
  have hF' := hF.mono fun s h => h.2
  rcases lt_or_gt_of_ne (h1 r2 hr2) with h | h
  · have h2 : ∀ r ∈ K1, q χ d (X r).1 k < 0 := fun r hr => by
      by_contra h3
      obtain ⟨r', hr', h4⟩ := H.c1.isPreconnected.intermediate_value hr2 hr hc.continuousOn ⟨h.le, not_lt.1 h3⟩
      exact h1 r' hr' h4
    refine cross cs χ hM X Q H hr2 hV hs' hf.2.1 (k := k) (fun r hr => ?_) (fun i hik => by rw [flip_lab cs χ hf hik]; exact hi i hik) hF'
    rw [flip_sign cs χ hM hf]; linarith [h2 r hr]
  · have h2 : ∀ r ∈ K1, 0 < q χ d (X r).1 k := fun r hr => by
      by_contra h3
      obtain ⟨r', hr', h4⟩ := H.c1.isPreconnected.intermediate_value hr hr2 hc.continuousOn ⟨not_lt.1 h3, h.le⟩
      exact h1 r' hr' h4
    exact cross cs χ hM X Q H hr2 hV hs' hf.1 h2 hi hF'

end Core

end CLCOVER

namespace CLCOVER

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLMAXI

open FANCHAR (Lists mem_ap)

section Core

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

variable {O : Type} [TopologicalSpace O]

variable [T2Space O] {K1 K2 : Set (B → ℝ)} {Ge : TT χ × TT χ → O} {P : (B → ℝ) × (B → ℝ) → O} (X Q : (B → ℝ) ≃ₜ TT χ)

omit [DecidableEq B] in
theorem lists_fin [DecidableEq B] : Finite {c : B → B →₀ ℝ // Lists χ c} :=
  Finite.of_injective (β := B → Lbl cs) (fun c i => lab c.2 i) fun c c' h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))

/-- **all rows over open cones are good** -/
theorem allgood (H : BX cs χ hM K1 K2 Ge P) (hB : 2 ≤ Fintype.card B) {r2 : B → ℝ} (hr2 : r2 ∈ K1) (hV : ∀ s ∈ K2, OK cs χ X Q Ge P (r2, s)) {s1 : B → ℝ} (hs1 : s1 ∈ K2) {c1 : B → B →₀ ℝ} (hc1 : Lists χ c1)
    (h1c : Q s1 ∈ opn cs χ c1) (h1 : ∀ r ∈ K1, OK cs χ X Q Ge P (r, s1)) : ∀ s ∈ K2, ∀ d, Lists χ d → Q s ∈ opn cs χ d → ∀ r ∈ K1, OK cs χ X Q Ge P (r, s) := by
  have pd : ∀ s ∈ K2, ∀ d, Lists χ d → (∃ᶠ s' in 𝓝 s, Q s' ∈ opn cs χ d ∧ ∀ r ∈ K1, OK cs χ X Q Ge P (r, s')) → ∀ᶠ s' in 𝓝 s, Q s' ∈ opn cs χ d → ∀ r ∈ K1, OK cs χ X Q Ge P (r, s') := by
    intro s hs d hd hF
    obtain ⟨J, j1, j2, j3, j4, j5⟩ := cone cs χ hM Q H.o2 hd hs
    obtain ⟨s0, ⟨a1, a2⟩, a3⟩ := (hF.and_eventually j5).exists
    obtain ⟨h2, -⟩ := row cs χ hM X Q H hr2 j1 j2 j3 (fun s hs => hV s (j3 hs)) (a3 a1) a2 hd (β := Finset.univ) fun r hr s hs => opn_snd cs χ hM hd (j4 s hs) _
    filter_upwards [j5] with s' h3 h4 r hr using h2 r hr s' (h3 h4)
  have hfin := lists_fin cs χ
  let E : Set (B → ℝ) := {s | ∀ᶠ s' in 𝓝 s, ∀ d : {c : B → B →₀ ℝ // Lists χ c}, Q s' ∈ opn cs χ d.1 → ∀ r ∈ K1, OK cs χ X Q Ge P (r, s')}
  suffices h : K2 ⊆ E from fun s hs d hd hQ => (h hs).self_of_nhds ⟨d, hd⟩ hQ
  refine H.c2.isPreconnected.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨s1, hs1, ?_⟩ ?_
  · have h2 := pd s1 hs1 c1 hc1 (Filter.frequently_iff.2 fun {U} hU => ⟨s1, mem_of_mem_nhds hU, h1c, h1⟩)
    have h3 : ∀ᶠ s in 𝓝 s1, Q s ∈ opn cs χ c1 := (Q.continuous.tendsto s1).eventually ((opn_open cs χ c1).mem_nhds h1c)
    show ∀ᶠ s' in 𝓝 s1, _
    filter_upwards [h2, h3] with s h4 h5 d _ using h4 h5
  rintro s ⟨hsc, hs⟩
  have hfr : ∃ᶠ s' in 𝓝 s, s' ∈ E := mem_closure_iff_frequently.1 hsc
  have hd : ∃ d : {c : B → B →₀ ℝ // Lists χ c}, ∃ᶠ s' in 𝓝 s, Q s' ∈ opn cs χ d.1 ∧ ∀ r ∈ K1, OK cs χ X Q Ge P (r, s') := by
    by_contra hc
    push Not at hc
    have h2 := eventually_all.2 hc
    obtain ⟨s', h3, h4⟩ := (hfr.and_eventually h2.eventually_nhds).exists
    have h5 : ∀ᶠ y in 𝓝 (Q s'), ∀ d : {c : B → B →₀ ℝ // Lists χ c}, y ∈ opn cs χ d.1 → (∀ r ∈ K1, OK cs χ X Q Ge P (r, Q.symm y)) ∧ ¬ (∀ r ∈ K1, OK cs χ X Q Ge P (r, Q.symm y)) := by
      have h6 : Tendsto Q.symm (𝓝 (Q s')) (𝓝 s') := by
        have := Q.symm.continuous.tendsto (Q s')
        rwa [Q.symm_apply_apply] at this
      filter_upwards [h6.eventually h3, h6.eventually h4] with y a1 a2 d hy
      have hy' : Q (Q.symm y) ∈ opn cs χ d.1 := by rw [Q.apply_symm_apply]; exact hy
      refine ⟨a1 d hy', fun h => ?_⟩
      obtain ⟨r, hr, h7⟩ := a2 d hy'
      exact h7 (h r hr)
    obtain ⟨c, hc', y, h6, h7⟩ := opn_dense cs χ hM (Q s') h5
    obtain ⟨h8, h9⟩ := h6 ⟨c, hc'⟩ h7
    exact h9 h8
  obtain ⟨⟨d, hd⟩, hF⟩ := hd
  have hyd : (Q s).1 ∈ TTD χ d := opn_lim cs χ hM hd ((Q.continuous.tendsto s).frequently (hF.mono fun s' h => h.1))
  have hstar : ∀ d', Lists χ d' → (Q s).1 ∈ TTD χ d' → ∀ᶠ s' in 𝓝 s, Q s' ∈ opn cs χ d' → ∀ r ∈ K1, OK cs χ X Q Ge P (r, s') := by
    intro d' hd' hyd'
    refine star_ind cs χ hM (τ := supp cs (Q s).1) (fun a => ∀ᶠ s' in 𝓝 s, Q s' ∈ opn cs χ a → ∀ r ∈ K1, OK cs χ X Q Ge P (r, s')) (fun a e ha h => ?_) (fun a a' k hf h2 _ h4 _ h6 => ?_)
      hd (has_supp cs hyd.2) (pd s hs d hd hF) hd' (has_supp cs hyd'.2)
    · filter_upwards [h] with s' h2 h3
      exact h2 fun i => by
        have := h3 (e.symm i)
        rwa [q_perm cs χ hM ha, Equiv.apply_symm_apply] at this
    · have hya : (Q s).1 ∈ TTD χ a := (TTD_iff cs χ hf.1).2 ⟨(Q s).2.1, fun b hb => h4 b.1 ((mem_supp cs).2 ⟨b, hb, rfl⟩)⟩
      have h0 : (Q s).1 (lab hf.1 k) = 0 := (not_supp cs χ hf.1).1 h2
      refine pd s hs a' hf.2.1 (Filter.frequently_iff.2 fun {U} hU => ?_)
      have h7 := ((h6.and (H.o2.mem_nhds hs)).and hU).eventually_nhds
      have h8 : Tendsto Q.symm (𝓝 (Q s)) (𝓝 s) := by
        have := Q.symm.continuous.tendsto (Q s)
        rwa [Q.symm_apply_apply] at this
      obtain ⟨y', h9, h10, h11, h12⟩ := facet_near cs χ hM hf.1 hya h0 (h8.eventually h7)
      set s' := Q.symm y' with hs'
      have e1 : Q s' = y' := Q.apply_symm_apply y'
      rw [← e1] at h10 h11 h12
      have h9' := (show ∀ᶠ s'' in 𝓝 s', _ from h9)
      have h13 : ∀ {c : B → B →₀ ℝ} (hc : Lists χ c), (Q s').1 ∈ TTD χ c → ∃ᶠ s'' in 𝓝 s', Q s'' ∈ opn cs χ c := fun {c} hc hyc => Filter.frequently_iff.2 fun {V} hV => by
        have h14 : Q.symm ⁻¹' V ∈ 𝓝 (Q s') := by
          have := Q.symm.continuous.tendsto (Q s')
          rw [Q.symm_apply_apply] at this
          exact this hV
        obtain ⟨y2, h15, h16⟩ := opn_near cs χ hM hc hyc h14
        exact ⟨Q.symm y2, h15, by rw [Q.apply_symm_apply]; exact h16⟩
      have hF' : ∃ᶠ s'' in 𝓝 s', Q s'' ∈ opn cs χ a ∧ ∀ r ∈ K1, OK cs χ X Q Ge P (r, s'') := ((h13 hf.1 h10).and_eventually h9').mono fun s'' h => ⟨h.1, h.2.1.1 h.1⟩
      have h17 := facet cs χ hM X Q H hB hr2 hV hf h9'.self_of_nhds.1.2 h10 h11 h12 hF'
      obtain ⟨s'', h18, h19, h20⟩ := ((h13 hf.2.1 (flip_TTD cs χ hf h10 h11)).and_eventually (h17.and h9')).exists
      exact ⟨s'', h20.2, h18, h19⟩
  show ∀ᶠ s' in 𝓝 s, _
  refine eventually_all.2 fun d' => ?_
  by_cases hyd' : (Q s).1 ∈ TTD χ d'.1
  · exact hstar d'.1 d'.2 hyd'
  · have h2 : ∀ᶠ s' in 𝓝 s, Q s' ∉ opn cs χ d'.1 := by
      by_contra hc
      exact hyd' (opn_lim cs χ hM d'.2 ((Q.continuous.tendsto s).frequently (Filter.not_eventually.1 hc |>.mono fun s' h => not_not.1 h)))
    filter_upwards [h2] with s' h3 h4 using absurd h4 h3

/-- **the whole box is in `S`, and `(X, Q)` is a section over it** -/
theorem allbox (H : BX cs χ hM K1 K2 Ge P) (hB : 2 ≤ Fintype.card B) {r2 : B → ℝ} (hr2 : r2 ∈ K1) (hV : ∀ s ∈ K2, OK cs χ X Q Ge P (r2, s)) {s1 : B → ℝ} (hs1 : s1 ∈ K2) {c1 : B → B →₀ ℝ} (hc1 : Lists χ c1)
    (h1c : Q s1 ∈ opn cs χ c1) (h1 : ∀ r ∈ K1, OK cs χ X Q Ge P (r, s1)) : ∀ r ∈ K1, ∀ s ∈ K2, OK cs χ X Q Ge P (r, s) := by
  have hG := allgood cs χ hM X Q H hB hr2 hV hs1 hc1 h1c h1
  have hfr : ∀ s ∈ K2, ∀ c, Lists χ c → (Q s).1 ∈ TTD χ c → ∃ᶠ s' in 𝓝 s, s' ∈ K2 ∧ Q s' ∈ opn cs χ c := fun s hs c hc hy => Filter.frequently_iff.2 fun {V} hV => by
    have h14 : Q.symm ⁻¹' (V ∩ K2) ∈ 𝓝 (Q s) := by
      have := Q.symm.continuous.tendsto (Q s)
      rw [Q.symm_apply_apply] at this
      exact this (Filter.inter_mem hV (H.o2.mem_nhds hs))
    obtain ⟨y2, h15, h16⟩ := opn_near cs χ hM hc hy h14
    exact ⟨Q.symm y2, h15.1, h15.2, by rw [Q.apply_symm_apply]; exact h16⟩
  intro r hr s hs
  by_cases hS : (X r, Q s) ∈ CS χ
  · obtain ⟨c, hc, hy⟩ := TT_list cs χ (Q s).2
    exact cl cs χ hM X Q H hr hs hS ((hfr s hs c hc hy).mono fun s' h => hG s' h.1 c hc h.2 r hr)
  exfalso
  obtain ⟨c, hc, k, hyc, hyk, hxk⟩ := wall cs χ hM hS
  obtain ⟨c', hf⟩ := CLJUMP.flip_exists cs χ hM hc k
  have hlin : ∀ d, ∀ hd : Lists χ d, (Q s).1 ∈ TTD χ d → ∃ N : Matrix B B ℝ, IsUnit N ∧ ∀ r ∈ K1, hq cs χ hM hd (X r) = N.mulVec r := by
    intro d hd hy
    obtain ⟨J, j1, j2, j3, j4, j5⟩ := cone cs χ hM Q H.o2 hd hs
    obtain ⟨s0, ⟨a1, a2⟩, a3⟩ := ((hfr s hs d hd hy).and_eventually j5).exists
    obtain ⟨-, N, hN, hX, -⟩ := row cs χ hM X Q H hr2 j1 j2 j3 (fun s hs => hV s (j3 hs)) (a3 a2) (hG s0 a1 d hd a2) hd (β := Finset.univ) fun r hr s hs => opn_snd cs χ hM hd (j4 s hs) _
    exact ⟨N, hN, hX⟩
  obtain ⟨N, hN, h5⟩ := hlin c hc hyc
  obtain ⟨N', -, h6⟩ := hlin c' hf.2.1 (flip_TTD cs χ hf hyc hyk)
  refine walljump cs χ hM hB hf (ξ := q χ c (X r).1) hxk (N' * N⁻¹) ?_
  have hc1 : Continuous fun η : B → ℝ => N⁻¹.mulVec η := Continuous.matrix_mulVec continuous_const continuous_id
  have hc2 : ∀ᶠ η in 𝓝 (q χ c (X r).1), N⁻¹.mulVec η ∈ K1 := (hc1.tendsto _).eventually (H.o1.mem_nhds (by
    have : q χ c (X r).1 = N.mulVec r := h5 r hr
    rw [this, (unit_inv hN _).2]; exact hr))
  filter_upwards [hc2] with η hη
  have e3 : (hq cs χ hM hf.1).symm η = X (N⁻¹.mulVec η) := by
    rw [Homeomorph.symm_apply_eq]
    exact ((h5 _ hη).trans (unit_inv hN _).1).symm
  rw [e3]
  have e4 : q χ c' (X (N⁻¹.mulVec η)).1 = N'.mulVec (N⁻¹.mulVec η) := h6 _ hη
  rw [e4, Matrix.mulVec_mulVec]

/-- a real invertible matrix and a chart as a homeomorphism `ℝ^B ≃ X` -/
noncomputable def mh (T : TT χ ≃ₜ (B → ℝ)) {N : Matrix B B ℝ} (hN : IsUnit N) : (B → ℝ) ≃ₜ TT χ :=
  (({ toFun := N.mulVec, invFun := N⁻¹.mulVec, left_inv := fun r => (unit_inv hN r).2, right_inv := fun r => (unit_inv hN r).1,
      continuous_toFun := Continuous.matrix_mulVec continuous_const continuous_id, continuous_invFun := Continuous.matrix_mulVec continuous_const continuous_id } : (B → ℝ) ≃ₜ (B → ℝ))).trans T.symm

/-- **the section over the box through each point of `S` over the box** -/
theorem sec (H : BX cs χ hM K1 K2 Ge P) (hB : 2 ≤ Fintype.card B) {z0 : TT χ × TT χ} (hz0 : z0 ∈ CS χ) {b0 : (B → ℝ) × (B → ℝ)} (hb0 : b0 ∈ K1 ×ˢ K2) (h0 : Ge z0 = P b0) :
    ∃ F : (B → ℝ) × (B → ℝ) → TT χ × TT χ, Continuous F ∧ F b0 = z0 ∧ ∀ b ∈ K1 ×ˢ K2, F b ∈ CS χ ∧ Ge (F b) = P b := by
  have hSo := CS_open cs χ hM
  obtain ⟨⟨⟨c, hc⟩, β⟩, hα⟩ := (CS_iff cs χ hM z0).1 hz0
  obtain ⟨N, hN, h2, h3⟩ := H.fl z0 hz0 b0 hb0 c hc β hα h0
  have hσ := wsc cs χ hM hc N
  have hσ0 : (Wc cs χ hM hc).symm (Na N b0) = z0 := by rw [← h2, Homeomorph.symm_apply_apply]
  have h4 : ∀ᶠ b in 𝓝 b0, Ge ((Wc cs χ hM hc).symm (Na N b)) = P b ∧ (Wc cs χ hM hc).symm (Na N b) ∈ CS χ ∧ b ∈ K1 ×ˢ K2 :=
    h3.and (Filter.Eventually.and ((hσ.tendsto b0).eventually (hSo.mem_nhds (by show (Wc cs χ hM hc).symm (Na N b0) ∈ CS χ; rw [hσ0]; exact hz0))) ((H.o1.prod H.o2).mem_nhds hb0))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h4
  obtain ⟨c1, hc1, y1, ⟨s1, hs1, e1⟩, hy1⟩ := opn_dense cs χ hM _ (back (hqb cs χ hM hc) hN Metric.isOpen_ball (Metric.mem_ball_self (x := b0.2) hε))
  have hb1 : (b0.1, s1) ∈ Metric.ball b0 ε := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self]; exact max_lt hε hs1
  obtain ⟨a1, a2, a3⟩ := hb _ hb1
  set x1 := (hq cs χ hM hc).symm (N.mulVec b0.1) with hx1
  have e2 : (Wc cs χ hM hc).symm (Na N (b0.1, s1)) = (x1, y1) := Prod.ext rfl e1
  rw [e2] at a1 a2
  obtain ⟨N1, n1, n2, n3, n4⟩ := slH cs χ hM H hc1 hy1 a3 a1
  let X : (B → ℝ) ≃ₜ TT χ := mh cs χ (hq cs χ hM hc1) n1
  obtain ⟨c2, hc2, x2, ⟨r2, hr2, e3⟩, hx2⟩ := opn_dense cs χ hM (X b0.1) (back (hq cs χ hM hc1) n1 H.o1 a3.1)
  have e4 : X r2 = x2 := e3
  have h5 : Ge (x2, y1) = P (r2, s1) := by rw [← e3]; exact n4 r2 hr2
  obtain ⟨N2, m1, m2, m3⟩ := slV cs χ hM H hc2 hx2 (b := (r2, s1)) ⟨hr2, a3.2⟩ h5
  let Q : (B → ℝ) ≃ₜ TT χ := mh cs χ (hqb cs χ hM hc2) m1
  have e5 : Q s1 = y1 := m2
  have hV : ∀ s ∈ K2, OK cs χ X Q Ge P (r2, s) := fun s hs => by
    refine ⟨?_, ?_⟩
    · show (X r2, Q s) ∈ CS χ
      rw [e4]; exact Ut_CS cs χ hM (opn_fst cs χ hc2 hx2 _)
    · show Ge (X r2, Q s) = _
      rw [e4]; exact m3 s hs
  have hH : ∀ r ∈ K1, OK cs χ X Q Ge P (r, s1) := fun r hr => by
    refine ⟨?_, ?_⟩
    · show (X r, Q s1) ∈ CS χ
      rw [e5]; exact Ut_CS cs χ hM (opn_snd cs χ hM hc1 hy1 _)
    · show Ge (X r, Q s1) = _
      rw [e5]; exact n4 r hr
  have hall := allbox cs χ hM X Q H hB hr2 hV a3.2 hc1 (by rw [e5]; exact hy1) hH
  have hFc : Continuous fun b : (B → ℝ) × (B → ℝ) => (X b.1, Q b.2) := (X.continuous.comp continuous_fst).prodMk (Q.continuous.comp continuous_snd)
  refine ⟨fun b => (X b.1, Q b.2), hFc, ?_, fun b hb => hall b.1 hb.1 b.2 hb.2⟩
  let G' : CS χ → O := fun s => Ge s.1
  have hl : IsLocallyInjective G' := isLocallyInjective_iff_nhds.2 fun s => by
    obtain ⟨V, hV, hi⟩ := H.gl s.1 s.2
    exact ⟨Subtype.val ⁻¹' V, continuous_subtype_val.tendsto s hV, fun a ha a' ha' h => Subtype.ext (hi ha ha' h)⟩
  have hsep : IsSeparatedMap G' := T2Space.isSeparatedMap _
  have hpre : PreconnectedSpace (Metric.ball b0 ε) := isPreconnected_iff_preconnectedSpace.1 (convex_ball b0 ε).isPreconnected
  let g1 : Metric.ball b0 ε → CS χ := fun b => ⟨(X b.1.1, Q b.1.2), (hall _ (hb b.1 b.2).2.2.1 _ (hb b.1 b.2).2.2.2).1⟩
  let g2 : Metric.ball b0 ε → CS χ := fun b => ⟨(Wc cs χ hM hc).symm (Na N b.1), (hb b.1 b.2).2.1⟩
  have hg := hsep.eq_of_comp_eq hl (g₁ := g1) (g₂ := g2) ((hFc.comp continuous_subtype_val).subtype_mk _) ((hσ.comp continuous_subtype_val).subtype_mk _)
    (funext fun b => ((hall _ (hb b.1 b.2).2.2.1 _ (hb b.1 b.2).2.2.2).2).trans (hb b.1 b.2).1.symm) ⟨(b0.1, s1), hb1⟩ (Subtype.ext (by
      show (X b0.1, Q s1) = (Wc cs χ hM hc).symm (Na N (b0.1, s1))
      rw [e2, e5]
      exact Prod.ext n2 rfl))
  have := congrArg Subtype.val (congrFun hg ⟨b0, Metric.mem_ball_self hε⟩)
  exact this.trans hσ0

end Core

end CLCOVER

namespace CLCOVER

section Top

variable {T S O : Type} [TopologicalSpace T] [TopologicalSpace S] [TopologicalSpace O]

/-- a family of sections over a connected chart `P : T → O` gives an even covering -/
theorem ec [T2Space S] [PreconnectedSpace T] {P : T → O} (hP : IsOpenEmbedding P) {G : S → O} (hG : IsLocalHomeomorph G)
    (hsec : ∀ s t, G s = P t → ∃ F : T → S, Continuous F ∧ F t = s ∧ ∀ t', G (F t') = P t') (t0 : T) : IsEvenlyCovered G (P t0) (G ⁻¹' {P t0}) := by
  have hl := hG.isLocallyInjective
  have uniq : ∀ {F F' : T → S}, Continuous F → Continuous F' → (∀ t, G (F t) = P t) → (∀ t, G (F' t) = P t) → ∀ t, F t = F' t → F = F' := fun h1 h2 h3 h4 t ht =>
    (T2Space.isSeparatedMap G).eq_of_comp_eq hl h1 h2 (funext fun t => (h3 t).trans (h4 t).symm) t ht
  have hdisc : DiscreteTopology (G ⁻¹' {P t0}) := (discreteTopology_iff_locallyInjective (P t0)).2 (by
    have := hl.comp_right (g := (Subtype.val : G ⁻¹' {P t0} → S)) continuous_subtype_val Subtype.val_injective
    have h2 : (G ∘ (Subtype.val : G ⁻¹' {P t0} → S)) = fun _ => P t0 := funext fun i => i.2
    rwa [h2] at this)
  choose Φ h1 h2 h3 using fun i : G ⁻¹' {P t0} => hsec i.1 t0 i.2
  let Ψ : T × (G ⁻¹' {P t0}) → G ⁻¹' Set.range P := fun p => ⟨Φ p.2 p.1, p.1, (h3 p.2 p.1).symm⟩
  have hΨc : Continuous Ψ := continuous_prod_of_discrete_right.2 fun i => (h1 i).subtype_mk _
  have hΨo : IsOpenMap Ψ := isOpenMap_prod_of_discrete_right.2 fun i => by
    have h4 : IsLocalHomeomorph (G ∘ Φ i) := by
      rw [show G ∘ Φ i = P from funext (h3 i)]; exact hP.isLocalHomeomorph
    exact ((h4.of_comp hG (h1 i)).isOpenMap).subtype_mk _
  have hΨb : Function.Bijective Ψ := by
    constructor
    · rintro ⟨t, i⟩ ⟨t', i'⟩ h
      have e1 : Φ i t = Φ i' t' := congrArg Subtype.val h
      have e2 : t = t' := hP.injective (by rw [← h3 i t, ← h3 i' t', e1])
      subst e2
      have e3 := uniq (h1 i) (h1 i') (h3 i) (h3 i') t e1
      exact Prod.ext rfl (Subtype.ext (by rw [← h2 i, ← h2 i', e3]))
    · rintro ⟨s, t, ht⟩
      obtain ⟨F, f1, f2, f3⟩ := hsec s t ht.symm
      refine ⟨(t, ⟨F t0, f3 t0⟩), Subtype.ext ?_⟩
      have := uniq (h1 ⟨F t0, f3 t0⟩) f1 (h3 _) f3 t0 (h2 _)
      show Φ ⟨F t0, f3 t0⟩ t = s
      rw [this, f2]
  let H1 : T × (G ⁻¹' {P t0}) ≃ₜ G ⁻¹' Set.range P := (Equiv.ofBijective Ψ hΨb).toHomeomorphOfContinuousOpen hΨc hΨo
  refine ⟨hdisc, Set.range P, ⟨t0, rfl⟩, hP.isOpen_range, hP.isOpen_range.preimage hG.continuous, H1.symm.trans (hP.isEmbedding.toHomeomorph.prodCongr (Homeomorph.refl _)), fun x => ?_⟩
  obtain ⟨p, rfl⟩ := H1.surjective x
  show P (H1.symm (H1 p)).1 = G (Φ p.2 p.1)
  rw [Homeomorph.symm_apply_apply, h3]

/-- the image of a covering map is closed -/
theorem cov_range {G : S → O} (h : IsCoveringMap G) : IsClosed (Set.range G) := by
  refine isClosed_of_closure_subset fun u hu => ?_
  obtain ⟨-, U, hxU, hU, -, H, hH⟩ := h u
  obtain ⟨_, hv, s, rfl⟩ := mem_closure_iff.1 hu U hU hxU
  exact ⟨_, (H ⟨s, hv⟩).2.2⟩

/-- a covering map onto a connected space with one one-point fibre is injective -/
theorem cov_inj [PreconnectedSpace O] {G : S → O} (h : IsCoveringMap G) (h1 : ∃ u, ∀ s s', G s = u → G s' = u → s = s') : Function.Injective G := by
  let A : Set O := {u | ∀ s s', G s = u → G s' = u → s = s'}
  have key : ∀ u, ∃ U, u ∈ U ∧ IsOpen U ∧ ∀ v ∈ U, (v ∈ A ↔ Subsingleton (G ⁻¹' {u})) := fun u => by
    obtain ⟨-, U, hxU, hU, -, H, hH⟩ := h u
    refine ⟨U, hxU, hU, fun v hv => ⟨fun hA => ⟨fun i j => ?_⟩, fun hs s s' e e' => ?_⟩⟩
    · have e1 : ∀ i, G (H.symm (⟨v, hv⟩, i)).1 = v := fun i => by rw [← hH, Homeomorph.apply_symm_apply]
      have e2 := Subtype.ext (hA _ _ (e1 i) (e1 j))
      exact congrArg Prod.snd (H.symm.injective e2)
    · subst e
      have e1 : H ⟨s, hv⟩ = H ⟨s', by show G s' ∈ U; rw [e']; exact hv⟩ := Prod.ext (Subtype.ext (by rw [hH, hH, e'])) (Subsingleton.elim _ _)
      exact congrArg Subtype.val (H.injective e1)
  have hA : IsClopen A := by
    constructor
    · refine ⟨isOpen_iff_mem_nhds.2 fun u hu => ?_⟩
      obtain ⟨U, h2, h3, h4⟩ := key u
      filter_upwards [h3.mem_nhds h2] with v hv hvA
      exact hu ((h4 u h2).2 ((h4 v hv).1 hvA))
    · refine isOpen_iff_mem_nhds.2 fun u hu => ?_
      obtain ⟨U, h2, h3, h4⟩ := key u
      filter_upwards [h3.mem_nhds h2] with v hv
      exact (h4 v hv).2 ((h4 u h2).1 hu)
  have hu := hA.eq_univ h1
  intro s s' hs
  have : G s' ∈ A := by rw [hu]; trivial
  exact this s s' hs rfl

/-- a covering map of a path connected space that is onto on the fundamental groups at one point is injective -/
theorem cov_pi1 [PathConnectedSpace S] [PreconnectedSpace O] {G : S → O} (h : IsCoveringMap G) (hG : Continuous G) (s₀ : S) (A : Set (FundamentalGroup O (G s₀))) (hA : Subgroup.closure A = ⊤)
    (hl : ∀ t ∈ A, ∃ l : FundamentalGroup S s₀, FundamentalGroup.map ⟨G, hG⟩ s₀ l = t) : Function.Injective G := by
  have hr : (FundamentalGroup.map ⟨G, hG⟩ s₀).range = ⊤ := by
    rw [eq_top_iff, ← hA, Subgroup.closure_le]
    exact fun t ht => hl t ht
  have key : ∀ s, G s = G s₀ → s = s₀ := fun s hs => by
    let γ : Path s₀ s := PathConnectedSpace.somePath s₀ s
    let δ : Path (G s₀) (G s₀) := (γ.map hG).cast rfl hs.symm
    obtain ⟨l, hl⟩ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) ∈ (FundamentalGroup.map ⟨G, hG⟩ s₀).range := by rw [hr]; trivial
    obtain ⟨γ', hγ'⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath l)
    have e1 : (h.monodromy (.mk δ) ⟨s₀, rfl⟩ : S) = s := by
      rw [h.monodromy_eq_apply_one (Γ := γ.toContinuousMap) rfl γ.source]; exact γ.target
    have e2 : (h.monodromy (.mk (γ'.map hG)) ⟨s₀, rfl⟩ : S) = s₀ := by
      rw [h.monodromy_eq_apply_one (Γ := γ'.toContinuousMap) rfl γ'.source]; exact γ'.target
    have e3 : (Path.Homotopic.Quotient.mk δ : Path.Homotopic.Quotient (G s₀) (G s₀)) = .mk (γ'.map hG) := by
      have h4 : l = FundamentalGroup.fromPath (.mk γ') := by rw [hγ']
      rw [h4] at hl
      exact (congrArg FundamentalGroup.toPath hl).symm
    rw [← e1, e3, e2]
  exact cov_inj h ⟨G s₀, fun s s' h1 h2 => (key s h1).trans (key s' h2).symm⟩

end Top

end CLCOVER

namespace CLCOVER

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLMAXI

open FANCHAR (Lists mem_ap)

section Global

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {G : CS χ → Orb cs} {R : Reg cs → Set ((B → ℂ) → ℂ)}

/-- the map to the orbit space is locally injective, because `W` acts freely on the regular points -/
theorem oc_inj (hM : IsIrreducible M) (χ : Bicolouring cs) (e : Reg cs) : ∃ U ∈ 𝓝 e, Set.InjOn (oc cs) U := by
  obtain ⟨ω, k, p, hω, hk, hp⟩ := ex_forget cs χ hM
  have hfree := (preimage_S cs χ hM hω hk hp e.1).2.1 e.2
  have h1 : ∀ g : W, ∃ N ∈ 𝓝 e, g ≠ 1 → ∀ u ∈ N, g • u ∉ N := fun g => by
    by_cases hg : g = 1
    · exact ⟨Set.univ, Filter.univ_mem, fun h => absurd hg h⟩
    have hne : g • e ≠ e := fun h => hg (hfree g (congrArg Subtype.val h))
    obtain ⟨U, V, hU, hV, heU, heV, hd⟩ := t2_separation hne
    have hcg : Continuous fun u : Reg cs => g • u := continuous_const_smul g
    exact ⟨V ∩ (fun u => g • u) ⁻¹' U, (hV.inter (hU.preimage hcg)).mem_nhds ⟨heV, heU⟩, fun _ u hu hgu => Set.disjoint_left.1 hd hu.2 hgu.1⟩
  choose N hN hN' using h1
  refine ⟨⋂ g, N g, Filter.iInter_mem.2 hN, fun u hu v hv h => ?_⟩
  obtain ⟨g, hg⟩ := (oc_eq cs).1 h
  have hg' : g • v = u := Subtype.ext hg
  by_cases h1 : g = 1
  · rw [← hg', h1, one_smul]
  · exact absurd (Set.mem_iInter.1 hu g) (by rw [← hg']; exact hN' g h1 v (Set.mem_iInter.1 hv g))

/-- a flat map is locally injective -/
theorem flat_inj (hM : IsIrreducible M) (hG : IsFlat cs χ G) (s : CS χ) : ∃ V ∈ 𝓝 s, Set.InjOn G V := by
  obtain ⟨α, e, g, hs, hGs, hfr, hev⟩ := frame_ex hM hG s
  rw [nhds_prod_eq, eventually_prod_iff] at hev
  obtain ⟨p1, hp1, p2, hp2, hp⟩ := hev
  have h1 : ∀ᶠ u in 𝓝 (oc cs e), ∃ e', p2 e' ∧ oc cs e' = u := (oc_quot cs).isOpenMap.image_mem_nhds hp2
  have h2 : Tendsto G (𝓝 s) (𝓝 (oc cs e)) := by rw [← hGs]; exact hG.1.tendsto s
  refine ⟨{s' | p1 s' ∧ ∃ e', p2 e' ∧ oc cs e' = G s'}, hp1.and (h2.eventually h1), ?_⟩
  rintro a ⟨ha, e', he', h3⟩ b ⟨hb, -⟩ hab
  have h4 := hp ha he' h3.symm
  have h5 := hp hb he' (hab.symm.trans h3.symm)
  refine Subtype.ext ((wH cs χ hM α).injective ?_)
  rw [wH_apply, wH_apply, h4, h5]

theorem flat_loc (hM : IsIrreducible M) (hG : IsFlat cs χ G) : IsLocalHomeomorph G := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun s => ?_
  obtain ⟨V, hV, hi⟩ := flat_inj hM hG s
  obtain ⟨U, hUV, hUo, hsU⟩ := mem_nhds_iff.1 hV
  refine ⟨U, hUo.mem_nhds hsU, IsOpenEmbedding.of_continuous_injective_isOpenMap (hG.1.comp continuous_subtype_val) (fun a b h => Subtype.ext (hi (hUV a.2) (hUV b.2) h)) ?_⟩
  exact (range_open hM hG).comp hUo.isOpenMap_subtype_val

open Classical in
/-- **COVER: a flat map with real frames is a covering map** -/
theorem cover (hM : IsIrreducible M) (hB : 2 ≤ Fintype.card B) (hR : IsRealForm cs χ R) (hG : IsFlat cs χ G) (h1 : RealAt cs χ R G) : IsCoveringMap G := by
  obtain ⟨t1, t2, t3⟩ := orb_top hM χ
  intro u
  obtain ⟨e, rfl⟩ := oc_surj cs u
  obtain ⟨q, hq⟩ := rf_near hR e
  obtain ⟨H, hH1, hH2⟩ := frame_inv hq.self_of_nhds.1
  obtain ⟨Ue, hUe, hUi⟩ := oc_inj hM χ e
  have : Nonempty (Reg cs) := ⟨e⟩
  let K : OpenPartialHomeomorph (Reg cs) ((B → ℝ) × (B → ℝ)) := (rv_emb.toOpenPartialHomeomorph (rv cs)).trans (H.transHomeomorph cxH.symm)
  have hKs : ∀ e', e' ∈ K.source ↔ rv cs e' ∈ H.source := fun e' => by simp [K]
  have hKe : ∀ e', cxH (K e') = q (rv cs e') := fun e' => by
    show cxH (cxH.symm (H (rv cs e'))) = _
    rw [Homeomorph.apply_symm_apply, hH2]
  have heK : e ∈ K.source := (hKs e).2 hH1
  have hsy : Tendsto K.symm (𝓝 (K e)) (𝓝 e) := K.tendsto_symm heK
  have h3 : ∀ᶠ b in 𝓝 (K e), b ∈ K.target ∧ RF cs χ R q (K.symm b) ∧ K.symm b ∈ Ue := Filter.Eventually.and (K.open_target.mem_nhds (K.map_source heK)) ((hsy.eventually hq).and (hsy hUe))
  obtain ⟨U1, hU1, U2, hU2, hUU⟩ := mem_nhds_prod_iff.1 h3
  obtain ⟨ε1, hε1, hb1⟩ := Metric.mem_nhds_iff.1 hU1
  obtain ⟨ε2, hε2, hb2⟩ := Metric.mem_nhds_iff.1 hU2
  set K1 := Metric.ball (K e).1 ε1
  set K2 := Metric.ball (K e).2 ε2
  have hbox : ∀ b ∈ K1 ×ˢ K2, b ∈ K.target ∧ RF cs χ R q (K.symm b) ∧ K.symm b ∈ Ue := fun b hb => hUU ⟨hb1 hb.1, hb2 hb.2⟩
  have hqb : ∀ b ∈ K.target, q (rv cs (K.symm b)) = cxH b := fun b hb => by rw [← hKe, K.right_inv hb]
  let P : (B → ℝ) × (B → ℝ) → Orb cs := fun b => oc cs (K.symm b)
  let Ge : TT χ × TT χ → Orb cs := fun z => if h : z ∈ CS χ then G ⟨z, h⟩ else oc cs e
  have hGe : ∀ s : CS χ, Ge s.1 = G s := fun s => dite_eq_left s.2
  have hWw : ∀ (c : B → B →₀ ℝ) (hc : Lists χ c) (β : Finset B) z, cxH (Wc cs χ hM hc z) = wm χ (⟨c, hc⟩, β) z := fun c hc β z => rfl
  have hNa : ∀ (N : Matrix B B ℝ) b, cxH (Na N b) = (N.map ((↑) : ℝ → ℂ)).mulVec (cxH b) := fun N b => (cx_mul N b.1 b.2).symm
  have hBX : BX cs χ hM K1 K2 Ge P := by
    refine ⟨Metric.isOpen_ball, Metric.isOpen_ball, convex_ball _ _, convex_ball _ _, ?_, fun z hz => ?_, ?_, fun b hb b' hb' h => ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact hG.1.congr fun s => (hGe s).symm
    · obtain ⟨V, hV, hi⟩ := flat_inj hM hG ⟨z, hz⟩
      refine ⟨Subtype.val '' V, (CS_open cs χ hM).isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hV, ?_⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      rw [hGe, hGe] at hab
      rw [hi ha hb hab]
    · exact (oc_cont cs).comp_continuousOn (K.continuousOn_symm.mono fun b hb => (hbox b hb).1)
    · have h4 := hUi (hbox b hb).2.2 (hbox b' hb').2.2 h
      rw [← K.right_inv (hbox b hb).1, h4, K.right_inv (hbox b' hb').1]
    · intro z hz b hb c hc β hzU hzb
      rw [hGe ⟨z, hz⟩] at hzb
      obtain ⟨g, hF⟩ := hG.2 ⟨z, hz⟩ (⟨c, hc⟩, β) (K.symm b) hzU hzb
      have hr := all_real hM hR hG h1 hF
      obtain ⟨hbt, hRF, -⟩ := hbox b hb
      obtain ⟨N, hN⟩ := real_mat (q := q) fun i => (hRF.2 _).1 (hr i)
      have hopen := flat_open hG.1 hF (V := Set.univ) univ_mem hM
      have hN' : ∀ᶠ e' in 𝓝 (K.symm b), g (rv cs e') = (N.map ((↑) : ℝ → ℂ)).mulVec (q (rv cs e')) := ev_iff.2 hN
      have hcont : Tendsto K.symm (𝓝 b) (𝓝 (K.symm b)) := K.continuousAt_symm hbt
      refine ⟨N, frame_unit hF.2.2.1 hRF.1 hN, ?_, ?_⟩
      · apply cxH.injective
        have h4 : wm χ (⟨c, hc⟩, β) z = g (rv cs (K.symm b)) := hF.2.2.2.self_of_nhds hzb
        rw [hWw c hc β, h4, hN'.self_of_nhds, hqb b hbt, hNa]
      · filter_upwards [hcont.eventually hopen, hcont.eventually hN', K.open_target.mem_nhds hbt] with b' ⟨s', _, h5, h6⟩ h7 h8
        have h9 : Wc cs χ hM hc s'.1 = Na N b' := by
          apply cxH.injective
          rw [hWw c hc β, h6, h7, hqb b' h8, hNa]
        rw [← h9, Homeomorph.symm_apply_apply, hGe, h5]
  let T := (K1 ×ˢ K2 : Set ((B → ℝ) × (B → ℝ)))
  have hTo : IsOpen T := Metric.isOpen_ball.prod Metric.isOpen_ball
  have : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.1 ((convex_ball _ _).isPreconnected.prod (convex_ball _ _).isPreconnected)
  have hPe : IsOpenEmbedding fun b : T => P b.1 := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuousOn_iff_continuous_domRestrict.1 hBX.pc) (fun b b' h => Subtype.ext (hBX.pi b.2 b'.2 h)) fun V hV => ?_
    have h4 : IsOpen (Subtype.val '' V) := hTo.isOpenMap_subtype_val V hV
    have h5 := K.isOpen_image_symm_of_subset_target h4 (by rintro _ ⟨b, -, rfl⟩; exact (hbox b.1 b.2).1)
    have h6 := (oc_quot cs).isOpenMap _ h5
    rwa [Set.image_image, Set.image_image] at h6
  have hKeT : K e ∈ T := ⟨Metric.mem_ball_self hε1, Metric.mem_ball_self hε2⟩
  have h7 := ec hPe (flat_loc hM hG) (fun s b hsb => by
    obtain ⟨F, f1, f2, f3⟩ := sec cs χ hM hBX hB s.2 b.2 ((hGe s).trans hsb)
    refine ⟨fun b' => ⟨F b'.1, (f3 _ b'.2).1⟩, (f1.comp continuous_subtype_val).subtype_mk _, Subtype.ext f2, fun b' => ?_⟩
    have := (f3 _ b'.2).2
    rwa [hGe ⟨F b'.1, (f3 _ b'.2).1⟩] at this) ⟨K e, hKeT⟩
  have h8 : P (K e) = oc cs e := by show oc cs (K.symm (K e)) = _; rw [K.left_inv heK]
  rwa [h8] at h7

theorem cover_surj (hM : IsIrreducible M) (χ : Bicolouring cs) {G : CS χ → Orb cs} (h : IsCoveringMap G) : Function.Surjective G := by
  obtain ⟨t1, t2, t3⟩ := orb_top hM χ
  obtain ⟨z, hz⟩ := CS_nonempty cs χ hM
  exact Set.range_eq_univ.1 (IsClopen.eq_univ ⟨cov_range h, h.isOpenMap.isOpen_range⟩ ⟨_, ⟨z, hz⟩, rfl⟩)

theorem CS_path (hM : IsIrreducible M) (χ : Bicolouring cs) : PathConnectedSpace (CS χ) := by
  obtain ⟨ω, k, p, hω, hk, hp⟩ := ex_forget cs χ hM
  obtain ⟨Ψ, hΨ⟩ := PP_homeo cs χ hM hω hk hp
  obtain ⟨z, hz⟩ := CS_nonempty cs χ hM
  obtain ⟨e, he⟩ := oc_surj cs (Ψ.symm ⟨z, hz⟩)
  have h1 : PathConnectedSpace (Reg cs) := isPathConnected_iff_pathConnectedSpace.1 (reg_path cs e.2)
  exact (Ψ.surjective.comp (oc_quot cs).surjective).pathConnectedSpace (Ψ.continuous.comp (oc_cont cs))

end Global

end CLCOVER

namespace CLCOVER

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLMAXI

theorem unitProof_CLCOVER : UNIT_CLCOVER := by
  intro B W _ _ M _ _ cs hM h2 χ
  obtain ⟨m1, m2⟩ := unitProof_CLMAXI B W M cs hM h2 χ
  obtain ⟨t1, t2, t3⟩ := orb_top hM χ
  have t4 := CS_path hM χ
  have key : ∀ (R : Reg cs → Set ((B → ℂ) → ℂ)) (G : CS χ → Orb cs), IsRealForm cs χ R → IsFlat cs χ G → RealAt cs χ R G →
      ((∃ Φ : Orb cs ≃ₜ CS χ, (∀ s, Φ (G s) = s) ∧ IsPer cs χ Φ) ↔ ∃ u, ∃! s, G s = u) := by
    intro R G hR hG h1
    constructor
    · rintro ⟨Φ, h3, -⟩
      obtain ⟨z, hz⟩ := CS_nonempty cs χ hM
      exact ⟨G ⟨z, hz⟩, ⟨z, hz⟩, rfl, fun s hs => by rw [← h3 s, ← h3 ⟨z, hz⟩, hs]⟩
    · rintro ⟨u, s, -, hs⟩
      exact m1 R G hR hG (cov_inj (cover hM h2 hR hG h1) ⟨u, fun a b ha hb => (hs a ha).trans (hs b hb).symm⟩) h1
  refine ⟨fun R G hR hG h1 => ⟨⟨cover hM h2 hR hG h1, cover_surj hM χ (cover hM h2 hR hG h1)⟩, key R G hR hG h1, fun hGc s₀ T hT hl => cov_pi1 (cover hM h2 hR hG h1) hGc s₀ T hT hl⟩, ?_⟩
  rw [m2]
  constructor
  · rintro ⟨R, G, hR, hG, hi, h1⟩
    obtain ⟨z, hz⟩ := CS_nonempty cs χ hM
    exact ⟨R, G, hR, hG, h1, G ⟨z, hz⟩, ⟨z, hz⟩, rfl, fun s hs => hi hs⟩
  · rintro ⟨R, G, hR, hG, h1, u, s, -, hs⟩
    exact ⟨R, G, hR, hG, cov_inj (cover hM h2 hR hG h1) ⟨u, fun a b ha hb => (hs a ha).trans (hs b hb).symm⟩, h1⟩

end CLCOVER
