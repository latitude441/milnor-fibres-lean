/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PushTend
public import Library.MilnorTools.PfSum

@[expose] public section

/-!
# The condition at the mirrors, for even `m`

HAND PROOF. The setting is a model with charts: points `z` with linked pairs `(A, B)`, a map `G` on
the points, and frames, that is, families of vectors `f_a`, `a ∈ A`, that write `G` on the star of
`A` as a function `β` of the point `∑ Q^A(z)_a f_a`, as long as this point is in a set `K`.

(1) `walk`: if the frame is a linear image `f_a = L(Y_a)` of vectors `Y` that solve the relations
`Y_b = ∑ G_ab Y_a` of all linked pairs, then it can be carried along the gallery between two facets
at `z`, and stays of the form `L(Y_a)`; one step uses the relation once and its inverse once. (2)
`fix_even`: let an involution `σ` of the model fix `z`, with `G ∘ σ = G`. The frame carried by (1)
from `A` to `σ A` and the reflected frame on `σ A` have the same value at `z`, so they are equal by
the uniqueness of frames. So `L(Y_(σa)) = L(Y_a)`, and `L` is injective; hence `Y_(σa) = Y_a` for
all `a ∈ A`.

(3) `mir_even`: for even `m` the vector of a vertex does not depend on the choice of the lift,
because the sign of a full turn is `+1`. These vectors solve the relations (`yv_rel`) and are a
basis on each facet (`yv_bj`). If a point with a frame were on a mirror, a reflection of `W` would
fix it (`off_or`), and by (2) this reflection would fix all vectors of a facet. But a reflection
moves some vertex of each facet (`rf_nf`). This is a contradiction, so there is no frame at a point
on a mirror.

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`. `W` is any finite irreducible Coxeter group with a two-colouring, and `m ≥ 2` is even
in the last part.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

open Topology Filter

namespace COVA

open FLATCHARTS FLATCHARTS.PM

section Abs

variable {X E T U : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

variable [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] [TopologicalSpace U] [T2Space U]

variable {P : PM X E} {K : Set (T × T)} {β : T × T → U} {G : E → U}

/-- an involution of the model -/
structure Sy (P : PM X E) (S : E → E) (σ : X → X) : Prop where
  ss : ∀ z, S (S z) = z
  tt : ∀ a, σ (σ a) = a
  at' : ∀ {z A B}, P.At z A B → P.At (S z) (A.image σ) (B.image σ)
  ps : ∀ z a, P.psi (S z) (σ a) = P.psi z a
  ph : ∀ z a, P.phi (S z) (σ a) = P.phi z a
  gg : ∀ {A B}, P.lk A B → ∀ a ∈ A, ∀ b ∈ B, P.g (A.image σ) (σ a) (σ b) = P.g A a b
  sF : ∀ {A}, A ∈ P.F → A.image σ ∈ P.F

namespace Sy

variable {S : E → E} {σ : X → X}

theorem im (H : Sy P S σ) {z : E} {A B : Finset X} (h : P.At z A B) {a : X} (ha : a ∈ A) : P.im (A.image σ) (S z) (σ a) = P.im A z a := by
  rw [im_eq (H.at' h), im_eq h, Finset.sum_image fun x _ y _ e => by rw [← H.tt x, e, H.tt]]
  exact Finset.sum_congr rfl fun b hb => by rw [H.gg h.1 a ha b hb, H.ph]

theorem cA (H : Sy P S σ) {z : E} {A B : Finset X} (h : P.At z A B) (f : X → T) : COVA.cA P (A.image σ) (f ∘ σ) (S z) = COVA.cA P A f z := by
  refine Prod.ext ?_ ?_
  · show ∑ a ∈ A.image σ, P.psi (S z) a • f (σ a) = ∑ a ∈ A, P.psi z a • f a
    rw [Finset.sum_image fun x _ y _ e => by rw [← H.tt x, e, H.tt]]
    exact Finset.sum_congr rfl fun a _ => by rw [H.ps, H.tt]
  · show ∑ a ∈ A.image σ, P.im (A.image σ) (S z) a • f (σ a) = ∑ a ∈ A, P.im A z a • f a
    rw [Finset.sum_image fun x _ y _ e => by rw [← H.tt x, e, H.tt]]
    exact Finset.sum_congr rfl fun a ha => by rw [H.im h ha, H.tt]

theorem ii (H : Sy P S σ) (A : Finset X) : (A.image σ).image σ = A := by
  rw [Finset.image_image, show σ ∘ σ = id from funext H.tt, Finset.image_id]

theorem Bj (H : Sy P S σ) {A : Finset X} {f : X → T} (h : COVA.Bj A f) : COVA.Bj (A.image σ) (f ∘ σ) := by
  have hm : ∀ a : A, σ a ∈ A.image σ := fun a => Finset.mem_image_of_mem _ a.2
  have hm' : ∀ a : (A.image σ : Finset X), σ a ∈ A := fun a => by
    have := Finset.mem_image_of_mem σ a.2; rwa [H.ii] at this
  let e : A ≃ (A.image σ : Finset X) := ⟨fun a => ⟨σ a, hm a⟩, fun a => ⟨σ a, hm' a⟩, fun a => Subtype.ext (H.tt a), fun a => Subtype.ext (H.tt a)⟩
  have h1 : ⇑(NL (A.image σ) (f ∘ σ)) = NL A f ∘ fun q a => q (e a) := by
    funext q
    rw [Function.comp_apply, NL_ap, NL_ap, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun a _ => by rw [show (f ∘ σ) (e a) = f a from congrArg f (H.tt a)]
  unfold COVA.Bj
  rw [h1]
  exact h.comp ⟨fun q q' h => funext fun a => by have := congrFun h (e.symm a); simpa using this, fun q => ⟨fun a => q (e.symm a), funext fun a => by simp⟩⟩

/-- an invariant map has the reflected frame on the reflected facet -/
theorem GA (H : Sy P S σ) (hG : ∀ z, G (S z) = G z) {A : Finset X} {f : X → T} (h : COVA.GA P K β G A f) : COVA.GA P K β G (A.image σ) (f ∘ σ) := by
  refine ⟨H.sF h.mem, H.Bj h.bj, fun z hz hK => ?_⟩
  have h1 : ∀ a ∈ A, 0 < P.psi (S z) a := fun a ha => by
    have := hz (σ a) (Finset.mem_image_of_mem _ ha)
    rwa [← H.ps z (σ a), H.tt] at this
  obtain ⟨B, hB⟩ := at_pos h.mem h1
  have h2 := H.cA hB f
  rw [H.ss] at h2
  rw [h2] at hK ⊢
  rw [← hG z]; exact h.eq _ h1 hK

end Sy

/-- the frame goes along the gallery at a point, if the frame is a linear image of a system of vectors that solves the relations of the linked pairs -/
theorem walk (D : Dat P K β G) {T' : Type} [AddCommGroup T'] [Module ℝ T'] {Y : X → T'} (hY : ∀ {A B}, P.lk A B → ∀ b ∈ B, Y b = ∑ a ∈ A, P.g A a b • Y a) {z : E} {L : T' →ₗ[ℝ] T}
    {A B : Finset X} {f : X → T} (h : GA P K β G A f) (hz : P.At z A B) (hK : cA P A f z ∈ K) (hf : ∀ a ∈ A, f a = L (Y a)) {A' B' : Finset X} (hz' : P.At z A' B') :
    ∃ f', GA P K β G A' f' ∧ cA P A' f' z = cA P A f z ∧ ∀ a ∈ A', f' a = L (Y a) := by
  have key := chain hz hz'
  clear hz'
  induction key with
  | refl => exact ⟨f, h, rfl, hf⟩
  | @tail A₁ A₂ _ h1 ih =>
    obtain ⟨f₁, k1, k2, k3⟩ := ih
    obtain ⟨B₁, a, h2, h3, -⟩ := h1
    obtain ⟨k4, k5⟩ := k1.move D h2 h3 (by rw [k2]; exact hK)
    refine ⟨_, k4, k5.trans k2, fun a ha => ?_⟩
    have e1 : ∀ b ∈ B₁, tr P A₁ f₁ b = L (Y b) := fun b hb => by
      unfold tr
      rw [hY h2.1 b hb, map_sum]
      exact Finset.sum_congr rfl fun a ha => by rw [map_smul, k3 a ha]
    have e2 : ∀ a ∈ A₂, tr P.dual B₁ (tr P A₂ Y) a = Y a := fun a ha => tr_tr h3.1 Y ha
    rw [← e2 a ha]
    show ∑ b ∈ B₁, P.h B₁ b a • tr P A₁ f₁ b = L (∑ b ∈ B₁, P.h B₁ b a • tr P A₂ Y b)
    rw [map_sum]
    exact Finset.sum_congr rfl fun b hb => by rw [map_smul, e1 b hb, hY h3.1 b hb]; rfl

/-- **no frame at a point that an involution fixes**, if the involution moves the vectors -/
theorem fix_even (D : Dat P K β G) {S : E → E} {σ : X → X} (H : Sy P S σ) (hG : ∀ z, G (S z) = G z) {T' : Type} [AddCommGroup T'] [Module ℝ T'] {Y : X → T'} (hY : ∀ {A B}, P.lk A B → ∀ b ∈ B, Y b = ∑ a ∈ A, P.g A a b • Y a)
    (hYb : ∀ A ∈ P.F, Bj A Y) {z : E} (hS : S z = z) {A B : Finset X} {f : X → T} (h : GA P K β G A f) (hz : P.At z A B) (hK : cA P A f z ∈ K) : ∀ a ∈ A, Y (σ a) = Y a := by
  let e : (A → ℝ) ≃ₗ[ℝ] T' := LinearEquiv.ofBijective (NL A Y) (hYb A h.mem)
  let L : T' →ₗ[ℝ] T := (NL A f).comp e.symm.toLinearMap
  have hL : Function.Injective L := h.bj.1.comp e.symm.injective
  have hs : ∀ (f : X → T) (a : A), NL A f (Pi.single a 1) = f a := fun f a => by
    rw [NL_ap, Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul]) fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same, one_smul]
  have hs' : ∀ (a : A), e (Pi.single a 1) = Y a := fun a => by
    show NL A Y (Pi.single a 1) = Y a
    rw [NL_ap, Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul]) fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same, one_smul]
  have hf : ∀ a ∈ A, f a = L (Y a) := fun a ha => by
    show f a = NL A f (e.symm (Y a))
    rw [← hs' ⟨a, ha⟩, e.symm_apply_apply, hs]
  have hz2 := H.at' hz
  rw [hS] at hz2
  obtain ⟨f', k1, k2, k3⟩ := walk D hY h hz hK hf hz2
  have k4 := H.GA hG h
  have k5 := H.cA hz f
  rw [hS] at k5
  intro a ha
  have k6 := k1.uniq D k4 hz2 (by rw [k2]; exact hK) (by rw [k5]; exact hK) (σ a) (Finset.mem_image_of_mem _ ha)
  rw [k3 _ (Finset.mem_image_of_mem _ ha), show (f ∘ σ) (σ a) = f a from congrArg f (H.tt a), hf a ha] at k6
  exact hL k6

end Abs

section Conc

open F1 F16 FUSSPL VIII11M

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

theorem rf_sq {w : W} (hw : IsRf cs w) : w * w = 1 := by
  obtain ⟨u, i, rfl⟩ := hw
  have := cs.simple_mul_simple_self i
  calc u * cs.simple i * u⁻¹ * (u * cs.simple i * u⁻¹) = u * (cs.simple i * cs.simple i) * u⁻¹ := by group
    _ = 1 := by rw [this]; group

theorem rf_inv {w : W} (hw : IsRf cs w) : w⁻¹ = w := inv_eq_of_mul_eq_one_left (rf_sq hw)

/-- a reflection of `W` is an involution of the model -/
theorem sy_rf {w : W} (hw : IsRf cs w) : Sy (MP hM χ hm2 hst) (FUSSRAY.wL cs w) (Wa cs w) := by
  have hinv := rf_inv hw
  have tt : ∀ a : Cl, Wa cs w (Wa cs w a) = a := fun a => by have := Wa_inv (cs := cs) w a; rwa [hinv] at this
  have key : ∀ {z : V × V} {A A' : Finset Cl}, (MP hM χ hm2 hst).At z A A' → (MP hM χ hm2 hst).At (FUSSRAY.wL cs w z) (A.image (Wa cs w)) (A'.image (Wa cs w)) ∧
      psiV χ st m (FUSSRAY.wL cs w z) = pf (Wa cs w) A (psiV χ st m z) ∧ phiV χ st m (FUSSRAY.wL cs w z) = pf (Wa cs w) A' (phiV χ st m z) := fun {z A A'} h => by
    have hl : LK χ st m (A.image (Wa cs w)) (A'.image (Wa cs w)) := lk_WF hM χ hm2 hst w h.1
    obtain ⟨u1, u2⟩ := push1 hM χ hm2 hst h hl (φ := FUSSRAY.wL cs w) (fun a ha => W_rv χ w false (fcs_vtx χ h.1.1 ha)) (fun a ha => W_rv χ w true (fcs_vtx χ h.1.2.1 ha))
    exact ⟨⟨hl, fun i hi => (congrFun u1 i).trans (pf_off _ _ _ i hi), fun i hi => (congrFun u2 i).trans (pf_off _ _ _ i hi)⟩, u1, u2⟩
  have pp : ∀ (A : Finset Cl) (p : Cl → ℝ), (∀ i, i ∉ A → p i = 0) → ∀ a, pf (Wa cs w) A p (Wa cs w a) = p a := fun A p hp a => by
    by_cases ha : a ∈ A
    · exact pf_at _ _ _ (fun a _ b _ e => Wa_inj w e) ha
    · rw [hp a ha]; exact pf_off _ _ _ _ fun h => by
        obtain ⟨b, hb, e⟩ := Finset.mem_image.1 h
        exact ha (Wa_inj w e ▸ hb)
  refine ⟨fun z => ?_, tt, fun h => (key h).1, fun z a => ?_, fun z a => ?_, fun {A A'} h a ha b hb => ?_, fun {A} hA => ?_⟩
  · refine Prod.ext ?_ ?_
    · show ρ cs w (ρ cs w z.1) = z.1
      rw [← rho_mul, rf_sq hw, rho_one]
    · show ρ cs w (ρ cs w z.2) = z.2
      rw [← rho_mul, rf_sq hw, rho_one]
  · obtain ⟨A, A', h⟩ := (MP hM χ hm2 hst).at_ex z
    exact (congrFun (key h).2.1 _).trans (pp A _ h.2.1 a)
  · obtain ⟨A, A', h⟩ := (MP hM χ hm2 hst).at_ex z
    exact (congrFun (key h).2.2 _).trans (pp A' _ h.2.2 a)
  · have h1 := gV_W hM χ hm2 hst w h ha hb
    rw [← Finset.coe_image] at h1
    exact h1
  · have h1 : LK χ st m (A.image (Wa cs w)) (A.image (Wa cs w)) := lk_WF hM χ hm2 hst w ((MP hM χ hm2 hst).self hA)
    exact ((MP hM χ hm2 hst).lkF h1).1

/-- a point that is on some mirror of the fan is fixed by a reflection -/
theorem off_or {z : V × V} (h : ¬ (MP hM χ hm2 hst).Off z) : ∃ w, IsRf cs w ∧ FUSSRAY.wL cs w z = z := by
  have c1 := (crd_all hM χ hm2 hst).1
  have c2 := (crd_all hM χ hm2 hst).2.1
  unfold PM.Off at h
  push Not at h
  obtain ⟨A, A', hz, h⟩ := h
  by_cases h1 : ∀ a ∈ A, (MP hM χ hm2 hst).psi z a = 0 → (MP hM χ hm2 hst).im A z a ≠ 0
  · obtain ⟨b, hb, h2, h3⟩ := h h1
    obtain ⟨s, hs⟩ := ((RP hM χ hm2 hst).mirror' c1 c2 z).2 ⟨A, A', hz, b, hb, h2, h3⟩
    exact ⟨s.1, s.2, hs⟩
  · push Not at h1
    obtain ⟨a, ha, h2, h3⟩ := h1
    obtain ⟨s, hs⟩ := ((RP hM χ hm2 hst).mirror c1 c2 z).2 ⟨A, A', hz, a, ha, h2, h3⟩
    exact ⟨s.1, s.2, hs⟩

/-- the vector of a class (for even `m` it does not depend on the lift) -/
noncomputable def yv (v : Cl) : V := by classical exact if h : v.Nonempty then h.some.2 else 0

theorem yv_cl (hev : Even m) (x : ℤ × B) (y : V) : yv (cl χ st m x y) = y := by
  have h : (cl χ st m x y).Nonempty := ⟨_, cl_self χ x y⟩
  unfold yv
  rw [dif_pos h]
  obtain ⟨k, hk⟩ := h.some_mem
  rw [hk]
  exact sgv_even (by rw [Int.even_mul]; exact Or.inl (by exact_mod_cast hev)) y

include hM hst hm2 in
theorem yv_rel (hev : Even m) {A A' : Finset Cl} (h : LK χ st m A A') {b : Cl} (hb : b ∈ A') : yv b = ∑ a ∈ A, gV χ st m (A : Set Cl) a b • yv a := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst h.1
  obtain ⟨D, y', f', hB⟩ := fcs_ex hM χ hm hst h.2.1
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hA.clu D
  obtain ⟨b0, hb0, rfl⟩ := (hB.vec b).1 hb
  have e : A = (Wn χ m C (b0.1 - LL + 1)).image fun a => cl χ st m a (y a) := Finset.coe_injective (by rw [Finset.coe_image]; exact A_img hM χ hst hA _)
  rw [yv_cl χ hev, G_vec hM χ hm hst hA hB h.2.2 hG hb0]
  conv_rhs => rw [e]
  rw [Finset.sum_image fun a ha a' ha' h => cl_win hM χ hst ha ha' h]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [yv_cl χ hev, ← e, gV_eq hM χ hm hst hA hG hB.clu.1.pl hb0 ha]

include hM hst hm2 in
theorem yv_bj (hev : Even m) {A : Finset Cl} (hAF : (A : Set Cl) ∈ Fcs χ st m) : Bj A (yv : Cl → V) := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst hAF
  have hs : Function.Surjective (NL A (yv : Cl → V)) := fun v => by
    obtain ⟨c, hc⟩ := y_span hM χ hm2 hst hA 0 v
    have e : A = (Wn χ m C 0).image fun a => cl χ st m a (y a) := Finset.coe_injective (by rw [Finset.coe_image]; exact A_img hM χ hst hA _)
    refine ⟨fun v => ∑ a ∈ Wn χ m C 0, if cl χ st m a (y a) = v then c a else 0, ?_⟩
    rw [NL_ap, Finset.sum_coe_sort A fun v => (∑ a ∈ Wn χ m C 0, if cl χ st m a (y a) = v then c a else 0) • (yv v : V)]
    simp only [Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm, hc]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_ite_eq, if_pos (by rw [e]; exact Finset.mem_image_of_mem _ ha), yv_cl χ hev]
  have hd : Module.finrank ℝ (A → ℝ) = Module.finrank ℝ V := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, A_card hM χ hm hst hA, Module.finrank_finsupp_self]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2 hs, hs⟩

variable {T U : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] [TopologicalSpace U] [T2Space U]

variable {K : Set (T × T)} {β : T × T → U} {G : (B →₀ ℝ) × (B →₀ ℝ) → U}

/-- **the condition at the mirrors for even `m`** -/
theorem mir_even (hev : Even m) (D : Dat (MP hM χ hm2 hst) K β G) (hG : ∀ w z, G (FUSSRAY.wL cs w z) = G z) : Mir (MP hM χ hm2 hst) K β G := by
  have hm : 1 ≤ m := by omega
  intro A f z A' h hz hK
  by_contra hO
  obtain ⟨w, hw, hS⟩ := off_or hM χ hm2 hst hO
  have k1 : ∀ {A B : Finset Cl}, (MP hM χ hm2 hst).lk A B → ∀ b ∈ B, (yv b : V) = ∑ a ∈ A, (MP hM χ hm2 hst).g A a b • (yv a : V) := fun h b hb => yv_rel hM χ hm2 hst hev h hb
  have k2 : ∀ A ∈ (MP hM χ hm2 hst).F, Bj A (yv : Cl → V) := fun A hA => yv_bj hM χ hm2 hst hev ((mem_Fs hM χ hm hst).1 hA)
  have h1 := fix_even D (sy_rf hM χ hm2 hst hw) (hG w) k1 k2 hS h hz hK
  obtain ⟨a, ha, h2⟩ := rf_nf hM χ hm2 hst hw hz.1.1
  refine h2 ?_
  have h3 := h1 a ha
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst hz.1.1
  obtain ⟨a0, ha0, rfl⟩ := (hA.vec a).1 ha
  rw [Wa_cl χ w a0 (y a0), yv_cl χ hev, yv_cl χ hev] at h3
  exact (Wa_fix hM χ hst).2 h3

end Conc

end COVA
