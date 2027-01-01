/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.WaRmFix
public import Library.MilnorTools.CopiesBridge
public import Library.MilnorTools.FlipBEx
public import Library.MilnorTools.StcEq

@[expose] public section

/-!
# Reflections, walls and the change of the flat chart

HAND PROOF. (1) The vectors of a facet span the space (`y_span`), so a reflection does not fix all
vertices of a facet (`rf_nf`). (2) `wallA`: for `a` in a facet `A` let `w` be the reflection in the
root of the place `a`, moved by the element that belongs to its window. The root of `a` is
orthogonal to the vectors of the other places of `A` in the window, so `w` fixes each vertex of `A`
except `a`. The vector of `b` in a linked facet is `∑_e G_eb y_e`; so `w` fixes `b` if `G_ab = 0`,
and `fixA` is the converse, as `w` moves `a`. `wallB` and `fixB` are the same for the second facet,
by the rotation `R`, which exchanges `G` and `-H`.

(3) `fix_iff'`: `w z = z` if and only if `w` fixes each vertex with a coordinate of `z` that is not
`0`. If `w z = z`, then the coordinates of `z` are carried to coordinates over `(w A, w A')`, and
they are the same by uniqueness; a vertex and its image in one facet are equal, because `W` keeps
the label of a vertex. (4) `chg22`: if `ψ_a(z) = 0`, the vertex `a` can be exchanged for the vertex
`q` that the sign of `Im Q_a` selects. The column relation of the exchange gives `Q_q = -Q_a` and
`Q_e` becomes `Q_e + c_e Q_a`.

(5) `flat3` collects this: the next and the previous complement of a place exist; the change of the
chart is (4); two facets at `z` are joined by such changes; if `Q_a(z) = 0`, a reflection fixes `z`
and all vertices of `A` except `a`; and `z` is on a mirror if and only if some coordinate `Q_a(z)`
is `0`, in the first and in the second family of charts. The last two come from the general
statements on mirrors of the model (`mir_a`, `mirror`, `mirror'`), with (1) to (3) as input.

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`. `W` is any finite irreducible Coxeter group with a two-colouring, and `m ≥ 1`.
-/

set_option linter.ambiguousOpen false

namespace K1

namespace FLATCHARTS

open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 chg22 crd_all fac_Psi fan_Psi fixA fixB fix_iff' flat2 flat3 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_row hV_row lk_RF lk_WF mem_Psi mono_eq rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span

open F1 F16 FUSSPL

open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h

open K1.VIII11M

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

section Refl

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C D : Set (ℤ × B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))}

include hM hst hm2 in
/-- the vectors of a facet span the space -/
theorem y_span (hA : Fct χ st m C y f A) (s : ℤ) (v : V) : ∃ c : ℤ × B → ℝ, v = ∑ a ∈ Wn χ m C s, c a • y a := by
  have hm : 1 ≤ m := by omega
  obtain ⟨c, hc⟩ := l_span hM χ hm hst hA.clu s (ρ cs (f s)⁻¹ v)
  refine ⟨c, ?_⟩
  have := congrArg (ρ cs (f s)) hc
  rw [rho_inv', map_sum] at this
  rw [this]; exact Finset.sum_congr rfl fun a ha => by rw [map_smul, ← hA.el s a ha]

include hM hst hm2 in
/-- a reflection fixes no facet pointwise -/
theorem rf_nf {w : W} (hw : IsRf cs w) {A : Finset Cl} (hAF : (A : Set Cl) ∈ Fcs χ st m) : ∃ a ∈ A, Wa cs w a ≠ a := by
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst hAF
  by_contra hn
  push Not at hn
  obtain ⟨β, h0, hβ⟩ := rf_root hw
  have h1 : ∀ v, ρ cs w v = v := fun v => by
    obtain ⟨c, hc⟩ := y_span hM χ hm2 hst hA 0 v
    rw [hc, map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, (Wa_fix hM χ hst).1 (hn _ (Finset.mem_coe.1 ((hA.vec _).2 ⟨a, ((mem_Wn χ).1 ha).1, rfl⟩)))]
  have h2 := hβ β
  rw [h1] at h2
  have h3 : ip M β β • β = 0 := by have := sub_eq_self.1 h2.symm; exact this
  rcases smul_eq_zero.1 h3 with h4 | h4
  · exact (ip_pos (cs := cs) h0).ne' h4
  · exact h0 h4

include hM hst hm2 in
/-- the reflection of the wall root of `A` at `a` (Lemma 1.3, with the root `f_s d_a`, `s = t_a`) -/
theorem wallA {A : Finset Cl} (hAF : (A : Set Cl) ∈ Fcs χ st m) {a : Cl} (ha : a ∈ A) : ∃ w, IsRf cs w ∧ (∀ e ∈ A.erase a, Wa cs w e = e) ∧
    ∀ A', LK χ st m A A' → ∀ b ∈ A', gV χ st m (A : Set Cl) a b = 0 → Wa cs w b = b := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst hAF
  obtain ⟨a0, ha0, rfl⟩ := (hA.vec a).1 ha
  let w : W := f a0.1 * (Fw χ a0.1 * cs.simple a0.2 * (Fw χ a0.1)⁻¹) * (f a0.1)⁻¹
  have hw : ∀ v, ρ cs w v = v - ip M (dv χ a0) (ρ cs (f a0.1)⁻¹ v) • ρ cs (f a0.1) (dv χ a0) := fun v => by
    simp only [w]; rw [rho_mul, rho_mul, refl_d, map_sub, map_smul, rho_inv']
  have h1 : ∀ e ∈ A.erase (cl χ st m a0 (y a0)), Wa cs w e = e := fun e he => by
    obtain ⟨hne, he⟩ := Finset.mem_erase.1 he
    obtain ⟨e0, he0, rfl⟩ := vlift hM χ hst hA a0.1 he
    obtain ⟨p1, p2, p3⟩ := (mem_Wn χ).1 he0
    refine (Wa_fix hM χ hst).2 ?_
    have h2 : bk χ a0 e0 = 0 := FIVEFLIPS.cp0 hM χ hA.clu.1 p1 ha0 (fun h => hne (by rw [h])) (by omega) (by omega)
    rw [hw, hA.el a0.1 e0 he0, rho_inv]
    unfold bk at h2
    rw [h2, zero_smul, sub_zero]
  refine ⟨w, ⟨f a0.1 * Fw χ a0.1, a0.2, by simp only [w, mul_inv_rev, mul_assoc]⟩, h1, fun A' h b hb h0 => ?_⟩
  obtain ⟨D, y', f', hB⟩ := fcs_ex hM χ hm hst h.2.1
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hA.clu D
  obtain ⟨b0, hb0, rfl⟩ := (hB.vec b).1 hb
  refine (Wa_fix hM χ hst).2 ?_
  rw [G_vec hM χ hm hst hA hB h.2.2 hG hb0, map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [map_smul]
  have hev := (hA.vec _).2 ⟨e, ((mem_Wn χ).1 he).1, rfl⟩
  by_cases h2 : cl χ st m e (y e) = cl χ st m a0 (y a0)
  · rw [← gV_eq hM χ hm hst hA hG hB.clu.1.pl hb0 he (y' b0), h2, h0, zero_smul, zero_smul]
  · rw [(Wa_fix hM χ hst).1 (h1 _ (Finset.mem_erase.2 ⟨h2, Finset.mem_coe.1 hev⟩))]

include hM hst hm2 in
theorem fixA {A A' : Finset Cl} (h : LK χ st m A A') {w : W} {a : Cl} (ha : a ∈ A) (h1 : ∀ e ∈ A.erase a, Wa cs w e = e) (h2 : Wa cs w a ≠ a) {b : Cl} (hb : b ∈ A') (h3 : Wa cs w b = b) :
    gV χ st m (A : Set Cl) a b = 0 := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst h.1
  obtain ⟨D, y', f', hB⟩ := fcs_ex hM χ hm hst h.2.1
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hA.clu D
  obtain ⟨b0, hb0, rfl⟩ := (hB.vec b).1 hb
  obtain ⟨a0, ha0, rfl⟩ := vlift hM χ hst hA (b0.1 - LL + 1) ha
  have h4 := (Wa_fix hM χ hst).1 h3
  have e1 := G_vec hM χ hm hst hA hB h.2.2 hG hb0
  have h5 : ∑ e ∈ Wn χ m C (b0.1 - LL + 1), G e b0 • (ρ cs w (y e) - y e) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← map_smul]
    rw [← map_sum, ← e1, h4, sub_self]
  rw [Finset.sum_eq_single a0 (fun e he hn => by
    have hev := (hA.vec _).2 ⟨e, ((mem_Wn χ).1 he).1, rfl⟩
    rw [(Wa_fix hM χ hst).1 (h1 _ (Finset.mem_erase.2 ⟨fun e1 => hn (cl_win hM χ hst he ha0 e1), Finset.mem_coe.1 hev⟩)), sub_self, smul_zero]) fun hn => absurd ha0 hn] at h5
  rw [gV_eq hM χ hm hst hA hG hB.clu.1.pl hb0 ha0 (y' b0)]
  exact (smul_eq_zero.1 h5).resolve_right fun h6 => h2 ((Wa_fix hM χ hst).2 (sub_eq_zero.1 h6))

include hM hst hm2 in
theorem wallB {A' : Finset Cl} (hBF : (A' : Set Cl) ∈ Fcs χ st m) {b : Cl} (hb : b ∈ A') : ∃ w, IsRf cs w ∧ (∀ e ∈ A'.erase b, Wa cs w e = e) ∧
    ∀ A, LK χ st m A A' → ∀ a ∈ A, hV χ st m (A' : Set Cl) b a = 0 → Wa cs w a = a := by
  have hm : 1 ≤ m := by omega
  obtain ⟨w, h1, h2, h3⟩ := wallA hM χ hm2 hst (A := RF χ st A') (by rw [coe_RF]; exact fcs_R hM χ hm hst hBF) (Finset.mem_image_of_mem _ hb)
  refine ⟨w, h1, fun e he => ?_, fun A h a ha h0 => ?_⟩
  · obtain ⟨hne, he⟩ := Finset.mem_erase.1 he
    exact (Wa_Rm_fix hM χ hst hBF w he).1 (h2 _ (Finset.mem_erase.2 ⟨fun h => hne (Rm_inj hM χ hst (fcs_vtx χ hBF he) (fcs_vtx χ hBF hb) h), Finset.mem_image_of_mem _ he⟩))
  · exact h3 A ((lk_RF hM χ hm2 hst h.1 h.2.1).2 h) a ha (by rw [coe_RF, (rot12 hM χ hm2 hst h ha hb).1, h0, neg_zero])

include hM hst hm2 in
theorem fixB {A A' : Finset Cl} (h : LK χ st m A A') {w : W} {b : Cl} (hb : b ∈ A') (h1 : ∀ e ∈ A'.erase b, Wa cs w e = e) (h2 : Wa cs w b ≠ b) {a : Cl} (ha : a ∈ A) (h3 : Wa cs w a = a) :
    hV χ st m (A' : Set Cl) b a = 0 := by
  have h' := (lk_RF hM χ hm2 hst h.1 h.2.1).2 h
  have := fixA hM χ hm2 hst h' (w := w) (Finset.mem_image_of_mem _ hb) (fun e he => by
    obtain ⟨hne, he⟩ := Finset.mem_erase.1 he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 he
    exact (Wa_Rm_fix hM χ hst h.2.1 w hu).2 (h1 u (Finset.mem_erase.2 ⟨fun e => hne (by rw [e]), hu⟩))) (fun e => h2 ((Wa_Rm_fix hM χ hst h.2.1 w hb).1 e)) ha h3
  rw [coe_RF, (rot12 hM χ hm2 hst h ha hb).1] at this
  linarith

include hM hst hm2 in
theorem lk_WF (w : W) {A A' : Finset Cl} (h : LK χ st m A A') : LK χ st m (WF cs w A) (WF cs w A') := by
  have hm : 1 ≤ m := by omega
  unfold WF
  refine ⟨by rw [Finset.coe_image]; exact fcs_W χ w h.1, by rw [Finset.coe_image]; exact fcs_W χ w h.2.1, fun v hv v' hv' => ?_⟩
  rw [Finset.coe_image] at hv hv'
  obtain ⟨u, hu, rfl⟩ := hv
  obtain ⟨u', hu', rfl⟩ := hv'
  exact lk_W hM χ hm hst w (h.2.2 u hu u' hu')

end Refl

end FLATCHARTS

namespace FLATCHARTS

open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 chg22 crd_all fac_Psi fan_Psi fixA fixB fix_iff' flat2 flat3 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_row hV_row lk_RF lk_WF mem_Psi mono_eq rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span

open F1 F16 FUSSPL

open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h

open K1.VIII11M

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

section Glob

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
/-- the points fixed by `w ∈ W`: all vertices of the coordinates are fixed -/
theorem fix_iff' (w : W) (z : V × V) : FUSSRAY.wL cs w z = z ↔ ∀ x, (psiV χ st m z x ≠ 0 ∨ phiV χ st m z x ≠ 0) → Wa cs w x = x := by
  have hm : 1 ≤ m := by omega
  obtain ⟨A, A', h⟩ := (MP hM χ hm2 hst).at_ex z
  have hl : LK χ st m A A' := h.1
  have he : z = ∑ a ∈ A, psiV χ st m z a • rv χ m false a + ∑ b ∈ A', phiV χ st m z b • rv χ m true b := h.eq
  have hp : ∀ i, i ∉ A → psiV χ st m z i = 0 := h.2.1
  have hq : ∀ i, i ∉ A' → phiV χ st m z i = 0 := h.2.2
  have hw : FUSSRAY.wL cs w z = ∑ a ∈ A, psiV χ st m z a • rv χ m false (Wa cs w a) + ∑ b ∈ A', phiV χ st m z b • rv χ m true (Wa cs w b) := by
    conv_lhs => rw [he]
    rw [map_add, map_sum, map_sum]
    congr 1
    · exact Finset.sum_congr rfl fun a ha => by rw [map_smul, W_rv χ w false (fcs_vtx χ hl.1 ha)]
    · exact Finset.sum_congr rfl fun a ha => by rw [map_smul, W_rv χ w true (fcs_vtx χ hl.2.1 ha)]
  constructor
  · intro hz
    have h1 := lk_WF hM χ hm2 hst w hl
    have ex : ∀ (S : Finset Cl) (p : Cl → ℝ) (b : Bool), ∑ a ∈ WF cs w S, p (Wa cs w⁻¹ a) • rv χ m b a = ∑ a ∈ S, p a • rv χ m b (Wa cs w a) := fun S p b => by
      unfold WF
      rw [Finset.sum_image fun a _ a' _ e => Wa_inj w e]
      refine Finset.sum_congr rfl fun a _ => ?_
      have := Wa_inv (cs := cs) w⁻¹ a
      rw [inv_inv] at this; rw [this]
    have ez : ∀ (S : Finset Cl) (p : Cl → ℝ), (∀ i, i ∉ S → p i = 0) → ∀ i, i ∉ WF cs w S → p (Wa cs w⁻¹ i) = 0 := fun S p hS i hi =>
      hS _ fun h2 => hi (by have := Finset.mem_image_of_mem (Wa cs w) h2; rwa [Wa_inv] at this)
    obtain ⟨u1, u2⟩ := (MP hM χ hm2 hst).uni h1 (fun i => psiV χ st m z (Wa cs w⁻¹ i)) (fun i => phiV χ st m z (Wa cs w⁻¹ i)) (fun i => (MP hM χ hm2 hst).psi0 z _) (fun i => (MP hM χ hm2 hst).phi0 z _) (ez _ _ hp) (ez _ _ hq) z
      (by
        show z = ∑ a ∈ WF cs w A, psiV χ st m z (Wa cs w⁻¹ a) • rv χ m false a + ∑ b ∈ WF cs w A', phiV χ st m z (Wa cs w⁻¹ b) • rv χ m true b
        rw [ex, ex]; exact hz.symm.trans hw)
    have inv' : ∀ x : Cl, Wa cs w⁻¹ (Wa cs w x) = x := fun x => by have := Wa_inv (cs := cs) w⁻¹ x; rwa [inv_inv] at this
    rintro x (hx | hx)
    · have h2 : psiV χ st m z (Wa cs w x) ≠ 0 := by
        have := congrFun u1 (Wa cs w x)
        rw [inv' x] at this
        exact fun e => hx (this.symm.trans e)
      obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst hl.1
      exact Wa_lab hM χ hst hA (by by_contra hn; exact hx (hp x hn)) (by by_contra hn; exact h2 (hp _ hn))
    · have h2 : phiV χ st m z (Wa cs w x) ≠ 0 := by
        have := congrFun u2 (Wa cs w x)
        rw [inv' x] at this
        exact fun e => hx (this.symm.trans e)
      obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst hl.2.1
      exact Wa_lab hM χ hst hA (by by_contra hn; exact hx (hq x hn)) (by by_contra hn; exact h2 (hq _ hn))
  · intro hx
    rw [hw]
    conv_rhs => rw [he]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h0 : psiV χ st m z a = 0
      · rw [h0, zero_smul, zero_smul]
      · rw [hx a (Or.inl h0)]
    · refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h0 : phiV χ st m z a = 0
      · rw [h0, zero_smul, zero_smul]
      · rw [hx a (Or.inr h0)]

/-- the reflections of `W` on the model -/
noncomputable def RP : MR (MP hM χ hm2 hst) {w : W // IsRf cs w} where
  act s := FUSSRAY.wL cs s.1
  prm s := Wa cs s.1
  fix_iff s z := fix_iff' hM χ hm2 hst s.1 z
  dim s := rf_dim s.2
  nf s A hA := rf_nf hM χ hm2 hst s.2 ((mem_Fs hM χ (by omega) hst).1 hA)
  wA A hA a ha := by
    obtain ⟨w, h1, h2, h3⟩ := wallA hM χ hm2 hst ((mem_Fs hM χ (by omega) hst).1 hA) ha
    exact ⟨⟨w, h1⟩, h2, h3⟩
  wB A hA a ha := by
    obtain ⟨w, h1, h2, h3⟩ := wallB hM χ hm2 hst ((mem_Fs hM χ (by omega) hst).1 hA) ha
    exact ⟨⟨w, h1⟩, h2, h3⟩
  gA s A B h a ha h1 h2 b hb h3 := fixA hM χ hm2 hst h ha h1 h2 hb h3
  gB s A B h b hb h1 h2 a ha h3 := fixB hM χ hm2 hst h hb h1 h2 ha h3

end Glob

end FLATCHARTS

namespace FLATCHARTS

open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 chg22 crd_all fac_Psi fan_Psi fixA fixB fix_iff' flat2 flat3 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_row hV_row lk_RF lk_WF mem_Psi mono_eq rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span

open F1 F16 FUSSPL

open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h

open K1.VIII11M

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

/-- `FLAT3` for each finite irreducible Coxeter system, each two-colouring and each `m ≥ 2` -/
def UNIT_FLATCH3 : Prop :=
  ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    (∃! st : B → B, ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → FLAT3 cs χ st m

section Prf3

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
theorem QU_im (A : Finset Cl) (z : V × V) (a : Cl) : (QU χ st m A z a).im = (MP hM χ hm2 hst).im A z a := by
  rw [QU_eq hM χ hm2 hst, PM.QA]; simp

include hM hst hm2 in
theorem QL_re (A : Finset Cl) (z : V × V) (a : Cl) : (QL χ st m A z a).re = (MP hM χ hm2 hst).re A z a := by
  rw [QL_eq hM χ hm2 hst]; simp

include hM hst hm2 in
/-- a change of the chart -/
theorem chg22 {z : V × V} {A : Finset Cl} {C : Set (ℤ × B)} {y : ℤ × B → V} {f : ℤ → W} {a₀ q₀ : ℤ × B} {c : ℝ} {g : (ℤ × B) →₀ ℝ} (h : Chg χ st m z A C y f a₀ q₀ c g) :
    nwv χ st m y a₀ q₀ g ∉ A ∧ (∃ A', (MP hM χ hm2 hst).At z A A' ∧ (MP hM χ hm2 hst).At z (newF χ st m A y a₀ q₀ g) A') ∧
      QU χ st m (newF χ st m A y a₀ q₀ g) z (nwv χ st m y a₀ q₀ g) = -QU χ st m A z (cl χ st m a₀ (y a₀)) ∧
      ∀ e ∈ A, e ≠ cl χ st m a₀ (y a₀) → QU χ st m (newF χ st m A y a₀ q₀ g) z e = QU χ st m A z e + (cfe χ st m y g e : ℂ) * QU χ st m A z (cl χ st m a₀ (y a₀)) := by
  obtain ⟨hA, ha₀, hz, h0, hs⟩ := h
  rw [Stc_eq hM χ hm2 hst] at hz
  obtain ⟨A', h1⟩ := hz
  have ha : cl χ st m a₀ (y a₀) ∈ A := Finset.mem_coe.1 ((hA.vec _).2 ⟨a₀, ha₀, rfl⟩)
  simp only [QU_im hM χ hm2 hst] at hs
  obtain ⟨s, hs1, hs2⟩ : ∃ s : Bool, (if s then FIVEFLIPS.IsNext χ st m (FIVEFLIPS.Rem χ st m C a₀) q₀ a₀ c g else FIVEFLIPS.IsNext χ st m (FIVEFLIPS.Rem χ st m C a₀) a₀ q₀ c g) ∧
      0 ≤ bsg s * (MP hM χ hm2 hst).im A z (cl χ st m a₀ (y a₀)) := by
    rcases hs with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact ⟨true, by simpa using h2, by simpa [bsg] using h3⟩
    · exact ⟨false, by simpa using h2, by simpa [bsg] using h3⟩
  obtain ⟨A₁, h2, h3⟩ := PM.row_at h1 ha s hs2
  obtain ⟨k1, k2, k3, -⟩ := flipA_ex hM χ hm2 hst hA ha₀ s hs1 A₁ h2.1 h3
  obtain ⟨g1, g2, g3, g4⟩ := PM.change h2 ha h0 k1 k2 k3
  rw [newF_eq]
  refine ⟨k1, ⟨A₁, h2, g1⟩, ?_, fun e he hne => ?_⟩
  · rw [QU_eq hM χ hm2 hst, QU_eq hM χ hm2 hst, PM.QA, PM.QA, g2, g3, show (MP hM χ hm2 hst).psi z (cl χ st m a₀ (y a₀)) = 0 from h0]
    push_cast; ring
  · rw [QU_eq hM χ hm2 hst, QU_eq hM χ hm2 hst, QU_eq hM χ hm2 hst, PM.QA, PM.QA, PM.QA, g4 e (Finset.mem_erase.2 ⟨hne, he⟩), show (MP hM χ hm2 hst).psi z (cl χ st m a₀ (y a₀)) = 0 from h0]
    push_cast; ring

include hM hst hm2 in
theorem flat3 : FLAT3 cs χ st m := by
  have hm : 1 ≤ m := by omega
  obtain ⟨k1, k2, -⟩ := crd_all hM χ hm2 hst
  refine ⟨fun C hC a₀ ha₀ => ?_, fun z A C y f a₀ q₀ c g h => ?_, fun z A A₁ h h' => ?_, fun z A h a ha h0 hi => ?_, fun z => ?_, fun z => ?_⟩
  · obtain ⟨h1, h2, -⟩ := FIVEFLIPS.flip1 χ hM hm2 hst C hC a₀ ha₀
    exact ⟨h2, h1⟩
  · obtain ⟨h1, ⟨A', h2, h3⟩, h4, h5⟩ := chg22 hM χ hm2 hst h
    refine ⟨h1, ?_, ⟨A', h2.1, h3.1, (tau_iff hM χ hm2 hst h2.1 z).2 h2, (tau_iff hM χ hm2 hst h3.1 z).2 h3⟩, h4, h5⟩
    rw [Stc_eq hM χ hm2 hst]; exact ⟨A', h3⟩
  · rw [Stc_eq hM χ hm2 hst] at h h'
    obtain ⟨A', h⟩ := h
    obtain ⟨A₁', h'⟩ := h'
    refine Relation.ReflTransGen.mono (fun S T ⟨D, a, g1, g2, g3, g4, g5, g6⟩ => ?_) _ _ (PM.chain h h')
    have hS : (S : Set Cl) ∈ Fcs χ st m := g1.1.1
    obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst hS
    obtain ⟨a₀, ha₀, rfl⟩ := (hA.vec a).1 g3
    obtain ⟨⟨b₁, c₁, g₁, hn⟩, ⟨b₂, c₂, g₂, hp⟩, -⟩ := FIVEFLIPS.flip1 χ hM hm2 hst C hA.clu a₀ ha₀
    have hzS : z ∈ Stc χ st m S := by rw [Stc_eq hM χ hm2 hst]; exact ⟨D, g1⟩
    obtain ⟨s, hs⟩ := PM.rgs g1.1 g3
    have hs' : 0 ≤ bsg s * (MP hM χ hm2 hst).im S z (cl χ st m a₀ (y a₀)) := by
      rw [PM.im_eq g1, Finset.mul_sum]
      exact Finset.sum_nonneg fun b hb => by rw [← mul_assoc]; exact mul_nonneg (hs b hb) ((MP hM χ hm2 hst).phi0 z b)
    cases s
    · obtain ⟨-, -, -, u⟩ := flipA_ex hM χ hm2 hst hA ha₀ false (q0 := b₁) (c0 := c₁) (g := g₁) (by simpa using hn) D g1.1 hs
      exact ⟨C, y, f, a₀, b₁, c₁, g₁, ⟨hA, ha₀, hzS, g4, Or.inr ⟨hn, by rw [QU_im hM χ hm2 hst]; simpa [bsg] using hs'⟩⟩, by rw [newF_eq]; exact u T g2.1 g5 g6⟩
    · obtain ⟨-, -, -, u⟩ := flipA_ex hM χ hm2 hst hA ha₀ true (q0 := b₂) (c0 := c₂) (g := g₂) (by simpa using hp) D g1.1 hs
      exact ⟨C, y, f, a₀, b₂, c₂, g₂, ⟨hA, ha₀, hzS, g4, Or.inl ⟨hp, by rw [QU_im hM χ hm2 hst]; simpa [bsg] using hs'⟩⟩, by rw [newF_eq]; exact u T g2.1 g5 g6⟩
  · rw [Stc_eq hM χ hm2 hst] at h
    obtain ⟨A', h⟩ := h
    rw [QU_im hM χ hm2 hst] at hi
    obtain ⟨s, h1, h2⟩ := (RP hM χ hm2 hst).mir_a h ha h0 hi
    have h3 : ∀ e ∈ A, e ≠ a → Wa cs s.1 e = e := fun e he hne => h2 e (Finset.mem_erase.2 ⟨hne, he⟩)
    refine ⟨s.1, s.2, h3, fun h4 => ?_, (mir_wL s.1 z).1 h1⟩
    obtain ⟨x, hx, hx'⟩ := rf_nf hM χ hm2 hst s.2 h.1.1
    by_cases e : x = a
    · exact hx' (e ▸ h4)
    · exact hx' (h3 x hx e)
  · have := (RP hM χ hm2 hst).mirror k1 k2 z
    constructor
    · rintro ⟨w, hw, h1⟩
      obtain ⟨A, A', h2, a, ha, h3, h4⟩ := this.1 ⟨⟨w, hw⟩, (mir_wL w z).2 h1⟩
      exact ⟨A, by rw [Stc_eq hM χ hm2 hst]; exact ⟨A', h2⟩, a, ha, h3, by rw [QU_im hM χ hm2 hst]; exact h4⟩
    · rintro ⟨A, h1, a, ha, h3, h4⟩
      rw [Stc_eq hM χ hm2 hst] at h1
      obtain ⟨A', h2⟩ := h1
      rw [QU_im hM χ hm2 hst] at h4
      obtain ⟨s, h5⟩ := this.2 ⟨A, A', h2, a, ha, h3, h4⟩
      exact ⟨s.1, s.2, (mir_wL s.1 z).1 h5⟩
  · have := (RP hM χ hm2 hst).mirror' k1 k2 z
    constructor
    · rintro ⟨w, hw, h1⟩
      obtain ⟨A, A', h2, a, ha, h3, h4⟩ := this.1 ⟨⟨w, hw⟩, (mir_wL w z).2 h1⟩
      exact ⟨A', by rw [Std_eq hM χ hm2 hst]; exact ⟨A, (PM.At_dual _).2 h2⟩, a, ha, h3, by rw [QL_re hM χ hm2 hst]; exact h4⟩
    · rintro ⟨A', h1, a, ha, h3, h4⟩
      rw [Std_eq hM χ hm2 hst] at h1
      obtain ⟨A, h2⟩ := h1
      rw [QL_re hM χ hm2 hst] at h4
      obtain ⟨s, h5⟩ := this.2 ⟨A, A', (PM.At_dual _).1 h2, a, ha, h3, h4⟩
      exact ⟨s.1, s.2, (mir_wL s.1 z).1 h5⟩

end Prf3

theorem unitProof_FLATCH3 : UNIT_FLATCH3 := by
  intro B W _ _ _ _ M cs hM χ m hm2
  exact ⟨(FIVEFLIPS.unitProof_FIVEFLIPS2 cs hM χ m hm2).1, fun st hst => flat3 hM χ hm2 hst⟩

end FLATCHARTS

end K1
