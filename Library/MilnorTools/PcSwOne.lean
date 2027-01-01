/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RfReflOfNotMem
public import Library.MilnorTools.RootUnique

@[expose] public section

/-!
# The sign law for two linked clusters of level `m`

HAND PROOF of `unitProof_FUSSP1`. Let `m ≥ 2`, `L = mh + 2` and `φ = π/L`. The two `m`-clusters are lifted to all integer times. The matrix `G` gives the letters of the second cluster in terms of the letters of the first in a window of length `L`.
1. `unwind`, `lpair`. By the linking rule, two letters whose elapsed time is not in `[0, h]` modulo `L` are compatible. So the matrix of the two facets is the matrix `G`, up to the sign `(-1)^m` where the row is later than the column.
2. `Qb_expand'`, `LPair.G_out`. The backward projections of a letter cut off its expansion in the window. They become zero after `h` steps. So `G` is zero for the elapsed times over `h`. This is the first claim of the theorem.
3. For a sequence `w` with `w_1 = 1`, `w_2 = M + k` and `w_(j+1) = M w_j - s w_(j-1)`, let `N_w` be the matrix with the entries `w_e G`, where `e` is the elapsed time plus 1. A vector in the kernel of `N_w` gives bounded weights on the second cluster (`LPair.det_ne`). The sum `S` of the weighted backward trajectories is then an eigenvector of `s A + B + k A B` with the eigenvalue `M + k` (`eigen`). Here `A` and `B` are the backward and the forward projection.
4. `step_back`, `step_forw`, `stepA`, `stepB`. The operators `A` and `B` carry a nonnegative combination of admissible positive roots to another one, and the cost of the combination grows at most by a known factor. The slack functions give this factor.
5. `grow`. If the eigenvalue is larger than the growth factor of the cost, then `S = 0`. Then the kernel vector is zero (`q_zero`), so `det N_w ≠ 0`. This holds in three ranges: `s = 1` with the given `k` and each larger `M` (`good_one`); large `M` with `0 ≤ s ≤ 1` (`good_two`); and `s = k = 0`, `M ≠ 0`, where `B` is nilpotent (`good_three`, `opB_nil`).
6. `LPair.sign`. Join the three ranges by a path from the given parameters to `M = 1`, `s = k = 0`. There all weights are 1 and `N_w = G`. The determinant is continuous and not zero on the path, so its sign is constant.
7. `wt_sin`, `ang_lt`. For `M = 2 cos(mφ)`, `s = 1`, `k = sin((m - 1)φ)/sin φ`, the numbers are `w_n = sin((m(n - 1) + 1)φ)/sin φ`. So `N_w` is the sine matrix of the theorem, up to the positive factor `sin φ`. The angle `mφ` is smaller than the root `ω` of the cost equation, so `M` lies in the first range.

The last lemma `lst_x0` shows that an `m`-cluster exists: the nodes of one colour at the time 0 and the others at the time 1.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

namespace FUSSP1

open F1 F16 F74

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- The period `L = mh + 2` of the m-clusters; `h` is the order of the bipartite Coxeter element. -/
noncomputable def per {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) : ℤ := (m : ℤ) * χ.order + 2

/-- A place, given as a pair (time `t`, root `d`): `d = F_t α_i` for a node `i` of the colour of `t`. (The node is determined by `t` and `d`.) -/
def IsPl (cs : CoxeterSystem M W) (χ : Bicolouring cs) (x : ℤ × (B →₀ ℝ)) : Prop :=
  ∃ i, χ.colour i = SGINST.tc x.1 ∧ x.2 = SGINST.rt cs χ x.1 i

/-- The `k`-th power of the shift: `(t, d) ↦ (t + k L, ((-1)^m g)^k d)`, `g` the Coxeter element. -/
noncomputable def sh (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (k : ℤ) (x : ℤ × (B →₀ ℝ)) : ℤ × (B →₀ ℝ) :=
  (x.1 + k * per χ m, (((-1 : ℝ) ^ m) ^ k) • cs.geometricRepresentation (SGINST.cox cs χ ^ k) x.2)

/-- The weight `l_x` of a place: the vector with `d_x = l_x - g l_x`. -/
noncomputable def lw {cs : CoxeterSystem M W} (χ : Bicolouring cs) (x : ℤ × (B →₀ ℝ)) : B →₀ ℝ := xv χ x.2

/-- A label is given by its place in the window `0 ≤ t ≤ mh + 1`. -/
def IsLbl (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (x : ℤ × (B →₀ ℝ)) : Prop := IsPl cs χ x ∧ 0 ≤ x.1 ∧ x.1 < per χ m

/-- Compatible labels: `⟨d_y, l_x'⟩ = 0` for each lift `x'` of `x` with `0 ≤ t_x' - t_y ≤ mh + 1`. -/
def Cpt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (x y : ℤ × (B →₀ ℝ)) : Prop :=
  ∀ k : ℤ, 0 ≤ (sh cs χ m k x).1 - y.1 → (sh cs χ m k x).1 - y.1 < per χ m → M.geometricForm y.2 (lw χ (sh cs χ m k x)) = 0

/-- `x` lists the labels of an m-cluster: as many different labels as there are nodes, pairwise compatible. -/
structure Lst (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (x : B → ℤ × (B →₀ ℝ)) : Prop where
  lbl : ∀ i, IsLbl cs χ m (x i)
  inj : Function.Injective x
  cpt : ∀ i j, i ≠ j → Cpt cs χ m (x i) (x j)

/-- Equality of the vertex classes `[x; y] = [sh x; (-1)^m y]` of `K(W, m)`. -/
def SameV (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (p q : (ℤ × (B →₀ ℝ)) × (B →₀ ℝ)) : Prop :=
  ∃ k : ℤ, q.1 = sh cs χ m k p.1 ∧ q.2 = (((-1 : ℝ) ^ m) ^ k) • p.2

/-- `p` is a vertex of the facet `[C, u] = {[a; u l_a] : a in C}`, `C` listed by `x`. -/
def InFac (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (x : B → ℤ × (B →₀ ℝ)) (u : W) (p : (ℤ × (B →₀ ℝ)) × (B →₀ ℝ)) : Prop :=
  ∃ i, SameV cs χ m p (x i, cs.geometricRepresentation u (lw χ (x i)))

/-- The linking rule: (a) equal vertices or an edge of `K`; or (b) lifts `y`, `y'` with `0 ≤ t_y' - t_y ≤ h` and one `w` in `W` with
`p = [y; w l_y]`, `q = [y'; w l_y']`. -/
def Lkd (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (p q : (ℤ × (B →₀ ℝ)) × (B →₀ ℝ)) : Prop :=
  (SameV cs χ m p q ∨ ∃ e w, Lst cs χ m e ∧ InFac cs χ m e w p ∧ InFac cs χ m e w q) ∨
  ∃ y y' w, IsPl cs χ y ∧ IsPl cs χ y' ∧ 0 ≤ y'.1 - y.1 ∧ y'.1 - y.1 ≤ χ.order ∧
    SameV cs χ m p (y, cs.geometricRepresentation w (lw χ y)) ∧ SameV cs χ m q (y', cs.geometricRepresentation w (lw χ y'))

/-- The matrix `(M_ab sin((m (t_b - t_a) + 1) π/(mh + 2)))`. -/
noncomputable def fsM {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (x y : B → ℤ × (B →₀ ℝ)) (P : Matrix B B ℝ) : Matrix B B ℝ :=
  Matrix.of fun i j => P i j * Real.sin (((m : ℝ) * (((y j).1 : ℝ) - ((x i).1 : ℝ)) + 1) * Real.pi / ((m : ℝ) * χ.order + 2))

/-- The matrix `G`: `M_ab` with the sign `(-1)^m` where the row is later than the column. -/
def lcM (m : ℕ) (x y : B → ℤ × (B →₀ ℝ)) (P : Matrix B B ℝ) : Matrix B B ℝ :=
  Matrix.of fun i j => if (x i).1 ≤ (y j).1 then P i j else (-1) ^ m * P i j

def UNIT_FUSSP1 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ m : ℕ, 2 ≤ m → ∀ x y : B → ℤ × (B →₀ ℝ), Lst cs χ m x → Lst cs χ m y → ∀ u : W,
    (∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y j, cs.geometricRepresentation u (lw χ (y j)))) →
    ∀ P : Matrix B B ℝ, (∀ j, cs.geometricRepresentation u (lw χ (y j)) = ∑ i, P i j • lw χ (x i)) →
      (∀ i j, P i j ≠ 0 → ((y j).1 - (x i).1) % per χ m ≤ χ.order) ∧
      (fsM χ m x y P).det ≠ 0 ∧ SignType.sign (fsM χ m x y P).det = SignType.sign (lcM m x y P).det

end FUSSP1

open Finset

namespace MGAL

open SGAL SGAL.Gal

set_option linter.unusedSectionVars false

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {G : Gal V}

/-- Every weight has one sign on every frame. -/
theorem lev_sgn {r : ℤ} {e : V} (he : e ∈ G.Fr r) (s' : ℤ) :
    (∀ b ∈ G.Fr s', 0 ≤ G.B (G.X e) b) ∨ (∀ b ∈ G.Fr s', G.B (G.X e) b ≤ 0) := by
  have up : ∀ s : ℤ, ((∀ b ∈ G.Fr s, 0 ≤ G.B (G.X e) b) ∨ (∀ b ∈ G.Fr s, G.B (G.X e) b ≤ 0)) ↔
      ((∀ b ∈ G.Fr (s + G.h), 0 ≤ G.B (G.X e) b) ∨ (∀ b ∈ G.Fr (s + G.h), G.B (G.X e) b ≤ 0)) := by
    intro s
    have h1 : ∀ b, b ∈ G.Fr (s + G.h) → -b ∈ G.Fr s := fun b hb => G.neg_mem.mp hb
    have h2 : ∀ b, b ∈ G.Fr s → -b ∈ G.Fr (s + G.h) := fun b hb => G.neg_mem.mpr (by rwa [neg_neg])
    constructor
    · rintro (h | h)
      · right; intro b hb; have := h _ (h1 b hb); rw [map_neg] at this; linarith
      · left; intro b hb; have := h _ (h1 b hb); rw [map_neg] at this; linarith
    · rintro (h | h)
      · right; intro b hb; have := h _ (h2 b hb); rw [map_neg] at this; linarith
      · left; intro b hb; have := h _ (h2 b hb); rw [map_neg] at this; linarith
  have hh : (0 : ℤ) < G.h := by have := G.two_le; omega
  have m1 := Int.emod_nonneg (s' - r) hh.ne'
  have m2 := Int.emod_lt_of_pos (s' - r) hh
  have key : ∀ k : ℤ, ((∀ b ∈ G.Fr (r + (s' - r) % G.h + k * G.h), 0 ≤ G.B (G.X e) b) ∨
      (∀ b ∈ G.Fr (r + (s' - r) % G.h + k * G.h), G.B (G.X e) b ≤ 0)) := by
    intro k
    induction k using Int.induction_on with
    | zero =>
      left; intro b hb
      have hb' : b ∈ G.Fr (r + (s' - r) % G.h) := by simpa using hb
      exact G.wt_pos he (by omega) (by omega) hb'
    | succ n ih =>
      rw [show r + (s' - r) % G.h + ((n : ℤ) + 1) * G.h = (r + (s' - r) % G.h + n * G.h) + G.h by ring]; exact (up _).mp ih
    | pred n ih =>
      refine (up _).mpr ?_
      rw [show r + (s' - r) % G.h + (-(n : ℤ) - 1) * G.h + G.h = r + (s' - r) % G.h + -n * G.h by ring]; exact ih
  have := key ((s' - r) / G.h)
  rwa [show r + (s' - r) % G.h + (s' - r) / G.h * G.h = s' by
    have := Int.emod_add_mul_ediv (s' - r) G.h; rw [mul_comm] at this; linarith] at this

/-- An m-cluster, lifted to all integer times, with the period `L` and the shift `ε c`. -/
structure MClu (G : Gal V) (L : ℤ) (ε : ℝ) (C : ℤ → Finset V) : Prop where
  sub : ∀ t : ℤ, C t ⊆ G.Fr t
  deck : ∀ (t : ℤ) (a : V), a ∈ C t → ε • G.c a ∈ C (t + L)
  deck' : ∀ (t : ℤ) (a : V), a ∈ C (t + L) → ∃ b ∈ C t, a = ε • G.c b
  van : ∀ (s s' : ℤ) (a b : V), a ∈ C s → b ∈ C s' → s < s' → s' < s + L → G.B (G.X b) a = 0
  span : ∀ (t : ℤ) (v : V), (∀ s : ℤ, t ≤ s → s < t + L → ∀ a ∈ C s, G.B (G.X a) v = 0) → v = 0

/-- The linking rule: two letters whose elapsed time is not in `[0, h]` (modulo the period) are compatible. -/
def Lnk (G : Gal V) (L : ℤ) (C D : ℤ → Finset V) : Prop :=
  ∀ (s s' : ℤ) (a b : V), a ∈ C s → b ∈ D s' → s + G.h + 1 ≤ s' → s' < s + L → G.B (G.X b) a = 0

variable {L : ℤ} {ε : ℝ} {C D : ℤ → Finset V}

theorem Xdeck (ε : ℝ) (b v : V) : G.B (G.X (ε • G.c b)) v = ε * G.B (G.c (G.X b)) v := by
  rw [map_smul, G.cX, map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem Lnk.two (hl : Lnk G L C D) (hC : MClu G L ε C) {s s' : ℤ} {a b : V} (ha : a ∈ C s) (hb : b ∈ D s') (h1 : s' < s)
    (h2 : s ≤ s' + L - G.h - 1) : G.B (G.X a) b = 0 := by
  obtain ⟨a0, ha0, rfl⟩ := hC.deck' (s - L) a (by rwa [sub_add_cancel])
  rw [Xdeck, G.euler', hl _ _ _ _ ha0 hb (by omega) (by omega)]; simp

theorem MClu.pre (hC : MClu G L ε C) {s s' : ℤ} {a b : V} (ha : a ∈ C s) (hb : b ∈ C s') (h1 : s < s') (h2 : s' < s + L) :
    G.B (G.c (G.X a)) b = 0 := by
  rw [G.euler', hC.van _ _ _ _ ha hb h1 h2, neg_zero]

/-- Admissible at the cut `t`. -/
structure Adm (G : Gal V) (L : ℤ) (C D : ℤ → Finset V) (t : ℤ) (r : V) : Prop where
  c0 : ∀ s : ℤ, t ≤ s → s < t + L - G.h - 1 → ∀ a ∈ C s, G.B (G.X a) r = 0
  c1 : ∀ s : ℤ, t - G.h - 1 ≤ s → s < t → ∀ a ∈ C s, 0 ≤ G.B (G.c (G.X a)) r
  d0 : ∀ s : ℤ, t + G.h + 2 ≤ s → s < t + L → ∀ b ∈ D s, G.B (G.X b) r = 0
  d1 : ∀ s : ℤ, t ≤ s → s < t + G.h + 2 → ∀ b ∈ D s, 0 ≤ G.B (G.X b) r

/-- `x` is a nonnegative combination of admissible positive roots at the cut `t`, of cost at most `w`. -/
def Pieces (G : Gal V) (L : ℤ) (C D : ℤ → Finset V) (f : ℤ → V → ℝ) (t : ℤ) (x : V) (w : ℝ) : Prop :=
  ∃ T : ℕ → Finset V, (∀ n, T n ⊆ G.Fr (t + n)) ∧ ∃ k : ℕ → V → ℝ, (∀ n a, 0 ≤ k n a) ∧
    (∀ n < G.h, ∀ a ∈ T n, 0 < k n a → Adm G L C D t a) ∧
    x = ∑ n ∈ range G.h, ∑ a ∈ T n, k n a • a ∧ ∑ n ∈ range G.h, ∑ a ∈ T n, k n a * f (t + n) a ≤ w

theorem adm_seed (hL : 2 * (G.h : ℤ) + 2 ≤ L) (hC : MClu G L ε C) (hD : MClu G L ε D) (hl : Lnk G L C D) {t : ℤ} {b : V}
    (hb : b ∈ D t) (hbC : b ∉ C t) : Adm G L C D t b := by
  have h2h := G.two_le
  refine ⟨fun s h1 h2 a ha => ?_, fun s h1 h2 a ha => ?_, fun s h1 h2 a ha => ?_, fun s h1 h2 a ha => ?_⟩
  · rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact G.wt_orth (hC.sub _ ha) (hD.sub _ hb) (fun e => hbC (e ▸ ha))
    · exact hl.two hC ha hb hlt (by omega)
  · exact G.cwt_nonneg (hC.sub _ ha) h2 (by omega) (hD.sub _ hb)
  · exact hD.van _ _ _ _ hb ha (by omega) (by omega)
  · rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact G.wt_pos (hD.sub _ ha) le_rfl (by omega) (hD.sub _ hb)
    · rw [hD.van _ _ _ _ hb ha hlt (by omega)]

theorem neg_lev {ψ : V →ₗ[ℝ] ℝ} {s : ℤ} (h : (∀ b ∈ G.Fr s, 0 ≤ ψ b) ∨ (∀ b ∈ G.Fr s, ψ b ≤ 0)) :
    (∀ b ∈ G.Fr s, 0 ≤ (-ψ) b) ∨ (∀ b ∈ G.Fr s, (-ψ) b ≤ 0) := by
  rcases h with h | h
  · right; intro b hb; rw [LinearMap.neg_apply]; linarith [h b hb]
  · left; intro b hb; rw [LinearMap.neg_apply]; linarith [h b hb]

theorem lev_cX {r : ℤ} {e : V} (he : e ∈ G.Fr r) (s' : ℤ) :
    (∀ b ∈ G.Fr s', 0 ≤ G.B (G.c (G.X e)) b) ∨ (∀ b ∈ G.Fr s', G.B (G.c (G.X e)) b ≤ 0) := by
  rw [← G.cX]; exact lev_sgn (G.c_mem' he) s'

/-- The backwards step. -/
theorem step_back (hcov : Cov G) (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (hC : MClu G L ε C) (hD : MClu G L ε D)
    (hl : Lnk G L C D) {f : ℤ → V → ℝ} {t : ℤ} (hf : G.Slack t f) (hf0 : ∀ a ∈ G.Fr (t + G.h), f (t + G.h) a = 0) {s : ℤ} {r : V}
    (h1 : t + 1 ≤ s) (h2 : s < t + 1 + G.h) (hr : r ∈ G.Fr s) (hadm : Adm G L C D (t + 1) r) :
    (s = t + G.h ∧ G.pc C t r = 0) ∨ (s < t + G.h ∧ Pieces G L C D f t (G.pc C t r) (f s r)) := by
  classical
  have h2h := G.two_le
  rcases eq_or_lt_of_le (show s ≤ t + G.h by omega) with rfl | hlt
  · left
    refine ⟨rfl, ?_⟩
    have hα : -r ∈ G.Fr t := G.neg_mem.mp hr
    have hmem : -r ∈ C t := by
      by_contra hno
      refine ne_zero_of_mem hα (hC.span (t + 1) (-r) fun s' hs1 hs2 a ha => ?_)
      rcases lt_or_ge s' (t + L - G.h) with h3 | h3
      · rw [map_neg, hadm.c0 s' hs1 (by omega) a ha, neg_zero]
      · obtain ⟨b, hb, rfl⟩ := hC.deck' (s' - L) a (by rwa [sub_add_cancel])
        rw [Xdeck]
        rcases eq_or_lt_of_le (show s' - L ≤ t by omega) with h4 | h4
        · rw [h4] at hb
          rw [G.euler', G.wt_orth hα (hC.sub _ hb) (fun e => hno (e ▸ hb))]; simp
        · have e1 := G.cwt_nonneg (hC.sub _ hb) h4 (by omega) hα
          have e2 := hadm.c1 (s' - L) (by omega) (by omega) b hb
          rw [map_neg] at e1 ⊢
          rw [show G.B (G.c (G.X b)) r = 0 by linarith]; simp
    rw [pc_apply, Finset.sum_eq_single (-r)]
    · rw [map_neg, map_neg, LinearMap.neg_apply]
      have := G.wt_self hα
      simp only [map_neg, LinearMap.neg_apply, neg_neg] at this
      rw [this]; module
    · intro a ha hne
      have := G.wt_orth (hC.sub _ ha) hα hne
      rw [map_neg] at this
      rw [neg_eq_zero.mp this, zero_smul]
    · intro h; exact absurd hmem h
  · right
    refine ⟨hlt, ?_⟩
    obtain ⟨T, hT, k, hk, he, hu⟩ := del_pc hcov (fun t => hC.sub t) (by omega : t ≤ s) hlt hr
    refine ⟨T, hT, k, hk, ?_, he, ?_⟩
    · intro n hn a ha hpos
      have clip : ∀ ψ : V →ₗ[ℝ] ℝ, (∀ s', (∀ b ∈ G.Fr s', 0 ≤ ψ b) ∨ (∀ b ∈ G.Fr s', ψ b ≤ 0)) →
          ψ r ≤ 0 → (∀ α ∈ C t, 0 ≤ ψ α) → ψ a ≤ 0 := by
        intro ψ hψ hψr hψα
        have := hu _ (clip_slack ψ fun s' _ _ => hψ s')
        have hz : ∑ α ∈ C t, G.B (G.X α) r * max 0 (ψ (-α)) = 0 := by
          refine Finset.sum_eq_zero fun α hα => ?_
          rw [map_neg, max_eq_left (by have := hψα α hα; linarith), mul_zero]
        rw [hz, max_eq_left hψr, zero_add] at this
        have h0 := sum_mul_eq_zero (g := fun _ a => max 0 (ψ a)) hk (fun _ _ _ _ => le_max_left _ _) this n hn a ha hpos
        exact max_eq_left_iff.mp h0
      have clip0 : ∀ ψ : V →ₗ[ℝ] ℝ, (∀ s', (∀ b ∈ G.Fr s', 0 ≤ ψ b) ∨ (∀ b ∈ G.Fr s', ψ b ≤ 0)) →
          ψ r = 0 → (∀ α ∈ C t, ψ α = 0) → ψ a = 0 := by
        intro ψ hψ hψr hψα
        have e1 := clip ψ hψ hψr.le (fun α hα => (hψα α hα).ge)
        have e2 := clip (-ψ) (fun s' => neg_lev (hψ s')) (by rw [LinearMap.neg_apply, hψr, neg_zero])
          (fun α hα => by rw [LinearMap.neg_apply, hψα α hα, neg_zero])
        rw [LinearMap.neg_apply] at e2; linarith
      refine ⟨fun s' hs1 hs2 a' ha' => ?_, fun s' hs1 hs2 a' ha' => ?_, fun s' hs1 hs2 b' hb' => ?_, fun s' hs1 hs2 b' hb' => ?_⟩
      · rcases eq_or_lt_of_le hs1 with rfl | hs3
        · have e1 : ∑ n ∈ range G.h, ∑ a ∈ T n, k n a * G.B (G.X a') a = 0 := by
            have := X_pc (fun t => hC.sub t) (hC.sub _ ha') r
            rw [ite_eq_left ha', he, map_sum] at this
            simpa only [map_sum, map_smul, smul_eq_mul] using this
          exact sum_mul_eq_zero (g := fun _ a => G.B (G.X a') a) hk (fun n hn a ha =>
            G.wt_pos (hC.sub _ ha') (by omega) (by omega) (hT n ha)) e1.le n hn a ha hpos
        · exact clip0 (G.B (G.X a')) (lev_sgn (hC.sub _ ha')) (hadm.c0 s' (by omega) (by omega) a' ha')
            (fun α hα => hC.van _ _ _ _ hα ha' hs3 (by omega))
      · have hr0 : 0 ≤ G.B (G.c (G.X a')) r := by
          rcases eq_or_lt_of_le hs1 with h3 | h3
          · have := hadm.c0 (s' + L) (by omega) (by omega) _ (hC.deck _ _ ha')
            rw [Xdeck] at this
            exact ((mul_eq_zero.mp this).resolve_left hε).ge
          · exact hadm.c1 s' (by omega) (by omega) a' ha'
        have := clip (-G.B (G.c (G.X a'))) (fun s'' => neg_lev (lev_cX (hC.sub _ ha') s''))
          (by rw [LinearMap.neg_apply]; linarith)
          (fun α hα => by rw [LinearMap.neg_apply, hC.pre ha' hα hs2 (by omega), neg_zero])
        rw [LinearMap.neg_apply] at this; linarith
      · refine clip0 (G.B (G.X b')) (lev_sgn (hD.sub _ hb')) ?_ (fun α hα => hl _ _ _ _ hα hb' (by omega) hs2)
        rcases eq_or_lt_of_le hs1 with h3 | h3
        · exact le_antisymm (G.wt_nonpos (hD.sub _ hb') (by omega) (by omega) hr) (hadm.d1 s' (by omega) (by omega) b' hb')
        · exact hadm.d0 s' (by omega) (by omega) b' hb'
      · rcases eq_or_lt_of_le hs1 with rfl | hs3
        · exact G.wt_pos (hD.sub _ hb') (by omega) (by omega) (hT n ha)
        · have := clip (-G.B (G.X b')) (fun s'' => neg_lev (lev_sgn (hD.sub _ hb') s''))
            (by rw [LinearMap.neg_apply]; linarith [hadm.d1 s' (by omega) (by omega) b' hb'])
            (fun α hα => by
              rw [LinearMap.neg_apply]
              linarith [G.wt_nonpos (hD.sub _ hb') (by omega) hs3 (hC.sub _ hα)])
          rw [LinearMap.neg_apply] at this; linarith
    · refine (hu f hf).trans (le_of_eq ?_)
      rw [Finset.sum_eq_zero, add_zero]
      intro α hα
      rw [hf0 _ (G.neg_mem.mpr (by simpa using hC.sub _ hα)), mul_zero]

/-- The forwards step. -/
theorem step_forw (hcov : Cov G) (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (hC : MClu G L ε C) (hD : MClu G L ε D)
    (hl : Lnk G L C D) {f : ℤ → V → ℝ} {t : ℤ} (hf : G.Slack (t + 1) f) (hf0 : ∀ a ∈ G.Fr t, f t a = 0) {s : ℤ} {r : V} (h1 : t ≤ s)
    (h2 : s < t + G.h) (hr : r ∈ G.Fr s) (hadm : Adm G L C D t r) :
    (s = t ∧ G.pd D t r = 0) ∨ (t < s ∧ Pieces G L C D f (t + 1) (G.pd D t r) (f s r)) := by
  classical
  have h2h := G.two_le
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · left
    refine ⟨rfl, ?_⟩
    have hmem : r ∈ D t := by
      by_contra hno
      refine ne_zero_of_mem hr (hD.span t r fun s' hs1 hs2 b hb => ?_)
      rcases eq_or_lt_of_le hs1 with rfl | hs3
      · exact G.wt_orth (hD.sub _ hb) hr (fun e => hno (e ▸ hb))
      · rcases lt_or_ge s' (t + G.h + 2) with h4 | h4
        · exact le_antisymm (G.wt_nonpos (hD.sub _ hb) (by omega) hs3 hr) (hadm.d1 s' hs1 h4 b hb)
        · exact hadm.d0 s' h4 hs2 b hb
    rw [pd_apply, Finset.sum_eq_single r]
    · rw [G.euler', G.wt_self hr]; module
    · intro b hb hne
      rw [G.euler', G.wt_orth hr (hD.sub _ hb) hne.symm, neg_zero, zero_smul]
    · intro h; exact absurd hmem h
  · right
    refine ⟨hlt, ?_⟩
    obtain ⟨T, hT, k, hk, he, hu⟩ := del_pd hcov (fun t => hD.sub t) hlt (by omega) hr
    refine ⟨T, hT, k, hk, ?_, he, ?_⟩
    · intro n hn a ha hpos
      have clip : ∀ ψ : V →ₗ[ℝ] ℝ, (∀ s', (∀ b ∈ G.Fr s', 0 ≤ ψ b) ∨ (∀ b ∈ G.Fr s', ψ b ≤ 0)) →
          ψ r ≤ 0 → (∀ b ∈ D t, ψ b ≤ 0) → ψ a ≤ 0 := by
        intro ψ hψ hψr hψα
        have := hu _ (clip_slack ψ fun s' _ _ => hψ s')
        have hz : ∑ α ∈ D t, G.B (G.c (G.X α)) r * max 0 (ψ α) = 0 := by
          refine Finset.sum_eq_zero fun α hα => ?_
          rw [max_eq_left (hψα α hα), mul_zero]
        rw [hz, max_eq_left hψr, zero_add] at this
        have h0 := sum_mul_eq_zero (g := fun _ a => max 0 (ψ a)) hk (fun _ _ _ _ => le_max_left _ _) this n hn a ha hpos
        exact max_eq_left_iff.mp h0
      have clip0 : ∀ ψ : V →ₗ[ℝ] ℝ, (∀ s', (∀ b ∈ G.Fr s', 0 ≤ ψ b) ∨ (∀ b ∈ G.Fr s', ψ b ≤ 0)) →
          ψ r = 0 → (∀ b ∈ D t, ψ b = 0) → ψ a = 0 := by
        intro ψ hψ hψr hψα
        have e1 := clip ψ hψ hψr.le (fun α hα => (hψα α hα).le)
        have e2 := clip (-ψ) (fun s' => neg_lev (hψ s')) (by rw [LinearMap.neg_apply, hψr, neg_zero])
          (fun α hα => by rw [LinearMap.neg_apply, hψα α hα, neg_zero])
        rw [LinearMap.neg_apply] at e2; linarith
      refine ⟨fun s' hs1 hs2 a' ha' => ?_, fun s' hs1 hs2 a' ha' => ?_, fun s' hs1 hs2 b' hb' => ?_, fun s' hs1 hs2 b' hb' => ?_⟩
      · refine clip0 (G.B (G.X a')) (lev_sgn (hC.sub _ ha')) ?_ (fun b hb => hl.two hC ha' hb (by omega) (by omega))
        rcases lt_or_ge s' (t + L - G.h - 1) with h3 | h3
        · exact hadm.c0 s' (by omega) h3 a' ha'
        · obtain ⟨a0, ha0, rfl⟩ := hC.deck' (s' - L) a' (by rwa [sub_add_cancel])
          have e1 := hadm.c1 (s' - L) (by omega) (by omega) a0 ha0
          have hr' : -r ∈ G.Fr (s - G.h) := G.neg_mem.mp (by rwa [sub_add_cancel])
          have e2 := G.cwt_nonneg (hC.sub _ ha0) (by omega) (by omega) hr'
          rw [map_neg] at e2
          rw [Xdeck, show G.B (G.c (G.X a0)) r = 0 by linarith, mul_zero]
      · rcases eq_or_lt_of_le (show s' ≤ t by omega) with rfl | h3
        · exact G.cwt_nonneg (hC.sub _ ha') (by omega) (by omega) (hT n ha)
        · have := clip (-G.B (G.c (G.X a'))) (fun s'' => neg_lev (lev_cX (hC.sub _ ha') s''))
            (by rw [LinearMap.neg_apply]; linarith [hadm.c1 s' (by omega) h3 a' ha'])
            (fun b hb => by
              rw [LinearMap.neg_apply]; linarith [G.cwt_nonneg (hC.sub _ ha') h3 (by omega) (hD.sub _ hb)])
          rw [LinearMap.neg_apply] at this; linarith
      · rcases eq_or_lt_of_le (show s' ≤ t + L by omega) with rfl | hs3
        · obtain ⟨b, hb, rfl⟩ := hD.deck' _ _ hb'
          have e1 : ∑ n ∈ range G.h, ∑ a ∈ T n, k n a * G.B (G.c (G.X b)) a = 0 := by
            have := cX_pd (fun t => hD.sub t) (hD.sub _ hb) r
            rw [ite_eq_left hb, he, map_sum] at this
            simpa only [map_sum, map_smul, smul_eq_mul] using this
          have := sum_mul_eq_zero (g := fun _ a => G.B (G.c (G.X b)) a) hk (fun n hn a ha =>
            G.cwt_nonneg (hD.sub _ hb) (by omega) (by omega) (hT n ha)) e1.le n hn a ha hpos
          rw [Xdeck, this, mul_zero]
        · exact clip0 (G.B (G.X b')) (lev_sgn (hD.sub _ hb')) (hadm.d0 s' (by omega) hs3 b' hb')
            (fun β hβ => hD.van _ _ _ _ hβ hb' (by omega) hs3)
      · have hr0 : 0 ≤ G.B (G.X b') r := by
          rcases lt_or_ge s' (t + G.h + 2) with h3 | h3
          · exact hadm.d1 s' (by omega) h3 b' hb'
          · exact (hadm.d0 s' h3 (by omega) b' hb').ge
        have := clip (-G.B (G.X b')) (fun s'' => neg_lev (lev_sgn (hD.sub _ hb') s''))
          (by rw [LinearMap.neg_apply]; linarith)
          (fun β hβ => by rw [LinearMap.neg_apply, hD.van _ _ _ _ hβ hb' (by omega) (by omega), neg_zero])
        rw [LinearMap.neg_apply] at this; linarith
    · refine (hu f hf).trans (le_of_eq ?_)
      rw [Finset.sum_eq_zero, add_zero]
      intro α hα
      rw [hf0 _ (hD.sub _ hα), mul_zero]

end MGAL

open Finset

namespace MGAL

open SGAL SGAL.Gal

set_option linter.unusedSectionVars false

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {G : Gal V}

/-- Finite nonnegative combinations of admissible positive roots placed at integer times, with their total cost. -/
inductive TG (G : Gal V) (L : ℤ) (C D : ℤ → Finset V) (f : ℤ → ℤ → V → ℝ) : (ℤ → V) → ℝ → Prop
  | zero : TG G L C D f 0 0
  | add (x y : ℤ → V) (w w' : ℝ) : TG G L C D f x w → TG G L C D f y w' → TG G L C D f (x + y) (w + w')
  | mono (x : ℤ → V) (w w' : ℝ) : TG G L C D f x w → w ≤ w' → TG G L C D f x w'
  | sgl (t s : ℤ) (r : V) (k : ℝ) : 0 ≤ k → t ≤ s → s < t + G.h → r ∈ G.Fr s → Adm G L C D t r →
      TG G L C D f (Pi.single t (k • r)) (k * f t s r)

variable {L : ℤ} {ε : ℝ} {C D : ℤ → Finset V} {f f1 f2 : ℤ → ℤ → V → ℝ}

theorem TG.sum {ι : Type*} (S : Finset ι) (x : ι → ℤ → V) (w : ι → ℝ) (h : ∀ i ∈ S, TG G L C D f (x i) (w i)) :
    TG G L C D f (∑ i ∈ S, x i) (∑ i ∈ S, w i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using TG.zero
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact TG.add _ _ _ _ (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem TG.smul {x : ℤ → V} {w : ℝ} (hx : TG G L C D f x w) {s : ℝ} (hs : 0 ≤ s) : TG G L C D f (s • x) (s * w) := by
  induction hx with
  | zero => rw [smul_zero, mul_zero]; exact TG.zero
  | add x y w w' _ _ h1 h2 => rw [smul_add, mul_add]; exact TG.add _ _ _ _ h1 h2
  | mono x w w' _ h ih => exact TG.mono _ _ _ ih (mul_le_mul_of_nonneg_left h hs)
  | sgl t s' r k hk h1 h2 hr ha =>
    rw [← Pi.single_smul, smul_smul, ← mul_assoc]
    exact TG.sgl t s' r _ (mul_nonneg hs hk) h1 h2 hr ha

theorem Pieces.toTG {t : ℤ} {x : V} {w : ℝ} (hx : Pieces G L C D (f t) t x w) {k : ℝ} (hk : 0 ≤ k) :
    TG G L C D f (Pi.single t (k • x)) (k * w) := by
  obtain ⟨T, hT, l, hl, ha, rfl, hw⟩ := hx
  refine TG.mono _ _ _ ?_ (mul_le_mul_of_nonneg_left hw hk)
  have e : (Pi.single t (k • ∑ n ∈ range G.h, ∑ a ∈ T n, l n a • a) : ℤ → V)
      = k • ∑ n ∈ range G.h, ∑ a ∈ T n, Pi.single t (l n a • a) := by
    rw [Pi.single_smul]
    congr 1
    ext s
    simp only [Finset.sum_apply]
    by_cases h : s = t
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  rw [e]
  refine TG.smul ?_ hk
  refine TG.sum _ _ _ fun n hn => TG.sum _ _ _ fun a haT => ?_
  rw [mem_range] at hn
  rcases eq_or_lt_of_le (hl n a) with h0 | hpos
  · rw [← h0, zero_smul, zero_mul, Pi.single_zero]; exact TG.zero
  · exact TG.sgl t (t + n) a _ hpos.le (by omega) (by omega) (hT n haT) (ha n hn a haT hpos)

theorem TG.conv {K : ℝ} (hK : 0 ≤ K) (e : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → f1 t s a ≤ K * f t s a) {x : ℤ → V} {w : ℝ}
    (hx : TG G L C D f x w) : TG G L C D f1 x (K * w) := by
  induction hx with
  | zero => rw [mul_zero]; exact TG.zero
  | add x y w w' _ _ h1 h2 => rw [mul_add]; exact TG.add _ _ _ _ h1 h2
  | mono x w w' _ h ih => exact TG.mono _ _ _ ih (mul_le_mul_of_nonneg_left h hK)
  | sgl t s r l hl h1 h2 hr ha =>
    refine TG.mono _ _ _ (TG.sgl t s r l hl h1 h2 hr ha) ?_
    have := mul_le_mul_of_nonneg_left (e t s r hr h1 h2) hl
    linarith

theorem TG.bound {δ : ℝ} (hδ : 0 < δ) (lo : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → δ ≤ f t s a)
    {ψ : V →ₗ[ℝ] ℝ} {K : ℝ} (hK : ∀ s, ∀ a ∈ G.Fr s, |ψ a| ≤ K) (hK0 : 0 ≤ K)
    {x : ℤ → V} {w : ℝ} (hx : TG G L C D f x w) (t : ℤ) : |ψ (x t)| ≤ K / δ * w := by
  induction hx with
  | zero => simp
  | add x y w w' _ _ h1 h2 =>
    rw [Pi.add_apply, map_add, mul_add]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
  | mono x w w' _ h ih => exact ih.trans (mul_le_mul_of_nonneg_left h (div_nonneg hK0 hδ.le))
  | sgl t' s r k hk h1 h2 hr ha =>
    have hf := lo t' s r hr h1 h2
    by_cases h : t = t'
    · subst h
      rw [Pi.single_eq_same, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hk]
      calc k * |ψ r| ≤ k * K := mul_le_mul_of_nonneg_left (hK s r hr) hk
        _ = K / δ * (k * δ) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hk) (div_nonneg hK0 hδ.le)
    · rw [Pi.single_eq_of_ne h, map_zero, abs_zero]
      exact mul_nonneg (div_nonneg hK0 hδ.le) (mul_nonneg hk (hδ.le.trans hf))

/-- The standing data of a linked pair. -/
structure Dat (G : Gal V) (L : ℤ) (ε : ℝ) (C D : ℤ → Finset V) : Prop where
  cov : Cov G
  hε : ε ≠ 0
  hL : 2 * (G.h : ℤ) + 2 ≤ L
  hC : MClu G L ε C
  hD : MClu G L ε D
  hl : Lnk G L C D

variable (H : Dat G L ε C D)

include H

/-- `α + k A` and the costs -/
theorem stepA {α k m : ℝ} (hα : 0 ≤ α) (hk : 0 ≤ k) (hm : 0 ≤ m) (sl : ∀ t, G.Slack t (f2 t))
    (hi0 : ∀ t a, a ∈ G.Fr (t + G.h) → f2 t (t + G.h) a = 0)
    (e : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → α * f2 t s a + k * f2 (t - 1) s a ≤ m * f1 t s a) {x : ℤ → V} {w : ℝ}
    (hx : TG G L C D f1 x w) : TG G L C D f2 (α • x + k • G.opA C x) (m * w) := by
  induction hx with
  | zero => rw [map_zero, smul_zero, smul_zero, add_zero, mul_zero]; exact TG.zero
  | add x y w w' _ _ h1 h2 =>
    rw [mul_add, map_add, smul_add, smul_add, add_add_add_comm]; exact TG.add _ _ _ _ h1 h2
  | mono x w w' _ h ih => exact TG.mono _ _ _ ih (mul_le_mul_of_nonneg_left h hm)
  | sgl t s r l hl h1 h2 hr ha =>
    have hA : TG G L C D f2 (G.opA C (Pi.single t (l • r))) (l * f2 (t - 1) s r) := by
      rw [opA_single, map_smul]
      rcases step_back H.cov H.hε H.hL H.hC H.hD H.hl (sl (t - 1)) (hi0 (t - 1)) (s := s) (r := r) (by omega) (by omega) hr
        (by rwa [sub_add_cancel]) with ⟨rfl, h0⟩ | ⟨h3, hp⟩
      · rw [h0, smul_zero, Pi.single_zero, hi0 _ _ hr, mul_zero]; exact TG.zero
      · exact hp.toTG hl
    refine TG.mono _ _ _ (TG.add _ _ _ _ ((TG.sgl t s r l hl h1 h2 hr ha).smul hα) (hA.smul hk)) ?_
    have := mul_le_mul_of_nonneg_left (e t s r hr h1 h2) hl
    linarith

/-- `α + k B` and the costs -/
theorem stepB {α k m : ℝ} (hα : 0 ≤ α) (hk : 0 ≤ k) (hm : 0 ≤ m) (sl : ∀ t, G.Slack t (f2 t))
    (lo0 : ∀ t a, a ∈ G.Fr t → f2 (t + 1) t a = 0)
    (e : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → α * f2 t s a + k * f2 (t + 1) s a ≤ m * f1 t s a) {x : ℤ → V} {w : ℝ}
    (hx : TG G L C D f1 x w) : TG G L C D f2 (α • x + k • G.opB D x) (m * w) := by
  induction hx with
  | zero => rw [map_zero, smul_zero, smul_zero, add_zero, mul_zero]; exact TG.zero
  | add x y w w' _ _ h1 h2 =>
    rw [mul_add, map_add, smul_add, smul_add, add_add_add_comm]; exact TG.add _ _ _ _ h1 h2
  | mono x w w' _ h ih => exact TG.mono _ _ _ ih (mul_le_mul_of_nonneg_left h hm)
  | sgl t s r l hl h1 h2 hr ha =>
    have hB : TG G L C D f2 (G.opB D (Pi.single t (l • r))) (l * f2 (t + 1) s r) := by
      rw [opB_single, map_smul]
      rcases step_forw H.cov H.hε H.hL H.hC H.hD H.hl (sl (t + 1)) (lo0 t) h1 h2 hr ha with ⟨rfl, h0⟩ | ⟨h3, hp⟩
      · rw [h0, smul_zero, Pi.single_zero, lo0 _ _ hr, mul_zero]; exact TG.zero
      · exact hp.toTG hl
    refine TG.mono _ _ _ (TG.add _ _ _ _ ((TG.sgl t s r l hl h1 h2 hr ha).smul hα) (hB.smul hk)) ?_
    have := mul_le_mul_of_nonneg_left (e t s r hr h1 h2) hl
    linarith

/-- The zero coordinates of the cone. -/
theorem TG.van {x : ℤ → V} {w : ℝ} (hx : TG G L C D f x w) (t : ℤ) {b : V} (hb : b ∈ D (t - 1)) :
    G.B (G.c (G.X b)) (x t) = 0 := by
  have h2h := G.two_le
  have hL := H.hL
  induction hx with
  | zero => simp
  | add x y w w' _ _ h1 h2 => rw [Pi.add_apply, map_add, h1, h2, add_zero]
  | mono x w w' _ h ih => exact ih
  | sgl t' s r k hk h1 h2 hr ha =>
    by_cases h : t = t'
    · subst h
      have e1 := ha.d0 (t - 1 + L) (by omega) (by omega) _ (H.hD.deck _ _ hb)
      rw [Xdeck] at e1
      rw [Pi.single_eq_same, map_smul, (mul_eq_zero.mp e1).resolve_left H.hε, smul_zero]
    · rw [Pi.single_eq_of_ne h, map_zero]

theorem tg_seed {t : ℤ} {b : V} (hb : b ∈ Ed C D t) : TG G L C D f (Pi.single t b) (f t t b) := by
  rw [mem_Ed] at hb
  have := TG.sgl (f := f) t t b 1 zero_le_one le_rfl (by have := G.two_le; omega) (H.hD.sub _ hb.1)
    (adm_seed H.hL H.hC H.hD H.hl hb.1 hb.2)
  rwa [one_smul, one_mul] at this

/-- The backwards projections of `h` steps annihilate a letter of `D` outside `C`. -/
theorem Qb_van {τ : ℤ} {b : V} (hb : b ∈ D τ) (hbC : b ∉ C τ) : ∀ j : ℕ, j ≤ G.h →
    ∀ s : ℤ, τ - j ≤ s → s ≤ τ + L - G.h - 1 → ∀ a ∈ C s, G.B (G.X a) (G.Qb C j (τ - j) b) = 0 := by
  classical
  have hL := H.hL
  have hC := H.hC
  intro j
  induction j with
  | zero =>
    intro _ s h1 h2 a ha
    push_cast at h1
    rw [sub_zero] at h1
    change G.B (G.X a) b = 0
    rcases eq_or_lt_of_le h1 with rfl | h3
    · exact G.wt_orth (hC.sub _ ha) (H.hD.sub _ hb) (fun e => hbC (e ▸ ha))
    · exact H.hl.two hC ha hb h3 h2
  | succ j ih =>
    intro hj s h1 h2 a ha
    push_cast at h1
    rw [Qb, LinearMap.comp_apply, show τ - ((j + 1 : ℕ) : ℤ) + 1 = τ - j by push_cast; ring]
    set t := τ - ((j + 1 : ℕ) : ℤ) with ht
    have ht' : t = τ - j - 1 := by rw [ht]; push_cast; ring
    rcases eq_or_lt_of_le (show t ≤ s by omega) with h3 | h3
    · subst h3; rw [X_pc (fun t => hC.sub t) (hC.sub _ ha), ite_eq_left ha]
    · rw [pc_apply, map_sub, ih (by omega) s (by omega) h2 a ha, map_sum, Finset.sum_eq_zero, sub_zero]
      intro α hα
      rw [map_smul, hC.van _ _ _ _ hα ha h3 (by omega), smul_zero]

theorem Qb_nil {t : ℤ} {b : V} (hb : b ∈ D (t + G.h)) (hbC : b ∉ C (t + G.h)) : G.Qb C G.h t b = 0 := by
  refine H.hC.span t _ fun s h1 h2 a ha => ?_
  have := Qb_van H hb hbC G.h le_rfl s (by omega) (by omega) a ha
  rwa [add_sub_cancel_right] at this

/-- The weights `0, 1, M + k, M (M + k) - s, ...`. -/
def wt (M s k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => M + k
  | j + 3 => M * wt M s k (j + 2) - s * wt M s k (j + 1)

omit H in
theorem wt_rec (M s k : ℝ) (j : ℕ) : wt M s k (j + 3) = M * wt M s k (j + 2) - s * wt M s k (j + 1) := rfl

/-- The sums of the backwards trajectories of the seeds. -/
noncomputable def Sw (G : Gal V) (C D : ℤ → Finset V) (q : ℤ → V → ℝ) (w : ℕ → ℝ) (k : ℕ) (t : ℤ) : V :=
  ∑ j ∈ range G.h, ∑ b ∈ Ed C D (t + j), (q (t + j) b * w (j + k)) • G.Qb C j t b

/-- the seeds at one time -/
noncomputable def sd (C D : ℤ → Finset V) (q : ℤ → V → ℝ) (t : ℤ) : V := ∑ b ∈ Ed C D t, q t b • b

theorem Sw_nil (q : ℤ → V → ℝ) (w : ℕ → ℝ) (k : ℕ) (t : ℤ) :
    ∑ b ∈ Ed C D (t + G.h), (q (t + G.h) b * w (G.h + k)) • G.Qb C G.h t b = 0 := by
  refine Finset.sum_eq_zero fun b hb => ?_
  rw [mem_Ed] at hb
  rw [Qb_nil H hb.1 hb.2, smul_zero]

omit H in
theorem pc_Sw (q : ℤ → V → ℝ) (w : ℕ → ℝ) (k : ℕ) (t : ℤ) :
    G.pc C t (Sw G C D q w k (t + 1)) = ∑ j ∈ range G.h, ∑ b ∈ Ed C D (t + ((j + 1 : ℕ) : ℤ)),
      (q (t + ((j + 1 : ℕ) : ℤ)) b * w (j + k)) • G.Qb C (j + 1) t b := by
  simp only [Sw, map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show t + 1 + (j : ℤ) = t + ((j + 1 : ℕ) : ℤ) by push_cast; ring]
  rfl

theorem pc_Sw_one (q : ℤ → V → ℝ) (w : ℕ → ℝ) (hw0 : w 0 = 0) (t : ℤ) :
    G.pc C t (Sw G C D q w 1 (t + 1)) = Sw G C D q w 0 t := by
  rw [pc_Sw]
  have := sum_shift (fun j => ∑ b ∈ Ed C D (t + j), (q (t + j) b * w (j + 0)) • G.Qb C j t b) G.h (Sw_nil H q w 0 t)
  have h0 : ∑ b ∈ Ed C D (t + ((0 : ℕ) : ℤ)), (q (t + ((0 : ℕ) : ℤ)) b * w (0 + 0)) • G.Qb C 0 t b = 0 :=
    Finset.sum_eq_zero fun b _ => by simp [hw0]
  rw [h0, add_zero] at this
  exact this.symm

omit H in
theorem sd_zero (q : ℤ → V → ℝ) (w : ℕ → ℝ) (k : ℕ) (t : ℤ) :
    ∑ b ∈ Ed C D (t + ((0 : ℕ) : ℤ)), (q (t + ((0 : ℕ) : ℤ)) b * w (0 + k)) • G.Qb C 0 t b = w k • sd C D q t := by
  rw [show t + ((0 : ℕ) : ℤ) = t by simp, sd, Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ => by simp [Qb, smul_smul, mul_comm]

theorem Sw_one (q : ℤ → V → ℝ) (w : ℕ → ℝ) (hw1 : w 1 = 1) (t : ℤ) :
    Sw G C D q w 1 t = G.pc C t (Sw G C D q w 2 (t + 1)) + sd C D q t := by
  rw [pc_Sw]
  have := sum_shift (fun j => ∑ b ∈ Ed C D (t + j), (q (t + j) b * w (j + 1)) • G.Qb C j t b) G.h (Sw_nil H q w 1 t)
  rw [Sw, this, sd_zero, hw1, one_smul]

omit H in
theorem Sw_rec (q : ℤ → V → ℝ) (M s k : ℝ) (t : ℤ) :
    Sw G C D q (wt M s k) 2 t = M • Sw G C D q (wt M s k) 1 t + k • sd C D q t - s • Sw G C D q (wt M s k) 0 t := by
  have hh : 0 < G.h := by have := G.two_le; omega
  have e : k • sd C D q t = ∑ j ∈ range G.h, ∑ b ∈ Ed C D (t + j), (q (t + j) b * (if j = 0 then k else 0)) • G.Qb C j t b := by
    rw [Finset.sum_eq_single 0]
    · have := sd_zero (G := G) (C := C) (D := D) q (fun _ => k) 0 t
      simp only [ite_true]; exact this.symm
    · intro j _ hj; exact Finset.sum_eq_zero fun b _ => by rw [ite_eq_right hj, mul_zero, zero_smul]
    · intro h; exact absurd (mem_range.mpr hh) h
  rw [e]
  simp only [Sw, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, smul_smul, ← sub_smul, ← add_smul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rcases j with _ | j
  · simp [wt]; ring
  · rw [ite_eq_right (Nat.succ_ne_zero j), show j + 1 + 2 = j + 3 by ring, wt_rec, show j + 1 + 1 = j + 2 by ring, add_zero]; ring

/-- `B A` is the identity on the cone, away from the letters of `C` outside `D`. -/
theorem pd_pc {t : ℤ} {y : V} (h1 : ∀ b ∈ D t, G.B (G.c (G.X b)) y = 0)
    (h2 : ∀ a ∈ C t, a ∉ D t → G.B (G.X a) y = 0) : G.pd D t (G.pc C t y) = y := by
  classical
  have hC := H.hC
  have hD := H.hD
  rw [pd_apply]
  have e1 : ∑ b ∈ D t, G.B (G.c (G.X b)) (G.pc C t y) • b
      = ∑ b ∈ (D t).filter (· ∈ C t), G.B (G.X b) y • b := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [pc_apply, map_sub, h1 b hb, cX_sum (hC.sub t) (hD.sub _ hb)]
    split_ifs <;> simp
  have e2 : ∑ a ∈ C t, G.B (G.X a) y • a = ∑ a ∈ (C t).filter (· ∈ D t), G.B (G.X a) y • a := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha => ?_
    split_ifs with h
    · rfl
    · rw [h2 a ha h, zero_smul]
  have e3 : (D t).filter (· ∈ C t) = (C t).filter (· ∈ D t) := by
    ext x; simp [and_comm]
  rw [e1, pc_apply, e2, e3]; abel

theorem pd_mem {t : ℤ} {b : V} (hb : b ∈ D t) : G.pd D t b = 0 := by
  classical
  have hD := H.hD
  rw [pd_apply, Finset.sum_eq_single b]
  · rw [G.euler', G.wt_self (hD.sub _ hb)]; module
  · intro b' hb' hne
    rw [G.euler', G.wt_orth (hD.sub _ hb) (hD.sub _ hb') hne.symm, neg_zero, zero_smul]
  · intro h; exact absurd hb h

theorem pd_sd (q : ℤ → V → ℝ) (t : ℤ) : G.pd D t (sd C D q t) = 0 := by
  rw [sd, map_sum]
  exact Finset.sum_eq_zero fun b hb => by rw [map_smul, pd_mem H (mem_Ed.mp hb).1, smul_zero]

theorem opA_pow {m0 δ Δ : ℝ} (hc : Cost G f m0 δ Δ) {x : ℤ → V} {w : ℝ} (hx : TG G L C D f x w) (r : ℕ) :
    TG G L C D f (((G.opA C : Module.End ℝ (ℤ → V)) ^ r) x) (m0 ^ r * w) := by
  induction r with
  | zero => simpa using hx
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply]
    have := stepA H (α := 0) (k := 1) le_rfl zero_le_one hc.m0_nonneg hc.slack hc.hi0 (fun t s a h1 h2 h3 => by
      have e1 := hc.step t s a h1 h2 h3
      have e2 : 0 ≤ f (t + 1) s a := by
        rcases eq_or_lt_of_le h2 with rfl | h4
        · exact (hc.lo0 _ _ h1).ge
        · exact hc.δpos.le.trans (hc.lo _ _ _ h1 (by omega) (by omega))
      linarith) ih
    rwa [zero_smul, zero_add, one_smul, ← mul_assoc, ← pow_succ'] at this

theorem Sw_van {m0 δ Δ : ℝ} (hc : Cost G f m0 δ Δ) (q : ℤ → V → ℝ) (w : ℕ → ℝ) (k : ℕ) (t : ℤ) {b : V} (hb : b ∈ D (t - 1)) :
    G.B (G.c (G.X b)) (Sw G C D q w k t) = 0 := by
  rw [Sw, map_sum, Finset.sum_eq_zero]
  intro j _
  rw [map_sum, Finset.sum_eq_zero]
  intro b' hb'
  have h1 := (opA_pow H hc (tg_seed (f := f) H hb') j).van H t hb
  rw [opA_pow_single, add_sub_cancel_right, Pi.single_eq_same] at h1
  rw [map_smul, h1, smul_zero]

/-- the equation `B S₁ = S₂` -/
theorem pd_Sw {m0 δ Δ : ℝ} (hc : Cost G f m0 δ Δ) (q : ℤ → V → ℝ) (w : ℕ → ℝ) (hw1 : w 1 = 1)
    (hK : ∀ t, ∀ a ∈ C t, a ∉ D t → G.B (G.X a) (Sw G C D q w 2 (t + 1)) = 0) (t : ℤ) :
    G.pd D t (Sw G C D q w 1 t) = Sw G C D q w 2 (t + 1) := by
  rw [Sw_one H q w hw1, map_add, pd_sd H, add_zero]
  exact pd_pc H (fun b hb => Sw_van H hc q w 2 (t + 1) (by rwa [add_sub_cancel_right])) (hK t)

/-- the operator `s A + B + k A B` -/
noncomputable def opT (G : Gal V) (C D : ℤ → Finset V) (s k : ℝ) : Module.End ℝ (ℤ → V) :=
  s • G.opA C + G.opB D + k • (G.opA C ∘ₗ G.opB D)

omit H in
theorem opT_apply (s k : ℝ) (x : ℤ → V) (t : ℤ) :
    opT G C D s k x t = s • G.pc C t (x (t + 1)) + G.pd D (t - 1) (x (t - 1)) + k • G.pc C t (G.pd D t (x t)) := by
  simp only [opT, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, LinearMap.comp_apply, opA_apply, opB_apply,
    add_sub_cancel_right]

/-- THE EIGENVECTOR. -/
theorem eigen {m0 δ Δ : ℝ} (hc : Cost G f m0 δ Δ) (q : ℤ → V → ℝ) (M s k : ℝ)
    (hK : ∀ t, ∀ a ∈ C t, a ∉ D t → G.B (G.X a) (Sw G C D q (wt M s k) 2 (t + 1)) = 0) :
    opT G C D s k (Sw G C D q (wt M s k) 1) = (M + k) • Sw G C D q (wt M s k) 1 := by
  ext t
  have e1 := pd_Sw H hc q (wt M s k) rfl hK t
  have e2 := pd_Sw H hc q (wt M s k) rfl hK (t - 1)
  rw [sub_add_cancel] at e2
  have e3 := Sw_one H q (wt M s k) rfl t
  rw [opT_apply, e1, e2, pc_Sw_one H q _ rfl, Sw_rec, Pi.smul_apply, add_smul]
  have e4 : k • Sw G C D q (wt M s k) 1 t = k • G.pc C t (Sw G C D q (wt M s k) 2 (t + 1)) + k • sd C D q t := by
    rw [← smul_add, ← e3]
  rw [e4]; abel

/-- A zero eigenvector forces the kernel vector to vanish outside `C`. -/
theorem q_zero {m0 δ Δ : ℝ} (hc : Cost G f m0 δ Δ) (q : ℤ → V → ℝ) (w : ℕ → ℝ) (hw1 : w 1 = 1)
    (hK : ∀ t, ∀ a ∈ C t, a ∉ D t → G.B (G.X a) (Sw G C D q w 2 (t + 1)) = 0) (hv : Sw G C D q w 1 = 0) :
    ∀ t, ∀ b ∈ Ed C D t, q t b = 0 := by
  classical
  intro t b hb
  have h2 := pd_Sw H hc q w hw1 hK t
  rw [hv, Pi.zero_apply, map_zero] at h2
  have h1 := Sw_one H q w hw1 t
  rw [hv, Pi.zero_apply, ← h2, map_zero, zero_add] at h1
  have hsub : Ed C D t ⊆ G.Fr t := fun x hx => H.hD.sub _ (mem_Ed.mp hx).1
  have h3 := X_sum hsub (hsub hb) (q t)
  rw [show ∑ b ∈ Ed C D t, q t b • b = 0 from h1.symm, map_zero, ite_eq_left hb] at h3
  exact h3.symm

omit H in
theorem loc_pow (T : Module.End ℝ (ℤ → V)) (hT : ∀ (t : ℤ) (x y : ℤ → V), (∀ u, t - 1 ≤ u → u ≤ t + 1 → x u = y u) → T x t = T y t) :
    ∀ (r : ℕ) (t : ℤ) (x y : ℤ → V), (∀ u, t - r ≤ u → u ≤ t + r → x u = y u) → (T ^ r) x t = (T ^ r) y t := by
  intro r
  induction r with
  | zero => intro t x y h; simpa using h t (by simp) (by simp)
  | succ r ih =>
    intro t x y h
    push_cast at h
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    exact hT t _ _ fun u h1 h2 => ih u x y fun v h3 h4 => h v (by omega) (by omega)

/-- THE SPECTRAL BOUND in general form. -/
theorem grow (T : Module.End ℝ (ℤ → V)) (hT : ∀ (t : ℤ) (x y : ℤ → V), (∀ u, t - 1 ≤ u → u ≤ t + 1 → x u = y u) → T x t = T y t)
    {δ m0 μ K : ℝ} (hd : 0 < δ) (lo : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → δ ≤ f t s a) (hm0 : 0 ≤ m0) (hm : m0 < μ)
    (hcon : ∀ x w, TG G L C D f x w → TG G L C D f (T x) (m0 * w)) (hK0 : 0 ≤ K)
    (hsd : ∀ j < G.h, ∀ τ, ∀ b ∈ Ed C D τ, TG G L C D f (((G.opA C : Module.End ℝ (ℤ → V)) ^ j) (Pi.single τ b)) K)
    (Φ : Finset V) (hΦ : ∀ t, G.Fr t ⊆ Φ) (q : ℤ → V → ℝ) (Kq : ℝ) (hq : ∀ t b, |q t b| ≤ Kq) (g : ℕ → ℝ)
    (hM : T (Sw G C D q g 1) = μ • Sw G C D q g 1) : Sw G C D q g 1 = 0 := by
  classical
  have hKq : 0 ≤ Kq := (abs_nonneg _).trans (hq 0 0)
  have hconr : ∀ (r : ℕ) x w, TG G L C D f x w → TG G L C D f ((T ^ r) x) (m0 ^ r * w) := by
    intro r
    induction r with
    | zero => intro x w hx; simpa using hx
    | succ r ih => intro x w hx; rw [pow_succ', Module.End.mul_apply, pow_succ', mul_assoc]; exact hcon _ _ (ih x w hx)
  have key : ∀ (ψ : V →ₗ[ℝ] ℝ) (t0 : ℤ), ψ (Sw G C D q g 1 t0) = 0 := by
    intro ψ t0
    set Kψ : ℝ := ∑ a ∈ Φ, |ψ a| with hKψ
    have hKψ0 : 0 ≤ Kψ := Finset.sum_nonneg fun a _ => abs_nonneg _
    have hKb : ∀ s, ∀ a ∈ G.Fr s, |ψ a| ≤ Kψ := fun s a ha =>
      Finset.single_le_sum (f := fun a => |ψ a|) (fun a _ => abs_nonneg _) (hΦ s ha)
    set W0 : ℝ := ∑ b ∈ Φ, ∑ j ∈ range G.h, Kq * |g (j + 1)| * (Kψ / δ * K) with hW0
    refine abs_eq_zero.mp (growth_zero (K := W0) (G.h + 1) hm0 hm (abs_nonneg _) fun r => ?_)
    let I : Finset ℤ := Finset.Ico (t0 - r) (t0 + r + G.h + 1)
    let term (τ : ℤ) (b : V) (j : ℕ) : ℤ → V :=
      (q τ b * g (j + 1)) • ((G.opA C : Module.End ℝ (ℤ → V)) ^ j) (Pi.single τ b)
    let y : ℤ → V := ∑ τ ∈ I, ∑ b ∈ Ed C D τ, ∑ j ∈ range G.h, term τ b j
    have hy : ∀ u, t0 - r ≤ u → u ≤ t0 + r → Sw G C D q g 1 u = y u := by
      intro u h1 h2
      simp only [y, Finset.sum_apply]
      have : ∀ τ ∈ I, ∑ b ∈ Ed C D τ, ∑ j ∈ range G.h, term τ b j u
          = ∑ j ∈ range G.h, if τ = u + j then
              ∑ b ∈ Ed C D (u + j), (q (u + j) b * g (j + 1)) • G.Qb C j u b else 0 := by
        intro τ _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with h
        · subst h
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [term, Pi.smul_apply, opA_pow_single]
          rw [add_sub_cancel_right, Pi.single_eq_same]
        · refine Finset.sum_eq_zero fun b _ => ?_
          simp only [term, Pi.smul_apply, opA_pow_single]
          rw [Pi.single_eq_of_ne (by omega), smul_zero]
      rw [Finset.sum_congr rfl this, Finset.sum_comm, Sw]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [Finset.sum_ite_eq' I (u + j), ite_eq_left]
      rw [Finset.mem_Ico]; omega
    have hloc := loc_pow T hT r t0 _ _ hy
    rw [pow_eigen hM, Pi.smul_apply] at hloc
    have hψ : |ψ (Sw G C D q g 1 t0)| * μ ^ r = |ψ ((T ^ r) y t0)| := by
      rw [← hloc, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (pow_nonneg (hm0.trans hm.le) r), mul_comm]
    rw [hψ]
    have hexp : (T ^ r) y t0 = ∑ τ ∈ I, ∑ b ∈ Ed C D τ, ∑ j ∈ range G.h,
        (q τ b * g (j + 1)) • ((T ^ r) (((G.opA C : Module.End ℝ (ℤ → V)) ^ j) (Pi.single τ b))) t0 := by
      simp only [y, term, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
    rw [hexp]
    simp only [map_sum, map_smul, smul_eq_mul]
    have hterm : ∀ τ ∈ I, |∑ b ∈ Ed C D τ, ∑ j ∈ range G.h, q τ b * g (j + 1) *
        ψ (((T ^ r) (((G.opA C : Module.End ℝ (ℤ → V)) ^ j) (Pi.single τ b))) t0)| ≤ W0 * m0 ^ r := by
      intro τ _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsub : Ed C D τ ⊆ Φ := fun x hx => hΦ τ (H.hD.sub _ (mem_Ed.mp hx).1)
      have hnn : ∀ b ∈ Φ, 0 ≤ ∑ j ∈ range G.h, Kq * |g (j + 1)| * (Kψ / δ * K) * m0 ^ r :=
        fun b _ => Finset.sum_nonneg fun j _ => by positivity
      calc _ ≤ ∑ b ∈ Ed C D τ, ∑ j ∈ range G.h, Kq * |g (j + 1)| * (Kψ / δ * K) * m0 ^ r := by
            refine Finset.sum_le_sum fun b hb => (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j hj => ?_)
            have h1 := (hconr r _ _ (hsd j (mem_range.mp hj) τ b hb)).bound hd lo hKb hKψ0 t0
            rw [abs_mul, abs_mul]
            calc |q τ b| * |g (j + 1)| * _ ≤ Kq * |g (j + 1)| * (Kψ / δ * (m0 ^ r * K)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (hq τ b) (abs_nonneg _)) h1 (abs_nonneg _)
                    (by positivity)
              _ = _ := by ring
        _ ≤ ∑ b ∈ Φ, ∑ j ∈ range G.h, Kq * |g (j + 1)| * (Kψ / δ * K) * m0 ^ r :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun b hb _ => hnn b hb
        _ = W0 * m0 ^ r := by simp only [hW0, Finset.sum_mul]
    calc _ ≤ ∑ τ ∈ I, W0 * m0 ^ r := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Int.card_Ico,
          show t0 + r + G.h + 1 - (t0 - r) = ((2 * r + (G.h + 1) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
        push_cast; ring
  funext t
  exact H.hC.span 0 _ fun s _ _ a _ => key (G.B (G.X a)) t

end MGAL

open Finset

namespace MGAL

open SGAL SGAL.Gal

set_option linter.unusedSectionVars false

variable {V : Type} [AddCommGroup V] [Module ℝ V] {G : Gal V}

variable {L : ℤ} {ε : ℝ} {C D : ℤ → Finset V} {f f0 f1 f2 : ℤ → ℤ → V → ℝ}

theorem TG.nonneg {δ : ℝ} (hδ : 0 < δ) (lo : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → δ ≤ f t s a) {x : ℤ → V} {w : ℝ}
    (hx : TG G L C D f x w) : 0 ≤ w := by
  induction hx with
  | zero => exact le_rfl
  | add x y w w' _ _ h1 h2 => exact add_nonneg h1 h2
  | mono x w w' _ h ih => exact ih.trans h
  | sgl t s r k hk h1 h2 hr ha => exact mul_nonneg hk (hδ.le.trans (lo t s r hr h1 h2))

variable (H : Dat G L ε C D)

include H

theorem seeds {m0 δ Δ Kc : ℝ} (hc : Cost G f0 m0 δ Δ) (hKc : 0 ≤ Kc)
    (e : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → f t s a ≤ Kc * f0 t s a) :
    ∀ j < G.h, ∀ τ, ∀ b ∈ Ed C D τ, TG G L C D f (((G.opA C : Module.End ℝ (ℤ → V)) ^ j) (Pi.single τ b))
      (Kc * ((∑ j ∈ range G.h, m0 ^ j) * |Δ|)) := by
  intro j hj τ b hb
  have h1 := (opA_pow H hc (tg_seed (f := f0) H hb) j).conv hKc e
  refine TG.mono _ _ _ h1 (mul_le_mul_of_nonneg_left ?_ hKc)
  have h2 : f0 τ τ b ≤ |Δ| := (hc.hi τ τ b (H.hD.sub _ (mem_Ed.mp hb).1) le_rfl
    (by have := G.two_le; omega)).trans (le_abs_self _)
  have h3 : m0 ^ j ≤ ∑ j ∈ range G.h, m0 ^ j :=
    Finset.single_le_sum (f := fun j => m0 ^ j) (fun i _ => pow_nonneg hc.m0_nonneg i) (mem_range.mpr hj)
  exact mul_le_mul h3 h2 (hc.δpos.le.trans (hc.lo τ τ b (H.hD.sub _ (mem_Ed.mp hb).1) le_rfl
    (by have := G.two_le; omega))) (Finset.sum_nonneg fun i _ => pow_nonneg hc.m0_nonneg i)

theorem fnn {m0 δ Δ : ℝ} (hc : Cost G f0 m0 δ Δ) : (∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → 0 ≤ f0 (t + 1) s a) ∧
    (∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → 0 ≤ f0 (t - 1) s a) := by
  constructor
  · intro t s a h1 h2 h3
    rcases eq_or_lt_of_le h2 with rfl | h4
    · exact (hc.lo0 _ _ h1).ge
    · exact hc.δpos.le.trans (hc.lo _ _ _ h1 (by omega) (by omega))
  · intro t s a h1 h2 h3
    rcases eq_or_lt_of_le (show s ≤ t - 1 + G.h by omega) with rfl | h4
    · exact (hc.hi0 _ _ h1).ge
    · exact hc.δpos.le.trans (hc.lo _ _ _ h1 (by omega) h4)

/-- the vanishing statement for a weight sequence -/
def Good (G : Gal V) (C D : ℤ → Finset V) (w : ℕ → ℝ) : Prop :=
  ∀ (q : ℤ → V → ℝ) (Kq : ℝ), (∀ t b, |q t b| ≤ Kq) →
    (∀ t, ∀ a ∈ C t, a ∉ D t → G.B (G.X a) (Sw G C D q w 2 (t + 1)) = 0) → ∀ t, ∀ b ∈ Ed C D t, q t b = 0

theorem good_one {m0 δ0 Δ0 k m δ K0 M : ℝ} (hc : Cost G f0 m0 δ0 Δ0) (h2 : FUSSK.Two G f0 f1 f2 k m δ K0)
    (hM : m < 1 + k * (M + k)) (Φ : Finset V) (hΦ : ∀ t, G.Fr t ⊆ Φ) : Good G C D (wt M 1 k) := by
  intro q Kq hq hK
  refine q_zero H hc q _ rfl hK ?_
  have he := eigen H hc q M 1 k hK
  have p1 : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → 0 ≤ f1 (t + 1) s a := by
    intro t s a h1 h3 h4
    rcases eq_or_lt_of_le h3 with rfl | h5
    · exact (h2.lo0 _ _ h1).ge
    · exact h2.hδ.le.trans (h2.lo _ _ _ h1 (by omega) (by omega))
  have lo2 : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → δ ≤ f2 t s a := by
    intro t s a h1 h3 h4
    have := h2.e2 t s a h1 h3 h4
    have := h2.lo t s a h1 h3 h4
    have := mul_nonneg h2.hk (p1 t s a h1 h3 h4)
    linarith
  have p2 : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → 0 ≤ f2 (t - 1) s a := by
    intro t s a h1 h3 h4
    rcases eq_or_lt_of_le (show s ≤ t - 1 + G.h by omega) with rfl | h5
    · exact (h2.hi0 _ _ h1).ge
    · exact h2.hδ.le.trans (lo2 _ _ _ h1 (by omega) h5)
  let T : Module.End ℝ (ℤ → V) := LinearMap.id + k • opT G C D 1 k
  have hT : ∀ x, T x = (1 : ℝ) • ((1 : ℝ) • x + k • G.opB D x) + k • G.opA C ((1 : ℝ) • x + k • G.opB D x) := by
    intro x
    simp only [T, opT, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_add, map_smul, one_smul,
      smul_add]
    abel
  refine grow H T ?_ (μ := 1 + k * (M + k)) h2.hδ lo2 h2.hm hM ?_ ?_ (seeds H hc (Kc := m * K0) (mul_nonneg h2.hm h2.hK) ?_) Φ hΦ q Kq hq _ ?_
  · intro t x y h
    simp only [T, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, opT_apply]
    rw [h t (by omega) (by omega), h (t + 1) (by omega) (by omega), h (t - 1) (by omega) (by omega)]
  · intro x w hx
    rw [hT]
    refine stepA H zero_le_one h2.hk h2.hm h2.sl2 h2.hi0 (fun t s a h1 h3 h4 => by rw [one_mul]; exact h2.e1 t s a h1 h3 h4) ?_
    have := stepB H zero_le_one h2.hk zero_le_one h2.sl1 h2.lo0
      (fun t s a h1 h3 h4 => by rw [one_mul, one_mul]; exact h2.e2 t s a h1 h3 h4) hx
    rwa [one_mul] at this
  · exact mul_nonneg (mul_nonneg h2.hm h2.hK) (mul_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg hc.m0_nonneg i) (abs_nonneg _))
  · intro t s a h1 h3 h4
    have e1 := h2.e1 t s a h1 h3 h4
    have e2 := mul_nonneg h2.hk (p2 t s a h1 h3 h4)
    have e3 := mul_le_mul_of_nonneg_left (h2.cmp t s a h1 h3 h4) h2.hm
    rw [mul_assoc]; linarith
  · simp only [T, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply]
    rw [he]; module

/-- Range II: large `M`, `0 ≤ s ≤ 1`. -/
theorem good_two {m0 δ0 Δ0 k s M : ℝ} (hc : Cost G f0 m0 δ0 Δ0) (hk : 0 ≤ k) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hM : 2 * m0 + k * m0 ^ 2 < M + k) (Φ : Finset V) (hΦ : ∀ t, G.Fr t ⊆ Φ) : Good G C D (wt M s k) := by
  intro q Kq hq hK
  refine q_zero H hc q _ rfl hK ?_
  have he := eigen H hc q M s k hK
  have hm := hc.m0_nonneg
  obtain ⟨n1, n2⟩ := fnn H hc
  have hA : ∀ x w, TG G L C D f0 x w → TG G L C D f0 (G.opA C x) (m0 * w) := by
    intro x w hx
    have := stepA H (α := 0) (k := 1) le_rfl zero_le_one hm hc.slack hc.hi0 (fun t s a h1 h2 h3 => by
      have := hc.step t s a h1 h2 h3; have := n1 t s a h1 h2 h3; linarith) hx
    rwa [zero_smul, zero_add, one_smul] at this
  have hB : ∀ x w, TG G L C D f0 x w → TG G L C D f0 (G.opB D x) (m0 * w) := by
    intro x w hx
    have := stepB H (α := 0) (k := 1) le_rfl zero_le_one hm hc.slack hc.lo0 (fun t s a h1 h2 h3 => by
      have := hc.step t s a h1 h2 h3; have := n2 t s a h1 h2 h3; linarith) hx
    rwa [zero_smul, zero_add, one_smul] at this
  refine grow H (opT G C D s k) ?_ (μ := M + k) (m0 := 2 * m0 + k * m0 ^ 2) hc.δpos hc.lo (by positivity) hM ?_ ?_
    (seeds H hc (Kc := 1) zero_le_one (fun t s a _ _ _ => by rw [one_mul])) Φ hΦ q Kq hq _ he
  · intro t x y h
    simp only [opT_apply]
    rw [h t (by omega) (by omega), h (t + 1) (by omega) (by omega), h (t - 1) (by omega) (by omega)]
  · intro x w hx
    have hw := hx.nonneg hc.δpos hc.lo
    have h1 := TG.add _ _ _ _ (TG.add _ _ _ _ ((hA x w hx).smul hs0) (hB x w hx)) ((hA _ _ (hB x w hx)).smul hk)
    refine TG.mono _ _ _ h1 ?_
    have : s * (m0 * w) ≤ m0 * w := mul_le_of_le_one_left (mul_nonneg hm hw) hs1
    nlinarith
  · exact mul_nonneg zero_le_one (mul_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg hm i) (abs_nonneg _))

theorem opB_nil (v : ℤ → V) (t : ℤ) : ((G.opB D : Module.End ℝ (ℤ → V)) ^ L.toNat) v t = 0 := by
  classical
  have hD := H.hD
  have hL := H.hL
  have key : ∀ n : ℕ, (n : ℤ) ≤ L → ∀ t s : ℤ, t - n ≤ s → s < t → ∀ b ∈ D s,
      G.B (G.c (G.X b)) (((G.opB D : Module.End ℝ (ℤ → V)) ^ n) v t) = 0 := by
    intro n
    induction n with
    | zero => intro _ t s h1 h2; push_cast at h1; omega
    | succ n ih =>
      intro hn t s h1 h2 b hb
      push_cast at h1 hn
      rw [pow_succ', Module.End.mul_apply, opB_apply]
      rcases eq_or_lt_of_le (show s ≤ t - 1 by omega) with rfl | h3
      · rw [cX_pd (fun t => hD.sub t) (hD.sub _ hb), ite_eq_left hb]
      · rw [pd_apply, map_add, ih (by omega) (t - 1) s (by omega) h3 b hb, map_sum, Finset.sum_eq_zero, add_zero]
        intro β hβ
        rw [map_smul, G.euler' β b, hD.van _ _ _ _ hb hβ h3 (by omega)]; simp
  refine hD.span t _ fun s h1 h2 a ha => ?_
  obtain ⟨b, hb, rfl⟩ := hD.deck' (s - L) a (by rwa [sub_add_cancel])
  rw [Xdeck, key _ (by omega) t _ (by omega) (by omega) b hb, mul_zero]

/-- Range III: `s = 0`, `k = 0`, `M ≠ 0`. -/
theorem good_three {m0 δ0 Δ0 M : ℝ} (hc : Cost G f0 m0 δ0 Δ0) (hM : M ≠ 0) : Good G C D (wt M 0 0) := by
  intro q Kq hq hK
  refine q_zero H hc q _ rfl hK ?_
  have he := eigen H hc q M 0 0 hK
  have hB : (G.opB D : Module.End ℝ (ℤ → V)) (Sw G C D q (wt M 0 0) 1) = M • Sw G C D q (wt M 0 0) 1 := by
    rw [add_zero] at he
    rw [← he, opT, zero_smul, zero_smul, zero_add, add_zero]
  have := pow_eigen hB L.toNat
  funext t
  have h1 := opB_nil H (Sw G C D q (wt M 0 0) 1) t
  rw [this, Pi.smul_apply] at h1
  exact (smul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hM)

omit H

/-- The shift of an m-cluster and its powers. -/
structure Tw (G : Gal V) (L : ℤ) (ε : ℝ) where
  S : ℤ → V →ₗ[ℝ] V
  zero : ∀ v, S 0 v = v
  add : ∀ j k v, S (j + k) v = S j (S k v)
  one : ∀ v, S 1 v = ε • G.c v
  mem : ∀ {t : ℤ} {a : V}, a ∈ G.Fr t → ∀ k : ℤ, S k a ∈ G.Fr (t + k * L)
  isoX : ∀ (k : ℤ) (u v : V), G.B (G.X (S k u)) (S k v) = G.B (G.X u) v

variable (T : Tw G L ε) {ι : Type*} [Fintype ι]

theorem Tw.inj (k : ℤ) {u v : V} (h : T.S k u = T.S k v) : u = v := by
  have : ∀ v, T.S (-k) (T.S k v) = v := fun v => by rw [← T.add, neg_add_cancel, T.zero]
  rw [← this u, h, this]

open Classical in
/-- all lifts of a list of letters with times in one period -/
noncomputable def lft (a : ι → V) (ta : ι → ℤ) (t : ℤ) : Finset V :=
  (univ.filter fun i => ta i = t % L).image fun i => T.S (t / L) (a i)

/-- A list of the letters of an m-cluster, with times in `[0, L)`. -/
structure Bs (G : Gal V) (L : ℤ) (a : ι → V) (ta : ι → ℤ) : Prop where
  r0 : ∀ i, 0 ≤ ta i
  r1 : ∀ i, ta i < L
  fr : ∀ i, a i ∈ G.Fr (ta i)
  inj : ∀ i j, ta i = ta j → a i = a j → i = j
  van : ∀ i j, ta i < ta j → G.B (G.X (a j)) (a i) = 0
  span : ∀ v, (∀ i, G.B (G.X (a i)) v = 0) → v = 0

variable {T} {a b : ι → V} {ta tb : ι → ℤ}

theorem dm (hL : 0 < L) {x k t : ℤ} (h0 : 0 ≤ x) (h1 : x < L) (ht : t = x + k * L) : t / L = k ∧ t % L = x :=
  (Int.ediv_emod_unique hL).mpr ⟨by rw [ht]; ring, h0, h1⟩

theorem mem_lft (hL : 0 < L) (hB : Bs G L a ta) {t : ℤ} {v : V} :
    v ∈ lft T a ta t ↔ ∃ i, ∃ k : ℤ, t = ta i + k * L ∧ v = T.S k (a i) := by
  classical
  simp only [lft, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, h3, rfl⟩
    refine ⟨i, t / L, ?_, rfl⟩
    rw [h3, mul_comm]; exact (Int.emod_add_mul_ediv t _).symm
  · rintro ⟨i, k, h3, rfl⟩
    obtain ⟨h4, h5⟩ := dm hL (hB.r0 i) (hB.r1 i) h3
    exact ⟨i, h5.symm, by rw [h4]⟩

theorem clu_lft (hL : 0 < L) (hε : ε ≠ 0) (hB : Bs G L a ta) : MClu G L ε (lft T a ta) := by
  classical
  have mem := fun {t v} => mem_lft (T := T) (t := t) (v := v) hL hB
  have succ : ∀ k v, T.S (k + 1) v = ε • G.c (T.S k v) := fun k v => by rw [add_comm, T.add, T.one]
  have hsub : ∀ t, lft T a ta t ⊆ G.Fr t := by
    intro t x hx
    obtain ⟨i, k, rfl, rfl⟩ := mem.mp hx
    exact T.mem (hB.fr i) k
  have hdeck : ∀ (t : ℤ) (x : V), x ∈ lft T a ta t → ε • G.c x ∈ lft T a ta (t + L) := by
    intro t x hx
    obtain ⟨i, k, rfl, rfl⟩ := mem.mp hx
    exact mem.mpr ⟨i, k + 1, by ring, (succ k _).symm⟩
  have hdeck' : ∀ (t : ℤ) (x : V), x ∈ lft T a ta (t + L) → ∃ y ∈ lft T a ta t, x = ε • G.c y := by
    intro t x hx
    obtain ⟨i, k, hk, rfl⟩ := mem.mp hx
    refine ⟨T.S (k - 1) (a i), mem.mpr ⟨i, k - 1, by linarith, rfl⟩, ?_⟩
    rw [← succ, sub_add_cancel]
  have hvan : ∀ (s s' : ℤ) (x y : V), x ∈ lft T a ta s → y ∈ lft T a ta s' → s < s' → s' < s + L → G.B (G.X y) x = 0 := by
    intro s s' x y hx hy h1 h2
    obtain ⟨i, k, rfl, rfl⟩ := mem.mp hx
    obtain ⟨j, k', rfl, rfl⟩ := mem.mp hy
    rcases two_cases hL (hB.r0 i) (hB.r1 i) (hB.r0 j) (hB.r1 j) h1 h2 with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [T.isoX]; exact hB.van _ _ h
    · rw [succ, Xdeck, G.euler', T.isoX, hB.van _ _ h]; simp
  have hspan : ∀ (t : ℤ) (v : V), (∀ s : ℤ, t ≤ s → s < t + L → ∀ x ∈ lft T a ta s, G.B (G.X x) v = 0) → v = 0 := by
    intro t
    have up : ∀ t : ℤ, (∀ v : V, (∀ s : ℤ, t ≤ s → s < t + L → ∀ x ∈ lft T a ta s, G.B (G.X x) v = 0) → v = 0) →
        (∀ v : V, (∀ s : ℤ, t + 1 ≤ s → s < t + 1 + L → ∀ x ∈ lft T a ta s, G.B (G.X x) v = 0) → v = 0) := by
      intro t ih v hv
      have hc0 : ∀ x ∈ lft T a ta t, G.B (G.c (G.X x)) v = 0 := fun x hx => by
        have := hv (t + L) (by omega) (by omega) _ (hdeck _ _ hx)
        rw [Xdeck] at this; exact (mul_eq_zero.mp this).resolve_left hε
      have hw : G.pc (lft T a ta) t v = 0 := by
        refine ih _ fun s h1 h2 x hx => ?_
        rcases eq_or_lt_of_le h1 with rfl | h3
        · rw [X_pc hsub (hsub _ hx), ite_eq_left hx]
        · rw [pc_apply, map_sub, hv s (by omega) (by omega) x hx, map_sum, Finset.sum_eq_zero, sub_zero]
          intro α hα; rw [map_smul, hvan _ _ _ _ hα hx h3 h2, smul_zero]
      rw [pc_apply, sub_eq_zero] at hw
      have hz : ∀ x ∈ lft T a ta t, G.B (G.X x) v = 0 := fun x hx => by
        have h1 := cX_sum (hsub t) (hsub _ hx) (fun x => G.B (G.X x) v)
        rw [← hw, hc0 x hx, ite_eq_left hx] at h1
        linarith
      rw [hw]; exact Finset.sum_eq_zero fun x hx => by rw [hz x hx, zero_smul]
    have down : ∀ t : ℤ, (∀ v : V, (∀ s : ℤ, t + 1 ≤ s → s < t + 1 + L → ∀ x ∈ lft T a ta s, G.B (G.X x) v = 0) → v = 0) →
        (∀ v : V, (∀ s : ℤ, t ≤ s → s < t + L → ∀ x ∈ lft T a ta s, G.B (G.X x) v = 0) → v = 0) := by
      intro t ih v hv
      have hc0 : ∀ x ∈ lft T a ta t, G.B (G.X x) v = 0 := fun x hx => hv t le_rfl (by omega) x hx
      have hw : G.pd (lft T a ta) t v = 0 := by
        refine ih _ fun s h1 h2 x hx => ?_
        rcases eq_or_lt_of_le (show s ≤ t + L by omega) with rfl | h3
        · obtain ⟨y, hy, rfl⟩ := hdeck' _ _ hx
          rw [Xdeck, cX_pd hsub (hsub _ hy), ite_eq_left hy, mul_zero]
        · rw [pd_apply, map_add, hv s (by omega) h3 x hx, map_sum, Finset.sum_eq_zero, add_zero]
          intro α hα; rw [map_smul, hvan _ _ _ _ hα hx (by omega) h3, smul_zero]
      rw [pd_apply] at hw
      have hz : ∀ x ∈ lft T a ta t, G.B (G.c (G.X x)) v = 0 := fun x hx => by
        have h1 := X_sum (hsub t) (hsub _ hx) (fun x => G.B (G.c (G.X x)) v)
        have h2 := congrArg (G.B (G.X x)) hw
        rw [map_add, map_zero, hc0 x hx, h1, ite_eq_left hx] at h2
        linarith
      rw [Finset.sum_eq_zero fun x hx => by rw [hz x hx, zero_smul], add_zero] at hw
      exact hw
    have base : ∀ v : V, (∀ s : ℤ, 0 ≤ s → s < 0 + L → ∀ x ∈ lft T a ta s, G.B (G.X x) v = 0) → v = 0 := by
      intro v hv
      refine hB.span v fun i => hv (ta i) (hB.r0 i) (by rw [zero_add]; exact hB.r1 i) (a i) ?_
      exact mem.mpr ⟨i, 0, by ring, (T.zero _).symm⟩
    induction t using Int.induction_on with
    | zero => exact base
    | succ n ih => exact up _ ih
    | pred n ih => exact down _ (by rwa [sub_add_cancel])
  exact ⟨hsub, hdeck, hdeck', hvan, hspan⟩

end MGAL

open Finset

namespace MGAL

open SGAL SGAL.Gal

set_option linter.unusedSectionVars false

variable {V : Type} [AddCommGroup V] [Module ℝ V] {G : Gal V}

variable {L : ℤ} {ε : ℝ} {C D : ℤ → Finset V} {f0 f1 f2 : ℤ → ℤ → V → ℝ}

variable {ι : Type*} [Fintype ι]

/-- The latest letters of a window expansion are read off by their weights. -/
theorem coef_zero' (hC : MClu G L ε C) (e : ι → V) (s : ι → ℤ) (hinj : ∀ i j, s i = s j → e i = e j → i = j)
    (hes : ∀ i, e i ∈ C (s i)) (t0 : ℤ) (h0 : ∀ i, t0 ≤ s i) (h1 : ∀ i, s i < t0 + L) (γ : ι → ℝ)
    {b : V} (hb : b = ∑ i, γ i • e i) (τ : ℤ) (hτ : ∀ i, τ ≤ s i → G.B (G.X (e i)) b = 0) : ∀ i, τ ≤ s i → γ i = 0 := by
  classical
  by_contra! hcon
  obtain ⟨i1, h2, h3⟩ := hcon
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => τ ≤ s i ∧ γ i ≠ 0) s ⟨i1, by simp [h2, h3]⟩
  simp only [mem_filter, mem_univ, true_and] at hi hmax
  have h4 := hτ i hi.1
  rw [hb, map_sum, Finset.sum_eq_single i] at h4
  · rw [map_smul, G.wt_self (hC.sub _ (hes i)), smul_eq_mul, mul_one] at h4
    exact hi.2 h4
  · intro j _ hne
    rw [map_smul, smul_eq_mul]
    rcases lt_trichotomy (s j) (s i) with h | h | h
    · rw [hC.van _ _ _ _ (hes j) (hes i) h (by have := h0 j; have := h1 i; omega), mul_zero]
    · rw [G.wt_orth (hC.sub _ (hes i)) (by rw [← h]; exact hC.sub _ (hes j)) (fun he => hne (hinj _ _ h.symm he).symm), mul_zero]
    · by_cases hz : γ j = 0
      · rw [hz, zero_mul]
      · exact absurd (hmax j ⟨by omega, hz⟩) (by omega)
  · intro h; exact absurd (mem_univ i) h

/-- The backwards projections of a letter cut its window expansion. -/
theorem Qb_expand' (hC : MClu G L ε C) (e : ι → V) (s : ι → ℤ) (hinj : ∀ i j, s i = s j → e i = e j → i = j)
    (hes : ∀ i, e i ∈ C (s i)) (τ : ℤ) (h0 : ∀ i, τ + 1 - L ≤ s i) (h1 : ∀ i, s i ≤ τ) (γ : ι → ℝ)
    {b : V} (hbF : b ∈ G.Fr τ) (hbC : b ∉ C τ) (hb : b = ∑ i, γ i • e i) :
    ∀ j : ℕ, G.Qb C j (τ - j) b = ∑ i, if s i < τ - j then γ i • e i else 0 := by
  classical
  have hz := coef_zero' hC e s hinj hes (τ + 1 - L) h0 (fun i => by have := h1 i; omega) γ hb τ (fun i hi => by
    have h : s i = τ := le_antisymm (h1 i) hi
    exact G.wt_orth (h ▸ hC.sub _ (hes i)) hbF (fun he => hbC (he ▸ (h ▸ hes i))))
  intro j
  induction j with
  | zero =>
    conv_lhs => rw [Qb, LinearMap.id_apply, hb]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · rw [hz i (by push_cast at h; omega), zero_smul]
  | succ j ih =>
    rw [Qb, LinearMap.comp_apply, show τ - ((j + 1 : ℕ) : ℤ) + 1 = τ - j by push_cast; ring, ih, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    set t := τ - ((j + 1 : ℕ) : ℤ) with ht
    have ht' : τ - j = t + 1 := by rw [ht]; push_cast; ring
    have htτ : t < τ := by rw [ht]; push_cast; omega
    rw [ht']
    rcases lt_trichotomy (s i) t with h | h | h
    · rw [ite_eq_left (by omega), ite_eq_left h, map_smul, pc_apply, Finset.sum_eq_zero, sub_zero]
      intro a ha
      rw [hC.van _ _ _ _ (hes i) ha h (by have := h0 i; omega), zero_smul]
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), map_smul, pc_apply, Finset.sum_eq_single (e i)]
      · rw [G.wt_self (hC.sub _ (hes i)), one_smul, sub_self, smul_zero]
      · intro a ha hne
        rw [G.wt_orth (hC.sub _ ha) (h ▸ hC.sub _ (hes i)) hne, zero_smul]
      · intro hno; exact absurd (h ▸ hes i) hno
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), map_zero]

theorem Qb_coef' (hC : MClu G L ε C) (e : ι → V) (s : ι → ℤ) (hinj : ∀ i j, s i = s j → e i = e j → i = j)
    (hes : ∀ i, e i ∈ C (s i)) (τ : ℤ) (h0 : ∀ i, τ + 1 - L ≤ s i) (h1 : ∀ i, s i ≤ τ) (γ : ι → ℝ)
    {b : V} (hbF : b ∈ G.Fr τ) (hbC : b ∉ C τ) (hb : b = ∑ i, γ i • e i) (i0 : ι) (j : ℕ) (hj : s i0 + 1 + j = τ) :
    G.B (G.X (e i0)) (G.Qb C j (s i0 + 1) b) = γ i0 := by
  classical
  have := Qb_expand' hC e s hinj hes τ h0 h1 γ hbF hbC hb j
  rw [show τ - j = s i0 + 1 by omega] at this
  rw [this, map_sum, Finset.sum_eq_single i0]
  · rw [ite_eq_left (by omega), map_smul, G.wt_self (hC.sub _ (hes i0)), smul_eq_mul, mul_one]
  · intro i _ hne
    split_ifs with h
    · rw [map_smul]
      rcases eq_or_lt_of_le (show s i ≤ s i0 by omega) with h3 | h3
      · rw [G.wt_orth (hC.sub _ (hes i0)) (by rw [← h3]; exact hC.sub _ (hes i)) (fun he => hne (hinj _ _ h3.symm he).symm), smul_zero]
      · rw [hC.van _ _ _ _ (hes i) (hes i0) h3 (by have := h0 i; have := h1 i0; omega), smul_zero]
    · exact map_zero _
  · intro h; exact absurd (mem_univ i0) h

/-- the period shift that brings the time `x` of the row into the window `(y - L, y]` of the column time `y` -/
def kp (x y : ℤ) : ℤ := if x ≤ y then 0 else -1

/-- the elapsed time in that window -/
def El (L x y : ℤ) : ℤ := y + 1 - (x + kp x y * L)

theorem El_range {x y : ℤ} (hx0 : 0 ≤ x) (hx1 : x < L) (hy0 : 0 ≤ y) (hy1 : y < L) : 1 ≤ El L x y ∧ El L x y ≤ L := by
  unfold El kp; split_ifs <;> constructor <;> omega

/-- An ordered linked pair of m-clusters, listed by `a`, `b` with times `ta`, `tb`, and the window coordinates `Gm`. -/
structure LPair (T : Tw G L ε) (a b : ι → V) (ta tb : ι → ℤ) (Gm : Matrix ι ι ℝ) : Prop where
  hA : Bs G L a ta
  hB : Bs G L b tb
  lk : ∀ (i j : ι) (k : ℤ), ta i + G.h + 1 ≤ tb j + k * L → tb j + k * L < ta i + L → G.B (G.X (T.S k (b j))) (a i) = 0
  exp : ∀ j, b j = ∑ i, Gm i j • T.S (kp (ta i) (tb j)) (a i)

variable {T : Tw G L ε} {a b : ι → V} {ta tb : ι → ℤ} {Gm : Matrix ι ι ℝ}

theorem LPair.dat (hP : LPair T a b ta tb Gm) (hcov : Cov G) (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) :
    Dat G L ε (lft T a ta) (lft T b tb) := by
  have hL0 : 0 < L := by have := G.two_le; omega
  refine ⟨hcov, hε, hL, clu_lft hL0 hε hP.hA, clu_lft hL0 hε hP.hB, ?_⟩
  intro s s' x y hx hy h1 h2
  obtain ⟨i, k, rfl, rfl⟩ := (mem_lft hL0 hP.hA).mp hx
  obtain ⟨j, k', rfl, rfl⟩ := (mem_lft hL0 hP.hB).mp hy
  rw [show k' = k + (k' - k) by ring, T.add, T.isoX]
  exact hP.lk i j (k' - k) (by linarith) (by linarith)

section

variable (hP : LPair T a b ta tb Gm)

include hP

theorem LPair.lift_exp (j : ι) (u : ℤ) : T.S u (b j) = ∑ i, Gm i j • T.S (u + kp (ta i) (tb j)) (a i) := by
  conv_lhs => rw [hP.exp j]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, T.add]

theorem LPair.time (i j : ι) (u : ℤ) : (tb j + u * L) + 1 - L ≤ ta i + (u + kp (ta i) (tb j)) * L ∧
    ta i + (u + kp (ta i) (tb j)) * L ≤ tb j + u * L := by
  have := El_range (hP.hA.r0 i) (hP.hA.r1 i) (hP.hB.r0 j) (hP.hB.r1 j)
  unfold El at this
  rw [add_mul]
  constructor <;> linarith

theorem LPair.linj (hL0 : 0 < L) (j : ι) (u : ℤ) (i i' : ι) (h1 : ta i + (u + kp (ta i) (tb j)) * L = ta i' + (u + kp (ta i') (tb j)) * L)
    (h2 : T.S (u + kp (ta i) (tb j)) (a i) = T.S (u + kp (ta i') (tb j)) (a i')) : i = i' := by
  obtain ⟨d1, d2⟩ := dm hL0 (hP.hA.r0 i) (hP.hA.r1 i) (t := ta i + (u + kp (ta i) (tb j)) * L) rfl
  obtain ⟨d3, d4⟩ := dm hL0 (hP.hA.r0 i') (hP.hA.r1 i') (t := ta i' + (u + kp (ta i') (tb j)) * L) rfl
  rw [h1] at d1 d2
  have hk := d1.symm.trans d3
  rw [hk] at h2
  exact hP.hA.inj _ _ (d2.symm.trans d4) (T.inj _ h2)

theorem LPair.G_unit (hcov : Cov G) (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) [DecidableEq ι] {j i' : ι} (ht : tb j = ta i') (h : b j = a i') (i : ι) :
    Gm i j = if i = i' then 1 else 0 := by
  have H := hP.dat hcov hε hL
  have hL0 : 0 < L := by have := G.two_le; omega
  have hk : kp (ta i') (tb j) = 0 := by unfold kp; rw [ite_eq_left (by omega)]
  have hs : (0 : V) = ∑ i, (Gm i j - if i = i' then 1 else 0) • T.S (0 + kp (ta i) (tb j)) (a i) := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← hP.lift_exp j 0, T.zero, Finset.sum_eq_single i']
    · rw [ite_eq_left rfl, one_smul, hk, add_zero, T.zero, h, sub_self]
    · intro i _ hne; rw [ite_eq_right hne, zero_smul]
    · intro h; exact absurd (mem_univ i') h
  have := coef_zero' H.hC _ (fun i => ta i + (0 + kp (ta i) (tb j)) * L) (hP.linj hL0 j 0)
    (fun i' => (mem_lft hL0 hP.hA).mpr ⟨i', _, rfl, rfl⟩) (tb j + 0 * L + 1 - L) (fun i' => (hP.time i' j 0).1)
    (fun i' => by have := (hP.time i' j 0).2; omega) _ hs (tb j + 0 * L + 1 - L) (fun _ _ => map_zero _) i (hP.time i j 0).1
  linarith [this]

/-- The coefficients vanish at elapsed time 1 and at elapsed times above `h + 1`, for a letter outside the row cluster. -/
theorem LPair.G_out (hcov : Cov G) (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) {j : ι} (hne : ∀ i', tb j = ta i' → b j ≠ a i') {i : ι}
    (hE : El L (ta i) (tb j) = 1 ∨ (G.h : ℤ) + 2 ≤ El L (ta i) (tb j)) : Gm i j = 0 := by
  classical
  have H := hP.dat hcov hε hL
  have hL0 : 0 < L := by have := G.two_le; omega
  have hbF : b j ∈ G.Fr (tb j) := hP.hB.fr j
  have hbC : b j ∉ lft T a ta (tb j) := by
    intro h
    obtain ⟨i', k, h1, h2⟩ := (mem_lft hL0 hP.hA).mp h
    obtain ⟨d1, d2⟩ := dm hL0 (hP.hA.r0 i') (hP.hA.r1 i') h1
    obtain ⟨d3, d4⟩ := dm hL0 (hP.hB.r0 j) (hP.hB.r1 j) (k := 0) (t := tb j) (by ring)
    have hk : k = 0 := d1.symm.trans d3
    subst hk
    rw [T.zero] at h2
    exact hne i' (by linarith) h2
  have hexp : b j = ∑ i, Gm i j • T.S (0 + kp (ta i) (tb j)) (a i) := by
    have := hP.lift_exp j 0; rwa [T.zero] at this
  have ht : ∀ i, tb j + 1 - L ≤ ta i + (0 + kp (ta i) (tb j)) * L ∧ ta i + (0 + kp (ta i) (tb j)) * L ≤ tb j := fun i => by
    have := hP.time i j 0; rw [zero_mul, add_zero] at this; exact this
  have hmem : ∀ i, T.S (0 + kp (ta i) (tb j)) (a i) ∈ lft T a ta (ta i + (0 + kp (ta i) (tb j)) * L) := fun i' =>
    (mem_lft hL0 hP.hA).mpr ⟨i', _, rfl, rfl⟩
  have hEi : El L (ta i) (tb j) = tb j + 1 - (ta i + (0 + kp (ta i) (tb j)) * L) := by unfold El; rw [zero_add]
  rcases hE with hE | hE
  · refine coef_zero' H.hC _ (fun i => ta i + (0 + kp (ta i) (tb j)) * L) (hP.linj hL0 j 0) hmem (tb j + 1 - L) (fun i' => (ht i').1)
      (fun i' => by have := (ht i').2; omega) (fun i => Gm i j) hexp (tb j) (fun i' h => ?_) i (by omega)
    have h3 : ta i' + (0 + kp (ta i') (tb j)) * L = tb j := le_antisymm (ht i').2 h
    have h4 := H.hC.sub _ (hmem i')
    have h5 := hmem i'
    rw [h3] at h4 h5
    exact G.wt_orth h4 hbF (fun he => hbC (he ▸ h5))
  · have e1 := Qb_expand' H.hC _ (fun i => ta i + (0 + kp (ta i) (tb j)) * L) (hP.linj hL0 j 0) hmem (tb j) (fun i' => (ht i').1)
      (fun i' => (ht i').2) (fun i => Gm i j) hbF hbC hexp G.h
    have hmB : b j ∈ lft T b tb (tb j) := (mem_lft hL0 hP.hB).mpr ⟨j, 0, by ring, (T.zero _).symm⟩
    have e2 := Qb_nil H (t := tb j - G.h) (b := b j) (by rwa [sub_add_cancel]) (by rwa [sub_add_cancel])
    rw [e2] at e1
    have e3 : (0 : V) = ∑ i, (if ta i + (0 + kp (ta i) (tb j)) * L < tb j - G.h then Gm i j else 0) • T.S (0 + kp (ta i) (tb j)) (a i) := by
      rw [e1]; exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    have e4 := coef_zero' H.hC _ (fun i => ta i + (0 + kp (ta i) (tb j)) * L) (hP.linj hL0 j 0) hmem (tb j + 1 - L) (fun i' => (ht i').1)
      (fun i' => by have := (ht i').2; omega) _ e3 (tb j + 1 - L) (fun _ _ => map_zero _) i (ht i).1
    rwa [ite_eq_left (by omega)] at e4

end

/-- The elapsed-time matrix with the weights `w`. -/
noncomputable def Nw (L : ℤ) (ta tb : ι → ℤ) (Gm : Matrix ι ι ℝ) (w : ℕ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => w (El L (ta i) (tb j)).toNat * Gm i j

/-- THE ELAPSED-TIME MATRIX IS INVERTIBLE for each weight sequence with the vanishing property. -/
theorem LPair.det_ne [DecidableEq ι] (hP : LPair T a b ta tb Gm) (hcov : Cov G) (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L)
    {w : ℕ → ℝ} (hw1 : w 1 = 1) (hg : Good G (lft T a ta) (lft T b tb) w) : (Nw L ta tb Gm w).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨q0, hq0, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h2h := G.two_le
  have hL0 : 0 < L := by omega
  have H := hP.dat hcov hε hL
  have hC := H.hC
  have hD := H.hD
  set C := lft T a ta with hCdef
  set D := lft T b tb with hDdef
  have memA := fun {t v} => mem_lft (T := T) (t := t) (v := v) hL0 hP.hA
  have memB := fun {t v} => mem_lft (T := T) (t := t) (v := v) hL0 hP.hB
  have hrow : ∀ i, ∑ j, w (El L (ta i) (tb j)).toNat * Gm i j * q0 j = 0 := fun i => by
    have := congrFun hker i
    simpa [Matrix.mulVec, dotProduct, Nw] using this
  let q (t : ℤ) (v : V) : ℝ := ∑ j, if tb j = t % L ∧ T.S (t / L) (b j) = v then q0 j else 0
  have hqb : ∀ t v, |q t v| ≤ ∑ j, |q0 j| := by
    intro t v
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  have divmod : ∀ (j : ι) (k t : ℤ), t = tb j + k * L → t / L = k ∧ t % L = tb j := fun j k t ht =>
    dm hL0 (hP.hB.r0 j) (hP.hB.r1 j) ht
  have back : ∀ (j : ι) (t : ℤ), tb j = t % L → t = tb j + (t / L) * L := fun j t h1 => by
    rw [h1, mul_comm]; exact (Int.emod_add_mul_ediv _ _).symm
  have hqlift : ∀ (j : ι) (k : ℤ), q (tb j + k * L) (T.S k (b j)) = q0 j := by
    intro j k
    obtain ⟨h1, h2⟩ := divmod j k _ rfl
    simp only [q, h1, h2]
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left ⟨rfl, rfl⟩]
    · intro j' _ hne
      rw [ite_eq_right]
      rintro ⟨h0, h3⟩; exact hne (hP.hB.inj _ _ h0 (T.inj _ h3))
    · intro h; exact absurd (mem_univ j) h
  have hinC : ∀ (j : ι) (k : ℤ), T.S k (b j) ∈ C (tb j + k * L) ↔ ∃ i', tb j = ta i' ∧ b j = a i' := by
    intro j k
    rw [memA]
    constructor
    · rintro ⟨i', k', h1, h2⟩
      obtain ⟨d1, d2⟩ := divmod j k _ rfl
      obtain ⟨d3, d4⟩ := dm hL0 (hP.hA.r0 i') (hP.hA.r1 i') h1
      have hk : k = k' := d1.symm.trans d3
      subst hk
      exact ⟨i', d2.symm.trans d4, T.inj _ h2⟩
    · rintro ⟨i', h0, h⟩
      exact ⟨i', k, by rw [h0], by rw [h]⟩
  have hK : ∀ t, ∀ x ∈ C t, x ∉ D t → G.B (G.X x) (Sw G C D q w 2 (t + 1)) = 0 := by
    intro t x hx hxD
    obtain ⟨i0, u, ht, hxe⟩ := memA.mp hx
    have hib : ∀ j, tb j = ta i0 → b j ≠ a i0 := by
      intro j h0 h
      exact hxD (memB.mpr ⟨j, u, by rw [h0]; exact ht, by rw [h]; exact hxe⟩)
    rw [← hrow i0, Sw, map_sum]
    have e1 : ∀ n ∈ range G.h, G.B (G.X x) (∑ v ∈ Ed C D (t + 1 + n), (q (t + 1 + n) v * w (n + 2)) • G.Qb C n (t + 1) v)
        = ∑ j, if tb j = (t + 1 + n) % L ∧ T.S ((t + 1 + n) / L) (b j) ∉ C (t + 1 + n) then
            q0 j * w (n + 2) * G.B (G.X x) (G.Qb C n (t + 1) (T.S ((t + 1 + n) / L) (b j))) else 0 := by
      intro n _
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, q, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rw [Finset.sum_eq_single (T.S ((t + 1 + n) / L) (b j))]
        · rw [ite_eq_left ⟨h.1, rfl⟩]
        · intro v _ hne
          rw [ite_eq_right (fun h => hne h.2.symm)]; ring
        · intro hno
          refine absurd (mem_Ed.mpr ⟨?_, h.2⟩) hno
          exact memB.mpr ⟨j, _, back j _ h.1, rfl⟩
      · refine Finset.sum_eq_zero fun v hv => ?_
        rw [mem_Ed] at hv
        rw [ite_eq_right]
        · ring
        · rintro ⟨h1, h2⟩; exact h ⟨h1, h2 ▸ hv.2⟩
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    set κ := kp (ta i0) (tb j) with hκ
    set E := El L (ta i0) (tb j) with hE
    have hEr := El_range (hP.hA.r0 i0) (hP.hA.r1 i0) (hP.hB.r0 j) (hP.hB.r1 j)
    rw [← hE] at hEr
    have hτ : t + E - 1 = tb j + (u - κ) * L := by
      rw [ht, hE, El, ← hκ]; ring
    have hun : ∀ n ∈ range G.h, tb j = (t + 1 + n) % L → (n : ℤ) = E - 2 := by
      intro n hn h1
      rw [mem_range] at hn
      have h2 := back j _ h1
      have h3 : (n : ℤ) - (E - 2) = ((t + 1 + n) / L - (u - κ)) * L := by linarith
      have h4 : ((t + 1 + n) / L - (u - κ)) * L < 1 * L := by rw [← h3]; omega
      have h5 : (-1) * L < ((t + 1 + n) / L - (u - κ)) * L := by rw [← h3]; omega
      have h6 := lt_of_mul_lt_mul_right h4 hL0.le
      have h7 := lt_of_mul_lt_mul_right h5 hL0.le
      have h8 : (t + 1 + n) / L - (u - κ) = 0 := by omega
      rw [h8, zero_mul] at h3
      omega
    by_cases hbC : ∃ i', tb j = ta i' ∧ b j = a i'
    · obtain ⟨i', h0', hi'⟩ := hbC
      have hG0 : Gm i0 j = 0 := by
        rw [hP.G_unit hcov hε hL h0' hi' i0, ite_eq_right]
        rintro rfl; exact hib j h0' hi'
      rw [hG0, mul_zero, zero_mul]
      refine Finset.sum_eq_zero fun n _ => ite_eq_right ?_
      rintro ⟨h1, h2⟩
      refine h2 ?_
      have := (hinC j ((t + 1 + n) / L)).mpr ⟨i', h0', hi'⟩
      rwa [← back j _ h1] at this
    · have hne : ∀ i', tb j = ta i' → b j ≠ a i' := fun i' h1 h2 => hbC ⟨i', h1, h2⟩
      rcases lt_or_ge E 2 with hE2 | hE2
      · rw [hP.G_out hcov hε hL hne (Or.inl (by omega)), mul_zero, zero_mul]
        refine Finset.sum_eq_zero fun n hn => ite_eq_right ?_
        rintro ⟨h1, _⟩
        have := hun n hn h1
        omega
      · rcases lt_or_ge E (G.h + 2) with hE3 | hE3
        · obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, (n0 : ℤ) = E - 2 := ⟨(E - 2).toNat, by omega⟩
          have ht0 : t + 1 + n0 = tb j + (u - κ) * L := by rw [← hτ]; omega
          obtain ⟨d1, d2⟩ := divmod j (u - κ) _ ht0
          rw [Finset.sum_eq_single n0]
          · rw [d1, d2, ite_eq_left]
            · have hnotC : T.S (u - κ) (b j) ∉ C (t + 1 + n0) := by
                rw [ht0]; exact fun h => hbC ((hinC j _).mp h)
              have hbF : T.S (u - κ) (b j) ∈ G.Fr (t + 1 + n0) := by
                rw [ht0]; exact T.mem (hP.hB.fr j) _
              have hs0 : ta i0 + (u - κ + kp (ta i0) (tb j)) * L = t := by
                rw [ht, ← hκ]; ring
              have := Qb_coef' hC _ (fun i => ta i + (u - κ + kp (ta i) (tb j)) * L) (hP.linj hL0 j (u - κ))
                (fun i => memA.mpr ⟨i, _, rfl, rfl⟩) (t + 1 + n0)
                (fun i => by rw [ht0]; exact (hP.time i j (u - κ)).1)
                (fun i => by rw [ht0]; exact (hP.time i j (u - κ)).2)
                (fun i => Gm i j) hbF hnotC (hP.lift_exp j (u - κ)) i0 n0 (by rw [hs0])
              simp only [hs0] at this
              rw [← hκ, sub_add_cancel, ← hxe] at this
              rw [this, show n0 + 2 = E.toNat by omega]; ring
            · refine ⟨rfl, ?_⟩
              rw [ht0]; exact fun h => hbC ((hinC j _).mp h)
          · intro n hn hne'
            refine ite_eq_right ?_
            rintro ⟨h1, _⟩
            have := hun n hn h1
            omega
          · intro h
            exact absurd (mem_range.mpr (by omega)) h
        · rw [hP.G_out hcov hε hL hne (Or.inr hE3), mul_zero, zero_mul]
          refine Finset.sum_eq_zero fun n hn => ite_eq_right ?_
          rintro ⟨h1, _⟩
          have := hun n hn h1
          rw [mem_range] at hn
          omega
  have hz := hg q _ hqb hK
  have hz' : ∀ j, (¬ ∃ i', tb j = ta i' ∧ b j = a i') → q0 j = 0 := by
    intro j hj
    rw [← hqlift j 0]
    exact hz _ _ (mem_Ed.mpr ⟨memB.mpr ⟨j, 0, rfl, rfl⟩, fun h => hj ((hinC j 0).mp h)⟩)
  apply hq0
  funext j
  by_cases hj : ∃ i', tb j = ta i' ∧ b j = a i'
  · obtain ⟨i', h0', hi'⟩ := hj
    have h1 := hrow i'
    rw [Finset.sum_eq_single j] at h1
    · have hE1 : El L (ta i') (tb j) = 1 := by
        unfold El kp; rw [h0', ite_eq_left (by omega)]; ring
      rw [hE1, hP.G_unit hcov hε hL h0' hi', ite_eq_left rfl] at h1
      simpa [hw1] using h1
    · intro j' _ hne
      by_cases hj' : ∃ i'', tb j' = ta i'' ∧ b j' = a i''
      · obtain ⟨i'', h0'', hi''⟩ := hj'
        rw [hP.G_unit hcov hε hL h0'' hi'', ite_eq_right]
        · ring
        · rintro rfl; exact hne (hP.hB.inj _ _ (h0''.trans h0'.symm) (hi''.trans hi'.symm))
      · rw [hz' j' hj', mul_zero]
    · intro h; exact absurd (mem_univ j) h
  · exact hz' j hj

theorem wt_cont {M s k : ℝ → ℝ} (hM : Continuous M) (hs : Continuous s) (hk : Continuous k) :
    ∀ n : ℕ, Continuous fun x => wt (M x) (s x) (k x) n
  | 0 => continuous_const
  | 1 => continuous_const
  | 2 => hM.add hk
  | n + 3 => (hM.mul (wt_cont hM hs hk (n + 2))).sub (hs.mul (wt_cont hM hs hk (n + 1)))

theorem Nw_cont [DecidableEq ι] {M s k : ℝ → ℝ} (hM : Continuous M) (hs : Continuous s) (hk : Continuous k) :
    Continuous fun x => (Nw L ta tb Gm (wt (M x) (s x) (k x))).det := by
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  exact (wt_cont hM hs hk _).mul continuous_const

theorem wt_unit : ∀ n : ℕ, 1 ≤ n → wt 1 0 0 n = 1
  | 0, h => by omega
  | 1, _ => rfl
  | 2, _ => by simp [wt]
  | n + 3, _ => by rw [wt_rec, wt_unit (n + 2) (by omega)]; ring

/-- THE SIGN LAW for a linked pair of m-clusters of any gallery. -/
theorem LPair.sign [DecidableEq ι] (hP : LPair T a b ta tb Gm) (hcov : Cov G) (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L)
    {m0 δ0 Δ0 k m δ K0 M : ℝ} (hc : Cost G f0 m0 δ0 Δ0) (h2 : FUSSK.Two G f0 f1 f2 k m δ K0) (hk : 0 < k)
    (hM : m < 1 + k * (M + k)) (Φ : Finset V) (hΦ : ∀ t, G.Fr t ⊆ Φ) :
    (Nw L ta tb Gm (wt M 1 k)).det ≠ 0 ∧ SignType.sign (Nw L ta tb Gm (wt M 1 k)).det = SignType.sign Gm.det := by
  have H := hP.dat hcov hε hL
  have hm := hc.m0_nonneg
  set Mb : ℝ := max M (2 * m0 + k * m0 ^ 2 + 1) with hMb
  have b1 : M ≤ Mb := le_max_left _ _
  have b2 : 2 * m0 + k * m0 ^ 2 + 1 ≤ Mb := le_max_right _ _
  have hkm : 0 ≤ k * m0 ^ 2 := by positivity
  have h1 : Nw L ta tb Gm (wt 1 0 0) = Gm := by
    ext i j
    have hr := El_range (hP.hA.r0 i) (hP.hA.r1 i) (hP.hB.r0 j) (hP.hB.r1 j)
    change wt 1 0 0 _ * Gm i j = Gm i j
    rw [wt_unit _ (by omega), one_mul]
  have g1 : ∀ x, M ≤ x → (Nw L ta tb Gm (wt x 1 k)).det ≠ 0 := fun x hx =>
    hP.det_ne hcov hε hL rfl (good_one H hc h2 (by nlinarith) Φ hΦ)
  have s1 := sign_const (Nw_cont (L := L) (ta := ta) (tb := tb) (Gm := Gm) (M := fun x => x) (s := fun _ => 1) (k := fun _ => k)
    continuous_id continuous_const continuous_const) (a := M) (b := Mb) fun x hx => by
      rw [Set.uIcc_of_le b1] at hx; exact g1 x hx.1
  have s2 := sign_const (Nw_cont (L := L) (ta := ta) (tb := tb) (Gm := Gm) (M := fun _ => Mb) (s := fun x => x) (k := fun x => x * k)
    continuous_const continuous_id (continuous_id.mul continuous_const)) (a := 1) (b := 0) fun x hx => by
      rw [Set.uIcc_of_ge zero_le_one] at hx
      have hxk : 0 ≤ x * k := mul_nonneg hx.1 hk.le
      have hxk2 : x * k * m0 ^ 2 ≤ k * m0 ^ 2 := by
        have := mul_le_mul_of_nonneg_right hx.2 hkm; linarith
      exact hP.det_ne hcov hε hL rfl (good_two H hc hxk hx.1 hx.2 (by linarith) Φ hΦ)
  have s3 := sign_const (Nw_cont (L := L) (ta := ta) (tb := tb) (Gm := Gm) (M := fun x => x) (s := fun _ => 0) (k := fun _ => 0)
    continuous_id continuous_const continuous_const) (a := Mb) (b := 1) fun x hx => by
      refine hP.det_ne hcov hε hL rfl (good_three H hc ?_)
      rcases Set.mem_uIcc.mp hx with h | h
      · linarith [h.1]
      · linarith [h.1]
  simp only [one_mul, zero_mul] at s1 s2 s3
  exact ⟨g1 M le_rfl, by rw [s1, s2, s3, h1]⟩

end MGAL

namespace FUSSP1

open F1 F16 F74 Finset MGAL

section

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) (m : ℕ)

local notation "V" => (B →₀ ℝ)

local notation "ρ" => CoxeterSystem.geometricRepresentation

local notation "GG" => SGINST.gal cs χ hM

theorem eps_ne : ((-1 : ℝ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)

theorem eps_zz (k : ℤ) : (((-1 : ℝ) ^ m) ^ k) * (((-1 : ℝ) ^ m) ^ k) = 1 := by
  rw [← mul_zpow, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zpow]

theorem neg_iter (t : ℤ) (a : V) : a ∈ (GG).Fr t ↔ ((-1 : ℝ) ^ m) • a ∈ (GG).Fr (t + m * χ.order) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [ih, pow_succ, show t + ((n + 1 : ℕ) : ℤ) * χ.order = (t + n * χ.order) + (GG).h by rw [SGINST.gal_h]; push_cast; ring, (GG).neg_mem]
    rw [show -(((-1 : ℝ) ^ n * -1) • a) = ((-1 : ℝ) ^ n) • a by rw [← neg_smul]; congr 1; ring]

theorem cinj {u v : V} (h : (GG).c u = (GG).c v) : u = v := (SGINST.deck cs χ hM).c_inj h

theorem fr_shift (t : ℤ) (a : V) : a ∈ (GG).Fr t ↔ ((-1 : ℝ) ^ m) • (GG).c a ∈ (GG).Fr (t + per χ m) := by
  have h1 : a ∈ (GG).Fr t ↔ (GG).c a ∈ (GG).Fr (t + 2) := by
    rw [(GG).c_mem]; exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨b, hb, h⟩ => cinj cs χ hM h ▸ hb⟩
  rw [h1, neg_iter cs χ hM m, show t + 2 + (m : ℤ) * χ.order = t + per χ m by unfold per; ring]

/-- the shift as data of the gallery -/
noncomputable def tw : Tw (GG) (per χ m) ((-1 : ℝ) ^ m) where
  S k := (((-1 : ℝ) ^ m) ^ k) • ρ cs (SGINST.cox cs χ ^ k)
  zero v := by rw [zpow_zero, zpow_zero, one_smul, F16.Glue.geometricRepresentation_one_apply]
  add j k v := by
    rw [zpow_add₀ (eps_ne m), zpow_add]
    simp only [LinearMap.smul_apply, map_smul, smul_smul]
    rw [F16.Glue.geometricRepresentation_mul_apply, mul_comm (((-1 : ℝ) ^ m) ^ j)]
  one v := by rw [zpow_one, zpow_one, LinearMap.smul_apply]; rfl
  mem := by
    intro t a ha k
    have succ : ∀ k : ℤ, (((-1 : ℝ) ^ m) ^ (k + 1)) • ρ cs (SGINST.cox cs χ ^ (k + 1)) a
        = ((-1 : ℝ) ^ m) • (GG).c ((((-1 : ℝ) ^ m) ^ k) • ρ cs (SGINST.cox cs χ ^ k) a) := by
      intro k
      rw [map_smul, smul_smul, add_comm k 1, zpow_add₀ (eps_ne m), zpow_add, zpow_one, zpow_one, F16.Glue.geometricRepresentation_mul_apply]; rfl
    rw [LinearMap.smul_apply]
    induction k using Int.induction_on with
    | zero => rwa [zpow_zero, zpow_zero, one_smul, F16.Glue.geometricRepresentation_one_apply, zero_mul, add_zero]
    | succ n ih =>
      rw [succ, show t + ((n : ℤ) + 1) * per χ m = t + n * per χ m + per χ m by ring]
      exact (fr_shift cs χ hM m _ _).mp ih
    | pred n ih =>
      refine (fr_shift cs χ hM m _ _).mpr ?_
      rw [← succ, sub_add_cancel, show t + (-(n : ℤ) - 1) * per χ m + per χ m = t + -n * per χ m by ring]
      exact ih
  isoX k u v := by
    have h := (SGINST.deck cs χ hM).iso_X k u v
    change (GG).B ((GG).X ((((-1 : ℝ) ^ k)) • ρ cs (SGINST.cox cs χ ^ k) u)) (((-1 : ℝ) ^ k) • ρ cs (SGINST.cox cs χ ^ k) v) = _ at h
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul] at h ⊢
    rw [← h, ← mul_assoc, eps_zz, ← mul_assoc]
    have := eps_zz 1 k
    rw [pow_one] at this
    rw [this]

theorem tw_apply (k : ℤ) (v : V) : (tw cs χ hM m).S k v = (((-1 : ℝ) ^ m) ^ k) • ρ cs (SGINST.cox cs χ ^ k) v := rfl

include hM in
theorem two_le_ord : 2 ≤ χ.order := SGINST.two_le_order cs χ hM

theorem B_eq (u v : V) : (GG).B u v = 2 * M.geometricForm u v := rfl

/-- the triangular argument: weights of an m-cluster separate -/
theorem Lst.bs {x : B → ℤ × V} (hx : Lst cs χ m x) : Bs (GG) (per χ m) (fun i => (x i).2) (fun i => (x i).1) := by
  have hfr : ∀ i, (x i).2 ∈ (GG).Fr (x i).1 := fun i => (SGINST.mem_Frm cs χ).mpr (hx.lbl i).1
  have hinj : ∀ i j, (x i).1 = (x j).1 → (x i).2 = (x j).2 → i = j := fun i j h1 h2 => hx.inj (Prod.ext h1 h2)
  have hvan : ∀ i j, (x i).1 < (x j).1 → (GG).B ((GG).X (x j).2) (x i).2 = 0 := by
    intro i j hij
    have h0 := hx.cpt j i (by rintro rfl; exact lt_irrefl _ hij) 0
    have hs : sh cs χ m 0 (x j) = x j := by
      unfold sh; rw [zero_mul, add_zero, zpow_zero, zpow_zero, one_smul, F16.Glue.geometricRepresentation_one_apply]
    rw [hs] at h0
    have h1 := h0 (by omega) (by have := (hx.lbl i).2.1; have := (hx.lbl j).2.2; omega)
    rw [B_eq, F16.Glue.geometricForm_comm]
    unfold lw at h1
    rw [SGINST.gal_X, h1, mul_zero]
  have tri : ∀ c : B → ℝ, (∀ i, (GG).B ((GG).X (x i).2) (∑ j, c j • (x j).2) = 0) → ∀ i, c i = 0 := by
    intro c hc
    by_contra! hcon
    obtain ⟨i1, h3⟩ := hcon
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => c i ≠ 0) (fun i => (x i).1) ⟨i1, by simp [h3]⟩
    simp only [mem_filter, mem_univ, true_and] at hi hmax
    have h4 := hc i
    rw [map_sum, Finset.sum_eq_single i] at h4
    · rw [map_smul, (GG).wt_self (hfr i), smul_eq_mul, mul_one] at h4; exact hi h4
    · intro j _ hne
      rw [map_smul, smul_eq_mul]
      rcases lt_trichotomy (x j).1 (x i).1 with h | h | h
      · rw [hvan _ _ h, mul_zero]
      · rw [(GG).wt_orth (hfr i) (by rw [← h]; exact hfr j) (fun he => hne (hinj _ _ h.symm he).symm), mul_zero]
      · by_cases hz : c j = 0
        · rw [hz, zero_mul]
        · exact absurd (hmax j hz) (by omega)
    · intro h; exact absurd (mem_univ i) h
  refine ⟨fun i => (hx.lbl i).2.1, fun i => (hx.lbl i).2.2, hfr, hinj, hvan, fun v hv => ?_⟩
  have hli : LinearIndependent ℝ fun i => (x i).2 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    exact tri c fun i => by rw [hc, map_zero]
  have hsp := hli.span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_finsupp_self])
  have hv' : v ∈ Submodule.span ℝ (Set.range fun i => (x i).2) := by rw [hsp]; trivial
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv'
  have := tri c hv
  exact Finset.sum_eq_zero fun i _ => by rw [this i, zero_smul]

theorem per_pos : 0 < per χ m := by unfold per; positivity

theorem kp_unique {L x y z : ℤ} (hx0 : 0 ≤ x) (hx1 : x < L) (hy0 : 0 ≤ y) (hy1 : y < L) (h0 : 0 ≤ y - (x + z * L)) (h1 : y - (x + z * L) < L) :
    z = kp x y := by
  have hr := El_range hx0 hx1 hy0 hy1
  unfold El at hr
  have hL : 0 < L := by omega
  have a1 := (dm hL h0 h1 (t := y - x) (k := z) (by ring)).1
  have a2 := (dm hL (x := y - (x + kp x y * L)) (by omega) (by omega) (t := y - x) (k := kp x y) (by ring)).1
  exact a1.symm.trans a2

theorem same_lbl {x y : ℤ × V} (hx : IsLbl cs χ m x) (hy : IsLbl cs χ m y) {k : ℤ} (h : y = sh cs χ m k x) : k = 0 ∧ y = x := by
  have h1 : y.1 = x.1 + k * per χ m := by rw [h]; rfl
  have a1 := (dm (per_pos cs χ m) hx.2.1 hx.2.2 h1).1
  have a2 := (dm (per_pos cs χ m) hy.2.1 hy.2.2 (t := y.1) (k := 0) (by ring)).1
  have hk : k = 0 := a1.symm.trans a2
  subst hk
  refine ⟨rfl, ?_⟩
  rw [h]; unfold sh
  rw [zero_mul, add_zero, zpow_zero, zpow_zero, one_smul, F16.Glue.geometricRepresentation_one_apply]

include hM in
/-- what the linking rule gives for two labels -/
theorem lkd_cases {x y : ℤ × V} (hx : IsLbl cs χ m x) (hy : IsLbl cs χ m y) {v : V}
    (h : Lkd cs χ m (x, lw χ x) (y, v)) :
    ((x = y ∨ (Cpt cs χ m x y ∧ Cpt cs χ m y x)) ∧ ∃ w : W, ρ cs w (lw χ x) = lw χ x ∧ ρ cs w (lw χ y) = v) ∨
    ∃ k k' : ℤ, ∃ w : W, 0 ≤ (y.1 + k' * per χ m) - (x.1 + k * per χ m) ∧ (y.1 + k' * per χ m) - (x.1 + k * per χ m) ≤ χ.order ∧
      ρ cs w (ρ cs (SGINST.cox cs χ ^ k) (lw χ x)) = lw χ x ∧ ρ cs w (ρ cs (SGINST.cox cs χ ^ k') (lw χ y)) = v := by
  have hpow : ∀ (k : ℤ) (z : ℤ × V), lw χ (sh cs χ m k z) = (((-1 : ℝ) ^ m) ^ k) • ρ cs (SGINST.cox cs χ ^ k) (lw χ z) := by
    intro k z
    have hX : ∀ v : V, (GG).X (ρ cs (SGINST.cox cs χ ^ k) v) = ρ cs (SGINST.cox cs χ ^ k) ((GG).X v) := by
      intro v
      have h := (SGINST.deck cs χ hM).X_comm k v
      change (GG).X ((((-1 : ℝ) ^ k)) • ρ cs (SGINST.cox cs χ ^ k) v) = ((-1 : ℝ) ^ k) • ρ cs (SGINST.cox cs χ ^ k) ((GG).X v) at h
      rw [map_smul] at h
      exact smul_right_injective _ (zpow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)) h
    change (GG).X _ = _ • ρ cs _ ((GG).X z.2)
    unfold sh
    rw [map_smul, hX]
  rcases h with (⟨k, h1, h2⟩ | ⟨e, w, he, ⟨p, k, h1, h2⟩, ⟨q, k', h3, h4⟩⟩) | ⟨y1, y2, w, -, -, h0, h1, ⟨k, h2, h3⟩, ⟨k', h4, h5⟩⟩
  · obtain ⟨rfl, h6⟩ := same_lbl cs χ m hx hy h1
    left
    refine ⟨Or.inl h6.symm, 1, F16.Glue.geometricRepresentation_one_apply cs _, ?_⟩
    simp only [zpow_zero, one_smul] at h2
    rw [F16.Glue.geometricRepresentation_one_apply, h2, h6]
  · obtain ⟨rfl, h6⟩ := same_lbl cs χ m hx (he.lbl p) h1
    obtain ⟨rfl, h7⟩ := same_lbl cs χ m hy (he.lbl q) h3
    simp only [zpow_zero, one_smul] at h2 h4
    left
    refine ⟨?_, w, by rw [← h6, h2, h6], by rw [← h7, h4]⟩
    by_cases hpq : p = q
    · left; rw [← h6, ← h7, hpq]
    · right; rw [← h6, ← h7]; exact ⟨he.cpt p q hpq, he.cpt q p (Ne.symm hpq)⟩
  · right
    simp only at h2 h3 h4 h5
    refine ⟨k, k', w, ?_, ?_, ?_, ?_⟩
    · rw [h2, h4] at h0; exact h0
    · rw [h2, h4] at h1; exact h1
    · rw [h2, hpow, map_smul] at h3
      exact smul_right_injective _ (zpow_ne_zero k (eps_ne m)) h3
    · rw [h4, hpow, map_smul] at h5
      exact smul_right_injective _ (zpow_ne_zero k' (eps_ne m)) h5

/-- one step of the shift does not change the product of two weights that are compatible in this order -/
theorem wt_step (u v : V) (h : (GG).B ((GG).X v) u = 0) :
    (GG).B ((GG).X u) (ρ cs (SGINST.cox cs χ ^ (-1 : ℤ)) ((GG).X v)) = (GG).B ((GG).X u) ((GG).X v) := by
  have h1 : (GG).c (ρ cs (SGINST.cox cs χ ^ (-1 : ℤ)) ((GG).X v)) = (GG).X v := by
    change ρ cs (SGINST.cox cs χ) _ = _
    rw [← F16.Glue.geometricRepresentation_mul_apply, zpow_neg_one, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply]
  rw [← (GG).iso, h1]
  have h2 := (GG).X_sub u
  have h3 : (GG).c ((GG).X u) = (GG).X u - u := by
    rw [sub_eq_iff_eq_add] at h2; rw [eq_sub_iff_add_eq, add_comm]; exact h2.symm
  rw [h3, map_sub, LinearMap.sub_apply, (GG).symm u, h, sub_zero]

end

end FUSSP1

namespace FUSSP1

open F1 F16 F74 Finset MGAL

section

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) (m : ℕ)

local notation "V" => (B →₀ ℝ)

local notation "ρ" => CoxeterSystem.geometricRepresentation

local notation "GG" => SGINST.gal cs χ hM

local notation "gg" => SGINST.cox cs χ

theorem B_rep (w : W) (u v : V) : (GG).B (ρ cs w u) (ρ cs w v) = (GG).B u v := SGINST.B2_rep cs w u v

theorem iso_pow (k k' : ℤ) (u v : V) : (GG).B (ρ cs (gg ^ k') u) (ρ cs (gg ^ k) v) = (GG).B u (ρ cs (gg ^ (k - k')) v) := by
  rw [show gg ^ k = gg ^ k' * gg ^ (k - k') by rw [← zpow_add]; congr 1; ring, F16.Glue.geometricRepresentation_mul_apply, B_rep]

theorem rep_zero (v : V) : ρ cs (gg ^ (0 : ℤ)) v = v := by rw [zpow_zero, F16.Glue.geometricRepresentation_one_apply]

theorem X_S (k : ℤ) (v : V) : (GG).X ((tw cs χ hM m).S k v) = (((-1 : ℝ) ^ m) ^ k) • ρ cs (gg ^ k) ((GG).X v) := by
  have h := (SGINST.deck cs χ hM).X_comm k v
  change (GG).X ((((-1 : ℝ) ^ k)) • ρ cs (gg ^ k) v) = ((-1 : ℝ) ^ k) • ρ cs (gg ^ k) ((GG).X v) at h
  rw [map_smul] at h
  have h' := smul_right_injective _ (zpow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)) h
  rw [tw_apply, map_smul, h']

variable {m} {x y : B → ℤ × (B →₀ ℝ)} (hm2 : 2 ≤ m) (hx : Lst cs χ m x) (hy : Lst cs χ m y) {u : W}
  (hl : ∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y j, ρ cs u (lw χ (y j))))

include hm2 in
theorem ord_lt : 2 * (χ.order : ℤ) + 2 ≤ per χ m := by
  unfold per
  have : (2 : ℤ) * χ.order ≤ m * χ.order := mul_le_mul_of_nonneg_right (by exact_mod_cast hm2) (by positivity)
  linarith

include hM hm2 hx hy hl in
/-- the products of the weights of the two facets, in the window of the column -/
theorem claimA (i j : B) : (GG).B (ρ cs u ((GG).X (y j).2)) ((GG).X (x i).2)
    = (GG).B ((GG).X (y j).2) (ρ cs (gg ^ (kp (x i).1 (y j).1)) ((GG).X (x i).2)) := by
  have hbx := hx.bs cs χ hM m
  have hby := hy.bs cs χ hM m
  have hord := ord_lt cs χ hm2
  have ho : (0 : ℤ) ≤ χ.order := by positivity
  rcases lkd_cases cs χ hM m (hx.lbl i) (hy.lbl j) (hl i j) with ⟨hc, w, h1, h2⟩ | ⟨k, k', w, h1, h2, h3, h4⟩
  · change ρ cs w ((GG).X (x i).2) = (GG).X (x i).2 at h1
    change ρ cs w ((GG).X (y j).2) = ρ cs u ((GG).X (y j).2) at h2
    rw [← h2]
    conv_lhs => rw [← h1]
    rw [B_rep]
    by_cases ht : (x i).1 ≤ (y j).1
    · rw [kp, ite_eq_left ht, rep_zero]
    · rw [kp, ite_eq_right ht]
      rcases hc with hc | ⟨hc, -⟩
      · exact absurd (by rw [hc]) ht
      · have h5 := hc 0
        have hs : sh cs χ m 0 (x i) = x i := by
          unfold sh; rw [zero_mul, add_zero, zpow_zero, zpow_zero, one_smul, F16.Glue.geometricRepresentation_one_apply]
        rw [hs] at h5
        have h6 := h5 (by omega) (by have := (hy.lbl j).2.1; have := (hx.lbl i).2.2; omega)
        refine (wt_step cs χ hM _ _ ?_).symm
        rw [B_eq, F16.Glue.geometricForm_comm]
        change 2 * M.geometricForm (y j).2 (lw χ (x i)) = 0
        rw [h6, mul_zero]
  · change ρ cs w (ρ cs (gg ^ k) ((GG).X (x i).2)) = (GG).X (x i).2 at h3
    change ρ cs w (ρ cs (gg ^ k') ((GG).X (y j).2)) = ρ cs u ((GG).X (y j).2) at h4
    rw [← h4]
    conv_lhs => rw [← h3]
    rw [B_rep, iso_pow]
    congr 3
    exact congrArg _ (kp_unique (L := per χ m) (hx.lbl i).2.1 (hx.lbl i).2.2 (hy.lbl j).2.1 (hy.lbl j).2.2 (by linarith) (by linarith))

include hM hx in
/-- the products of the weights of one facet do not depend on the window -/
theorem claimB (i i' : B) (t : ℤ) : (GG).B (ρ cs (gg ^ (kp (x i).1 t)) ((GG).X (x i).2)) (ρ cs (gg ^ (kp (x i').1 t)) ((GG).X (x i').2))
    = (GG).B ((GG).X (x i).2) ((GG).X (x i').2) := by
  have hbx := hx.bs cs χ hM m
  by_cases h1 : (x i).1 ≤ t <;> by_cases h2 : (x i').1 ≤ t
  · rw [kp, kp, ite_eq_left h1, ite_eq_left h2, rep_zero, rep_zero]
  · rw [kp, kp, ite_eq_left h1, ite_eq_right h2, rep_zero]
    exact wt_step cs χ hM _ _ (hbx.van i i' (by omega))
  · rw [kp, kp, ite_eq_right h1, ite_eq_left h2, rep_zero, (GG).symm, (GG).symm ((GG).X (x i).2)]
    exact wt_step cs χ hM _ _ (hbx.van i' i (by omega))
  · rw [kp, kp, ite_eq_right h1, ite_eq_right h2, B_rep]

include hM hm2 hx hy hl in
/-- UNWINDING: the matrix of the linked pair is the matrix of the window expansion of the weights. -/
theorem unwind {P : Matrix B B ℝ} (hP : ∀ j, ρ cs u (lw χ (y j)) = ∑ i, P i j • lw χ (x i)) (j : B) :
    (GG).X (y j).2 = ∑ i, P i j • ρ cs (gg ^ (kp (x i).1 (y j).1)) ((GG).X (x i).2) := by
  have hbx := hx.bs cs χ hM m
  have hL0 := per_pos cs χ m
  have hC := clu_lft (T := tw cs χ hM m) hL0 (eps_ne m) hbx
  rw [← sub_eq_zero]
  refine hC.span ((y j).1 + 1 - per χ m) _ fun s h1 h2 v hv => ?_
  obtain ⟨i', k, rfl, rfl⟩ := (mem_lft hL0 hbx).mp hv
  have hk : k = kp (x i').1 (y j).1 := kp_unique (L := per χ m) (hx.lbl i').2.1 (hx.lbl i').2.2 (hy.lbl j).2.1 (hy.lbl j).2.2
    (by linarith) (by linarith)
  subst hk
  rw [X_S, map_smul, LinearMap.smul_apply, smul_eq_mul, (GG).symm, map_sub, LinearMap.sub_apply]
  rw [← claimA cs χ hM hm2 hx hy hl i' j]
  have h3 : ρ cs u ((GG).X (y j).2) = ∑ i, P i j • (GG).X (x i).2 := hP j
  rw [h3, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_congr rfl fun i _ => ?_, sub_self, mul_zero]
  rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, claimB cs χ hM hx]

theorem lcM_eq (P : Matrix B B ℝ) (i j : B) : lcM m x y P i j * (((-1 : ℝ) ^ m) ^ (kp (x i).1 (y j).1)) = P i j := by
  unfold lcM kp
  rw [Matrix.of_apply]
  split_ifs with h
  · rw [zpow_zero, mul_one]
  · rw [zpow_neg_one, mul_right_comm, mul_inv_cancel₀ (eps_ne m), one_mul]

include hM hm2 hx hy hl in
theorem lpair {P : Matrix B B ℝ} (hP : ∀ j, ρ cs u (lw χ (y j)) = ∑ i, P i j • lw χ (x i)) :
    LPair (tw cs χ hM m) (fun i => (x i).2) (fun j => (y j).2) (fun i => (x i).1) (fun j => (y j).1) (lcM m x y P) := by
  have hbx := hx.bs cs χ hM m
  have hby := hy.bs cs χ hM m
  have hL0 := per_pos cs χ m
  have hord := ord_lt cs χ hm2
  have ho : (0 : ℤ) ≤ χ.order := by positivity
  refine ⟨hbx, hby, fun i j k h1 h2 => ?_, fun j => ?_⟩
  · rw [SGINST.gal_h] at h1
    rcases lkd_cases cs χ hM m (hx.lbl i) (hy.lbl j) (hl i j) with ⟨hc, -⟩ | ⟨k0, k', w, h3, h4, -⟩
    · rcases hc with hc | ⟨-, hc⟩
      · exfalso
        rw [hc] at h1 h2
        rcases le_or_gt k 0 with hk | hk
        · have := mul_nonpos_of_nonpos_of_nonneg hk hL0.le; linarith
        · have : 1 * per χ m ≤ k * per χ m := mul_le_mul_of_nonneg_right hk hL0.le; linarith
      · have h5 := hc k
        change 0 ≤ ((y j).1 + k * per χ m) - (x i).1 → ((y j).1 + k * per χ m) - (x i).1 < per χ m → _ at h5
        have h6 := h5 (by linarith) (by linarith)
        rw [B_eq, F16.Glue.geometricForm_comm]
        change 2 * M.geometricForm (x i).2 (lw χ (sh cs χ m k (y j))) = 0
        rw [h6, mul_zero]
    · exfalso
      have e1 : (k - (k' - k0)) * per χ m < 1 * per χ m := by linarith
      have e2 : 0 * per χ m < (k - (k' - k0)) * per χ m := by linarith
      have := lt_of_mul_lt_mul_right e1 hL0.le
      have := lt_of_mul_lt_mul_right e2 hL0.le
      omega
  · have h1 := unwind cs χ hM hm2 hx hy hl hP j
    have h2 := (GG).X_sub (y j).2
    change (y j).2 = ∑ i, lcM m x y P i j • (tw cs χ hM m).S (kp (x i).1 (y j).1) (x i).2
    conv_lhs => rw [← h2, h1]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← smul_sub, tw_apply, smul_smul, lcM_eq]
    congr 1
    have h3 : (GG).c (ρ cs (gg ^ (kp (x i).1 (y j).1)) ((GG).X (x i).2)) = ρ cs (gg ^ (kp (x i).1 (y j).1)) ((GG).c ((GG).X (x i).2)) := by
      change ρ cs gg _ = ρ cs _ (ρ cs gg _)
      rw [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply, ← zpow_one_add, ← zpow_add_one, add_comm]
    rw [h3, ← map_sub, (GG).X_sub]

theorem wt_sin (m : ℕ) (φ : ℝ) (hφ : Real.sin φ ≠ 0) : ∀ n : ℕ, 1 ≤ n →
    Real.sin φ * wt (2 * Real.cos (m * φ)) 1 (Real.sin (((m : ℝ) - 1) * φ) / Real.sin φ) n = Real.sin (((m : ℝ) * ((n : ℝ) - 1) + 1) * φ)
  | 0, h => by omega
  | 1, _ => by simp [wt]
  | 2, _ => by
    have e : Real.sin φ * wt (2 * Real.cos (m * φ)) 1 (Real.sin (((m : ℝ) - 1) * φ) / Real.sin φ) 2
        = 2 * Real.cos (m * φ) * Real.sin φ + Real.sin (((m : ℝ) - 1) * φ) := by
      rw [show wt (2 * Real.cos (m * φ)) 1 (Real.sin (((m : ℝ) - 1) * φ) / Real.sin φ) 2
        = 2 * Real.cos (m * φ) + Real.sin (((m : ℝ) - 1) * φ) / Real.sin φ from rfl]
      field_simp
    rw [e, show ((m : ℝ) - 1) * φ = m * φ - φ by ring, show ((m : ℝ) * (((2 : ℕ) : ℝ) - 1) + 1) * φ = m * φ + φ by push_cast; ring,
      Real.sin_sub, Real.sin_add]; ring
  | n + 3, _ => by
    have h1 := wt_sin m φ hφ (n + 2) (by omega)
    have h2 := wt_sin m φ hφ (n + 1) (by omega)
    rw [wt_rec, one_mul, mul_sub, h2, mul_left_comm, h1,
      show ((m : ℝ) * (((n + 3 : ℕ) : ℝ) - 1) + 1) * φ = ((m : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) + 1) * φ + m * φ by push_cast; ring,
      show ((m : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) + 1) * φ = ((m : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) + 1) * φ - m * φ by push_cast; ring,
      Real.sin_sub, Real.sin_add]; ring

/-- the angle `mφ` is below the root of the cost equation -/
theorem ang_lt {h m : ℕ} (h2 : 2 ≤ h) (hm : 2 ≤ m) {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < Real.pi / h)
    (hr : FUSSK.ff h (Real.sin (((m : ℝ) - 1) * (Real.pi / (m * h + 2))) / Real.sin (Real.pi / (m * h + 2))) ω = 0) :
    (m : ℝ) * (Real.pi / (m * h + 2)) < ω := by
  have hpi := Real.pi_pos
  have h2r : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hLr : (0 : ℝ) < m * h + 2 := by positivity
  set φ := Real.pi / ((m : ℝ) * h + 2) with hφ
  have hφ0 : 0 < φ := by positivity
  have hLφ : ((m : ℝ) * h + 2) * φ = Real.pi := by rw [hφ]; field_simp
  have hmφ : (m : ℝ) * φ * h = Real.pi - 2 * φ := by linarith
  have hmh : 0 < (m : ℝ) * h * φ := by positivity
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have hs2 : 0 < Real.sin (m * φ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hk : 0 ≤ Real.sin (((m : ℝ) - 1) * φ) / Real.sin φ :=
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by linarith) hφ0.le) (by nlinarith)) hs.le
  have hval : 0 < FUSSK.ff h (Real.sin (((m : ℝ) - 1) * φ) / Real.sin φ) (m * φ) := by
    unfold FUSSK.ff
    have e1 : Real.sin (((h : ℝ) + 1) * (m * φ)) = Real.sin (2 * φ - m * φ) := by
      rw [show ((h : ℝ) + 1) * (m * φ) = Real.pi - (2 * φ - m * φ) by linarith, Real.sin_pi_sub]
    have e2 : Real.sin ((h : ℝ) * (m * φ)) = Real.sin (2 * φ) := by
      rw [show (h : ℝ) * (m * φ) = Real.pi - 2 * φ by linarith, Real.sin_pi_sub]
    have e3 : Real.sin (((m : ℝ) - 1) * φ) / Real.sin φ * Real.sin (2 * φ) = 2 * Real.cos φ * Real.sin (((m : ℝ) - 1) * φ) := by
      rw [Real.sin_two_mul]; field_simp
    rw [e1, e2, e3]
    have e4 : Real.sin (2 * φ - m * φ) + 2 * Real.cos φ * Real.sin (((m : ℝ) - 1) * φ) = Real.sin (m * φ) := by
      rw [show 2 * φ - m * φ = φ - ((m : ℝ) - 1) * φ by ring, show (m : ℝ) * φ = φ + ((m : ℝ) - 1) * φ by ring, Real.sin_sub, Real.sin_add]; ring
    rw [e4]; exact hs2
  by_contra hcon
  rw [not_lt] at hcon
  have hlow := FUSSK.root_low h2 hk hω0 hω1 hr
  rcases eq_or_lt_of_le hcon with h' | h'
  · rw [← h', hr] at hval; exact lt_irrefl _ hval
  · have h3 : (m : ℝ) * φ < Real.pi / h := by rw [lt_div_iff₀ (by linarith)]; linarith
    have := FUSSK.ff_anti h2 hk hlow h' h3
    linarith

end

theorem unitProof_FUSSP1 : UNIT_FUSSP1 := by
  classical
  intro B W _ _ M _ _ cs hM χ m hm x y hx hy u hl P hP
  have hLP := lpair cs χ hM hm hx hy hl hP
  have hcov := SGINST.cov cs χ hM
  have h2 := two_le_ord cs χ hM
  have hL0 := per_pos cs χ m
  have hL : 2 * ((SGINST.gal cs χ hM).h : ℤ) + 2 ≤ per χ m := ord_lt cs χ hm
  have hpi := Real.pi_pos
  have h2r : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hLr : (0 : ℝ) < m * χ.order + 2 := by positivity
  set φ := Real.pi / ((m : ℝ) * χ.order + 2) with hφ
  have hφ0 : 0 < φ := by positivity
  have hLφ : ((m : ℝ) * χ.order + 2) * φ = Real.pi := by rw [hφ]; field_simp
  have hmh : 0 < (m : ℝ) * χ.order * φ := by positivity
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  set k := Real.sin (((m : ℝ) - 1) * φ) / Real.sin φ with hk
  have hk0 : 0 < k := div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) hφ0) (by nlinarith)) hs
  obtain ⟨ω, ⟨hω0, hω1, hω2⟩, -⟩ := FUSSK.root_unique h2 hk0.le
  have hlt := ang_lt h2 hm hω0 hω1 hω2
  rw [← hφ] at hlt
  obtain ⟨v, v', m0, δ0, Δ0, δ, K0, hc, htwo⟩ := FUSSK.two cs χ hM hk0.le hω0 hω1 hω2
  obtain ⟨Φ, hΦ⟩ := SGINST.finite_roots cs χ hM
  have hωpi : ω ≤ Real.pi := hω1.le.trans (div_le_self hpi.le (by linarith))
  have hcos : Real.cos ω < Real.cos (m * φ) := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hωpi hlt
  have hsgn := hLP.sign hcov (eps_ne m) hL hc htwo hk0 (M := 2 * Real.cos (m * φ)) (by nlinarith) Φ hΦ
  have hEr : ∀ i j, 1 ≤ El (per χ m) (x i).1 (y j).1 ∧ El (per χ m) (x i).1 (y j).1 ≤ per χ m := fun i j =>
    El_range (hx.lbl i).2.1 (hx.lbl i).2.2 (hy.lbl j).2.1 (hy.lbl j).2.2
  have hmat : fsM χ m x y P = Real.sin φ • Nw (per χ m) (fun i => (x i).1) (fun j => (y j).1) (lcM m x y P) (wt (2 * Real.cos (m * φ)) 1 k) := by
    ext i j
    have hr := hEr i j
    have hw := wt_sin m φ hs.ne' (El (per χ m) (x i).1 (y j).1).toNat (by omega)
    have hcast : (((El (per χ m) (x i).1 (y j).1).toNat : ℕ) : ℝ) = ((El (per χ m) (x i).1 (y j).1 : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ El (per χ m) (x i).1 (y j).1)
    rw [hcast] at hw
    rw [Matrix.smul_apply, smul_eq_mul]
    change P i j * Real.sin _ = Real.sin φ * (wt _ 1 k _ * lcM m x y P i j)
    rw [← mul_assoc, hk, hw]
    unfold El kp lcM
    rw [Matrix.of_apply]
    have e0 : ((m : ℝ) * (((y j).1 : ℝ) - ((x i).1 : ℝ)) + 1) * Real.pi / ((m : ℝ) * χ.order + 2) = ((m : ℝ) * (((y j).1 : ℝ) - ((x i).1 : ℝ)) + 1) * φ := by
      rw [hφ]; ring
    rw [e0]
    split_ifs with h
    · push_cast
      rw [show ((m : ℝ) * (((y j).1 : ℝ) + 1 - (((x i).1 : ℝ) + 0 * (per χ m : ℝ)) - 1) + 1) * φ
        = ((m : ℝ) * (((y j).1 : ℝ) - ((x i).1 : ℝ)) + 1) * φ by ring]; ring
    · have e1 : ((per χ m : ℤ) : ℝ) = (m : ℝ) * χ.order + 2 := by unfold per; push_cast; ring
      push_cast
      rw [e1, show ((m : ℝ) * (((y j).1 : ℝ) + 1 - (((x i).1 : ℝ) + -1 * ((m : ℝ) * χ.order + 2)) - 1) + 1) * φ
        = ((m : ℝ) * (((y j).1 : ℝ) - ((x i).1 : ℝ)) + 1) * φ + m * Real.pi by rw [← hLφ]; ring, Real.sin_add_nat_mul_pi]
      have := eps_zz m 1
      rw [zpow_one] at this
      linear_combination (-(P i j * Real.sin (((m : ℝ) * (((y j).1 : ℝ) - ((x i).1 : ℝ)) + 1) * φ))) * this
  refine ⟨fun i j hP0 => ?_, ?_, ?_⟩
  · have hr := hEr i j
    have hE : ((y j).1 - (x i).1) % per χ m = El (per χ m) (x i).1 (y j).1 - 1 :=
      (dm hL0 (x := El (per χ m) (x i).1 (y j).1 - 1) (k := kp (x i).1 (y j).1) (by omega) (by omega) (by unfold El; ring)).2
    rw [hE]
    have hG0 : lcM m x y P i j ≠ 0 := fun h => hP0 (by rw [← lcM_eq (m := m) (x := x) (y := y) P i j, h, zero_mul])
    by_cases hcom : ∃ i', (y j).1 = (x i').1 ∧ (y j).2 = (x i').2
    · obtain ⟨i', h3, h4⟩ := hcom
      have h5 := hLP.G_unit hcov (eps_ne m) hL h3 h4 i
      rw [h5] at hG0
      have h6 : i = i' := by by_contra hne; exact hG0 (ite_eq_right hne)
      subst h6
      unfold El kp
      rw [h3, ite_eq_left le_rfl]
      have : (0 : ℤ) ≤ χ.order := by positivity
      linarith
    · by_contra hcon
      exact hG0 (hLP.G_out hcov (eps_ne m) hL (fun i' h3 h4 => hcom ⟨i', h3, h4⟩) (Or.inr (by rw [SGINST.gal_h]; omega)))
  · rw [hmat, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hs.ne') hsgn.1
  · rw [hmat, Matrix.det_smul, sign_mul, sign_pos (pow_pos hs _), one_mul]
    exact hsgn.2

end FUSSP1

namespace FUSSP1

open F1 F16 F74 Finset MGAL

section

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) (m : ℕ)

local notation "ρ" => CoxeterSystem.geometricRepresentation

local notation "GG" => SGINST.gal cs χ hM

/-- the time of a node in the initial m-cluster -/
def t0 (i : B) : ℤ := if χ.colour i then 1 else 0

/-- the initial m-cluster: the nodes of one colour at the time 0, the others at the time 1 -/
noncomputable def x0 (i : B) : ℤ × (B →₀ ℝ) := (t0 cs χ i, SGINST.rt cs χ (t0 cs χ i) i)

theorem col_t0 (i : B) : χ.colour i = SGINST.tc (t0 cs χ i) := by
  unfold t0 SGINST.tc
  cases h : χ.colour i <;> simp

include hM in
/-- Every `W` and `m ≥ 1` has an m-cluster. -/
theorem lst_x0 (hm : 1 ≤ m) : Lst cs χ m (x0 cs χ) := by
  have h2 := two_le_ord cs χ hM
  have hper : (4 : ℤ) ≤ per χ m := by
    unfold per
    have : (1 : ℤ) * 2 ≤ m * χ.order := mul_le_mul (by exact_mod_cast hm) (by exact_mod_cast h2) (by norm_num) (by positivity)
    linarith
  have hr : ∀ i, t0 cs χ i = 0 ∨ t0 cs χ i = 1 := fun i => by unfold t0; split_ifs <;> simp
  have hfr : ∀ i, (x0 cs χ i).2 ∈ (GG).Fr (x0 cs χ i).1 := fun i => (SGINST.mem_Frm cs χ).mpr ⟨i, col_t0 cs χ i, rfl⟩
  refine ⟨fun i => ⟨⟨i, col_t0 cs χ i, rfl⟩, ?_, ?_⟩, ?_, ?_⟩
  · change 0 ≤ t0 cs χ i; rcases hr i with h | h <;> omega
  · change t0 cs χ i < _; rcases hr i with h | h <;> omega
  · intro i j h
    have h1 : t0 cs χ i = t0 cs χ j := congrArg Prod.fst h
    have h3 : SGINST.rt cs χ (t0 cs χ i) i = SGINST.rt cs χ (t0 cs χ j) j := congrArg Prod.snd h
    rw [← h1] at h3
    exact SGINST.rt_inj cs χ _ h3
  · intro i j hij k h0 h1
    have hne : ∀ t, SGINST.rt cs χ t i ≠ SGINST.rt cs χ t j := fun t h => hij (SGINST.rt_inj cs χ t h)
    change 0 ≤ (t0 cs χ i + k * per χ m) - t0 cs χ j at h0
    change (t0 cs χ i + k * per χ m) - t0 cs χ j < per χ m at h1
    have key : (GG).B ((GG).X ((tw cs χ hM m).S k (x0 cs χ i).2)) (x0 cs χ j).2 = 0 := by
      have hk : k = 0 ∨ k = 1 := by
        have e1 : k * per χ m < 2 * per χ m := by rcases hr i with h | h <;> rcases hr j with h' | h' <;> rw [h, h'] at h1 <;> linarith
        have e2 : (-1) * per χ m < k * per χ m := by rcases hr i with h | h <;> rcases hr j with h' | h' <;> rw [h, h'] at h0 <;> linarith
        have := lt_of_mul_lt_mul_right e1 (by linarith)
        have := lt_of_mul_lt_mul_right e2 (by linarith)
        omega
      rcases hk with rfl | rfl
      · rw [(tw cs χ hM m).zero]
        rcases hr i with h | h <;> rcases hr j with h' | h'
        · refine (GG).wt_orth (t := 0) (by have := hfr i; change _ ∈ (GG).Fr (t0 cs χ i) at this; rwa [h] at this)
            (by have := hfr j; change _ ∈ (GG).Fr (t0 cs χ j) at this; rwa [h'] at this) ?_
          change SGINST.rt cs χ (t0 cs χ i) i ≠ SGINST.rt cs χ (t0 cs χ j) j
          rw [h, h']; exact hne 0
        · rw [h, h'] at h0; omega
        · refine (GG).wt_adj (t := 0) (by have := hfr i; change _ ∈ (GG).Fr (t0 cs χ i) at this; rwa [h] at this)
            (by have := hfr j; change _ ∈ (GG).Fr (t0 cs χ j) at this; rwa [h'] at this)
        · refine (GG).wt_orth (t := 1) (by have := hfr i; change _ ∈ (GG).Fr (t0 cs χ i) at this; rwa [h] at this)
            (by have := hfr j; change _ ∈ (GG).Fr (t0 cs χ j) at this; rwa [h'] at this) ?_
          change SGINST.rt cs χ (t0 cs χ i) i ≠ SGINST.rt cs χ (t0 cs χ j) j
          rw [h, h']; exact hne 1
      · rw [(tw cs χ hM m).one, Xdeck, (GG).euler']
        rcases hr i with h | h <;> rcases hr j with h' | h'
        · rw [h, h'] at h1; omega
        · rw [(GG).wt_adj (t := 0) (by have := hfr j; change _ ∈ (GG).Fr (t0 cs χ j) at this; rwa [h'] at this)
            (by have := hfr i; change _ ∈ (GG).Fr (t0 cs χ i) at this; rwa [h] at this)]; simp
        · rw [h, h'] at h1; omega
        · rw [h, h'] at h1; omega
    rw [B_eq] at key
    rw [F16.Glue.geometricForm_comm]
    change M.geometricForm ((GG).X ((tw cs χ hM m).S k (x0 cs χ i).2)) (x0 cs χ j).2 = 0
    linarith

end

end FUSSP1
