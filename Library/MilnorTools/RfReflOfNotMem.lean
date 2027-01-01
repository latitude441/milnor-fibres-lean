/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ParkingComplex.Step79.Basic
public import Library.ParkingComplex.Step84.Plugs
public import Library.ParkingComplex.Step24.Glue
public import Library.MilnorTools.PureMinusOne

@[expose] public section

/-!
# The sign law for the elapsed-time matrix

Setting. `W` is finite and irreducible with a bipartite Coxeter element `c`. The frame `Fr t` is the set of the roots of the colour of the time `t`, moved by the first `t` colour reflections; `x_a = (1 - c)⁻¹ a`. A cluster `C`, lifted to all integer times, is a choice `C t ⊆ Fr t`, periodic up to `-c` with the period `h + 2`. For two clusters `a`, `b`, `G` is the matrix of the coordinates of the `b_j` in the lifts of the `a_i` in the window that ends one unit after `b_j`, and `E_ij` is the elapsed time in this window.

CLAIM (`signAngle`, `mSign`). For `0 < ϑ < π/(h + 1)`, `det(sin(E_ij ϑ) G_ij)` has the same sign as `det G`. For `ϑ = π/(h + 2)` this is the sign law `MSign`.

HAND PROOF.
1. (`run_end`) The product of the reflections of the letters of a cluster over one period is `c`. It fixes the weights of the later letters and applies `c` to those of the earlier ones.
2. (`Ch.forward`, `Ch.backward`, `chain_low`, `chain_high`, `pf_le`) The partial products applied to a weight go down in the order given by reflections in positive roots. So the linear form that agrees with a function `u` on the letters of a cluster is `≤ u` on all roots of the window, if `u` has nonnegative slack in the mesh relations.
3. (`cov`, `del_pc`, `del_pd`) In each window each vector is a nonnegative combination of the letters of one cluster. Let `P_t` be the projection that removes the coordinates of `C t`, and `Q_t` the one that removes those of `D t`. With step 2, the projection of a positive root is a nonnegative combination of positive roots, and its cost does not grow.
4. (`Adm`, `step_back`, `step_forw`) Call a root admissible at the cut `t` if it is `≤ 0` against the weights of `C` and `≥ 0` against those of `D`. The two projections keep nonnegative combinations of admissible positive roots.
5. (`clock`, `TG.step`) The cost `v_i sin((s - t + 1) π/(h + 1))`, `v` the Perron vector, has nonnegative slack. By the formula for `sin(x - 1) + sin(x + 1)`, the costs of the two projections of a root together are at most `m₀ = 2 cos(π/(h + 1))` times its cost.
6. (`Sq`, `eigen`) Let the matrix with the entries `[E_ij] G_ij` have a kernel vector `q`, where `[0] = 0`, `[1] = 1`, `[j+2] = μ[j+1] - σ[j]`. The sum of the projected letters with the coefficients `q_b [j]` is an eigenvector of `M = σP + Q` with the eigenvalue `μ`.
7. (`Sq_zero_of_gt`, `growth_zero`, `nonvanish`) The powers of `M` grow at most as a polynomial times `m₀^r`, for `0 ≤ σ ≤ 1`, by step 5. So for `μ > m₀` the eigenvector is `0`, and then `q = 0`. For `σ = 0`, `μ ≠ 0` the operator `Q` is nilpotent, and again `q = 0`.
8. (`det_ne_zero`, `sign`) So the determinant of `([E_ij] G_ij)` is not `0` on the region `μ > m₀`, `0 ≤ σ ≤ 1` and on the line `σ = 0`, `μ ≠ 0`. Join the point `(μ, 1)` to `(1, 0)` in this region. The determinant is continuous and keeps its sign. At `(1, 0)` all brackets with `E ≥ 1` are `1`, and the entries of `G` with `E = 0` are `0`. So the determinant there is `det G`.
9. (`brk_sin`) For `μ = 2 cos ϑ`, `σ = 1`, `[E] = sin(Eϑ)/sin ϑ`. As `ϑ < π/(h + 1)`, `μ > m₀`. So the claim follows.
The second half of the file (`gal`, `deck`, `base_of_cluster`, `cov0`, `cov`) proves that the frames and the clusters of `(W, χ)` have all the abstract properties used above.

FIDELITY. This is a support file. It states no numbered result of the paper. The claim holds for each finite irreducible Coxeter system and each two-colouring, with no hypothesis, and without a computation for the single types.
-/

namespace SIGN1GAL

open F1 F16

def UNIT_SIGN1GAL : Prop :=
  (∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ χ : Bicolouring cs, F79.MSign cs χ) ∧
  (∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ϑ : ℝ), 0 < ϑ → ϑ < Real.pi / ((χ.order : ℝ) + 1) →
    ∀ (a a' : B → B →₀ ℝ), Function.Injective a → Function.Injective a' →
      F74.IsCluster χ (Finset.univ.image a) → F74.IsCluster χ (Finset.univ.image a') →
      ∀ G : Matrix B B ℝ, (∀ j, a' j = ∑ i, G i j • F79.winLift χ (HXT41.levIdx χ (a' j) + 1) (a i)) →
        SignType.sign (Matrix.det (Matrix.of fun i j =>
            Real.sin ((F79.elapsed χ (HXT41.levIdx χ (a' j) + 1) (a i) : ℝ) * ϑ) * G i j)) =
          SignType.sign (Matrix.det G))

end SIGN1GAL

open Finset

namespace SGAL

/-- The frame data of a bipartite gallery over all integer times: roots of square length two. -/
structure Gal (V : Type*) [AddCommGroup V] [Module ℝ V] where
  B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  symm : ∀ u v, B u v = B v u
  c : V →ₗ[ℝ] V
  iso : ∀ u v, B (c u) (c v) = B u v
  X : V →ₗ[ℝ] V
  X_sub : ∀ v, X v - c (X v) = v
  cX : ∀ v, X (c v) = c (X v)
  h : ℕ
  two_le : 2 ≤ h
  Fr : ℤ → Finset V
  norm : ∀ {t : ℤ} {a : V}, a ∈ Fr t → B a a = 2
  orth : ∀ {t : ℤ} {a b : V}, a ∈ Fr t → b ∈ Fr t → a ≠ b → B a b = 0
  neg_mem : ∀ {t : ℤ} {a : V}, a ∈ Fr (t + h) ↔ -a ∈ Fr t
  c_mem : ∀ {t : ℤ} {a : V}, a ∈ Fr (t + 2) ↔ ∃ b ∈ Fr t, c b = a
  wt_pos : ∀ {t s : ℤ} {a p : V}, a ∈ Fr t → t ≤ s → s < t + h → p ∈ Fr s → 0 ≤ B (X a) p
  wt_orth : ∀ {t : ℤ} {a b : V}, a ∈ Fr t → b ∈ Fr t → a ≠ b → B (X a) b = 0
  wt_adj : ∀ {t : ℤ} {a b : V}, a ∈ Fr (t + 1) → b ∈ Fr t → B (X a) b = 0
  mesh : ∀ {t : ℤ} {a : V}, a ∈ Fr t → a + c a = ∑ b ∈ Fr (t + 1), B a b • b
  mesh_nonneg : ∀ {t : ℤ} {a b : V}, a ∈ Fr t → b ∈ Fr (t + 1) → 0 ≤ B a b
  expand : ∀ (t : ℤ) (v : V),
    v = ∑ a ∈ Fr (t + 1), B (X a) v • a - ∑ b ∈ Fr t, B (c (X b)) v • b
  flip : ∀ {t s : ℤ} {p : V} (T : Finset V), T ⊆ Fr t → p ∈ Fr s → t < s → s < t + h →
    ∃ s', t < s' ∧ s' < t + h ∧ p - ∑ a ∈ T, B a p • a ∈ Fr s'

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (G : Gal V)

namespace Gal

theorem wt_self {t : ℤ} {a : V} (ha : a ∈ G.Fr t) : G.B (G.X a) a = 1 := by
  have h2 := G.norm ha
  have hx := G.X_sub a
  have e1 : G.B a a = G.B (G.X a - G.c (G.X a)) (G.X a - G.c (G.X a)) := by rw [hx]
  have e2 : G.B (G.X a) a = G.B (G.X a) (G.X a - G.c (G.X a)) := by rw [hx]
  simp only [map_sub, LinearMap.sub_apply] at e1 e2
  rw [G.iso, G.symm (G.c (G.X a)) (G.X a)] at e1
  linarith

/-- The Euler form identity `⟨a, c x_b⟩ = -⟨x_a, b⟩`. -/
theorem euler (a b : V) : G.B a (G.c (G.X b)) = -G.B (G.X a) b := by
  have h1 : G.B a (G.c (G.X b)) = G.B (G.X a - G.c (G.X a)) (G.c (G.X b)) := by rw [G.X_sub]
  have h2 : G.B (G.X a) b = G.B (G.X a) (G.X b - G.c (G.X b)) := by rw [G.X_sub]
  rw [h1, h2]
  simp only [map_sub, LinearMap.sub_apply]
  rw [G.iso]
  ring

theorem euler' (a b : V) : G.B (G.c (G.X b)) a = -G.B (G.X a) b := by
  rw [G.symm, G.euler]

theorem wt_nonpos {t s : ℤ} {a p : V} (ha : a ∈ G.Fr t) (h1 : t - G.h - 1 ≤ s) (h2 : s < t)
    (hp : p ∈ G.Fr s) : G.B (G.X a) p ≤ 0 := by
  have hn : -p ∈ G.Fr (s + G.h) := G.neg_mem.mpr (by simpa using hp)
  have h0 : 0 ≤ G.B (G.X a) (-p) := by
    rcases eq_or_lt_of_le h1 with he | hl
    · have : a ∈ G.Fr ((s + G.h) + 1) := by rwa [show (s + G.h) + 1 = t by omega]
      exact (G.wt_adj this hn).symm.le
    · exact G.wt_pos ha (by omega) (by omega) hn
  rw [map_neg] at h0
  linarith

theorem cwt_nonneg {t s : ℤ} {b p : V} (hb : b ∈ G.Fr t) (h1 : t < s) (h2 : s ≤ t + 1 + G.h)
    (hp : p ∈ G.Fr s) : 0 ≤ G.B (G.c (G.X b)) p := by
  rw [G.euler']
  have := G.wt_nonpos hp (by omega) h1 hb
  linarith

theorem c_mem' {t : ℤ} {a : V} (ha : a ∈ G.Fr t) : G.c a ∈ G.Fr (t + 2) := G.c_mem.mpr ⟨a, ha, rfl⟩

/-- The product of the reflections in the roots of `T` (pairwise orthogonal). -/
noncomputable def rf (T : Finset V) : V →ₗ[ℝ] V := LinearMap.id - ∑ a ∈ T, (G.B a).smulRight a

theorem rf_apply (T : Finset V) (v : V) : G.rf T v = v - ∑ a ∈ T, G.B a v • a := by
  simp [rf, LinearMap.sum_apply]

variable {G}

theorem B_sum_frame {t : ℤ} {T : Finset V} (hT : T ⊆ G.Fr t) {a : V} (ha : a ∈ G.Fr t) (f : V → ℝ)
    [Decidable (a ∈ T)] : G.B a (∑ b ∈ T, f b • b) = if a ∈ T then 2 * f a else 0 := by
  classical
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single a]
    · rw [G.norm ha]; ring
    · intro b hb hne; rw [G.orth ha (hT hb) hne.symm, mul_zero]
    · intro h'; exact absurd h h'
  · refine Finset.sum_eq_zero fun b hb => ?_
    rw [G.orth ha (hT hb) (fun e => h (e ▸ hb)), mul_zero]

theorem B_rf_frame {t : ℤ} {T : Finset V} (hT : T ⊆ G.Fr t) {a : V} (ha : a ∈ G.Fr t) (v : V)
    [Decidable (a ∈ T)] : G.B a (G.rf T v) = if a ∈ T then -G.B a v else G.B a v := by
  rw [rf_apply, map_sub, B_sum_frame hT ha]
  split_ifs <;> ring

theorem rf_iso {t : ℤ} {T : Finset V} (hT : T ⊆ G.Fr t) (u v : V) :
    G.B (G.rf T u) (G.rf T v) = G.B u v := by
  classical
  conv_lhs => rw [G.rf_apply T u, map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply]
  have : ∀ a ∈ T, G.B (G.B a u • a) (G.rf T v) = -(G.B a u * G.B a v) := by
    intro a ha
    rw [map_smul, LinearMap.smul_apply, B_rf_frame hT (hT ha), if_pos ha, smul_eq_mul]; ring
  rw [Finset.sum_congr rfl this, rf_apply, map_sub, map_sum]
  simp only [map_smul, smul_eq_mul, Finset.sum_neg_distrib]
  have : ∑ a ∈ T, G.B a v * G.B u a = ∑ a ∈ T, G.B a u * G.B a v :=
    Finset.sum_congr rfl fun a _ => by rw [G.symm u a]; ring
  rw [this]; ring

theorem rf_invol {t : ℤ} {T : Finset V} (hT : T ⊆ G.Fr t) (v : V) : G.rf T (G.rf T v) = v := by
  classical
  rw [G.rf_apply T (G.rf T v)]
  have : ∀ a ∈ T, G.B a (G.rf T v) • a = -(G.B a v • a) := by
    intro a ha; rw [B_rf_frame hT (hT ha), if_pos ha, neg_smul]
  rw [Finset.sum_congr rfl this, rf_apply, Finset.sum_neg_distrib]
  abel

theorem rf_insert {T : Finset V} [DecidableEq V] {a : V} (ha : a ∉ T) (v : V) :
    G.rf (insert a T) v = G.rf T v - G.B a v • a := by
  rw [rf_apply, rf_apply, Finset.sum_insert ha]; abel

/-- One more reflection of the same frame, applied first. -/
theorem rf_refl_of_notMem {t : ℤ} {T : Finset V} [DecidableEq V] (hT : T ⊆ G.Fr t) {a : V} (ha : a ∈ G.Fr t)
    (haT : a ∉ T) (v : V) : G.rf T (v - G.B a v • a) = G.rf (insert a T) v := by
  rw [rf_insert haT, map_sub, map_smul]
  have : G.rf T a = a := by
    rw [rf_apply, Finset.sum_eq_zero, sub_zero]
    intro b hb
    rw [G.orth (hT hb) ha (fun e => haT (e ▸ hb)), zero_smul]
  rw [this]

theorem refl_refl {t : ℤ} {a : V} (ha : a ∈ G.Fr t) (v : V) :
    (v - G.B a v • a) - G.B a (v - G.B a v • a) • a = v := by
  rw [map_sub, map_smul, G.norm ha, smul_eq_mul]
  module

theorem rf_insert_refl {t : ℤ} {T : Finset V} [DecidableEq V] (hT : T ⊆ G.Fr t) {a : V} (ha : a ∈ G.Fr t)
    (haT : a ∉ T) (v : V) : G.rf (insert a T) (v - G.B a v • a) = G.rf T v := by
  rw [← rf_refl_of_notMem hT ha haT, refl_refl ha]

variable (G)

/-- `Y` goes to `X` by increasing reflections in positive roots of time `t`. -/
inductive Ch (t : ℤ) : V → V → Prop
  | refl (X : V) : Ch t X X
  | step (Y X β : V) (s : ℤ) : β ∈ G.Fr s → t ≤ s → s < t + G.h → G.B β Y ≤ 0 →
      Ch t (Y - G.B β Y • β) X → Ch t Y X

variable {G}

theorem Ch.le {t : ℤ} {Y X : V} (hc : G.Ch t Y X) (σ : V →ₗ[ℝ] ℝ)
    (hσ : ∀ s p, t ≤ s → s < t + G.h → p ∈ G.Fr s → 0 ≤ σ p) : σ Y ≤ σ X := by
  induction hc with
  | refl X => exact le_rfl
  | step Y X β s hβ h1 h2 h3 _ ih =>
    refine le_trans ?_ ih
    rw [map_sub, map_smul, smul_eq_mul]
    nlinarith [hσ s β h1 h2 hβ]

/-- Lifting, forwards: reflect `Y` in any part of the frame `t`, keep `X`, go to the positive system `t+1`. -/
theorem Ch.forward {t : ℤ} {Y X : V} (hc : G.Ch t Y X) (hX : ∀ α ∈ G.Fr t, G.B α X ≤ 0) :
    ∀ T ⊆ G.Fr t, G.Ch (t + 1) (G.rf T Y) X := by
  classical
  induction hc with
  | refl X =>
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; rw [show G.rf ∅ X = X by simp [rf_apply]]; exact Ch.refl X
    | insert a T haT ih =>
      intro hT
      have ha : a ∈ G.Fr t := hT (mem_insert_self _ _)
      have hT' : T ⊆ G.Fr t := fun x hx => hT (mem_insert_of_mem hx)
      have hv : G.B a (G.rf (insert a T) X) = -G.B a X := by
        rw [B_rf_frame hT ha, if_pos (mem_insert_self _ _)]
      refine Ch.step _ _ (-a) (t + G.h) (G.neg_mem.mpr (by simpa using ha)) ?_ (by omega) ?_ ?_
      · have := G.two_le; omega
      · rw [map_neg, LinearMap.neg_apply, hv, neg_neg]; exact hX a ha
      · have : G.rf (insert a T) X - G.B (-a) (G.rf (insert a T) X) • (-a) = G.rf T X := by
          rw [map_neg, LinearMap.neg_apply, hv, rf_insert haT]; module
        rw [this]; exact ih hT'
  | step Y X β s hβ h1 h2 h3 _ ih =>
    intro T hT
    by_cases hF : β ∈ G.Fr t
    · by_cases hβT : β ∈ T
      · have := ih hX (T.erase β) (fun x hx => hT (mem_of_mem_erase hx))
        rwa [rf_refl_of_notMem (fun x hx => hT (mem_of_mem_erase hx)) hF (notMem_erase _ _),
          insert_erase hβT] at this
      · have := ih hX (insert β T) (insert_subset hF hT)
        rwa [rf_insert_refl hT hF hβT] at this
    · have hts : t < s := lt_of_le_of_ne h1 (fun e => hF (e ▸ hβ))
      obtain ⟨s', hs1, hs2, hs3⟩ := G.flip T hT hβ hts h2
      rw [← rf_apply] at hs3
      have key := ih hX T hT
      refine Ch.step _ _ (G.rf T β) s' hs3 (by omega) (by omega) ?_ ?_
      · rw [rf_iso hT]; exact h3
      · rw [rf_iso hT, ← map_smul, ← map_sub]; exact key

/-- Lifting, backwards: from the positive system `t+1` to the positive system `t`. -/
theorem Ch.backward {t : ℤ} {Y X : V} (hc : G.Ch (t + 1) Y X) (hX : ∀ α ∈ G.Fr t, 0 ≤ G.B α X) :
    ∀ T ⊆ G.Fr t, G.Ch t (G.rf T Y) X := by
  classical
  induction hc with
  | refl X =>
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; rw [show G.rf ∅ X = X by simp [rf_apply]]; exact Ch.refl X
    | insert a T haT ih =>
      intro hT
      have ha : a ∈ G.Fr t := hT (mem_insert_self _ _)
      have hT' : T ⊆ G.Fr t := fun x hx => hT (mem_insert_of_mem hx)
      have hv : G.B a (G.rf (insert a T) X) = -G.B a X := by
        rw [B_rf_frame hT ha, if_pos (mem_insert_self _ _)]
      refine Ch.step _ _ a t ha le_rfl ?_ ?_ ?_
      · have := G.two_le; omega
      · rw [hv]; have := hX a ha; linarith
      · have : G.rf (insert a T) X - G.B a (G.rf (insert a T) X) • a = G.rf T X := by
          rw [hv, rf_insert haT]; module
        rw [this]; exact ih hT'
  | step Y X β s hβ h1 h2 h3 _ ih =>
    intro T hT
    by_cases hF : -β ∈ G.Fr t
    · have e : Y - G.B β Y • β = Y - G.B (-β) Y • (-β) := by
        rw [map_neg, LinearMap.neg_apply]; module
      rw [e] at ih
      by_cases hβT : -β ∈ T
      · have := ih hX (T.erase (-β)) (fun x hx => hT (mem_of_mem_erase hx))
        rwa [rf_refl_of_notMem (fun x hx => hT (mem_of_mem_erase hx)) hF (notMem_erase _ _),
          insert_erase hβT] at this
      · have := ih hX (insert (-β) T) (insert_subset hF hT)
        rwa [rf_insert_refl hT hF hβT] at this
    · have hts : s < t + G.h := by
        refine lt_of_le_of_ne (by omega) (fun e => hF ?_)
        exact G.neg_mem.mp (e ▸ hβ)
      obtain ⟨s', hs1, hs2, hs3⟩ := G.flip T hT hβ (by omega) hts
      rw [← rf_apply] at hs3
      have key := ih hX T hT
      refine Ch.step _ _ (G.rf T β) s' hs3 (by omega) (by omega) ?_ ?_
      · rw [rf_iso hT]; exact h3
      · rw [rf_iso hT, ← map_smul, ← map_sub]; exact key

end Gal

end SGAL

open Finset

namespace SGAL

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {G : Gal V}

/-- A cluster, lifted to all integer times: ordered vanishing in every window of length `h + 2`; its weights separate. -/
structure Clu (G : Gal V) (C : ℤ → Finset V) : Prop where
  sub : ∀ t : ℤ, C t ⊆ G.Fr t
  deck : ∀ (t : ℤ) (a : V), a ∈ C t → -G.c a ∈ C (t + (G.h + 2))
  deck' : ∀ (t : ℤ) (a : V), a ∈ C (t + (G.h + 2)) → ∃ b ∈ C t, a = -G.c b
  van : ∀ (s s' : ℤ) (a b : V), a ∈ C s → b ∈ C s' → s < s' → s' < s + (G.h + 2) → G.B (G.X b) a = 0
  span : ∀ (t : ℤ) (v : V), (∀ s : ℤ, t ≤ s → s < t + (G.h + 2) → ∀ a ∈ C s, G.B (G.X a) v = 0) → v = 0

namespace Gal

variable (G) in
/-- The run of the reflections of `C` at the times `s0, ..., s0 + n - 1`. -/
noncomputable def run (C : ℤ → Finset V) (s0 : ℤ) : ℕ → V →ₗ[ℝ] V
  | 0 => LinearMap.id
  | n + 1 => (G.rf (C (s0 + n))).comp (run C s0 n)

theorem run_zero (C : ℤ → Finset V) (s0 : ℤ) (v : V) : G.run C s0 0 v = v := rfl

theorem run_succ (C : ℤ → Finset V) (s0 : ℤ) (n : ℕ) (v : V) :
    G.run C s0 (n + 1) v = G.rf (C (s0 + n)) (G.run C s0 n v) := rfl

theorem run_iso {C : ℤ → Finset V} (hC : ∀ t, C t ⊆ G.Fr t) (s0 : ℤ) (n : ℕ) (u v : V) :
    G.B (G.run C s0 n u) (G.run C s0 n v) = G.B u v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, run_succ, rf_iso (hC _), ih]

theorem rf_fix {T : Finset V} {v : V} (hv : ∀ a ∈ T, G.B a v = 0) : G.rf T v = v := by
  rw [rf_apply, Finset.sum_eq_zero, sub_zero]
  intro a ha; rw [hv a ha, zero_smul]

theorem run_before {C : ℤ → Finset V} (hC : Clu G C) (s0 : ℤ) (n0 : ℕ) (hn0 : n0 < G.h + 2) {j : V}
    (hj : j ∈ C (s0 + n0)) : ∀ n ≤ n0, G.run C s0 n (G.X j) = G.X j := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ, ih (by omega)]
    refine rf_fix fun a ha => ?_
    rw [G.symm]
    exact hC.van _ _ _ _ ha hj (by omega) (by omega)

theorem run_after {C : ℤ → Finset V} (hC : Clu G C) (s0 : ℤ) (n0 : ℕ) {j : V}
    (hj : j ∈ C (s0 + n0)) : ∀ n, n0 < n → n ≤ G.h + 2 → G.run C s0 n (G.X j) = G.c (G.X j) := by
  classical
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h1 h2
    rw [run_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hlt | rfl
    · rw [ih hlt (by omega)]
      refine rf_fix fun a ha => ?_
      rw [G.euler, hC.van _ _ _ _ hj ha (by omega) (by omega), neg_zero]
    · rw [run_before hC s0 n0 (by omega) hj n0 le_rfl, rf_apply, Finset.sum_eq_single j]
      · rw [G.symm, G.wt_self (hC.sub _ hj), one_smul]
        have := G.X_sub j
        rw [sub_eq_iff_eq_add] at this ⊢
        rw [add_comm]; exact this
      · intro b hb hne
        rw [G.symm, G.wt_orth (hC.sub _ hj) (hC.sub _ hb) hne.symm, zero_smul]
      · intro h; exact absurd hj h

/-- The whole run of one period is `c` (the deletion identity of FOUNDATIONS 2). -/
theorem run_end {C : ℤ → Finset V} (hC : Clu G C) (s0 : ℤ) (v : V) :
    G.run C s0 (G.h + 2) v = G.c v := by
  rw [← sub_eq_zero]
  refine hC.span (s0 + (G.h + 2)) _ fun s h1 h2 a ha => ?_
  obtain ⟨b, hb, rfl⟩ := hC.deck' (s - (G.h + 2)) a (by rwa [sub_add_cancel])
  obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, s - (G.h + 2) = s0 + n0 := ⟨(s - (G.h + 2) - s0).toNat, by omega⟩
  rw [hn0] at hb
  rw [map_neg, G.cX, map_neg, LinearMap.neg_apply, map_sub, G.iso]
  have := run_iso (fun t => hC.sub t) s0 (G.h + 2) (G.X b) v
  rw [run_after hC s0 n0 hb _ (by omega) le_rfl] at this
  rw [this]; ring

theorem chain_low {C : ℤ → Finset V} (hC : Clu G C) (s0 s1 : ℤ) {e : V} (he : e ∈ G.Fr s1)
    (h1 : s1 < s0 + (G.h + 2)) : ∀ n : ℕ, s0 + n ≤ s1 → G.Ch (s0 + n) (G.run C s0 n (G.X e)) (G.X e) := by
  intro n
  induction n with
  | zero => intro _; exact Ch.refl _
  | succ n ih =>
    intro hn
    push_cast at hn ⊢
    rw [← add_assoc, run_succ]
    refine Ch.forward (ih (by omega)) (fun α hα => ?_) _ (hC.sub _)
    rw [G.symm]
    exact G.wt_nonpos he (by omega) (by omega) hα

theorem chain_high {C : ℤ → Finset V} (hC : Clu G C) (s0 s1 : ℤ) {e : V} (he : e ∈ G.Fr s1)
    (h0 : s0 ≤ s1) : ∀ k n : ℕ, n + k = G.h + 2 → s1 < s0 + n →
      G.Ch (s0 + n) (G.run C s0 n (G.X e)) (G.c (G.X e)) := by
  intro k
  induction k with
  | zero =>
    intro n hn _
    rw [show n = G.h + 2 by omega, run_end hC]; exact Ch.refl _
  | succ k ih =>
    intro n hn hs
    have := ih (n + 1) (by omega) (by push_cast; omega)
    push_cast at this
    rw [← add_assoc, run_succ] at this
    have h2 := Ch.backward this (fun α hα => ?_) _ (hC.sub (s0 + n))
    · rwa [rf_invol (hC.sub _)] at h2
    · rw [G.symm]
      exact G.cwt_nonneg he hs (by omega) hα

variable (G) in
/-- The linear functional with the values `u s`, `u (s+1)` on the frames `s`, `s+1`. -/
noncomputable def phi (u : ℤ → V → ℝ) (s : ℤ) : V →ₗ[ℝ] ℝ :=
  ∑ a ∈ G.Fr (s + 1), u (s + 1) a • G.B (G.X a) - ∑ b ∈ G.Fr s, u s b • G.B (G.c (G.X b))

theorem phi_apply (u : ℤ → V → ℝ) (s : ℤ) (v : V) :
    G.phi u s v = ∑ a ∈ G.Fr (s + 1), u (s + 1) a * G.B (G.X a) v
      - ∑ b ∈ G.Fr s, u s b * G.B (G.c (G.X b)) v := by
  simp [phi, LinearMap.sum_apply]

theorem phi_hi (u : ℤ → V → ℝ) (s : ℤ) {a : V} (ha : a ∈ G.Fr (s + 1)) : G.phi u s a = u (s + 1) a := by
  classical
  rw [phi_apply, Finset.sum_eq_single a, G.wt_self ha, Finset.sum_eq_zero]
  · ring
  · intro b hb; rw [G.euler', G.wt_adj ha hb]; ring
  · intro b hb hne; rw [G.wt_orth hb ha hne, mul_zero]
  · intro h; exact absurd ha h

theorem phi_lo (u : ℤ → V → ℝ) (s : ℤ) {b : V} (hb : b ∈ G.Fr s) : G.phi u s b = u s b := by
  classical
  rw [phi_apply, Finset.sum_eq_zero (s := G.Fr (s + 1)), Finset.sum_eq_single b, G.euler', G.wt_self hb]
  · ring
  · intro a ha hne; rw [G.euler', G.wt_orth hb ha hne.symm]; ring
  · intro h; exact absurd hb h
  · intro a ha; rw [G.wt_adj ha hb, mul_zero]

variable (G) in
/-- Nonnegative mesh slacks at the middle columns `t, ..., t + h - 1`. -/
def Slack (t : ℤ) (u : ℤ → V → ℝ) : Prop :=
  ∀ s, t - 1 ≤ s → s < t - 1 + G.h → ∀ a ∈ G.Fr s,
    ∑ b ∈ G.Fr (s + 1), G.B a b * u (s + 1) b ≤ u s a + u (s + 2) (G.c a)

theorem phi_step (u : ℤ → V → ℝ) (s : ℤ)
    (hs : ∀ a ∈ G.Fr s, ∑ b ∈ G.Fr (s + 1), G.B a b * u (s + 1) b ≤ u s a + u (s + 2) (G.c a))
    {r : ℤ} {p : V} (h1 : s + 2 ≤ r) (h2 : r < s + 2 + G.h) (hp : p ∈ G.Fr r) :
    G.phi u s p ≤ G.phi u (s + 1) p := by
  have key : ∀ a ∈ G.Fr (s + 1 + 1), G.phi u s a ≤ u (s + 1 + 1) a := by
    intro a ha
    rw [show s + 1 + 1 = s + 2 by ring] at ha ⊢
    obtain ⟨a', ha', rfl⟩ := G.c_mem.mp ha
    have hm := G.mesh ha'
    have e : G.c a' = ∑ b ∈ G.Fr (s + 1), G.B a' b • b - a' := by rw [← hm]; abel
    have h3 : G.phi u s (G.c a') = ∑ b ∈ G.Fr (s + 1), G.B a' b * u (s + 1) b - u s a' := by
      conv_lhs => rw [e]
      rw [map_sub, map_sum, phi_lo u s ha']
      congr 1
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [map_smul, phi_hi u s hb, smul_eq_mul]
    have := hs a' ha'
    rw [h3]; linarith
  have hx := G.expand (s + 1) p
  have e1 : G.phi u s p = ∑ a ∈ G.Fr (s + 1 + 1), G.B (G.X a) p * G.phi u s a
      - ∑ b ∈ G.Fr (s + 1), G.B (G.c (G.X b)) p * u (s + 1) b := by
    conv_lhs => rw [hx]
    rw [map_sub, map_sum, map_sum]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
    · exact Finset.sum_congr rfl fun b hb => by rw [map_smul, smul_eq_mul, phi_hi u s hb]
  rw [e1, phi_apply]
  have : ∑ a ∈ G.Fr (s + 1 + 1), G.B (G.X a) p * G.phi u s a
      ≤ ∑ a ∈ G.Fr (s + 1 + 1), u (s + 1 + 1) a * G.B (G.X a) p := by
    refine Finset.sum_le_sum fun a ha => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (key a ha) (G.wt_pos ha (by omega) (by omega) hp)
  have e2 : ∑ b ∈ G.Fr (s + 1), G.B (G.c (G.X b)) p * u (s + 1) b
      = ∑ b ∈ G.Fr (s + 1), u (s + 1) b * G.B (G.c (G.X b)) p :=
    Finset.sum_congr rfl fun b _ => mul_comm _ _
  linarith

variable (G) in
/-- The linear functional equal to `u` on the rays of `C` in the window `[s0, s0 + h + 1]`. -/
noncomputable def pf (C : ℤ → Finset V) (s0 : ℤ) (u : ℤ → V → ℝ) : V →ₗ[ℝ] ℝ :=
  ∑ n ∈ range (G.h + 2), ∑ a ∈ C (s0 + n), u (s0 + n) a • ((G.B a).comp ((G.run C s0 n).comp G.X))

theorem pf_apply (C : ℤ → Finset V) (s0 : ℤ) (u : ℤ → V → ℝ) (v : V) :
    G.pf C s0 u v = ∑ n ∈ range (G.h + 2), ∑ a ∈ C (s0 + n), u (s0 + n) a * G.B a (G.run C s0 n (G.X v)) := by
  simp [pf, LinearMap.sum_apply]

theorem pf_mem {C : ℤ → Finset V} (hC : Clu G C) (s0 : ℤ) (u : ℤ → V → ℝ) {n0 : ℕ} (hn0 : n0 < G.h + 2)
    {j : V} (hj : j ∈ C (s0 + n0)) : G.pf C s0 u j = u (s0 + n0) j := by
  classical
  rw [pf_apply, Finset.sum_eq_single n0]
  · rw [Finset.sum_eq_single j, run_before hC s0 n0 hn0 hj n0 le_rfl, G.symm, G.wt_self (hC.sub _ hj), mul_one]
    · intro b hb hne
      rw [run_before hC s0 n0 hn0 hj n0 le_rfl, G.symm, G.wt_orth (hC.sub _ hj) (hC.sub _ hb) hne.symm, mul_zero]
    · intro h; exact absurd hj h
  · intro n hn hne
    rw [mem_range] at hn
    refine Finset.sum_eq_zero fun a ha => ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [run_before hC s0 n0 hn0 hj n hlt.le, G.symm, hC.van _ _ _ _ ha hj (by omega) (by omega), mul_zero]
    · rw [run_after hC s0 n0 hj n hgt hn.le, G.euler, hC.van _ _ _ _ hj ha (by omega) (by omega)]; ring
  · intro h; exact absurd (mem_range.mpr hn0) h

/-- CLOCK (1) in functional form: on every ray of the window the functional of the cluster `C` lies below a function
with nonnegative mesh slacks. -/
theorem pf_le {C : ℤ → Finset V} (hC : Clu G C) (t : ℤ) {u : ℤ → V → ℝ} (hu : G.Slack t u) {s1 : ℤ} {e : V}
    (h0 : t - 1 ≤ s1) (h1 : s1 ≤ t + G.h) (he : e ∈ G.Fr s1) : G.pf C (t - 1) u e ≤ u s1 e := by
  classical
  set s0 := t - 1 with hs0
  let L (n : ℕ) : V := if s0 + n ≤ s1 then G.X e else G.c (G.X e)
  let W (n : ℕ) : V := G.run C s0 n (G.X e)
  let τ (n : ℕ) : ℝ := ∑ a ∈ C (s0 + n), u (s0 + n) a * G.B a (W n)
  let Θ (n : ℕ) : ℝ := G.phi u (s0 + n - 1) (L n - W n)
  have hch : ∀ n ≤ G.h + 2, G.Ch (s0 + n) (W n) (L n) := by
    intro n hn
    by_cases hc : s0 + n ≤ s1
    · simp only [L, ite_eq_left hc]; exact chain_low hC s0 s1 he (by omega) n hc
    · simp only [L, ite_eq_right hc]
      exact chain_high hC s0 s1 he h0 (G.h + 2 - n) n (by omega) (by omega)
  have hstep : ∀ n < G.h + 2, Θ n + τ n - (if s0 + n = s1 then u s1 e else 0) ≤ Θ (n + 1) := by
    intro n hn
    have hC' : C (s0 + n) ⊆ G.Fr (s0 + n - 1 + 1) := by rw [sub_add_cancel]; exact hC.sub _
    have hW : W (n + 1) = W n - ∑ a ∈ C (s0 + n), G.B a (W n) • a := by
      change G.run C s0 (n + 1) (G.X e) = _
      rw [run_succ, rf_apply]
    have hL : L (n + 1) = L n - (if s0 + n = s1 then e else 0) := by
      have hxe : G.c (G.X e) = G.X e - e := by
        have := G.X_sub e
        rw [sub_eq_iff_eq_add] at this
        rw [eq_sub_iff_add_eq, add_comm]; exact this.symm
      simp only [L]
      push_cast
      by_cases h3 : s0 + n = s1
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h3, hxe]
      · rw [ite_eq_right h3, sub_zero]
        by_cases h4 : s0 + n ≤ s1
        · rw [ite_eq_left h4, ite_eq_left (by omega)]
        · rw [ite_eq_right h4, ite_eq_right (by omega)]
    have hφ : G.phi u (s0 + n - 1) (L (n + 1) - W (n + 1))
        = Θ n + τ n - (if s0 + n = s1 then u s1 e else 0) := by
      have e1 : L (n + 1) - W (n + 1) = (L n - W n) + ∑ a ∈ C (s0 + n), G.B a (W n) • a
          - (if s0 + n = s1 then e else 0) := by rw [hL, hW]; abel
      rw [e1, map_sub, map_add, map_sum]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [map_smul, phi_hi u _ (hC' ha), sub_add_cancel, smul_eq_mul, mul_comm]
      · split_ifs with h3
        · have : e ∈ G.Fr (s0 + n - 1 + 1) := by rw [sub_add_cancel, h3]; exact he
          rw [phi_hi u _ this, sub_add_cancel, h3]
        · exact map_zero _
    rw [← hφ]
    change _ ≤ G.phi u (s0 + ((n + 1 : ℕ) : ℤ) - 1) (L (n + 1) - W (n + 1))
    have hidx : s0 + ((n + 1 : ℕ) : ℤ) - 1 = (s0 + n - 1) + 1 := by push_cast; ring
    rw [hidx]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    ·
      refine le_of_eq ?_
      have hL0 : L 0 = W 0 := by
        simp only [L, W, Nat.cast_zero, add_zero, ite_eq_left h0]; rfl
      have e2 : L (0 + 1) - W (0 + 1) = ∑ a ∈ C (s0 + (0 : ℕ)), G.B a (W 0) • a
          - (if s0 + ((0 : ℕ) : ℤ) = s1 then e else 0) := by rw [hL, hW, hL0]; abel
      have hcol : ∀ x ∈ G.Fr (s0 + ((0 : ℕ) : ℤ)), G.phi u (s0 + ((0 : ℕ) : ℤ) - 1) x
          = G.phi u (s0 + ((0 : ℕ) : ℤ) - 1 + 1) x := by
        intro x hx
        rw [phi_hi u _ (by rwa [sub_add_cancel]), phi_lo u _ (by rwa [sub_add_cancel])]
      rw [e2, map_sub, map_sub, map_sum, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun a ha => ?_
        rw [map_smul, map_smul, hcol a (hC.sub _ ha)]
      · split_ifs with h3
        · exact hcol e (by rw [h3]; exact he)
        · rw [map_zero, map_zero]
    · rcases Nat.lt_or_ge n (G.h + 1) with hlt | hge
      · have hc := hch (n + 1) (by omega)
        have := hc.le (G.phi u (s0 + n - 1 + 1) - G.phi u (s0 + n - 1)) (fun s p h2 h3 hp => by
          rw [LinearMap.sub_apply, sub_nonneg]
          push_cast at h2 h3
          exact phi_step u _ (hu _ (by omega) (by omega)) (by omega) (by omega) hp)
        simp only [LinearMap.sub_apply] at this
        rw [map_sub, map_sub]; linarith
      · have hn' : n + 1 = G.h + 2 := by omega
        have : L (n + 1) - W (n + 1) = 0 := by
          have h5 : L (n + 1) = G.c (G.X e) := by
            simp only [L]; rw [ite_eq_right]; push_cast; omega
          have h6 : W (n + 1) = G.c (G.X e) := by
            change G.run C s0 (n + 1) (G.X e) = _
            rw [hn', run_end hC]
          rw [h5, h6, sub_self]
        rw [this, map_zero, map_zero]
  have hsum : ∀ n ≤ G.h + 2, Θ 0 + ∑ i ∈ range n, τ i - (if s0 + n ≤ s1 then 0 else u s1 e) ≤ Θ n := by
    intro n
    induction n with
    | zero => intro _; simp [h0]
    | succ n ih =>
      intro hn
      have a1 := ih (by omega)
      have a2 := hstep n (by omega)
      rw [Finset.sum_range_succ]
      push_cast
      by_cases h3 : s0 + n = s1
      · rw [ite_eq_left h3] at a2
        rw [ite_eq_left h3.le] at a1
        rw [ite_eq_right (by omega)]; linarith
      · rw [ite_eq_right h3] at a2
        by_cases h4 : s0 + n ≤ s1
        · rw [ite_eq_left h4] at a1
          rw [ite_eq_left (by omega)]; linarith
        · rw [ite_eq_right h4] at a1
          rw [ite_eq_right (by omega)]; linarith
  have hf := hsum (G.h + 2) le_rfl
  have hΘ0 : Θ 0 = 0 := by
    have : L 0 - W 0 = 0 := by
      simp only [L, W, Nat.cast_zero, add_zero, ite_eq_left h0]; exact sub_self _
    change G.phi u _ (L 0 - W 0) = 0
    rw [this, map_zero]
  have hΘL : Θ (G.h + 2) = 0 := by
    have : L (G.h + 2) - W (G.h + 2) = 0 := by
      have h5 : L (G.h + 2) = G.c (G.X e) := by
        simp only [L]; rw [ite_eq_right]; push_cast; omega
      have h6 : W (G.h + 2) = G.c (G.X e) := run_end hC s0 _
      rw [h5, h6, sub_self]
    change G.phi u _ (L (G.h + 2) - W (G.h + 2)) = 0
    rw [this, map_zero]
  rw [hΘ0, hΘL, ite_eq_right (by push_cast; omega)] at hf
  rw [pf_apply]
  change ∑ n ∈ range (G.h + 2), τ n ≤ _
  linarith

end Gal

end SGAL

open Finset

namespace SGAL

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {G : Gal V}

/-- COVERING BY COMPATIBLE BASES (FOUNDATIONS 3): in every window every vector is a nonnegative combination of the rays of
one cluster. -/
def Cov (G : Gal V) : Prop :=
  ∀ (t : ℤ) (v : V), ∃ T : ℤ → Finset V, Clu G T ∧ ∃ k : ℕ → V → ℝ, (∀ n a, 0 ≤ k n a) ∧
    v = ∑ n ∈ range (G.h + 2), ∑ a ∈ T (t + n), k n a • a

namespace Gal

set_option linter.unusedSectionVars false

theorem sum_mul_eq_zero {h : ℕ} {T : ℕ → Finset V} {k g : ℕ → V → ℝ} (hk : ∀ n a, 0 ≤ k n a)
    (hg : ∀ n < h, ∀ a ∈ T n, 0 ≤ g n a) (hs : ∑ n ∈ range h, ∑ a ∈ T n, k n a * g n a ≤ 0) :
    ∀ n < h, ∀ a ∈ T n, 0 < k n a → g n a = 0 := by
  intro n hn a ha hpos
  have hnn : ∀ n ∈ range h, 0 ≤ ∑ a ∈ T n, k n a * g n a := fun n hn =>
    Finset.sum_nonneg fun a ha => mul_nonneg (hk n a) (hg n (mem_range.mp hn) a ha)
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm hs (Finset.sum_nonneg hnn)) n
    (mem_range.mpr hn)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a ha => mul_nonneg (hk n a) (hg n hn a ha))).mp h0 a ha
  exact (mul_eq_zero.mp h1).resolve_left hpos.ne'

theorem split_sum {A : Type*} [AddCommMonoid A] {h : ℕ} {T : ℤ → Finset V} {t : ℤ} (f : ℕ → V → A)
    (hf0 : ∀ b ∈ T (t - 1 + ((0 : ℕ) : ℤ)), f 0 b = 0)
    (hf1 : ∀ a ∈ T (t - 1 + ((h + 1 : ℕ) : ℤ)), f (h + 1) a = 0) :
    ∑ n ∈ range (h + 2), ∑ a ∈ T (t - 1 + n), f n a = ∑ n ∈ range h, ∑ a ∈ T (t + n), f (n + 1) a := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_eq_zero hf0, Finset.sum_eq_zero hf1,
    add_zero, add_zero]
  exact Finset.sum_congr rfl fun n _ => by
    rw [show t - 1 + ((n + 1 : ℕ) : ℤ) = t + n by push_cast; ring]

variable (G) in
theorem X_deck (b v : V) : G.B (G.X (-G.c b)) v = -G.B (G.c (G.X b)) v := by
  rw [map_neg, G.cX, map_neg, LinearMap.neg_apply]

/-- A vector with nonnegative coordinates in the simple system of time `t` is a nonnegative combination of positive roots
of one cluster, and for every `u` with nonnegative mesh slacks a linear functional takes the interpolated value there and
lies below `u` on every ray. -/
theorem del (hcov : Cov G) (t : ℤ) (r : V) (h1 : ∀ a ∈ G.Fr t, 0 ≤ G.B (G.X a) r)
    (h2 : ∀ b ∈ G.Fr (t - 1), 0 ≤ G.B (G.c (G.X b)) r) :
    ∃ T : ℕ → Finset V, (∀ n, T n ⊆ G.Fr (t + n)) ∧ ∃ k : ℕ → V → ℝ, (∀ n a, 0 ≤ k n a) ∧
      r = ∑ n ∈ range G.h, ∑ a ∈ T n, k n a • a ∧
      ∀ u : ℤ → V → ℝ, G.Slack t u → ∃ p : V →ₗ[ℝ] ℝ,
        p r = ∑ n ∈ range G.h, ∑ a ∈ T n, k n a * u (t + n) a ∧
        ∀ s e, t - 1 ≤ s → s ≤ t + G.h → e ∈ G.Fr s → p e ≤ u s e := by
  classical
  obtain ⟨T, hT, k, hk, hr⟩ := hcov (t - 1) r
  have hfirst : ∀ b ∈ T (t - 1 + ((0 : ℕ) : ℤ)), k 0 b = 0 := by
    intro b hb
    have hb' : b ∈ G.Fr (t - 1) := by simpa using hT.sub _ hb
    have e : G.B (G.c (G.X b)) r = -k 0 b := by
      conv_lhs => rw [hr]
      simp only [map_sum, map_smul, smul_eq_mul]
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single b]
        · rw [G.euler', G.wt_self hb']; ring
        · intro a ha hne
          rw [G.euler', G.wt_orth (hT.sub _ ha) (hT.sub _ hb) hne]; ring
        · intro h; exact absurd hb h
      · intro n hn hne
        rw [mem_range] at hn
        refine Finset.sum_eq_zero fun a ha => ?_
        rw [G.euler', hT.van _ _ _ _ hb ha (by omega) (by omega)]; ring
      · intro h; exact absurd (mem_range.mpr (by omega)) h
    have := h2 b hb'
    have := hk 0 b
    linarith
  have hlast : ∀ a ∈ T (t - 1 + ((G.h + 1 : ℕ) : ℤ)), k (G.h + 1) a = 0 := by
    intro b hb
    have hb' : -b ∈ G.Fr t := G.neg_mem.mp (by
      have := hT.sub _ hb
      rwa [show t - 1 + ((G.h + 1 : ℕ) : ℤ) = t + G.h by push_cast; ring] at this)
    have e : G.B (G.X b) r = k (G.h + 1) b := by
      conv_lhs => rw [hr]
      simp only [map_sum, map_smul, smul_eq_mul]
      rw [Finset.sum_eq_single (G.h + 1)]
      · rw [Finset.sum_eq_single b]
        · rw [G.wt_self (hT.sub _ hb)]; ring
        · intro a ha hne
          rw [G.wt_orth (hT.sub _ hb) (hT.sub _ ha) hne.symm]; ring
        · intro h; exact absurd hb h
      · intro n hn hne
        rw [mem_range] at hn
        refine Finset.sum_eq_zero fun a ha => ?_
        rw [hT.van _ _ _ _ ha hb (by omega) (by push_cast; omega)]; ring
      · intro h; exact absurd (mem_range.mpr (by omega)) h
    have h3 := h1 (-b) hb'
    rw [map_neg, map_neg, LinearMap.neg_apply, e] at h3
    have := hk (G.h + 1) b
    linarith
  have hidx : ∀ n : ℕ, t - 1 + ((n + 1 : ℕ) : ℤ) = t + n := fun n => by push_cast; ring
  refine ⟨fun n => T (t + n), fun n => hT.sub _, fun n a => k (n + 1) a, fun n a => hk _ _, ?_, ?_⟩
  · conv_lhs => rw [hr]
    exact split_sum (fun n a => k n a • a) (fun b hb => by simp only [hfirst b hb, zero_smul])
      (fun b hb => by simp only [hlast b hb, zero_smul])
  · intro u hu
    refine ⟨G.pf T (t - 1) u, ?_, fun s e hs1 hs2 he => pf_le hT t hu hs1 hs2 he⟩
    conv_lhs => rw [hr]
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [split_sum (fun n a => k n a * G.pf T (t - 1) u a) (fun b hb => by simp only [hfirst b hb, zero_mul])
      (fun b hb => by simp only [hlast b hb, zero_mul])]
    refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun a ha => ?_
    rw [mem_range] at hn
    rw [pf_mem hT (t - 1) u (n0 := n + 1) (by omega) (by rwa [hidx]), hidx]

variable (G) in
/-- The backwards projection at time `t` (kills the coordinates of `C t`). -/
noncomputable def pc (C : ℤ → Finset V) (t : ℤ) : V →ₗ[ℝ] V :=
  LinearMap.id - ∑ a ∈ C t, (G.B (G.X a)).smulRight a

variable (G) in
/-- The forwards projection from time `t` to time `t + 1` (kills the coordinates of `D t`). -/
noncomputable def pd (D : ℤ → Finset V) (t : ℤ) : V →ₗ[ℝ] V :=
  LinearMap.id + ∑ b ∈ D t, (G.B (G.c (G.X b))).smulRight b

theorem pc_apply (C : ℤ → Finset V) (t : ℤ) (v : V) :
    G.pc C t v = v - ∑ a ∈ C t, G.B (G.X a) v • a := by simp [pc, LinearMap.sum_apply]

theorem pd_apply (D : ℤ → Finset V) (t : ℤ) (v : V) :
    G.pd D t v = v + ∑ b ∈ D t, G.B (G.c (G.X b)) v • b := by simp [pd, LinearMap.sum_apply]

theorem X_sum {t : ℤ} {T : Finset V} (hT : T ⊆ G.Fr t) {a : V} (ha : a ∈ G.Fr t) (f : V → ℝ)
    [Decidable (a ∈ T)] : G.B (G.X a) (∑ b ∈ T, f b • b) = if a ∈ T then f a else 0 := by
  classical
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single a]
    · rw [G.wt_self ha]; ring
    · intro b hb hne; rw [G.wt_orth ha (hT hb) hne.symm, mul_zero]
    · intro h'; exact absurd h h'
  · refine Finset.sum_eq_zero fun b hb => ?_
    rw [G.wt_orth ha (hT hb) (fun e => h (e ▸ hb)), mul_zero]

theorem cX_sum {t : ℤ} {T : Finset V} (hT : T ⊆ G.Fr t) {a : V} (ha : a ∈ G.Fr t) (f : V → ℝ)
    [Decidable (a ∈ T)] : G.B (G.c (G.X a)) (∑ b ∈ T, f b • b) = if a ∈ T then -f a else 0 := by
  classical
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single a]
    · rw [G.euler', G.wt_self ha]; ring
    · intro b hb hne; rw [G.euler', G.wt_orth (hT hb) ha hne]; ring
    · intro h'; exact absurd h h'
  · refine Finset.sum_eq_zero fun b hb => ?_
    rw [G.euler', G.wt_orth (hT hb) ha (fun e => h (e ▸ hb))]; ring

theorem X_pc {C : ℤ → Finset V} (hC : ∀ t, C t ⊆ G.Fr t) {t : ℤ} {a : V} (ha : a ∈ G.Fr t) (v : V)
    [Decidable (a ∈ C t)] : G.B (G.X a) (G.pc C t v) = if a ∈ C t then 0 else G.B (G.X a) v := by
  rw [pc_apply, map_sub, X_sum (hC t) ha]; split_ifs <;> ring

theorem cX_pd {D : ℤ → Finset V} (hD : ∀ t, D t ⊆ G.Fr t) {t : ℤ} {b : V} (hb : b ∈ G.Fr t) (v : V)
    [Decidable (b ∈ D t)] : G.B (G.c (G.X b)) (G.pd D t v) = if b ∈ D t then 0 else G.B (G.c (G.X b)) v := by
  rw [pd_apply, map_add, cX_sum (hD t) hb]; split_ifs <;> ring

/-- Deletion for the backwards projection of a positive root. -/
theorem del_pc (hcov : Cov G) {C : ℤ → Finset V} (hC : ∀ t, C t ⊆ G.Fr t) {t s : ℤ} {r : V} (h1 : t ≤ s)
    (h2 : s < t + G.h) (hr : r ∈ G.Fr s) :
    ∃ T : ℕ → Finset V, (∀ n, T n ⊆ G.Fr (t + n)) ∧ ∃ k : ℕ → V → ℝ, (∀ n a, 0 ≤ k n a) ∧
      G.pc C t r = ∑ n ∈ range G.h, ∑ a ∈ T n, k n a • a ∧
      ∀ u : ℤ → V → ℝ, G.Slack t u → ∑ n ∈ range G.h, ∑ a ∈ T n, k n a * u (t + n) a ≤
        u s r + ∑ α ∈ C t, G.B (G.X α) r * u (t + G.h) (-α) := by
  classical
  obtain ⟨T, hT, k, hk, he, hu⟩ := del hcov t (G.pc C t r)
    (fun a ha => by rw [X_pc hC ha]; split_ifs; exacts [le_rfl, G.wt_pos ha h1 h2 hr])
    (fun b hb => by
      rw [pc_apply, map_sub, map_sum, Finset.sum_eq_zero, sub_zero]
      · exact G.cwt_nonneg hb (by omega) (by omega) hr
      · intro a ha
        rw [map_smul, G.euler', G.wt_adj (t := t - 1) (by rw [sub_add_cancel]; exact hC _ ha) hb]; simp)
  refine ⟨T, hT, k, hk, he, fun u hs => ?_⟩
  obtain ⟨p, hp1, hp2⟩ := hu u hs
  rw [← hp1, pc_apply, map_sub, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine add_le_add (hp2 s r (by omega) (by omega) hr) (Finset.sum_le_sum fun α hα => ?_)
  rw [map_smul, smul_eq_mul, ← mul_neg, ← map_neg]
  exact mul_le_mul_of_nonneg_left (hp2 _ _ (by omega) le_rfl (G.neg_mem.mpr (by simpa using hC _ hα)))
    (G.wt_pos (hC _ hα) h1 h2 hr)

/-- Deletion for the forwards projection of a positive root. -/
theorem del_pd (hcov : Cov G) {D : ℤ → Finset V} (hD : ∀ t, D t ⊆ G.Fr t) {t s : ℤ} {r : V} (h1 : t < s)
    (h2 : s < t + 1 + G.h) (hr : r ∈ G.Fr s) :
    ∃ T : ℕ → Finset V, (∀ n, T n ⊆ G.Fr (t + 1 + n)) ∧ ∃ k : ℕ → V → ℝ, (∀ n a, 0 ≤ k n a) ∧
      G.pd D t r = ∑ n ∈ range G.h, ∑ a ∈ T n, k n a • a ∧
      ∀ u : ℤ → V → ℝ, G.Slack (t + 1) u → ∑ n ∈ range G.h, ∑ a ∈ T n, k n a * u (t + 1 + n) a ≤
        u s r + ∑ b ∈ D t, G.B (G.c (G.X b)) r * u t b := by
  classical
  obtain ⟨T, hT, k, hk, he, hu⟩ := del hcov (t + 1) (G.pd D t r)
    (fun a ha => by
      rw [pd_apply, map_add, map_sum, Finset.sum_eq_zero, add_zero]
      · exact G.wt_pos ha (by omega) h2 hr
      · intro b hb
        rw [map_smul, G.wt_adj ha (hD _ hb), smul_zero])
    (fun b hb => by
      rw [add_sub_cancel_right] at hb
      rw [cX_pd hD hb]; split_ifs; exacts [le_rfl, G.cwt_nonneg hb h1 (by omega) hr])
  refine ⟨T, hT, k, hk, he, fun u hs => ?_⟩
  obtain ⟨p, hp1, hp2⟩ := hu u hs
  rw [← hp1, pd_apply, map_add, map_sum]
  refine add_le_add (hp2 s r (by omega) (by omega) hr) (Finset.sum_le_sum fun α hα => ?_)
  rw [map_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hp2 _ _ (by omega) (by omega) (hD _ hα))
    (G.cwt_nonneg (hD _ hα) h1 (by omega) hr)

theorem clip_slack {t : ℤ} (ψ : V →ₗ[ℝ] ℝ)
    (hs : ∀ s', t ≤ s' → s' < t + G.h → (∀ b ∈ G.Fr s', 0 ≤ ψ b) ∨ (∀ b ∈ G.Fr s', ψ b ≤ 0)) :
    G.Slack t (fun _ a => max 0 (ψ a)) := by
  intro s h1 h2 a ha
  rcases hs (s + 1) (by omega) (by omega) with hp | hn
  · have e : ∑ b ∈ G.Fr (s + 1), G.B a b * max 0 (ψ b) = ψ a + ψ (G.c a) := by
      rw [← map_add, G.mesh ha, map_sum]
      exact Finset.sum_congr rfl fun b hb => by rw [max_eq_right (hp b hb), map_smul, smul_eq_mul]
    rw [e]; exact add_le_add (le_max_right _ _) (le_max_right _ _)
  · rw [Finset.sum_eq_zero]
    · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
    · intro b hb; change G.B a b * max 0 (ψ b) = 0; rw [max_eq_left (hn b hb), mul_zero]

theorem level_sign {t r : ℤ} {e : V} (he : e ∈ G.Fr r) (h1 : t ≤ r) (h2 : r < t + (G.h + 2)) (s' : ℤ)
    (h3 : t ≤ s') (h4 : s' < t + G.h) :
    (∀ b ∈ G.Fr s', 0 ≤ G.B (G.X e) b) ∨ (∀ b ∈ G.Fr s', G.B (G.X e) b ≤ 0) := by
  rcases le_or_gt r s' with h | h
  · exact Or.inl fun b hb => G.wt_pos he h (by omega) hb
  · exact Or.inr fun b hb => G.wt_nonpos he (by omega) h hb

variable (G) in
/-- Admissible at the cut `t`: nonpositive against the weights of `C`, nonnegative against the weights of `D`. -/
def Adm (C D : ℤ → Finset V) (t : ℤ) (r : V) : Prop :=
  (∀ s : ℤ, t ≤ s → s < t + (G.h + 2) → ∀ a ∈ C s, G.B (G.X a) r ≤ 0) ∧
  (∀ s : ℤ, t ≤ s → s < t + (G.h + 2) → ∀ b ∈ D s, 0 ≤ G.B (G.X b) r)

variable (G) in
/-- `x` is a nonnegative combination of admissible positive roots at the cut `t`, of cost at most `w`. -/
def Pieces (C D : ℤ → Finset V) (f : ℤ → V → ℝ) (t : ℤ) (x : V) (w : ℝ) : Prop :=
  ∃ T : ℕ → Finset V, (∀ n, T n ⊆ G.Fr (t + n)) ∧ ∃ k : ℕ → V → ℝ, (∀ n a, 0 ≤ k n a) ∧
    (∀ n < G.h, ∀ a ∈ T n, 0 < k n a → G.Adm C D t a) ∧
    x = ∑ n ∈ range G.h, ∑ a ∈ T n, k n a • a ∧ ∑ n ∈ range G.h, ∑ a ∈ T n, k n a * f (t + n) a ≤ w

theorem ne_zero_of_mem {t : ℤ} {a : V} (ha : a ∈ G.Fr t) : a ≠ 0 := by
  rintro rfl
  have := G.norm ha
  simp at this

/-- A seed is admissible. -/
theorem adm_seed {C D : ℤ → Finset V} (hC : Clu G C) (hD : Clu G D) {t : ℤ} {b : V} (hb : b ∈ D t) (hbC : b ∉ C t) :
    G.Adm C D t b := by
  classical
  constructor
  · intro s h1 h2 a ha
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · rw [G.wt_orth (hC.sub _ ha) (hD.sub _ hb) (fun e => hbC (e ▸ ha))]
    · exact G.wt_nonpos (hC.sub _ ha) (by omega) hlt (hD.sub _ hb)
  · intro s h1 h2 a ha
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact G.wt_pos (hD.sub _ ha) le_rfl (by have := G.two_le; omega) (hD.sub _ hb)
    · rw [hD.van _ _ _ _ hb ha hlt h2]

/-- CONE 3, the backwards step. -/
theorem step_back (hcov : Cov G) {C D : ℤ → Finset V} (hC : Clu G C) (hD : Clu G D) {f : ℤ → V → ℝ} {t : ℤ}
    (hf : G.Slack t f) (hf0 : ∀ a ∈ G.Fr (t + G.h), f (t + G.h) a = 0) {s : ℤ} {r : V} (h1 : t + 1 ≤ s)
    (h2 : s < t + 1 + G.h) (hr : r ∈ G.Fr s) (hadm : G.Adm C D (t + 1) r) :
    (s = t + G.h ∧ G.pc C t r = 0) ∨ (s < t + G.h ∧ G.Pieces C D f t (G.pc C t r) (f s r)) := by
  classical
  rcases eq_or_lt_of_le (show s ≤ t + G.h by omega) with rfl | hlt
  · left
    refine ⟨rfl, ?_⟩
    have hα : -r ∈ G.Fr t := G.neg_mem.mp hr
    have hmem : -r ∈ C t := by
      by_contra hno
      refine ne_zero_of_mem hα (hC.span (t + 1) (-r) fun s' hs1 hs2 a ha => ?_)
      rcases eq_or_lt_of_le (show s' ≤ t + (G.h + 2) by omega) with rfl | hs3
      · obtain ⟨b, hb, rfl⟩ := hC.deck' _ _ ha
        rw [G.X_deck, G.euler', G.wt_orth hα (hC.sub _ hb) (fun e => hno (e ▸ hb))]; ring
      · have e1 := G.wt_nonpos (hC.sub _ ha) (by omega) (by omega) hα
        have e2 := hadm.1 s' hs1 (by omega) a ha
        rw [map_neg] at e1 ⊢
        linarith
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
      have clip : ∀ ψ : V →ₗ[ℝ] ℝ, (∀ s', t ≤ s' → s' < t + G.h → (∀ b ∈ G.Fr s', 0 ≤ ψ b) ∨ (∀ b ∈ G.Fr s', ψ b ≤ 0)) →
          ψ r ≤ 0 → (∀ α ∈ C t, 0 ≤ ψ α) → ψ a ≤ 0 := by
        intro ψ hψ hψr hψα
        have := hu _ (clip_slack ψ hψ)
        have hz : ∑ α ∈ C t, G.B (G.X α) r * max 0 (ψ (-α)) = 0 := by
          refine Finset.sum_eq_zero fun α hα => ?_
          rw [map_neg, max_eq_left (by have := hψα α hα; linarith), mul_zero]
        rw [hz, max_eq_left hψr, zero_add] at this
        have h0 := sum_mul_eq_zero (g := fun _ a => max 0 (ψ a)) hk (fun _ _ _ _ => le_max_left _ _) this n hn a ha hpos
        exact max_eq_left_iff.mp h0
      constructor
      · intro s' hs1 hs2 a' ha'
        rcases eq_or_lt_of_le hs1 with rfl | hs3
        · have e1 : ∑ n ∈ range G.h, ∑ a ∈ T n, k n a * G.B (G.X a') a = 0 := by
            have := X_pc (fun t => hC.sub t) (hC.sub _ ha') r
            rw [ite_eq_left ha', he, map_sum] at this
            simpa only [map_sum, map_smul, smul_eq_mul] using this
          exact (sum_mul_eq_zero (g := fun _ a => G.B (G.X a') a) hk (fun n hn a ha =>
            G.wt_pos (hC.sub _ ha') (by omega) (by omega) (hT n ha)) e1.le n hn a ha hpos).le
        · refine clip (G.B (G.X a')) (level_sign (hC.sub _ ha') hs1 hs2) (hadm.1 s' (by omega) (by omega) a' ha')
            (fun α hα => ?_)
          rw [hC.van _ _ _ _ hα ha' hs3 hs2]
      · intro s' hs1 hs2 b' hb'
        rcases eq_or_lt_of_le hs1 with rfl | hs3
        · exact G.wt_pos (hD.sub _ hb') (by omega) (by omega) (hT n ha)
        · have := clip (-G.B (G.X b')) (fun s'' h3 h4 => by
              rcases level_sign (hD.sub _ hb') hs1 hs2 s'' h3 h4 with h | h
              · right; intro b hb; rw [LinearMap.neg_apply]; linarith [h b hb]
              · left; intro b hb; rw [LinearMap.neg_apply]; linarith [h b hb])
            (by rw [LinearMap.neg_apply]; linarith [hadm.2 s' (by omega) (by omega) b' hb'])
            (fun α hα => by
              rw [LinearMap.neg_apply]
              linarith [G.wt_nonpos (hD.sub _ hb') (by omega) hs3 (hC.sub _ hα)])
          rw [LinearMap.neg_apply] at this; linarith
    · refine (hu f hf).trans (le_of_eq ?_)
      rw [Finset.sum_eq_zero, add_zero]
      intro α hα
      rw [hf0 _ (G.neg_mem.mpr (by simpa using hC.sub _ hα)), mul_zero]

/-- CONE 3, the forwards step. -/
theorem step_forw (hcov : Cov G) {C D : ℤ → Finset V} (hC : Clu G C) (hD : Clu G D) {f : ℤ → V → ℝ} {t : ℤ}
    (hf : G.Slack (t + 1) f) (hf0 : ∀ a ∈ G.Fr t, f t a = 0) {s : ℤ} {r : V} (h1 : t ≤ s)
    (h2 : s < t + G.h) (hr : r ∈ G.Fr s) (hadm : G.Adm C D t r) :
    (s = t ∧ G.pd D t r = 0) ∨ (t < s ∧ G.Pieces C D f (t + 1) (G.pd D t r) (f s r)) := by
  classical
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · left
    refine ⟨rfl, ?_⟩
    have hmem : r ∈ D t := by
      by_contra hno
      refine ne_zero_of_mem hr (hD.span t r fun s' hs1 hs2 b hb => ?_)
      rcases eq_or_lt_of_le hs1 with rfl | hs3
      · exact G.wt_orth (hD.sub _ hb) hr (fun e => hno (e ▸ hb))
      · exact le_antisymm (G.wt_nonpos (hD.sub _ hb) (by omega) hs3 hr) (hadm.2 s' hs1 hs2 b hb)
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
      have clip : ∀ ψ : V →ₗ[ℝ] ℝ, (∀ s', t + 1 ≤ s' → s' < t + 1 + G.h →
          (∀ b ∈ G.Fr s', 0 ≤ ψ b) ∨ (∀ b ∈ G.Fr s', ψ b ≤ 0)) →
          ψ r ≤ 0 → (∀ b ∈ D t, ψ b ≤ 0) → ψ a ≤ 0 := by
        intro ψ hψ hψr hψα
        have := hu _ (clip_slack ψ hψ)
        have hz : ∑ α ∈ D t, G.B (G.c (G.X α)) r * max 0 (ψ α) = 0 := by
          refine Finset.sum_eq_zero fun α hα => ?_
          rw [max_eq_left (hψα α hα), mul_zero]
        rw [hz, max_eq_left hψr, zero_add] at this
        have h0 := sum_mul_eq_zero (g := fun _ a => max 0 (ψ a)) hk (fun _ _ _ _ => le_max_left _ _) this n hn a ha hpos
        exact max_eq_left_iff.mp h0
      constructor
      · intro s' hs1 hs2 a' ha'
        rcases eq_or_lt_of_le (show s' ≤ t + (G.h + 2) by omega) with rfl | hs3
        · obtain ⟨b, hb, rfl⟩ := hC.deck' _ _ ha'
          rw [G.X_deck]
          linarith [G.cwt_nonneg (hC.sub _ hb) (by omega) (by omega) (hT n ha)]
        · exact clip (G.B (G.X a')) (level_sign (hC.sub _ ha') hs1 hs2) (hadm.1 s' (by omega) hs3 a' ha')
            (fun b hb => G.wt_nonpos (hC.sub _ ha') (by omega) (by omega) (hD.sub _ hb))
      · intro s' hs1 hs2 b' hb'
        rcases eq_or_lt_of_le (show s' ≤ t + (G.h + 2) by omega) with rfl | hs3
        · obtain ⟨b, hb, rfl⟩ := hD.deck' _ _ hb'
          have e1 : ∑ n ∈ range G.h, ∑ a ∈ T n, k n a * G.B (G.c (G.X b)) a = 0 := by
            have := cX_pd (fun t => hD.sub t) (hD.sub _ hb) r
            rw [ite_eq_left hb, he, map_sum] at this
            simpa only [map_sum, map_smul, smul_eq_mul] using this
          have := sum_mul_eq_zero (g := fun _ a => G.B (G.c (G.X b)) a) hk (fun n hn a ha =>
            G.cwt_nonneg (hD.sub _ hb) (by omega) (by omega) (hT n ha)) e1.le n hn a ha hpos
          rw [G.X_deck]
          rw [this, neg_zero]
        · have := clip (-G.B (G.X b')) (fun s'' h3 h4 => by
              rcases level_sign (hD.sub _ hb') hs1 hs2 s'' h3 h4 with h | h
              · right; intro b hb; rw [LinearMap.neg_apply]; linarith [h b hb]
              · left; intro b hb; rw [LinearMap.neg_apply]; linarith [h b hb])
            (by rw [LinearMap.neg_apply]; linarith [hadm.2 s' (by omega) hs3 b' hb'])
            (fun α hα => by
              rw [LinearMap.neg_apply, hD.van _ _ _ _ hα hb' (by omega) hs3, neg_zero])
          rw [LinearMap.neg_apply] at this; linarith
    · refine (hu f hf).trans (le_of_eq ?_)
      rw [Finset.sum_eq_zero, add_zero]
      intro α hα
      rw [hf0 _ (hD.sub _ hα), mul_zero]

end Gal

end SGAL

open Finset

namespace SGAL

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {G : Gal V}

/-- The clock function (CLOCK 2) as data: a positive function of the positive roots of each time with nonnegative mesh
slacks, zero at the negative simple roots, contracted by `m0` under the two neighbouring times. -/
structure Cost (G : Gal V) (f : ℤ → ℤ → V → ℝ) (m0 δ Δ : ℝ) : Prop where
  slack : ∀ t : ℤ, G.Slack t (f t)
  lo : ∀ (t s : ℤ) (a : V), a ∈ G.Fr s → t ≤ s → s < t + G.h → δ ≤ f t s a
  hi : ∀ (t s : ℤ) (a : V), a ∈ G.Fr s → t ≤ s → s < t + G.h → f t s a ≤ Δ
  hi0 : ∀ (t : ℤ) (a : V), a ∈ G.Fr (t + G.h) → f t (t + G.h) a = 0
  lo0 : ∀ (t : ℤ) (a : V), a ∈ G.Fr t → f (t + 1) t a = 0
  step : ∀ (t s : ℤ) (a : V), a ∈ G.Fr s → t ≤ s → s < t + G.h → f (t - 1) s a + f (t + 1) s a ≤ m0 * f t s a
  δpos : 0 < δ
  m0_nonneg : 0 ≤ m0

namespace Gal

set_option linter.unusedSectionVars false

variable (G) in
/-- The backwards operator. -/
noncomputable def opA (C : ℤ → Finset V) : (ℤ → V) →ₗ[ℝ] (ℤ → V) where
  toFun x t := G.pc C t (x (t + 1))
  map_add' x y := by ext t; simp
  map_smul' r x := by ext t; simp

variable (G) in
/-- The forwards operator. -/
noncomputable def opB (D : ℤ → Finset V) : (ℤ → V) →ₗ[ℝ] (ℤ → V) where
  toFun x t := G.pd D (t - 1) (x (t - 1))
  map_add' x y := by ext t; simp
  map_smul' r x := by ext t; simp

theorem opA_apply (C : ℤ → Finset V) (x : ℤ → V) (t : ℤ) : G.opA C x t = G.pc C t (x (t + 1)) := rfl

theorem opB_apply (D : ℤ → Finset V) (x : ℤ → V) (t : ℤ) : G.opB D x t = G.pd D (t - 1) (x (t - 1)) := rfl

theorem opA_single (C : ℤ → Finset V) (t : ℤ) (x : V) :
    G.opA C (Pi.single t x) = Pi.single (t - 1) (G.pc C (t - 1) x) := by
  ext s
  rw [opA_apply]
  by_cases h : s = t - 1
  · subst h; rw [sub_add_cancel, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (by omega), map_zero]

theorem opB_single (D : ℤ → Finset V) (t : ℤ) (x : V) :
    G.opB D (Pi.single t x) = Pi.single (t + 1) (G.pd D t x) := by
  ext s
  rw [opB_apply]
  by_cases h : s = t + 1
  · subst h; rw [add_sub_cancel_right, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (by omega), map_zero]

variable (G) in
/-- Finite nonnegative combinations of admissible positive roots placed at integer times, with their total cost. -/
inductive TG (C D : ℤ → Finset V) (f : ℤ → ℤ → V → ℝ) : (ℤ → V) → ℝ → Prop
  | zero : TG C D f 0 0
  | add (x y : ℤ → V) (w w' : ℝ) : TG C D f x w → TG C D f y w' → TG C D f (x + y) (w + w')
  | mono (x : ℤ → V) (w w' : ℝ) : TG C D f x w → w ≤ w' → TG C D f x w'
  | sgl (t s : ℤ) (r : V) (k : ℝ) : 0 ≤ k → t ≤ s → s < t + G.h → r ∈ G.Fr s → G.Adm C D t r →
      TG C D f (Pi.single t (k • r)) (k * f t s r)

variable {C D : ℤ → Finset V} {f : ℤ → ℤ → V → ℝ} {m0 δ Δ : ℝ}

theorem TG.sum {ι : Type*} (S : Finset ι) (x : ι → ℤ → V) (w : ι → ℝ) (h : ∀ i ∈ S, G.TG C D f (x i) (w i)) :
    G.TG C D f (∑ i ∈ S, x i) (∑ i ∈ S, w i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using TG.zero
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact TG.add _ _ _ _ (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem TG.smul {x : ℤ → V} {w : ℝ} (hx : G.TG C D f x w) {s : ℝ} (hs : 0 ≤ s) : G.TG C D f (s • x) (s * w) := by
  induction hx with
  | zero => rw [smul_zero, mul_zero]; exact TG.zero
  | add x y w w' _ _ h1 h2 => rw [smul_add, mul_add]; exact TG.add _ _ _ _ h1 h2
  | mono x w w' _ h ih => exact TG.mono _ _ _ ih (mul_le_mul_of_nonneg_left h hs)
  | sgl t s' r k hk h1 h2 hr ha =>
    rw [← Pi.single_smul, smul_smul, ← mul_assoc]
    exact TG.sgl t s' r _ (mul_nonneg hs hk) h1 h2 hr ha

theorem TG.nonneg (hc : Cost G f m0 δ Δ) {x : ℤ → V} {w : ℝ} (hx : G.TG C D f x w) : 0 ≤ w := by
  induction hx with
  | zero => exact le_rfl
  | add x y w w' _ _ h1 h2 => exact add_nonneg h1 h2
  | mono x w w' _ h ih => exact ih.trans h
  | sgl t s r k hk h1 h2 hr ha => exact mul_nonneg hk (hc.δpos.le.trans (hc.lo t s r hr h1 h2))

theorem Pieces.toTG {t : ℤ} {x : V} {w : ℝ} (hx : G.Pieces C D (f t) t x w) {k : ℝ} (hk : 0 ≤ k) :
    G.TG C D f (Pi.single t (k • x)) (k * w) := by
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

/-- The clock estimate: both directed steps keep the cone, and their costs add up to at most `m0` times the cost. -/
theorem TG.step (hcov : Cov G) (hC : Clu G C) (hD : Clu G D) (hc : Cost G f m0 δ Δ) {x : ℤ → V} {w : ℝ}
    (hx : G.TG C D f x w) :
    ∃ wA wB, G.TG C D f (G.opA C x) wA ∧ G.TG C D f (G.opB D x) wB ∧ wA + wB ≤ m0 * w := by
  induction hx with
  | zero => exact ⟨0, 0, by rw [map_zero]; exact TG.zero, by rw [map_zero]; exact TG.zero, by simp⟩
  | add x y w w' _ _ h1 h2 =>
    obtain ⟨a1, b1, ha1, hb1, h1⟩ := h1
    obtain ⟨a2, b2, ha2, hb2, h2⟩ := h2
    refine ⟨a1 + a2, b1 + b2, ?_, ?_, by linarith⟩
    · rw [map_add]; exact TG.add _ _ _ _ ha1 ha2
    · rw [map_add]; exact TG.add _ _ _ _ hb1 hb2
  | mono x w w' _ h ih =>
    obtain ⟨a, b, ha, hb, h1⟩ := ih
    exact ⟨a, b, ha, hb, h1.trans (mul_le_mul_of_nonneg_left h hc.m0_nonneg)⟩
  | sgl t s r k hk h1 h2 hr ha =>
    refine ⟨k * f (t - 1) s r, k * f (t + 1) s r, ?_, ?_, ?_⟩
    · rw [opA_single, map_smul]
      rcases step_back hcov hC hD (hc.slack (t - 1)) (hc.hi0 (t - 1)) (s := s) (r := r) (by omega) (by omega) hr
        (by rwa [sub_add_cancel]) with ⟨rfl, h0⟩ | ⟨h3, hp⟩
      · rw [h0, smul_zero, Pi.single_zero, hc.hi0 _ _ hr, mul_zero]; exact TG.zero
      · exact hp.toTG hk
    · rw [opB_single, map_smul]
      rcases step_forw hcov hC hD (hc.slack (t + 1)) (hc.lo0 t) h1 h2 hr ha with ⟨rfl, h0⟩ | ⟨h3, hp⟩
      · rw [h0, smul_zero, Pi.single_zero, hc.lo0 _ _ hr, mul_zero]; exact TG.zero
      · exact hp.toTG hk
    · have := mul_le_mul_of_nonneg_left (hc.step t s r hr h1 h2) hk
      linarith

/-- The zero coordinates of the cone (they replace the cut spaces of GALLERY 1). -/
theorem TG.van (hD : Clu G D) {x : ℤ → V} {w : ℝ} (hx : G.TG C D f x w) (t : ℤ) {b : V} (hb : b ∈ D (t - 1)) :
    G.B (G.c (G.X b)) (x t) = 0 := by
  induction hx with
  | zero => simp
  | add x y w w' _ _ h1 h2 => rw [Pi.add_apply, map_add, h1, h2, add_zero]
  | mono x w w' _ h ih => exact ih
  | sgl t' s r k hk h1 h2 hr ha =>
    by_cases h : t = t'
    · subst h
      rw [Pi.single_eq_same, map_smul]
      have e1 := ha.2 (t - 1 + (G.h + 2)) (by omega) (by omega) _ (hD.deck _ _ hb)
      rw [G.X_deck] at e1
      have e2 := G.cwt_nonneg (hD.sub _ hb) (by omega) (by omega) hr
      rw [show G.B (G.c (G.X b)) r = 0 by linarith, smul_zero]
    · rw [Pi.single_eq_of_ne h, map_zero]

theorem TG.bound (hc : Cost G f m0 δ Δ) {ψ : V →ₗ[ℝ] ℝ} {K : ℝ} (hK : ∀ s, ∀ a ∈ G.Fr s, |ψ a| ≤ K) (hK0 : 0 ≤ K)
    {x : ℤ → V} {w : ℝ} (hx : G.TG C D f x w) (t : ℤ) : |ψ (x t)| ≤ K / δ * w := by
  induction hx with
  | zero => simp
  | add x y w w' _ _ h1 h2 =>
    rw [Pi.add_apply, map_add, mul_add]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
  | mono x w w' _ h ih => exact ih.trans (mul_le_mul_of_nonneg_left h (div_nonneg hK0 hc.δpos.le))
  | sgl t' s r k hk h1 h2 hr ha =>
    have hf := hc.lo t' s r hr h1 h2
    have hd := hc.δpos
    by_cases h : t = t'
    · subst h
      rw [Pi.single_eq_same, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hk]
      calc k * |ψ r| ≤ k * K := mul_le_mul_of_nonneg_left (hK s r hr) hk
        _ = K / δ * (k * δ) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hk) (div_nonneg hK0 hd.le)
    · rw [Pi.single_eq_of_ne h, map_zero, abs_zero]
      exact mul_nonneg (div_nonneg hK0 hd.le) (mul_nonneg hk (hd.le.trans hf))

variable (G) in
/-- The operator `M_s = s A + B`. -/
noncomputable def opM (C D : ℤ → Finset V) (s : ℝ) : Module.End ℝ (ℤ → V) := s • G.opA C + G.opB D

theorem opM_apply (s : ℝ) (x : ℤ → V) (t : ℤ) :
    G.opM C D s x t = s • G.pc C t (x (t + 1)) + G.pd D (t - 1) (x (t - 1)) := rfl

theorem TG.opM (hcov : Cov G) (hC : Clu G C) (hD : Clu G D) (hc : Cost G f m0 δ Δ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {x : ℤ → V} {w : ℝ} (hx : G.TG C D f x w) (r : ℕ) : G.TG C D f ((G.opM C D s ^ r) x) (m0 ^ r * w) := by
  induction r with
  | zero => simpa using hx
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply]
    obtain ⟨a, b, ha, hb, hab⟩ := ih.step hcov hC hD hc
    refine TG.mono _ _ _ (TG.add _ _ _ _ (ha.smul hs0) hb) ?_
    have : s * a ≤ a := by nlinarith [ha.nonneg hc]
    calc s * a + b ≤ m0 * (m0 ^ r * w) := by linarith
      _ = _ := by ring

theorem TG.opA_pow (hcov : Cov G) (hC : Clu G C) (hD : Clu G D) (hc : Cost G f m0 δ Δ)
    {x : ℤ → V} {w : ℝ} (hx : G.TG C D f x w) (r : ℕ) : G.TG C D f (((G.opA C : Module.End ℝ (ℤ → V)) ^ r) x) (m0 ^ r * w) := by
  induction r with
  | zero => simpa using hx
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply]
    obtain ⟨a, b, ha, hb, hab⟩ := ih.step hcov hC hD hc
    refine TG.mono _ _ _ ha ?_
    have := hb.nonneg hc
    calc a ≤ m0 * (m0 ^ r * w) := by linarith
      _ = _ := by ring

theorem local_pow (s : ℝ) : ∀ (r : ℕ) (t : ℤ) (x y : ℤ → V), (∀ u, t - r ≤ u → u ≤ t + r → x u = y u) →
    (G.opM C D s ^ r) x t = (G.opM C D s ^ r) y t := by
  intro r
  induction r with
  | zero => intro t x y h; simpa using h t (by simp) (by simp)
  | succ r ih =>
    intro t x y h
    push_cast at h
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, opM_apply, opM_apply,
      ih (t + 1) x y (fun u h1 h2 => h u (by omega) (by omega)),
      ih (t - 1) x y (fun u h1 h2 => h u (by omega) (by omega))]

variable (G) in
/-- `Q t j` is the composition of the backwards projections at the times `t, ..., t + j - 1`. -/
noncomputable def Qb (C : ℤ → Finset V) : ℕ → ℤ → V →ₗ[ℝ] V
  | 0, _ => LinearMap.id
  | j + 1, t => (G.pc C t).comp (Qb C j (t + 1))

theorem opA_pow_single (C : ℤ → Finset V) (τ : ℤ) (b : V) (j : ℕ) :
    ((G.opA C : Module.End ℝ (ℤ → V)) ^ j) (Pi.single τ b) = Pi.single (τ - j) (G.Qb C j (τ - j) b) := by
  induction j with
  | zero => simp [Qb]
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih, opA_single]
    have e : τ - ((j + 1 : ℕ) : ℤ) = τ - j - 1 := by push_cast; ring
    rw [e, Qb, LinearMap.comp_apply, sub_add_cancel]

/-- The backwards projections of one period annihilate a root outside `C`. -/
theorem Qb_van (hC : Clu G C) {τ : ℤ} {b : V} (hb : b ∈ G.Fr τ) (hbC : b ∉ C τ) : ∀ j : ℕ, j ≤ G.h →
    ∀ s : ℤ, τ - j ≤ s → s ≤ τ + 1 → ∀ a ∈ C s, G.B (G.X a) (G.Qb C j (τ - j) b) = 0 := by
  classical
  intro j
  induction j with
  | zero =>
    intro _ s h1 h2 a ha
    rcases eq_or_lt_of_le h2 with rfl | h3
    · exact G.wt_adj (hC.sub _ ha) (by simpa [Qb] using hb)
    · obtain rfl : s = τ := by push_cast at h1; omega
      exact G.wt_orth (hC.sub _ ha) (by simpa [Qb] using hb) (fun e => hbC (by simpa [Qb, e] using ha))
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

theorem Qb_nil (hC : Clu G C) {t : ℤ} {b : V} (hb : b ∈ G.Fr (t + G.h)) (hbC : b ∉ C (t + G.h)) :
    G.Qb C G.h t b = 0 := by
  refine hC.span t _ fun s h1 h2 a ha => ?_
  have := Qb_van hC hb hbC G.h le_rfl s (by omega) (by omega) a ha
  rwa [add_sub_cancel_right] at this

theorem opB_nil (hD : Clu G D) (v : ℤ → V) (t : ℤ) :
    ((G.opB D : Module.End ℝ (ℤ → V)) ^ (G.h + 2)) v t = 0 := by
  classical
  have key : ∀ n : ℕ, n ≤ G.h + 2 → ∀ t s : ℤ, t - n ≤ s → s < t → ∀ b ∈ D s,
      G.B (G.c (G.X b)) (((G.opB D : Module.End ℝ (ℤ → V)) ^ n) v t) = 0 := by
    intro n
    induction n with
    | zero => intro _ t s h1 h2; push_cast at h1; omega
    | succ n ih =>
      intro hn t s h1 h2 b hb
      push_cast at h1
      rw [pow_succ', Module.End.mul_apply, opB_apply]
      rcases eq_or_lt_of_le (show s ≤ t - 1 by omega) with rfl | h3
      · rw [cX_pd (fun t => hD.sub t) (hD.sub _ hb), ite_eq_left hb]
      · rw [pd_apply, map_add, ih (by omega) (t - 1) s (by omega) h3 b hb, map_sum, Finset.sum_eq_zero, add_zero]
        intro β hβ
        rw [map_smul, G.euler' β b, hD.van _ _ _ _ hb hβ h3 (by omega)]; simp
  refine hD.span t _ fun s h1 h2 a ha => ?_
  obtain ⟨b, hb, rfl⟩ := hD.deck' (s - (G.h + 2)) a (by rwa [sub_add_cancel])
  rw [G.X_deck, key _ le_rfl t _ (by push_cast; omega) (by omega) b hb, neg_zero]

end Gal

end SGAL

open Finset

namespace SGAL

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {G : Gal V}

/-- The brackets `[0] = 0, [1] = 1, [j+2] = m [j+1] - s [j]`. -/
def brk (m s : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | j + 2 => m * brk m s (j + 1) - s * brk m s j

theorem brk_step (m s : ℝ) (j : ℕ) : brk m s (j + 2) = m * brk m s (j + 1) - s * brk m s j := rfl

namespace Gal

set_option linter.unusedSectionVars false

variable {C D : ℤ → Finset V} {f : ℤ → ℤ → V → ℝ} {m0 δ Δ : ℝ}

open Classical in
/-- The letters of `D` at time `t` that are not letters of `C`. -/
noncomputable def Ed (C D : ℤ → Finset V) (t : ℤ) : Finset V := (D t).filter (· ∉ C t)

theorem mem_Ed {t : ℤ} {b : V} : b ∈ Ed C D t ↔ b ∈ D t ∧ b ∉ C t := by simp [Ed]

variable (G) in
/-- The sums of the backwards trajectories of the seeds, with bracket shift `k`. -/
noncomputable def Sq (C D : ℤ → Finset V) (q : ℤ → V → ℝ) (m s : ℝ) (k : ℕ) (t : ℤ) : V :=
  ∑ j ∈ range G.h, ∑ b ∈ Ed C D (t + j), (q (t + j) b * brk m s (j + k)) • G.Qb C j t b

theorem Sq_rec (q : ℤ → V → ℝ) (m s : ℝ) (t : ℤ) :
    G.Sq C D q m s 2 t = m • G.Sq C D q m s 1 t - s • G.Sq C D q m s 0 t := by
  simp only [Sq, Finset.smul_sum, ← Finset.sum_sub_distrib, smul_smul, ← sub_smul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  rw [brk_step, add_zero]; congr 1; ring

theorem sum_shift {A : Type*} [AddCommGroup A] (F : ℕ → A) (h : ℕ) (hz : F h = 0) :
    ∑ j ∈ range h, F j = ∑ j ∈ range h, F (j + 1) + F 0 := by
  have := Finset.sum_range_succ' F h
  rw [Finset.sum_range_succ, hz, add_zero] at this
  exact this

theorem Sq_nil (hC : Clu G C) (hD : Clu G D) (q : ℤ → V → ℝ) (m s : ℝ) (k : ℕ) (t : ℤ) :
    ∑ b ∈ Ed C D (t + G.h), (q (t + G.h) b * brk m s (G.h + k)) • G.Qb C G.h t b = 0 := by
  refine Finset.sum_eq_zero fun b hb => ?_
  rw [mem_Ed] at hb
  rw [Qb_nil hC (hD.sub _ hb.1) hb.2, smul_zero]

theorem pc_Sq (q : ℤ → V → ℝ) (m s : ℝ) (k : ℕ) (t : ℤ) :
    G.pc C t (G.Sq C D q m s k (t + 1)) = ∑ j ∈ range G.h, ∑ b ∈ Ed C D (t + ((j + 1 : ℕ) : ℤ)),
      (q (t + ((j + 1 : ℕ) : ℤ)) b * brk m s (j + k)) • G.Qb C (j + 1) t b := by
  simp only [Sq, map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show t + 1 + (j : ℤ) = t + ((j + 1 : ℕ) : ℤ) by push_cast; ring]
  rfl

theorem pc_Sq_one (hC : Clu G C) (hD : Clu G D) (q : ℤ → V → ℝ) (m s : ℝ) (t : ℤ) :
    G.pc C t (G.Sq C D q m s 1 (t + 1)) = G.Sq C D q m s 0 t := by
  rw [pc_Sq]
  have := sum_shift (fun j => ∑ b ∈ Ed C D (t + j), (q (t + j) b * brk m s (j + 0)) • G.Qb C j t b) G.h
    (Sq_nil hC hD q m s 0 t)
  have h0 : ∑ b ∈ Ed C D (t + ((0 : ℕ) : ℤ)), (q (t + ((0 : ℕ) : ℤ)) b * brk m s (0 + 0)) • G.Qb C 0 t b = 0 :=
    Finset.sum_eq_zero fun b _ => by simp [brk]
  rw [h0, add_zero] at this
  exact this.symm

theorem Sq_one (hC : Clu G C) (hD : Clu G D) (q : ℤ → V → ℝ) (m s : ℝ) (t : ℤ) :
    G.Sq C D q m s 1 t = G.pc C t (G.Sq C D q m s 2 (t + 1)) + ∑ b ∈ Ed C D t, q t b • b := by
  rw [pc_Sq]
  have := sum_shift (fun j => ∑ b ∈ Ed C D (t + j), (q (t + j) b * brk m s (j + 1)) • G.Qb C j t b) G.h
    (Sq_nil hC hD q m s 1 t)
  rw [Sq, this]
  have h0 : ∑ b ∈ Ed C D (t + ((0 : ℕ) : ℤ)), (q (t + ((0 : ℕ) : ℤ)) b * brk m s (0 + 1)) • G.Qb C 0 t b
      = ∑ b ∈ Ed C D t, q t b • b := by
    rw [show t + ((0 : ℕ) : ℤ) = t by simp]
    exact Finset.sum_congr rfl fun b _ => by simp [brk, Qb]
  rw [h0]

/-- `B A` is the identity on the cone, away from the letters of `C` outside `D`. -/
theorem pd_pc (hC : Clu G C) (hD : Clu G D) {t : ℤ} {y : V} (h1 : ∀ b ∈ D t, G.B (G.c (G.X b)) y = 0)
    (h2 : ∀ a ∈ C t, a ∉ D t → G.B (G.X a) y = 0) : G.pd D t (G.pc C t y) = y := by
  classical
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

theorem pd_mem (hD : Clu G D) {t : ℤ} {b : V} (hb : b ∈ D t) : G.pd D t b = 0 := by
  classical
  rw [pd_apply, Finset.sum_eq_single b]
  · rw [G.euler', G.wt_self (hD.sub _ hb)]; module
  · intro b' hb' hne
    rw [G.euler', G.wt_orth (hD.sub _ hb) (hD.sub _ hb') hne.symm, neg_zero, zero_smul]
  · intro h; exact absurd hb h

theorem tg_seed (hC : Clu G C) (hD : Clu G D) {t : ℤ} {b : V} (hb : b ∈ Ed C D t) :
    G.TG C D f (Pi.single t b) (f t t b) := by
  rw [mem_Ed] at hb
  have := TG.sgl (f := f) t t b 1 zero_le_one le_rfl (by have := G.two_le; omega) (hD.sub _ hb.1)
    (adm_seed hC hD hb.1 hb.2)
  rwa [one_smul, one_mul] at this

/-- The seeds' trajectories have the zero coordinates. -/
theorem Sq_van (hcov : Cov G) (hC : Clu G C) (hD : Clu G D) (hc : Cost G f m0 δ Δ) (q : ℤ → V → ℝ) (m s : ℝ)
    (k : ℕ) (t : ℤ) {b : V} (hb : b ∈ D (t - 1)) : G.B (G.c (G.X b)) (G.Sq C D q m s k t) = 0 := by
  rw [Sq, map_sum, Finset.sum_eq_zero]
  intro j _
  rw [map_sum, Finset.sum_eq_zero]
  intro b' hb'
  have h1 := ((tg_seed (f := f) hC hD hb').opA_pow hcov hC hD hc j).van hD t hb
  rw [opA_pow_single, add_sub_cancel_right, Pi.single_eq_same] at h1
  rw [map_smul, h1, smul_zero]

/-- THE EIGENVECTOR (GALLERY 2 in kernel form). -/
theorem eigen (hcov : Cov G) (hC : Clu G C) (hD : Clu G D) (hc : Cost G f m0 δ Δ) (q : ℤ → V → ℝ) (m s : ℝ)
    (hK : ∀ t, ∀ a ∈ C t, a ∉ D t → G.B (G.X a) (G.Sq C D q m s 2 (t + 1)) = 0) :
    G.opM C D s (G.Sq C D q m s 1) = m • G.Sq C D q m s 1 := by
  ext t
  rw [opM_apply, pc_Sq_one hC hD, Pi.smul_apply, Sq_one hC hD q m s (t - 1), map_add, map_sum,
    Finset.sum_eq_zero (s := Ed C D (t - 1)), add_zero, sub_add_cancel, pd_pc hC hD, Sq_rec]
  · abel
  · intro b hb; exact Sq_van hcov hC hD hc q m s 2 t hb
  · intro a ha haD; have := hK (t - 1) a ha haD; rwa [sub_add_cancel] at this
  · intro b hb
    rw [mem_Ed] at hb
    rw [map_smul, pd_mem hD hb.1, smul_zero]

theorem pow_eigen {M : Module.End ℝ (ℤ → V)} {m : ℝ} {v : ℤ → V} (h : M v = m • v) (r : ℕ) :
    (M ^ r) v = m ^ r • v := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, h, smul_smul, pow_succ]

/-- A zero eigenvector forces the kernel vector to vanish outside `C`. -/
theorem q_zero (hC : Clu G C) (hD : Clu G D) (q : ℤ → V → ℝ) (m s : ℝ) (hv : G.Sq C D q m s 1 = 0) :
    ∀ t, ∀ b ∈ Ed C D t, q t b = 0 := by
  classical
  intro t b hb
  have h0 : ∀ t, G.Sq C D q m s 0 t = 0 := fun t => by
    rw [← pc_Sq_one hC hD, hv, Pi.zero_apply, map_zero]
  have h2 : ∀ t, G.Sq C D q m s 2 t = 0 := fun t => by
    rw [Sq_rec, h0, hv, Pi.zero_apply, smul_zero, smul_zero, sub_zero]
  have h1 := Sq_one hC hD q m s t
  rw [hv, Pi.zero_apply, h2, map_zero, zero_add] at h1
  have hsub : Ed C D t ⊆ G.Fr t := fun x hx => hD.sub _ (mem_Ed.mp hx).1
  have h3 := X_sum hsub (hsub hb) (q t)
  rw [← h1, map_zero, ite_eq_left hb] at h3
  exact h3.symm

/-- The polynomial growth lemma. -/
theorem growth_zero {a m0 m K : ℝ} (L : ℕ) (hm0 : 0 ≤ m0) (hm : m0 < m) (ha : 0 ≤ a)
    (h : ∀ r : ℕ, a * m ^ r ≤ K * (2 * r + L) * m0 ^ r) : a = 0 := by
  have hmpos : 0 < m := lt_of_le_of_lt hm0 hm
  set ρ := m0 / m with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg hm0 hmpos.le
  have hρ1 : ρ < 1 := (div_lt_one hmpos).mpr hm
  have hle : ∀ r : ℕ, a ≤ K * (2 * (r * ρ ^ r) + L * ρ ^ r) := by
    intro r
    have h1 := h r
    have h2 : 0 < m ^ r := pow_pos hmpos r
    have h3 : a ≤ K * (2 * r + L) * m0 ^ r / m ^ r := by rwa [le_div_iff₀ h2]
    calc a ≤ K * (2 * r + L) * m0 ^ r / m ^ r := h3
      _ = _ := by rw [hρ, div_pow]; ring
  have t1 : Filter.Tendsto (fun r : ℕ => (r : ℝ) * ρ ^ r) Filter.atTop (nhds 0) :=
    tendsto_self_mul_const_pow_of_lt_one hρ0 hρ1
  have t2 : Filter.Tendsto (fun r : ℕ => ρ ^ r) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  have t3 : Filter.Tendsto (fun r : ℕ => K * (2 * (r * ρ ^ r) + L * ρ ^ r)) Filter.atTop (nhds 0) := by
    have := ((t1.const_mul 2).add (t2.const_mul (L : ℝ))).const_mul K
    simpa using this
  exact le_antisymm (ge_of_tendsto' t3 hle) ha

/-- THE SPECTRAL BOUND (CLOCK 3): an eigenvector with an eigenvalue above `m0` is zero. -/
theorem Sq_zero_of_gt (hcov : Cov G) (hC : Clu G C) (hD : Clu G D) (hc : Cost G f m0 δ Δ) (Φ : Finset V)
    (hΦ : ∀ t, G.Fr t ⊆ Φ) (q : ℤ → V → ℝ) (Kq : ℝ) (hq : ∀ t b, |q t b| ≤ Kq) {m s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hm : m0 < m) (hM : G.opM C D s (G.Sq C D q m s 1) = m • G.Sq C D q m s 1) : G.Sq C D q m s 1 = 0 := by
  classical
  have hKq : 0 ≤ Kq := (abs_nonneg _).trans (hq 0 0)
  have hd := hc.δpos
  have hm0 := hc.m0_nonneg
  have key : ∀ (ψ : V →ₗ[ℝ] ℝ) (t0 : ℤ), ψ (G.Sq C D q m s 1 t0) = 0 := by
    intro ψ t0
    set Kψ : ℝ := ∑ a ∈ Φ, |ψ a| with hKψ
    have hKψ0 : 0 ≤ Kψ := Finset.sum_nonneg fun a _ => abs_nonneg _
    have hKb : ∀ s, ∀ a ∈ G.Fr s, |ψ a| ≤ Kψ := fun s a ha =>
      Finset.single_le_sum (f := fun a => |ψ a|) (fun a _ => abs_nonneg _) (hΦ s ha)
    set W0 : ℝ := ∑ b ∈ Φ, ∑ j ∈ range G.h, Kq * |brk m s (j + 1)| * (Kψ / δ * (m0 ^ j * |Δ|)) with hW0
    refine abs_eq_zero.mp (growth_zero (K := W0) (G.h + 1) hm0 hm (abs_nonneg _) fun r => ?_)
    let I : Finset ℤ := Finset.Ico (t0 - r) (t0 + r + G.h + 1)
    let term (τ : ℤ) (b : V) (j : ℕ) : ℤ → V :=
      (q τ b * brk m s (j + 1)) • ((G.opA C : Module.End ℝ (ℤ → V)) ^ j) (Pi.single τ b)
    let y : ℤ → V := ∑ τ ∈ I, ∑ b ∈ Ed C D τ, ∑ j ∈ range G.h, term τ b j
    have hy : ∀ u, t0 - r ≤ u → u ≤ t0 + r → G.Sq C D q m s 1 u = y u := by
      intro u h1 h2
      simp only [y, Finset.sum_apply]
      have : ∀ τ ∈ I, ∑ b ∈ Ed C D τ, ∑ j ∈ range G.h, term τ b j u
          = ∑ j ∈ range G.h, if τ = u + j then
              ∑ b ∈ Ed C D (u + j), (q (u + j) b * brk m s (j + 1)) • G.Qb C j u b else 0 := by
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
      rw [Finset.sum_congr rfl this, Finset.sum_comm, Sq]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [Finset.sum_ite_eq' I (u + j), ite_eq_left]
      rw [Finset.mem_Ico]; omega
    have hloc := local_pow (C := C) (D := D) (G := G) s r t0 _ _ hy
    rw [pow_eigen hM, Pi.smul_apply] at hloc
    have hψ : |ψ (G.Sq C D q m s 1 t0)| * m ^ r = |ψ ((G.opM C D s ^ r) y t0)| := by
      rw [← hloc, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (pow_nonneg (hm0.trans hm.le) r), mul_comm]
    rw [hψ]
    have hexp : (G.opM C D s ^ r) y t0 = ∑ τ ∈ I, ∑ b ∈ Ed C D τ, ∑ j ∈ range G.h,
        (q τ b * brk m s (j + 1)) • ((G.opM C D s ^ r) (((G.opA C : Module.End ℝ (ℤ → V)) ^ j) (Pi.single τ b))) t0 := by
      simp only [y, term, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
    rw [hexp]
    simp only [map_sum, map_smul, smul_eq_mul]
    have hterm : ∀ τ ∈ I, |∑ b ∈ Ed C D τ, ∑ j ∈ range G.h, q τ b * brk m s (j + 1) *
        ψ (((G.opM C D s ^ r) (((G.opA C : Module.End ℝ (ℤ → V)) ^ j) (Pi.single τ b))) t0)| ≤ W0 * m0 ^ r := by
      intro τ _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsub : Ed C D τ ⊆ Φ := fun x hx => hΦ τ (hD.sub _ (mem_Ed.mp hx).1)
      have hnn : ∀ b ∈ Φ, 0 ≤ ∑ j ∈ range G.h, Kq * |brk m s (j + 1)| * (Kψ / δ * (m0 ^ j * |Δ|)) * m0 ^ r :=
        fun b _ => Finset.sum_nonneg fun j _ => by positivity
      calc _ ≤ ∑ b ∈ Ed C D τ, ∑ j ∈ range G.h, Kq * |brk m s (j + 1)| * (Kψ / δ * (m0 ^ j * |Δ|)) * m0 ^ r := by
            refine Finset.sum_le_sum fun b hb => (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j _ => ?_)
            have h1 := (((tg_seed (f := f) hC hD hb).opA_pow hcov hC hD hc j).opM hcov hC hD hc hs0 hs1 r).bound
              hc hKb hKψ0 t0
            have h2 : f τ τ b ≤ |Δ| := (hc.hi τ τ b (hD.sub _ (mem_Ed.mp hb).1) le_rfl
              (by have := G.two_le; omega)).trans (le_abs_self _)
            rw [abs_mul, abs_mul]
            have h3 : Kψ / δ * (m0 ^ r * (m0 ^ j * f τ τ b)) ≤ Kψ / δ * (m0 ^ j * |Δ|) * m0 ^ r := by
              have : m0 ^ r * (m0 ^ j * f τ τ b) ≤ m0 ^ r * (m0 ^ j * |Δ|) := by gcongr
              calc _ ≤ Kψ / δ * (m0 ^ r * (m0 ^ j * |Δ|)) :=
                    mul_le_mul_of_nonneg_left this (div_nonneg hKψ0 hd.le)
                _ = _ := by ring
            calc |q τ b| * |brk m s (j + 1)| * _ ≤ Kq * |brk m s (j + 1)| * (Kψ / δ * (m0 ^ j * |Δ|) * m0 ^ r) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (hq τ b) (abs_nonneg _)) (h1.trans h3) (abs_nonneg _)
                    (by positivity)
              _ = _ := by ring
        _ ≤ ∑ b ∈ Φ, ∑ j ∈ range G.h, Kq * |brk m s (j + 1)| * (Kψ / δ * (m0 ^ j * |Δ|)) * m0 ^ r :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun b hb _ => hnn b hb
        _ = W0 * m0 ^ r := by simp only [hW0, Finset.sum_mul]
    calc _ ≤ ∑ τ ∈ I, W0 * m0 ^ r := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Int.card_Ico,
          show t0 + r + G.h + 1 - (t0 - r) = ((2 * r + (G.h + 1) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
        push_cast; ring
  funext t
  exact hD.span 0 _ fun s _ _ a _ => key (G.B (G.X a)) t

/-- THE NONVANISHING THEOREM: in the range `m0 < m, 0 ≤ s ≤ 1`, and on the line `s = 0, m ≠ 0`, the equations of a kernel
vector of the elapsed-time matrix force the vector to vanish at every letter of `D` outside `C`. -/
theorem nonvanish (hcov : Cov G) (hC : Clu G C) (hD : Clu G D) (hc : Cost G f m0 δ Δ) (Φ : Finset V)
    (hΦ : ∀ t, G.Fr t ⊆ Φ) (q : ℤ → V → ℝ) (Kq : ℝ) (hq : ∀ t b, |q t b| ≤ Kq) {m s : ℝ}
    (hms : (m0 < m ∧ 0 ≤ s ∧ s ≤ 1) ∨ (s = 0 ∧ m ≠ 0))
    (hK : ∀ t, ∀ a ∈ C t, a ∉ D t → G.B (G.X a) (G.Sq C D q m s 2 (t + 1)) = 0) :
    ∀ t, ∀ b ∈ D t, b ∉ C t → q t b = 0 := by
  have hM := eigen hcov hC hD hc q m s hK
  have hv : G.Sq C D q m s 1 = 0 := by
    rcases hms with ⟨hm, hs0, hs1⟩ | ⟨rfl, hm⟩
    · exact Sq_zero_of_gt hcov hC hD hc Φ hΦ q Kq hq hs0 hs1 hm hM
    · have hB : (G.opB D : Module.End ℝ (ℤ → V)) (G.Sq C D q m 0 1) = m • G.Sq C D q m 0 1 := by
        rw [← hM]; ext t; rw [opM_apply, zero_smul, zero_add]; rfl
      have := pow_eigen hB (G.h + 2)
      funext t
      have h1 := opB_nil hD (G.Sq C D q m 0 1) t
      rw [this, Pi.smul_apply] at h1
      exact (smul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hm)
  exact fun t b hb hbC => q_zero hC hD q m s hv t b (mem_Ed.mpr ⟨hb, hbC⟩)

end Gal

end SGAL

open Finset

namespace SGAL

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {G : Gal V}

/-- The deck translations `(-c)^k`, `k ∈ ℤ`. -/
structure Deck (G : Gal V) where
  f : ℤ → V →ₗ[ℝ] V
  zero : ∀ v, f 0 v = v
  add : ∀ j k v, f (j + k) v = f j (f k v)
  one : ∀ v, f 1 v = -G.c v

namespace Deck

set_option linter.unusedSectionVars false

variable (T : Deck G)

theorem succ (k : ℤ) (v : V) : T.f (k + 1) v = -G.c (T.f k v) := by rw [add_comm, T.add, T.one]

theorem inv (k : ℤ) (v : V) : T.f (-k) (T.f k v) = v := by rw [← T.add, neg_add_cancel, T.zero]

theorem inj (k : ℤ) {u v : V} (h : T.f k u = T.f k v) : u = v := by rw [← T.inv k u, h, T.inv]

include T in
theorem c_inj {u v : V} (h : G.c u = G.c v) : u = v := T.inj 1 (by rw [T.one, T.one, h])

theorem iso (k : ℤ) (u v : V) : G.B (T.f k u) (T.f k v) = G.B u v := by
  have key : ∀ k, G.B (T.f (k + 1) u) (T.f (k + 1) v) = G.B (T.f k u) (T.f k v) := fun k => by
    rw [T.succ, T.succ, map_neg, map_neg, LinearMap.neg_apply, neg_neg, G.iso]
  induction k using Int.induction_on with
  | zero => rw [T.zero, T.zero]
  | succ n ih => rw [key, ih]
  | pred n ih => rw [← ih, ← key (-n - 1), sub_add_cancel]

theorem X_comm (k : ℤ) (v : V) : G.X (T.f k v) = T.f k (G.X v) := by
  have key : ∀ k, G.X (T.f k v) = T.f k (G.X v) ↔ G.X (T.f (k + 1) v) = T.f (k + 1) (G.X v) := fun k => by
    rw [T.succ, T.succ, map_neg, G.cX, neg_inj]
    exact ⟨fun h => by rw [h], fun h => T.c_inj h⟩
  induction k using Int.induction_on with
  | zero => rw [T.zero, T.zero]
  | succ n ih => exact (key n).mp ih
  | pred n ih => exact (key _).mpr (by rwa [sub_add_cancel])

theorem iso_X (k : ℤ) (u v : V) : G.B (G.X (T.f k u)) (T.f k v) = G.B (G.X u) v := by rw [T.X_comm, T.iso]

include T in
theorem deck_Fr {t : ℤ} {a : V} : a ∈ G.Fr t ↔ -G.c a ∈ G.Fr (t + (G.h + 2)) := by
  rw [show t + ((G.h : ℤ) + 2) = (t + 2) + G.h by ring, G.neg_mem, neg_neg, G.c_mem]
  exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨b, hb, h⟩ => T.c_inj h ▸ hb⟩

theorem mem_Fr {t : ℤ} {a : V} (ha : a ∈ G.Fr t) (k : ℤ) : T.f k a ∈ G.Fr (t + k * (G.h + 2)) := by
  induction k using Int.induction_on with
  | zero => rwa [T.zero, zero_mul, add_zero]
  | succ n ih =>
    rw [T.succ, show t + ((n : ℤ) + 1) * ((G.h : ℤ) + 2) = t + n * (G.h + 2) + (G.h + 2) by ring]
    exact T.deck_Fr.mp ih
  | pred n ih =>
    refine T.deck_Fr.mpr ?_
    rw [← T.succ, sub_add_cancel, show t + (-(n : ℤ) - 1) * ((G.h : ℤ) + 2) + (G.h + 2) = t + -n * (G.h + 2) by ring]
    exact ih

end Deck

/-- A base cluster: roots with levels in `[0, h + 1]`. -/
structure Base (G : Gal V) (C0 : Finset V) (lev : V → ℤ) : Prop where
  rng0 : ∀ a ∈ C0, 0 ≤ lev a
  rng1 : ∀ a ∈ C0, lev a < G.h + 2
  fr : ∀ a ∈ C0, a ∈ G.Fr (lev a)
  van : ∀ a ∈ C0, ∀ b ∈ C0, lev a < lev b → G.B (G.X b) a = 0
  span : ∀ v, (∀ a ∈ C0, G.B (G.X a) v = 0) → v = 0

open Classical in
/-- The lifts of a base cluster. -/
noncomputable def CL (T : Deck G) (C0 : Finset V) (lev : V → ℤ) (t : ℤ) : Finset V :=
  (C0.filter fun a => lev a = t % (G.h + 2)).image (T.f (t / (G.h + 2)))

theorem Lpos (G : Gal V) : (0 : ℤ) < G.h + 2 := by positivity

theorem mem_CL {T : Deck G} {C0 : Finset V} {lev : V → ℤ} (h0 : ∀ a ∈ C0, 0 ≤ lev a) (h1 : ∀ a ∈ C0, lev a < G.h + 2)
    {t : ℤ} {a : V} : a ∈ CL T C0 lev t ↔ ∃ a0 ∈ C0, ∃ k : ℤ, t = lev a0 + k * (G.h + 2) ∧ a = T.f k a0 := by
  classical
  have hL := Lpos G
  simp only [CL, mem_image, mem_filter]
  constructor
  · rintro ⟨a0, ⟨h2, h3⟩, rfl⟩
    refine ⟨a0, h2, t / (G.h + 2), ?_, rfl⟩
    rw [h3, mul_comm]; exact (Int.emod_add_mul_ediv t _).symm
  · rintro ⟨a0, h2, k, h3, rfl⟩
    have := (Int.ediv_emod_unique hL (a := t) (r := lev a0) (q := k)).mpr
      ⟨by rw [h3]; ring, h0 a0 h2, h1 a0 h2⟩
    exact ⟨a0, ⟨h2, this.2.symm⟩, by rw [this.1]⟩

theorem two_cases {L la lb k k' : ℤ} (hL : 0 < L) (a0 : 0 ≤ la) (a1 : la < L) (b0 : 0 ≤ lb) (b1 : lb < L)
    (h1 : la + k * L < lb + k' * L) (h2 : lb + k' * L < la + k * L + L) :
    (k' = k ∧ la < lb) ∨ (k' = k + 1 ∧ lb < la) := by
  have h3 : (k' - k) * L < 2 * L := by nlinarith
  have h4 : (-1) * L < (k' - k) * L := by nlinarith
  have h5 := lt_of_mul_lt_mul_right h3 hL.le
  have h6 := lt_of_mul_lt_mul_right h4 hL.le
  rcases (show k' = k ∨ k' = k + 1 by omega) with rfl | rfl
  · left; exact ⟨rfl, by linarith⟩
  · right; exact ⟨rfl, by nlinarith⟩

namespace Gal

set_option linter.unusedSectionVars false

theorem clu_CL (T : Deck G) {C0 : Finset V} {lev : V → ℤ} (hB : Base G C0 lev) : Clu G (CL T C0 lev) := by
  classical
  have hL := Lpos G
  have mem := fun {t a} => mem_CL (T := T) (t := t) (a := a) hB.rng0 hB.rng1
  have hsub : ∀ t, CL T C0 lev t ⊆ G.Fr t := by
    intro t a ha
    obtain ⟨a0, h0, k, rfl, rfl⟩ := mem.mp ha
    exact T.mem_Fr (hB.fr a0 h0) k
  have hdeck : ∀ (t : ℤ) (a : V), a ∈ CL T C0 lev t → -G.c a ∈ CL T C0 lev (t + (G.h + 2)) := by
    intro t a ha
    obtain ⟨a0, h0, k, rfl, rfl⟩ := mem.mp ha
    exact mem.mpr ⟨a0, h0, k + 1, by ring, (T.succ k a0).symm⟩
  have hdeck' : ∀ (t : ℤ) (a : V), a ∈ CL T C0 lev (t + (G.h + 2)) → ∃ b ∈ CL T C0 lev t, a = -G.c b := by
    intro t a ha
    obtain ⟨a0, h0, k, hk, rfl⟩ := mem.mp ha
    refine ⟨T.f (k - 1) a0, mem.mpr ⟨a0, h0, k - 1, by linarith, rfl⟩, ?_⟩
    rw [← T.succ, sub_add_cancel]
  have hvan : ∀ (s s' : ℤ) (a b : V), a ∈ CL T C0 lev s → b ∈ CL T C0 lev s' → s < s' → s' < s + (G.h + 2) →
      G.B (G.X b) a = 0 := by
    intro s s' a b ha hb h1 h2
    obtain ⟨a0, ha0, k, rfl, rfl⟩ := mem.mp ha
    obtain ⟨b0, hb0, k', rfl, rfl⟩ := mem.mp hb
    rcases two_cases hL (hB.rng0 _ ha0) (hB.rng1 _ ha0) (hB.rng0 _ hb0) (hB.rng1 _ hb0) h1 h2 with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [T.iso_X]; exact hB.van _ ha0 _ hb0 h
    · rw [T.succ, G.X_deck, G.euler', T.iso_X, hB.van _ hb0 _ ha0 h]; simp
  have hspan : ∀ (t : ℤ) (v : V), (∀ s : ℤ, t ≤ s → s < t + (G.h + 2) → ∀ a ∈ CL T C0 lev s, G.B (G.X a) v = 0) → v = 0 := by
    intro t
    have up : ∀ t : ℤ, (∀ v : V, (∀ s : ℤ, t ≤ s → s < t + (G.h + 2) → ∀ a ∈ CL T C0 lev s, G.B (G.X a) v = 0) → v = 0) →
        (∀ v : V, (∀ s : ℤ, t + 1 ≤ s → s < t + 1 + (G.h + 2) → ∀ a ∈ CL T C0 lev s, G.B (G.X a) v = 0) → v = 0) := by
      intro t ih v hv
      have hc0 : ∀ a ∈ CL T C0 lev t, G.B (G.c (G.X a)) v = 0 := fun a ha => by
        have := hv (t + (G.h + 2)) (by omega) (by omega) _ (hdeck _ _ ha)
        rw [G.X_deck] at this; linarith
      have hw : G.pc (CL T C0 lev) t v = 0 := by
        refine ih _ fun s h1 h2 a ha => ?_
        rcases eq_or_lt_of_le h1 with rfl | h3
        · rw [X_pc hsub (hsub _ ha), ite_eq_left ha]
        · rw [pc_apply, map_sub, hv s (by omega) (by omega) a ha, map_sum, Finset.sum_eq_zero, sub_zero]
          intro α hα; rw [map_smul, hvan _ _ _ _ hα ha h3 h2, smul_zero]
      rw [pc_apply, sub_eq_zero] at hw
      have hz : ∀ a ∈ CL T C0 lev t, G.B (G.X a) v = 0 := fun a ha => by
        have h1 := cX_sum (hsub t) (hsub _ ha) (fun a => G.B (G.X a) v)
        rw [← hw, hc0 a ha, ite_eq_left ha] at h1
        linarith
      rw [hw]; exact Finset.sum_eq_zero fun a ha => by rw [hz a ha, zero_smul]
    have down : ∀ t : ℤ, (∀ v : V, (∀ s : ℤ, t + 1 ≤ s → s < t + 1 + (G.h + 2) → ∀ a ∈ CL T C0 lev s, G.B (G.X a) v = 0) → v = 0) →
        (∀ v : V, (∀ s : ℤ, t ≤ s → s < t + (G.h + 2) → ∀ a ∈ CL T C0 lev s, G.B (G.X a) v = 0) → v = 0) := by
      intro t ih v hv
      have hc0 : ∀ a ∈ CL T C0 lev t, G.B (G.X a) v = 0 := fun a ha => hv t le_rfl (by omega) a ha
      have hw : G.pd (CL T C0 lev) t v = 0 := by
        refine ih _ fun s h1 h2 a ha => ?_
        rcases eq_or_lt_of_le (show s ≤ t + (G.h + 2) by omega) with rfl | h3
        · obtain ⟨b, hb, rfl⟩ := hdeck' _ _ ha
          rw [G.X_deck, cX_pd hsub (hsub _ hb), ite_eq_left hb, neg_zero]
        · rw [pd_apply, map_add, hv s (by omega) h3 a ha, map_sum, Finset.sum_eq_zero, add_zero]
          intro α hα; rw [map_smul, hvan _ _ _ _ hα ha (by omega) h3, smul_zero]
      rw [pd_apply] at hw
      have hz : ∀ a ∈ CL T C0 lev t, G.B (G.c (G.X a)) v = 0 := fun a ha => by
        have h1 := X_sum (hsub t) (hsub _ ha) (fun a => G.B (G.c (G.X a)) v)
        have h2 := congrArg (G.B (G.X a)) hw
        rw [map_add, map_zero, hc0 a ha, h1, ite_eq_left ha] at h2
        linarith
      rw [Finset.sum_eq_zero fun a ha => by rw [hz a ha, zero_smul], add_zero] at hw
      exact hw
    have base : ∀ v : V, (∀ s : ℤ, 0 ≤ s → s < 0 + (G.h + 2) → ∀ a ∈ CL T C0 lev s, G.B (G.X a) v = 0) → v = 0 := by
      intro v hv
      refine hB.span v fun a ha => hv (lev a) (hB.rng0 a ha) (by rw [zero_add]; exact hB.rng1 a ha) a ?_
      exact mem.mpr ⟨a, ha, 0, by ring, (T.zero a).symm⟩
    induction t using Int.induction_on with
    | zero => exact base
    | succ n ih => exact up _ ih
    | pred n ih => exact down _ (by rwa [sub_add_cancel])
  exact ⟨hsub, hdeck, hdeck', hvan, hspan⟩

/-- The latest letters of a window expansion are read off by their weights. -/
theorem coef_zero {C : ℤ → Finset V} (hC : Clu G C) {ι : Type*} [Fintype ι] (e : ι → V) (hinj : Function.Injective e)
    (s : ι → ℤ) (hes : ∀ i, e i ∈ C (s i)) (t0 : ℤ) (h0 : ∀ i, t0 ≤ s i) (h1 : ∀ i, s i < t0 + (G.h + 2)) (γ : ι → ℝ)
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
    · rw [G.wt_orth (hC.sub _ (hes i)) (by rw [← h]; exact hC.sub _ (hes j)) (fun he => hne (hinj he).symm), mul_zero]
    · by_cases hz : γ j = 0
      · rw [hz, zero_mul]
      · exact absurd (hmax j ⟨by omega, hz⟩) (by omega)
  · intro h; exact absurd (mem_univ i) h

/-- The backwards projections of a root cut its window expansion. -/
theorem Qb_expand {C : ℤ → Finset V} (hC : Clu G C) {ι : Type*} [Fintype ι] (e : ι → V) (hinj : Function.Injective e)
    (s : ι → ℤ) (hes : ∀ i, e i ∈ C (s i)) (τ : ℤ) (h0 : ∀ i, τ - G.h ≤ s i) (h1 : ∀ i, s i ≤ τ + 1) (γ : ι → ℝ)
    {b : V} (hbF : b ∈ G.Fr τ) (hbC : b ∉ C τ) (hb : b = ∑ i, γ i • e i) :
    ∀ j : ℕ, G.Qb C j (τ - j) b = ∑ i, if s i < τ - j then γ i • e i else 0 := by
  classical
  have hz := coef_zero hC e hinj s hes (τ - G.h) h0 (fun i => by have := h1 i; omega) γ hb τ (fun i hi => by
    rcases eq_or_lt_of_le hi with h | h
    · exact G.wt_orth (h ▸ hC.sub _ (hes i)) hbF (fun he => hbC (he ▸ (h ▸ hes i)))
    · have : s i = τ + 1 := by have := h1 i; omega
      exact G.wt_adj (this ▸ hC.sub _ (hes i)) hbF)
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

theorem Qb_coef {C : ℤ → Finset V} (hC : Clu G C) {ι : Type*} [Fintype ι] (e : ι → V) (hinj : Function.Injective e)
    (s : ι → ℤ) (hes : ∀ i, e i ∈ C (s i)) (τ : ℤ) (h0 : ∀ i, τ - G.h ≤ s i) (h1 : ∀ i, s i ≤ τ + 1) (γ : ι → ℝ)
    {b : V} (hbF : b ∈ G.Fr τ) (hbC : b ∉ C τ) (hb : b = ∑ i, γ i • e i) (i0 : ι) (j : ℕ) (hj : s i0 + 1 + j = τ) :
    G.B (G.X (e i0)) (G.Qb C j (s i0 + 1) b) = γ i0 := by
  classical
  have := Qb_expand hC e hinj s hes τ h0 h1 γ hbF hbC hb j
  rw [show τ - j = s i0 + 1 by omega] at this
  rw [this, map_sum, Finset.sum_eq_single i0]
  · rw [ite_eq_left (by omega), map_smul, G.wt_self (hC.sub _ (hes i0)), smul_eq_mul, mul_one]
  · intro i _ hne
    split_ifs with h
    · rw [map_smul]
      rcases eq_or_lt_of_le (show s i ≤ s i0 by omega) with h3 | h3
      · rw [G.wt_orth (hC.sub _ (hes i0)) (by rw [← h3]; exact hC.sub _ (hes i)) (fun he => hne (hinj he).symm), smul_zero]
      · rw [hC.van _ _ _ _ (hes i) (hes i0) h3 (by have := h0 i; have := h1 i0; omega), smul_zero]
    · exact map_zero _
  · intro h; exact absurd (mem_univ i0) h

end Gal

end SGAL

open Finset

namespace SGAL

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {G : Gal V}

theorem brk_cont (n : ℕ) : Continuous fun p : ℝ × ℝ => brk p.1 p.2 n := by
  induction n using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_const
  | more n h1 h2 => exact (continuous_fst.mul h2).sub (continuous_snd.mul h1)

theorem brk_one_zero : ∀ n : ℕ, 1 ≤ n → brk 1 0 n = 1 := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => intro h; omega
  | one => intro _; rfl
  | more n _ h2 => intro _; rw [brk_step, h2 (by omega)]; ring

theorem brk_sin (θ : ℝ) (n : ℕ) : Real.sin θ * brk (2 * Real.cos θ) 1 n = Real.sin (n * θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [brk]
  | one => simp [brk]
  | more n h1 h2 =>
    rw [brk_step, mul_sub, one_mul, h1,
      show Real.sin θ * (2 * Real.cos θ * brk (2 * Real.cos θ) 1 (n + 1))
        = 2 * Real.cos θ * (Real.sin θ * brk (2 * Real.cos θ) 1 (n + 1)) by ring, h2]
    push_cast
    rw [show ((n : ℝ) + 2) * θ = (n + 1) * θ + θ by ring, show (n : ℝ) * θ = (n + 1) * θ - θ by ring,
      Real.sin_add, Real.sin_sub]
    ring

theorem sign_const {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (h : ∀ x ∈ Set.uIcc a b, f x ≠ 0) :
    SignType.sign (f a) = SignType.sign (f b) := by
  have hiv := intermediate_value_uIcc (a := a) (b := b) hf.continuousOn
  have h0 : (0 : ℝ) ∉ Set.uIcc (f a) (f b) := fun h0 => by
    obtain ⟨x, hx, hx0⟩ := hiv h0; exact h x hx hx0
  have ha := h a Set.left_mem_uIcc
  have hb := h b Set.right_mem_uIcc
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
  · rw [sign_neg ha, sign_neg hb]
  · exact absurd (Set.mem_uIcc.mpr (Or.inl ⟨ha.le, hb.le⟩)) h0
  · exact absurd (Set.mem_uIcc.mpr (Or.inr ⟨hb.le, ha.le⟩)) h0
  · rw [sign_pos ha, sign_pos hb]

namespace Gal

set_option linter.unusedSectionVars false

/-- The frames of one window are disjoint. -/
theorem Fr_disj {s s' : ℤ} {p : V} (h1 : p ∈ G.Fr s) (h2 : p ∈ G.Fr s') (h : s < s') (h' : s' ≤ s + G.h + 1) : False := by
  have := G.wt_nonpos h2 (by omega) h h1
  rw [G.wt_self h1] at this
  linarith

section Pair

variable [DecidableEq V] {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Deck G) (lev : V → ℤ) (a b : ι → V)

/-- The number of deck translations that brings the row root into the window `[lev b - h, lev b + 1]`. -/
def kap (G : Gal V) (lev : V → ℤ) (x y : V) : ℤ :=
  if lev x < lev y - G.h then 1 else if lev x ≤ lev y + 1 then 0 else -1

/-- The elapsed time in that window. -/
def Ew (G : Gal V) (lev : V → ℤ) (x y : V) : ℤ := lev y + 1 - (lev x + kap G lev x y * (G.h + 2))

theorem Ew_range {x y : V} (hx0 : 0 ≤ lev x) (hx1 : lev x < G.h + 2) (hy0 : 0 ≤ lev y) (hy1 : lev y < G.h + 2) :
    0 ≤ Ew G lev x y ∧ Ew G lev x y ≤ G.h + 1 := by
  unfold Ew kap
  split_ifs <;> constructor <;> omega

/-- The hypotheses on an ordered pair of clusters listed by `a`, `b`, with the window coordinates `Gm`. -/
structure Pair (Gm : Matrix ι ι ℝ) : Prop where
  ainj : Function.Injective a
  binj : Function.Injective b
  hA : Base G (univ.image a) lev
  hB : Base G (univ.image b) lev
  exp : ∀ j, b j = ∑ i, Gm i j • (if lev (a i) ≤ lev (b j) + 1 then a i else T.f (-1) (a i))

variable {T lev a b} {Gm : Matrix ι ι ℝ}

section

variable (hP : Pair T lev a b Gm)

include hP

theorem Pair.a0 (i : ι) : 0 ≤ lev (a i) := hP.hA.rng0 _ (mem_image_of_mem _ (mem_univ i))

theorem Pair.a1 (i : ι) : lev (a i) < G.h + 2 := hP.hA.rng1 _ (mem_image_of_mem _ (mem_univ i))

theorem Pair.b0 (j : ι) : 0 ≤ lev (b j) := hP.hB.rng0 _ (mem_image_of_mem _ (mem_univ j))

theorem Pair.b1 (j : ι) : lev (b j) < G.h + 2 := hP.hB.rng1 _ (mem_image_of_mem _ (mem_univ j))

theorem Pair.aF (i : ι) : a i ∈ G.Fr (lev (a i)) := hP.hA.fr _ (mem_image_of_mem _ (mem_univ i))

theorem Pair.bF (j : ι) : b j ∈ G.Fr (lev (b j)) := hP.hB.fr _ (mem_image_of_mem _ (mem_univ j))

theorem Pair.memA {t : ℤ} {v : V} :
    v ∈ CL T (univ.image a) lev t ↔ ∃ i, ∃ k : ℤ, t = lev (a i) + k * (G.h + 2) ∧ v = T.f k (a i) := by
  rw [mem_CL hP.hA.rng0 hP.hA.rng1]
  constructor
  · rintro ⟨x, hx, k, h1, h2⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact ⟨i, k, h1, h2⟩
  · rintro ⟨i, k, h1, h2⟩
    exact ⟨a i, mem_image_of_mem _ (mem_univ i), k, h1, h2⟩

theorem Pair.memB {t : ℤ} {v : V} :
    v ∈ CL T (univ.image b) lev t ↔ ∃ i, ∃ k : ℤ, t = lev (b i) + k * (G.h + 2) ∧ v = T.f k (b i) := by
  rw [mem_CL hP.hB.rng0 hP.hB.rng1]
  constructor
  · rintro ⟨x, hx, k, h1, h2⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact ⟨i, k, h1, h2⟩
  · rintro ⟨i, k, h1, h2⟩
    exact ⟨b i, mem_image_of_mem _ (mem_univ i), k, h1, h2⟩

/-- At the full window the coefficient of a level-zero root is zero. -/
theorem Pair.G_far {i j : ι} (h : lev (a i) < lev (b j) - G.h) : Gm i j = 0 := by
  have ha0 := hP.a0 i
  have hb1 := hP.b1 j
  have hla : lev (a i) = 0 := by omega
  have hlb : lev (b j) = G.h + 1 := by omega
  have he : b j = ∑ i, Gm i j • a i := by
    conv_lhs => rw [hP.exp j]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [ite_eq_left (show lev (a i') ≤ lev (b j) + 1 by have := hP.a1 i'; omega)]
  have h1 : G.B (G.c (G.X (a i))) (b j) = 0 := by
    have h2 : -G.c (a i) ∈ G.Fr (lev (b j) + 1) := by
      have := T.deck_Fr.mp (hP.aF i)
      rwa [show lev (a i) + ((G.h : ℤ) + 2) = lev (b j) + 1 by omega] at this
    have := G.wt_adj h2 (hP.bF j)
    rw [G.X_deck] at this; linarith
  rw [he, map_sum, Finset.sum_eq_single i] at h1
  · rw [map_smul, G.euler', G.wt_self (hP.aF i), smul_eq_mul] at h1; linarith
  · intro i' _ hne
    rw [map_smul, G.euler']
    rcases eq_or_lt_of_le (hP.a0 i') with h3 | h3
    · rw [G.wt_orth (hP.aF i') (by rw [← h3, ← hla]; exact hP.aF i) (fun he => hne (hP.ainj he)), neg_zero, smul_zero]
    · rw [hP.hA.van _ (mem_image_of_mem _ (mem_univ i)) _ (mem_image_of_mem _ (mem_univ i')) (by omega), neg_zero,
        smul_zero]
  · intro h; exact absurd (mem_univ i) h

/-- The uniform window expansion. -/
theorem Pair.exp' (j : ι) : b j = ∑ i, Gm i j • T.f (kap G lev (a i) (b j)) (a i) := by
  conv_lhs => rw [hP.exp j]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : lev (a i) < lev (b j) - G.h
  · rw [hP.G_far h, zero_smul, zero_smul]
  · unfold kap
    rw [ite_eq_right h]
    split_ifs
    · rw [T.zero]
    · rfl

theorem Pair.lift_exp (j : ι) (u : ℤ) : T.f u (b j) = ∑ i, Gm i j • T.f (u + kap G lev (a i) (b j)) (a i) := by
  conv_lhs => rw [hP.exp' j]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, T.add]

theorem Pair.time (i j : ι) :
    lev (b j) - G.h ≤ lev (a i) + kap G lev (a i) (b j) * (G.h + 2) ∧
      lev (a i) + kap G lev (a i) (b j) * (G.h + 2) ≤ lev (b j) + 1 := by
  have := Ew_range (G := G) lev (hP.a0 i) (hP.a1 i) (hP.b0 j) (hP.b1 j)
  unfold Ew at this
  constructor <;> omega

theorem Pair.lift_inj (j : ι) (u : ℤ) : Function.Injective fun i => T.f (u + kap G lev (a i) (b j)) (a i) := by
  intro i i' h
  simp only at h
  rw [T.add, T.add] at h
  have h := T.inj _ h
  have m1 := T.mem_Fr (hP.aF i) (kap G lev (a i) (b j))
  have m2 := T.mem_Fr (hP.aF i') (kap G lev (a i') (b j))
  have t1 := hP.time i j
  have t2 := hP.time i' j
  rw [h] at m1
  have hs : lev (a i) + kap G lev (a i) (b j) * (G.h + 2) = lev (a i') + kap G lev (a i') (b j) * (G.h + 2) := by
    rcases lt_trichotomy (lev (a i) + kap G lev (a i) (b j) * (G.h + 2))
      (lev (a i') + kap G lev (a i') (b j) * (G.h + 2)) with h3 | h3 | h3
    · exact (Fr_disj m1 m2 h3 (by omega)).elim
    · exact h3
    · exact (Fr_disj m2 m1 h3 (by omega)).elim
  have hk : kap G lev (a i) (b j) = kap G lev (a i') (b j) := by
    have q1 := (Int.ediv_emod_unique (Lpos G) (a := lev (a i) + kap G lev (a i) (b j) * (G.h + 2))
      (r := lev (a i)) (q := kap G lev (a i) (b j))).mpr ⟨by ring, hP.a0 i, hP.a1 i⟩
    have q2 := (Int.ediv_emod_unique (Lpos G) (a := lev (a i') + kap G lev (a i') (b j) * (G.h + 2))
      (r := lev (a i')) (q := kap G lev (a i') (b j))).mpr ⟨by ring, hP.a0 i', hP.a1 i'⟩
    rw [← q1.1, ← q2.1, hs]
  rw [hk] at h
  exact hP.ainj (T.inj _ h)

/-- Coefficients of the letters at a time not before the column root are zero, unless the column root is in the row
cluster. -/
theorem Pair.G_late {i j : ι} (hE : Ew G lev (a i) (b j) ≤ 1) (hne : Ew G lev (a i) (b j) = 0 ∨ ∀ i', b j ≠ a i') :
    Gm i j = 0 := by
  have hC := clu_CL T hP.hA
  have hF := hP.bF j
  have key : ∀ τ : ℤ, (∀ i', τ ≤ lev (a i') + kap G lev (a i') (b j) * (G.h + 2) →
      G.B (G.X (T.f (0 + kap G lev (a i') (b j)) (a i'))) (b j) = 0) →
      τ ≤ lev (a i) + kap G lev (a i) (b j) * (G.h + 2) → Gm i j = 0 := by
    intro τ h1 h2
    exact coef_zero hC _ (hP.lift_inj j 0) (fun i => lev (a i) + kap G lev (a i) (b j) * (G.h + 2))
      (fun i' => hP.memA.mpr ⟨i', _, by rw [zero_add], rfl⟩) (lev (b j) - G.h) (fun i' => (hP.time i' j).1)
      (fun i' => by have := (hP.time i' j).2; omega) (fun i => Gm i j)
      (by have := hP.lift_exp j 0; rwa [T.zero] at this) τ h1 i h2
  have adj : ∀ i', lev (b j) + 1 ≤ lev (a i') + kap G lev (a i') (b j) * (G.h + 2) →
      G.B (G.X (T.f (0 + kap G lev (a i') (b j)) (a i'))) (b j) = 0 := by
    intro i' h
    have h1 := T.mem_Fr (hP.aF i') (kap G lev (a i') (b j))
    rw [show lev (a i') + kap G lev (a i') (b j) * (G.h + 2) = lev (b j) + 1 by
      have := (hP.time i' j).2; omega] at h1
    rw [zero_add]
    exact G.wt_adj h1 hF
  unfold Ew at hE hne
  rcases hne with h0 | hne
  · exact key (lev (b j) + 1) adj (by omega)
  · refine key (lev (b j)) (fun i' h => ?_) (by omega)
    rcases eq_or_lt_of_le h with h3 | h3
    · have h1 := T.mem_Fr (hP.aF i') (kap G lev (a i') (b j))
      rw [← h3] at h1
      rw [zero_add]
      refine G.wt_orth h1 hF fun he => hne i' ?_
      have q1 := (Int.ediv_emod_unique (Lpos G) (a := lev (a i') + kap G lev (a i') (b j) * (G.h + 2))
        (r := lev (a i')) (q := kap G lev (a i') (b j))).mpr ⟨by ring, hP.a0 i', hP.a1 i'⟩
      have q2 := (Int.ediv_emod_unique (Lpos G) (a := lev (b j)) (r := lev (b j)) (q := 0)).mpr
        ⟨by ring, hP.b0 j, hP.b1 j⟩
      rw [← h3, q2.1] at q1
      rw [← q1.1, T.zero] at he
      exact he.symm
    · exact adj i' (by omega)

theorem Pair.G_unit {j i' : ι} (h : b j = a i') (i : ι) : Gm i j = if i = i' then 1 else 0 := by
  have hC := clu_CL T hP.hA
  have hk : kap G lev (a i') (b j) = 0 := by
    unfold kap; rw [h, ite_eq_right (by omega), ite_eq_left (by omega)]
  have hs : (0 : V) = ∑ i, (Gm i j - if i = i' then 1 else 0) • T.f (0 + kap G lev (a i) (b j)) (a i) := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← hP.lift_exp j 0, T.zero, Finset.sum_eq_single i']
    · rw [ite_eq_left rfl, one_smul, hk, add_zero, T.zero, h, sub_self]
    · intro i _ hne; rw [ite_eq_right hne, zero_smul]
    · intro h; exact absurd (mem_univ i') h
  have := coef_zero hC _ (hP.lift_inj j 0) (fun i => lev (a i) + kap G lev (a i) (b j) * (G.h + 2))
    (fun i' => hP.memA.mpr ⟨i', _, by rw [zero_add], rfl⟩) (lev (b j) - G.h) (fun i' => (hP.time i' j).1)
    (fun i' => by have := (hP.time i' j).2; omega) _ hs (lev (b j) - G.h) (fun _ _ => map_zero _) i (hP.time i j).1
  linarith [this]

end

variable (G lev a b Gm) in
/-- The elapsed-time matrix with the brackets at `(m, s)`. -/
noncomputable def Nm (m s : ℝ) : Matrix ι ι ℝ := Matrix.of fun i j => brk m s (Ew G lev (a i) (b j)).toNat * Gm i j

variable {f : ℤ → ℤ → V → ℝ} {m0 δ Δ : ℝ}

/-- THE ELAPSED-TIME MATRIX IS INVERTIBLE in the range of `nonvanish`. -/
theorem Pair.det_ne_zero (hP : Pair T lev a b Gm) (hcov : Cov G) (hc : Cost G f m0 δ Δ) (Φ : Finset V)
    (hΦ : ∀ t, G.Fr t ⊆ Φ) {m s : ℝ} (hms : (m0 < m ∧ 0 ≤ s ∧ s ≤ 1) ∨ (s = 0 ∧ m ≠ 0)) :
    (Nm G lev a b Gm m s).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨q0, hq0, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hL := Lpos G
  have hC := clu_CL T hP.hA
  have hD := clu_CL T hP.hB
  set C := CL T (univ.image a) lev with hCdef
  set D := CL T (univ.image b) lev with hDdef
  have hrow : ∀ i, ∑ j, brk m s (Ew G lev (a i) (b j)).toNat * Gm i j * q0 j = 0 := fun i => by
    have := congrFun hker i
    simpa [Matrix.mulVec, dotProduct, Nm] using this
  let q (t : ℤ) (v : V) : ℝ := ∑ j, if lev (b j) = t % (G.h + 2) ∧ T.f (t / (G.h + 2)) (b j) = v then q0 j else 0
  have hqb : ∀ t v, |q t v| ≤ ∑ j, |q0 j| := by
    intro t v
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  have divmod : ∀ (j : ι) (k t : ℤ), t = lev (b j) + k * (G.h + 2) → t / (G.h + 2) = k ∧ t % (G.h + 2) = lev (b j) := by
    intro j k t ht
    exact (Int.ediv_emod_unique hL).mpr ⟨by rw [ht]; ring, hP.b0 j, hP.b1 j⟩
  have hqlift : ∀ (j : ι) (k : ℤ), q (lev (b j) + k * (G.h + 2)) (T.f k (b j)) = q0 j := by
    intro j k
    obtain ⟨h1, h2⟩ := divmod j k _ rfl
    simp only [q, h1, h2]
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left ⟨rfl, rfl⟩]
    · intro j' _ hne
      rw [ite_eq_right]
      rintro ⟨_, h3⟩; exact hne (hP.binj (T.inj _ h3))
    · intro h; exact absurd (mem_univ j) h
  have hinC : ∀ (j : ι) (k : ℤ), T.f k (b j) ∈ C (lev (b j) + k * (G.h + 2)) ↔ ∃ i', b j = a i' := by
    intro j k
    rw [hP.memA]
    constructor
    · rintro ⟨i', k', h1, h2⟩
      have q1 := (Int.ediv_emod_unique hL (a := lev (b j) + k * (G.h + 2)) (r := lev (b j)) (q := k)).mpr
        ⟨by ring, hP.b0 j, hP.b1 j⟩
      have q2 := (Int.ediv_emod_unique hL (a := lev (a i') + k' * (G.h + 2)) (r := lev (a i')) (q := k')).mpr
        ⟨by ring, hP.a0 i', hP.a1 i'⟩
      have hk : k = k' := by rw [← q1.1, ← q2.1, h1]
      subst hk
      exact ⟨i', T.inj _ h2⟩
    · rintro ⟨i', h⟩
      exact ⟨i', k, by rw [h], by rw [h]⟩
  have hK : ∀ t, ∀ x ∈ C t, x ∉ D t → G.B (G.X x) (G.Sq C D q m s 2 (t + 1)) = 0 := by
    intro t x hx hxD
    obtain ⟨i0, u, ht, hxe⟩ := hP.memA.mp hx
    have hib : ∀ j, b j ≠ a i0 := by
      intro j h
      exact hxD (hP.memB.mpr ⟨j, u, by rw [h]; exact ht, by rw [h]; exact hxe⟩)
    rw [← hrow i0, Sq, map_sum]
    have e1 : ∀ n ∈ range G.h, G.B (G.X x) (∑ v ∈ Ed C D (t + 1 + n), (q (t + 1 + n) v * brk m s (n + 2)) • G.Qb C n (t + 1) v)
        = ∑ j, if lev (b j) = (t + 1 + n) % (G.h + 2) ∧ T.f ((t + 1 + n) / (G.h + 2)) (b j) ∉ C (t + 1 + n) then
            q0 j * brk m s (n + 2) * G.B (G.X x) (G.Qb C n (t + 1) (T.f ((t + 1 + n) / (G.h + 2)) (b j))) else 0 := by
      intro n _
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, q, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rw [Finset.sum_eq_single (T.f ((t + 1 + n) / (G.h + 2)) (b j))]
        · rw [ite_eq_left ⟨h.1, rfl⟩]
        · intro v _ hne
          rw [ite_eq_right (fun h => hne h.2.symm)]; ring
        · intro hno
          refine absurd (mem_Ed.mpr ⟨?_, h.2⟩) hno
          refine hP.memB.mpr ⟨j, _, ?_, rfl⟩
          rw [h.1, mul_comm]; exact (Int.emod_add_mul_ediv _ _).symm
      · refine Finset.sum_eq_zero fun v hv => ?_
        rw [mem_Ed] at hv
        rw [ite_eq_right]
        · ring
        · rintro ⟨h1, h2⟩; exact h ⟨h1, h2 ▸ hv.2⟩
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    set κ := kap G lev (a i0) (b j) with hκ
    set E := Ew G lev (a i0) (b j) with hE
    have hEr := Ew_range (G := G) lev (hP.a0 i0) (hP.a1 i0) (hP.b0 j) (hP.b1 j)
    rw [← hE] at hEr
    have hτ : t + E - 1 = lev (b j) + (u - κ) * (G.h + 2) := by
      rw [ht, hE, Ew, ← hκ]; ring
    have hun : ∀ n ∈ range G.h, lev (b j) = (t + 1 + n) % (G.h + 2) → (n : ℤ) = E - 2 := by
      intro n hn h1
      rw [mem_range] at hn
      have h2 : t + 1 + n = lev (b j) + ((t + 1 + n) / (G.h + 2)) * (G.h + 2) := by
        rw [h1, mul_comm]; exact (Int.emod_add_mul_ediv _ _).symm
      have h3 : (n : ℤ) - (E - 2) = ((t + 1 + n) / (G.h + 2) - (u - κ)) * (G.h + 2) := by linarith
      have h4 : ((t + 1 + n) / (G.h + 2) - (u - κ)) * (G.h + 2) < 1 * ((G.h : ℤ) + 2) := by rw [← h3]; omega
      have h5 : (-1) * ((G.h : ℤ) + 2) < ((t + 1 + n) / (G.h + 2) - (u - κ)) * (G.h + 2) := by rw [← h3]; omega
      have h6 := lt_of_mul_lt_mul_right h4 hL.le
      have h7 := lt_of_mul_lt_mul_right h5 hL.le
      have h8 : (t + 1 + n) / ((G.h : ℤ) + 2) - (u - κ) = 0 := by omega
      rw [h8, zero_mul] at h3
      omega
    by_cases hbC : ∃ i', b j = a i'
    · obtain ⟨i', hi'⟩ := hbC
      have hG0 : Gm i0 j = 0 := by
        rw [hP.G_unit hi' i0, ite_eq_right]
        rintro rfl; exact hib j hi'
      rw [hG0, mul_zero, zero_mul]
      refine Finset.sum_eq_zero fun n _ => ite_eq_right ?_
      rintro ⟨h1, h2⟩
      refine h2 ?_
      have h3 : t + 1 + n = lev (b j) + ((t + 1 + n) / (G.h + 2)) * (G.h + 2) := by
        rw [h1, mul_comm]; exact (Int.emod_add_mul_ediv _ _).symm
      have := (hinC j ((t + 1 + n) / (G.h + 2))).mpr ⟨i', hi'⟩
      rwa [← h3] at this
    · rcases lt_or_ge E 2 with hE2 | hE2
      · rw [hP.G_late (i := i0) (j := j) (by omega) (Or.inr fun i' h => hbC ⟨i', h⟩), mul_zero, zero_mul]
        refine Finset.sum_eq_zero fun n hn => ite_eq_right ?_
        rintro ⟨h1, _⟩
        have := hun n hn h1
        omega
      · obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, (n0 : ℤ) = E - 2 := ⟨(E - 2).toNat, by omega⟩
        have ht0 : t + 1 + n0 = lev (b j) + (u - κ) * (G.h + 2) := by rw [← hτ]; omega
        obtain ⟨d1, d2⟩ := divmod j (u - κ) _ ht0
        rw [Finset.sum_eq_single n0]
        · rw [d1, d2, ite_eq_left]
          · have hnotC : T.f (u - κ) (b j) ∉ C (t + 1 + n0) := by
              rw [ht0]; exact fun h => hbC ((hinC j _).mp h)
            have hbF : T.f (u - κ) (b j) ∈ G.Fr (t + 1 + n0) := by
              rw [ht0]; exact T.mem_Fr (hP.bF j) _
            have hti : ∀ i, lev (a i) + (u - κ + kap G lev (a i) (b j)) * (G.h + 2)
                = lev (a i) + kap G lev (a i) (b j) * (G.h + 2) + (u - κ) * (G.h + 2) := fun i => by ring
            have hs0 : lev (a i0) + (u - κ + kap G lev (a i0) (b j)) * (G.h + 2) = t := by
              rw [ht, ← hκ]; ring
            have := Qb_coef hC _ (hP.lift_inj j (u - κ))
              (fun i => lev (a i) + (u - κ + kap G lev (a i) (b j)) * (G.h + 2))
              (fun i => hP.memA.mpr ⟨i, _, rfl, rfl⟩) (t + 1 + n0)
              (fun i => by rw [hti, ht0]; have := (hP.time i j).1; linarith)
              (fun i => by rw [hti, ht0]; have := (hP.time i j).2; linarith)
              (fun i => Gm i j) hbF hnotC (hP.lift_exp j (u - κ)) i0 n0 (by rw [hs0])
            simp only [hs0] at this
            rw [← hκ, sub_add_cancel, ← hxe] at this
            rw [this, show n0 + 2 = E.toNat by omega]; ring
          · refine ⟨rfl, ?_⟩
            rw [ht0]; exact fun h => hbC ((hinC j _).mp h)
        · intro n hn hne
          refine ite_eq_right ?_
          rintro ⟨h1, _⟩
          have := hun n hn h1
          omega
        · intro h
          exact absurd (mem_range.mpr (by omega)) h
  have hz := nonvanish hcov hC hD hc Φ hΦ q _ hqb hms hK
  have hz' : ∀ j, (¬ ∃ i', b j = a i') → q0 j = 0 := by
    intro j hj
    rw [← hqlift j 0]
    exact hz _ _ (hP.memB.mpr ⟨j, 0, rfl, rfl⟩) (fun h => hj ((hinC j 0).mp h))
  apply hq0
  funext j
  by_cases hj : ∃ i', b j = a i'
  · obtain ⟨i', hi'⟩ := hj
    have h1 := hrow i'
    rw [Finset.sum_eq_single j] at h1
    · have hE1 : Ew G lev (a i') (b j) = 1 := by
        unfold Ew kap; rw [hi', ite_eq_right (by omega), ite_eq_left (by omega)]; ring
      rw [hE1, hP.G_unit hi', ite_eq_left rfl] at h1
      simpa [brk] using h1
    · intro j' _ hne
      by_cases hj' : ∃ i'', b j' = a i''
      · obtain ⟨i'', hi''⟩ := hj'
        rw [hP.G_unit hi'', ite_eq_right]
        · ring
        · rintro rfl; exact hne (hP.binj (hi''.trans hi'.symm))
      · rw [hz' j' hj', mul_zero]
    · intro h; exact absurd (mem_univ j) h
  · exact hz' j hj

theorem Nm_cont (m s : ℝ → ℝ) (hm : Continuous m) (hs : Continuous s) :
    Continuous fun x => (Nm G lev a b Gm (m x) (s x)).det := by
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  exact ((brk_cont _).comp (hm.prodMk hs)).mul continuous_const

/-- THE SIGN: for `m > m0`, `m > 0` the elapsed-time matrix at `(m, 1)` has the determinant sign of the window matrix. -/
theorem Pair.sign (hP : Pair T lev a b Gm) (hcov : Cov G) (hc : Cost G f m0 δ Δ) (Φ : Finset V)
    (hΦ : ∀ t, G.Fr t ⊆ Φ) {m : ℝ} (hm : m0 < m) (hm0 : 0 < m) :
    SignType.sign (Nm G lev a b Gm m 1).det = SignType.sign Gm.det := by
  have h1 : Nm G lev a b Gm 1 0 = Gm := by
    ext i j
    have hr := Ew_range (G := G) lev (hP.a0 i) (hP.a1 i) (hP.b0 j) (hP.b1 j)
    change brk 1 0 _ * Gm i j = Gm i j
    by_cases h : Ew G lev (a i) (b j) = 0
    · rw [hP.G_late (by omega) (Or.inl h), mul_zero]
    · rw [brk_one_zero _ (by omega), one_mul]
  have s1 := sign_const (Nm_cont (G := G) (lev := lev) (a := a) (b := b) (Gm := Gm) (fun x => x) (fun _ => 0)
    continuous_id continuous_const) (a := 1) (b := m) fun x hx => by
      refine hP.det_ne_zero hcov hc Φ hΦ (Or.inr ⟨rfl, ?_⟩)
      have := (Set.mem_uIcc.mp hx)
      rcases this with h | h
      · linarith [h.1]
      · linarith [h.1]
  have s2 := sign_const (Nm_cont (G := G) (lev := lev) (a := a) (b := b) (Gm := Gm) (fun _ => m) (fun x => x)
    continuous_const continuous_id) (a := 0) (b := 1) fun x hx => by
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact hP.det_ne_zero hcov hc Φ hΦ (Or.inl ⟨hm, hx.1, hx.2⟩)
  rw [← s2, ← s1, h1]

end Pair

end Gal

end SGAL

open Finset

namespace SGINST

open F1 F16 F74

open HXT41 (levIdx)

open HXT190 (gT frameB posSys)

set_option linter.unusedSectionVars false

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

local notation "V" => (B →₀ ℝ)

local notation "ρ" => CoxeterSystem.geometricRepresentation

local notation "gf" => CoxeterMatrix.geometricForm

/-- The colour of the time `t`. -/
def tc (t : ℤ) : Bool := decide (t % 2 = 1)

theorem tc_succ (t : ℤ) : tc (t + 1) = !tc t := HXT190.time_colour_succ t

theorem tc_two (t : ℤ) : tc (t + 2) = tc t := by
  unfold tc; rw [show (t + 2) % 2 = t % 2 by omega]

section Basic

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- The Coxeter element `c = c_b c_w`. -/
noncomputable def cox : W := χ.prod true * χ.prod false

theorem gT_succ' (t : ℤ) : gT χ (t + 1) = gT χ t * χ.prod (tc t) := HXT190.gT_succ χ t

theorem gT_two (t : ℤ) : gT χ (t + 2) = cox cs χ * gT χ t := HXT190.gT_add_two χ t

/-- The root of the node `i` at the time `t`. -/
noncomputable def rt (t : ℤ) (i : B) : V := ρ cs (gT χ t) (simpleRoot i)

theorem rt_inj (t : ℤ) {i j : B} (h : rt cs χ t i = rt cs χ t j) : i = j :=
  HXT190.simpleRoot_inj (F16.Glue.geometricRepresentation_apply_injective cs _ h)

theorem rt_succ (t : ℤ) {i : B} (h : χ.colour i = tc t) : rt cs χ (t + 1) i = -rt cs χ t i := by
  unfold rt
  rw [gT_succ', F16.Glue.geometricRepresentation_mul_apply, HXT190.colour_prod_simple cs χ h, map_neg]

theorem rt_two (t : ℤ) (i : B) : rt cs χ (t + 2) i = ρ cs (cox cs χ) (rt cs χ t i) := by
  unfold rt; rw [gT_two, F16.Glue.geometricRepresentation_mul_apply]

/-- The frame of the time `t` as a finite set. -/
noncomputable def Frm (t : ℤ) : Finset V := by
  classical exact (univ.filter fun i => χ.colour i = tc t).image (rt cs χ t)

theorem mem_Frm {t : ℤ} {a : V} : a ∈ Frm cs χ t ↔ ∃ i, χ.colour i = tc t ∧ a = rt cs χ t i := by
  classical
  simp only [Frm, mem_image, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨i, h, e⟩ => ⟨i, h, e.symm⟩, fun ⟨i, h, e⟩ => ⟨i, h, e.symm⟩⟩

theorem mem_Frm_iff {t : ℤ} {a : V} : a ∈ Frm cs χ t ↔ a ∈ frameB cs χ t := mem_Frm cs χ

theorem sum_Frm {A : Type*} [AddCommMonoid A] (t : ℤ) (F : V → A) :
    ∑ a ∈ Frm cs χ t, F a = ∑ i ∈ univ.filter (fun i => χ.colour i = tc t), F (rt cs χ t i) := by
  classical
  unfold Frm
  rw [Finset.sum_image]
  intro i _ j _ h; exact rt_inj cs χ t h

/-- Twice the form, so that roots have square length two. -/
noncomputable def B2 (M : CoxeterMatrix B) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := (2 : ℝ) • gf M

theorem B2_apply (u v : V) : B2 M u v = 2 * gf M u v := rfl

theorem B2_rep (w : W) (u v : V) : B2 M (ρ cs w u) (ρ cs w v) = B2 M u v := by
  rw [B2_apply, B2_apply, F16.Glue.geometricForm_geometricRepresentation]

/-- `x ↦ x_a = (1 - c)⁻¹ a` as a linear map. -/
noncomputable def Xl : V →ₗ[ℝ] V where
  toFun a := xv χ a
  map_add' a b := F48.XApi.xv_add cs χ a b
  map_smul' r a := F48.XApi.xv_smul cs χ r a

theorem Xl_apply (a : V) : Xl cs χ a = xv χ a := rfl

/-- The coordinate functional of a node, by the fundamental weight. -/
theorem form_weight {ω : B → V} (hω : ∀ i j, gf M (simpleRoot j) (ω i) = if j = i then 1 else 0) (i : B) (x : V) :
    gf M (ω i) x = x i := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, hu, hv, Finsupp.add_apply]
  | single j r =>
    have : (Finsupp.single j r : V) = r • simpleRoot j := by simp [simpleRoot]
    rw [this, map_smul, F16.Glue.geometricForm_comm, hω, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [simpleRoot, Finsupp.single_apply]

theorem X_rt {ω : B → V} (hω : ∀ i j, gf M (simpleRoot j) (ω i) = if j = i then 1 else 0) {t : ℤ} {i : B}
    (hi : χ.colour i = tc t) (x : V) : B2 M (Xl cs χ (rt cs χ t i)) (ρ cs (gT χ t) x) = x i := by
  rw [Xl_apply, rt, HXT190.xv_frame cs χ ω hω t i hi, B2_apply, map_smul, LinearMap.smul_apply,
    F16.Glue.geometricForm_geometricRepresentation, form_weight hω, smul_eq_mul]; ring

theorem cX_rt {ω : B → V} (hω : ∀ i j, gf M (simpleRoot j) (ω i) = if j = i then 1 else 0) {t : ℤ} {i : B}
    (hi : χ.colour i = tc t) (x : V) :
    B2 M (ρ cs (cox cs χ) (Xl cs χ (rt cs χ t i))) (ρ cs (gT χ (t + 1)) x) = x i := by
  have h1 := HXT190.cox_xv_frame cs χ ω hω t i hi
  have hne : χ.colour i ≠ tc (t + 1) := by rw [tc_succ, hi]; cases tc t <;> decide
  have h2 : ρ cs (gT χ (t + 2)) (ω i) = ρ cs (gT χ (t + 1)) (ω i) := by
    rw [show t + 2 = t + 1 + 1 by ring, gT_succ', F16.Glue.geometricRepresentation_mul_apply,
      HXT190.colour_prod_weight cs χ ω hω, ite_eq_right hne, sub_zero]
  rw [Xl_apply]
  change B2 M (ρ cs (χ.prod true * χ.prod false) (xv χ (ρ cs (gT χ t) (simpleRoot i)))) _ = _
  rw [h1, h2, B2_apply, map_smul, LinearMap.smul_apply, F16.Glue.geometricForm_geometricRepresentation,
    form_weight hω, smul_eq_mul]; ring

theorem form_same {i j : B} (hij : i ≠ j) (h : χ.colour i = χ.colour j) :
    gf M (simpleRoot i) (simpleRoot j) = 0 := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij h

/-- A positive root that is not a simple root of the colour `e` stays so under any partial colour reflection. -/
theorem partial_refl (e : Bool) {x : V} (hx : x ∈ positiveRoots cs) (hne : ∀ i, χ.colour i = e → x ≠ simpleRoot i) :
    ∀ S : Finset B, (∀ i ∈ S, χ.colour i = e) →
      x - ∑ i ∈ S, (2 * gf M (simpleRoot i) x) • simpleRoot i ∈ positiveRoots cs ∧
      ∀ i, χ.colour i = e → x - ∑ i ∈ S, (2 * gf M (simpleRoot i) x) • simpleRoot i ≠ simpleRoot i := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; rw [Finset.sum_empty, sub_zero]; exact ⟨hx, hne⟩
  | insert i S hiS ih =>
    intro hS
    obtain ⟨h1, h2⟩ := ih fun j hj => hS j (mem_insert_of_mem hj)
    have hi := hS i (mem_insert_self _ _)
    set y := x - ∑ i ∈ S, (2 * gf M (simpleRoot i) x) • simpleRoot i with hy
    have hform : gf M (simpleRoot i) y = gf M (simpleRoot i) x := by
      rw [hy, map_sub, map_sum, Finset.sum_eq_zero, sub_zero]
      intro j hj
      rw [map_smul, form_same cs χ (show i ≠ j by rintro rfl; exact hiS hj) (hi.trans (hS j (mem_insert_of_mem hj)).symm), smul_zero]
    have e1 : x - ∑ j ∈ insert i S, (2 * gf M (simpleRoot j) x) • simpleRoot j = ρ cs (cs.simple i) y := by
      rw [F16.Glue.geometricRepresentation_simple_apply, hform, Finset.sum_insert hiS, hy]; abel
    rw [e1]
    obtain ⟨h3, h4⟩ := F26.Glue.simple_apply_mem_positiveRoots cs i h1 (h2 i hi)
    refine ⟨h3, fun j hj hc => ?_⟩
    by_cases hij : j = i
    · subst hij; exact h4 hc
    · have h5 := congrArg (ρ cs (cs.simple i)) hc
      rw [← F16.Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self,
        F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_simple_apply,
        form_same cs χ (Ne.symm hij) (hi.trans hj.symm), mul_zero, zero_smul, sub_zero] at h5
      exact h2 j hj h5

theorem two_le_order (hM : IsIrreducible M) : 2 ≤ χ.order := by
  obtain ⟨i⟩ := hM.1
  have hST := F84.Plugs.hST cs hM χ
  cases h : χ.colour i
  · exact HXT190.order_ge_two_of_frame cs χ hST 0 (v := rt cs χ 0 i) ⟨i, by simpa using h, rfl⟩
  · exact HXT190.order_ge_two_of_frame cs χ hST 1 (v := rt cs χ 1 i) ⟨i, by simpa using h, rfl⟩

include cs in
theorem neg_form_nonneg {i j : B} (hij : i ≠ j) : 0 ≤ -gf M (simpleRoot i) (simpleRoot j) := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, neg_neg]
  have := F9.Plane.cosMatrix_nonneg cs i j
  rwa [F9.Plane.cosMatrix_apply, ite_eq_right hij] at this

/-- THE FRAMES OF `(W, χ)`. -/
noncomputable def gal (hM : IsIrreducible M) : SGAL.Gal V where
  B := B2 M
  symm u v := by rw [B2_apply, B2_apply, F16.Glue.geometricForm_comm]
  c := ρ cs (cox cs χ)
  iso u v := B2_rep cs _ u v
  X := Xl cs χ
  X_sub v := F48.XApi.xv_spec cs χ v
  cX v := F48.XApi.xv_cox cs χ v
  h := χ.order
  two_le := two_le_order cs χ hM
  Fr := Frm cs χ
  norm := by
    intro t a ha
    obtain ⟨i, _, rfl⟩ := (mem_Frm cs χ).mp ha
    unfold rt; rw [B2_rep, B2_apply, F16.Glue.geometricForm_simpleRoot_self, mul_one]
  orth := by
    intro t a b ha hb hab
    rw [B2_apply, HXT190.frameB_orthogonal cs χ t ((mem_Frm_iff cs χ).mp ha) ((mem_Frm_iff cs χ).mp hb) hab, mul_zero]
  neg_mem := by
    intro t a
    rw [mem_Frm_iff, mem_Frm_iff]
    exact HXT190.frameB_add_order cs χ (F84.Plugs.hST cs hM χ) t a
  c_mem := by
    intro t a
    constructor
    · intro ha
      obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp ha
      rw [tc_two] at hi
      exact ⟨rt cs χ t i, (mem_Frm cs χ).mpr ⟨i, hi, rfl⟩, (rt_two cs χ t i).symm⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp hb
      exact (mem_Frm cs χ).mpr ⟨i, by rw [tc_two]; exact hi, (rt_two cs χ t i).symm⟩
  wt_pos := by
    intro t s a p ha h1 h2 hp
    obtain ⟨ω, hω⟩ := F24.Glue.exists_isFundamentalWeights cs
    obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp ha
    obtain ⟨x, hx, rfl⟩ := (HXT190.posSys_eq_frames cs χ (F84.Plugs.hST cs hM χ) t p).mpr
      ⟨(s - t).toNat, by omega, by rw [show t + ((s - t).toNat : ℤ) = s by omega]; exact (mem_Frm_iff cs χ).mp hp⟩
    rw [X_rt cs χ hω hi]; exact hx.2 i
  wt_orth := by
    intro t a b ha hb hab
    obtain ⟨ω, hω⟩ := F24.Glue.exists_isFundamentalWeights cs
    obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp ha
    obtain ⟨j, hj, rfl⟩ := (mem_Frm cs χ).mp hb
    have hij : i ≠ j := fun e => hab (by rw [e])
    unfold rt at *
    rw [← rt, X_rt cs χ hω hi, simpleRoot, Finsupp.single_apply, ite_eq_right (Ne.symm hij)]
  wt_adj := by
    intro t a b ha hb
    obtain ⟨ω, hω⟩ := F24.Glue.exists_isFundamentalWeights cs
    obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp ha
    obtain ⟨j, hj, rfl⟩ := (mem_Frm cs χ).mp hb
    have hij : j ≠ i := by
      rintro rfl; rw [hj, tc_succ] at hi; revert hi; cases tc t <;> decide
    have e : rt cs χ t j = -ρ cs (gT χ (t + 1)) (simpleRoot j) := by
      rw [← rt, rt_succ cs χ t hj, neg_neg]
    rw [e, map_neg, X_rt cs χ hω hi, simpleRoot, Finsupp.single_apply, ite_eq_right hij, neg_zero]
  mesh := by
    intro t a ha
    obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp ha
    have h1 : rt cs χ t i = -rt cs χ (t + 1) i := by rw [rt_succ cs χ t hi, neg_neg]
    have h2 : ρ cs (cox cs χ) (rt cs χ t i) = rt cs χ (t + 1) i -
        ∑ j ∈ univ.filter (fun j => χ.colour j = tc (t + 1)), (2 * gf M (simpleRoot j) (simpleRoot i)) • rt cs χ (t + 1) j := by
      rw [← rt_two, show t + 2 = t + 1 + 1 by ring]
      unfold rt
      rw [gT_succ', F16.Glue.geometricRepresentation_mul_apply, HXT190.colour_prod_apply, map_sub, map_sum]
      simp only [map_smul]
    rw [h2, sum_Frm]
    nth_rewrite 1 [h1]
    rw [neg_add_eq_sub, sub_sub_cancel_left, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← neg_smul]
    congr 1
    rw [h1, map_neg, LinearMap.neg_apply]
    unfold rt
    rw [B2_rep, B2_apply, F16.Glue.geometricForm_comm]
  mesh_nonneg := by
    intro t a b ha hb
    obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp ha
    obtain ⟨j, hj, rfl⟩ := (mem_Frm cs χ).mp hb
    have hij : i ≠ j := by
      rintro rfl; rw [hi, tc_succ] at hj; revert hj; cases tc t <;> decide
    have h1 : rt cs χ t i = -rt cs χ (t + 1) i := by rw [rt_succ cs χ t hi, neg_neg]
    rw [h1, map_neg, LinearMap.neg_apply]
    unfold rt
    rw [B2_rep, B2_apply]
    have := neg_form_nonneg cs hij
    linarith
  expand := by
    intro t v
    obtain ⟨ω, hω⟩ := F24.Glue.exists_isFundamentalWeights cs
    obtain ⟨y, rfl⟩ : ∃ y, v = ρ cs (gT χ (t + 1)) y :=
      ⟨ρ cs (gT χ (t + 1))⁻¹ v, (F16.Glue.geometricRepresentation_apply_inv_apply cs _ v).symm⟩
    rw [sum_Frm, sum_Frm]
    have e1 : ∀ i ∈ univ.filter (fun i => χ.colour i = tc (t + 1)),
        B2 M (Xl cs χ (rt cs χ (t + 1) i)) (ρ cs (gT χ (t + 1)) y) • rt cs χ (t + 1) i
          = y i • rt cs χ (t + 1) i := fun i hi => by rw [X_rt cs χ hω (mem_filter.mp hi).2]
    have e2 : ∀ i ∈ univ.filter (fun i => χ.colour i = tc t),
        B2 M (ρ cs (cox cs χ) (Xl cs χ (rt cs χ t i))) (ρ cs (gT χ (t + 1)) y) • rt cs χ t i
          = -(y i • rt cs χ (t + 1) i) := fun i hi => by
      rw [cX_rt cs χ hω (mem_filter.mp hi).2, rt_succ cs χ t (mem_filter.mp hi).2, smul_neg, neg_neg]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_neg_distrib, sub_neg_eq_add]
    have hy : y = ∑ i, y i • simpleRoot i := by
      conv_lhs => rw [← Finsupp.sum_single y, Finsupp.sum_fintype _ _ (by simp)]
      exact Finset.sum_congr rfl fun i _ => by simp [simpleRoot]
    conv_lhs => rw [hy, map_sum]
    simp only [map_smul]
    have hf : univ.filter (fun i => χ.colour i = tc t) = univ.filter (fun i => ¬ χ.colour i = tc (t + 1)) := by
      ext i; simp only [mem_filter, mem_univ, true_and, tc_succ]; cases χ.colour i <;> cases tc t <;> simp
    rw [hf]
    exact (Finset.sum_filter_add_sum_filter_not univ (fun i => χ.colour i = tc (t + 1)) _).symm
  flip := by
    classical
    intro t s p T hT hp h1 h2
    have hST := F84.Plugs.hST cs hM χ
    have h2h := two_le_order cs χ hM
    obtain ⟨x, hx, rfl⟩ := (HXT190.posSys_eq_frames cs χ hST t p).mpr
      ⟨(s - t).toNat, by omega, by rw [show t + ((s - t).toNat : ℤ) = s by omega]; exact (mem_Frm_iff cs χ).mp hp⟩
    have hne : ∀ i, χ.colour i = tc t → x ≠ simpleRoot i := by
      rintro i hi rfl
      have := HXT190.frameB_time_unique cs χ hST ((mem_Frm_iff cs χ).mp hp) (t' := t) ⟨i, hi, rfl⟩
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
      omega
    let S : Finset B := univ.filter fun i => χ.colour i = tc t ∧ rt cs χ t i ∈ T
    have hTS : T = S.image (rt cs χ t) := by
      ext a
      simp only [S, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · intro ha
        obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp (hT ha)
        exact ⟨i, ⟨hi, ha⟩, rfl⟩
      · rintro ⟨i, ⟨_, h⟩, rfl⟩; exact h
    obtain ⟨h3, h4⟩ := partial_refl cs χ (tc t) hx hne S (fun i hi => (mem_filter.mp hi).2.1)
    have e : ρ cs (gT χ t) x - ∑ a ∈ T, B2 M a (ρ cs (gT χ t) x) • a
        = ρ cs (gT χ t) (x - ∑ i ∈ S, (2 * gf M (simpleRoot i) x) • simpleRoot i) := by
      rw [hTS, Finset.sum_image (fun i _ j _ h => rt_inj cs χ t h), map_sub, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold rt
      rw [B2_rep, map_smul, B2_apply]
    rw [e]
    obtain ⟨j, hj, hj2⟩ := (HXT190.posSys_eq_frames cs χ hST t _).mp ⟨_, h3, rfl⟩
    refine ⟨t + j, ?_, by omega, (mem_Frm_iff cs χ).mpr hj2⟩
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · obtain ⟨i, hi, he⟩ := hj2
      simp only [Nat.cast_zero, add_zero] at hi he
      exact absurd (F16.Glue.geometricRepresentation_apply_injective cs _ he) (h4 i hi)
    · omega

end Basic

end SGINST

open Finset

namespace SGAL

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Transport of a lifted cluster along an isometry that carries one system of frames to a shift of another. -/
theorem Clu.transport {G G' : Gal V} (φ ψ : V →ₗ[ℝ] V) (hψφ : ∀ v, ψ (φ v) = v) (hφψ : ∀ v, φ (ψ v) = v)
    (hB : ∀ u v, G.B (φ u) (φ v) = G'.B u v) (hc : ∀ v, φ (G'.c v) = G.c (φ v)) (hX : ∀ v, G.X (φ v) = φ (G'.X v))
    (hh : G.h = G'.h) (t : ℤ) (hF : ∀ s a, a ∈ G'.Fr s → φ a ∈ G.Fr (s + t)) {T0 : ℤ → Finset V} (hT0 : Clu G' T0)
    [DecidableEq V] : Clu G (fun s => (T0 (s - t)).image φ) where
  sub s a ha := by
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    have := hF _ _ (hT0.sub _ hb)
    rwa [sub_add_cancel] at this
  deck s a ha := by
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    refine mem_image.mpr ⟨-G'.c b, ?_, by rw [map_neg, hc]⟩
    have := hT0.deck _ _ hb
    rwa [hh, show s + ((G'.h : ℤ) + 2) - t = s - t + (G'.h + 2) by ring]
  deck' s a ha := by
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    rw [hh, show s + ((G'.h : ℤ) + 2) - t = s - t + (G'.h + 2) by ring] at hb
    obtain ⟨d, hd, rfl⟩ := hT0.deck' _ _ hb
    exact ⟨φ d, mem_image_of_mem _ hd, by rw [map_neg, hc]⟩
  van s s' a b ha hb h1 h2 := by
    obtain ⟨a0, ha0, rfl⟩ := mem_image.mp ha
    obtain ⟨b0, hb0, rfl⟩ := mem_image.mp hb
    rw [hX, hB]
    rw [hh] at h2
    exact hT0.van _ _ _ _ ha0 hb0 (by omega) (by omega)
  span u v hv := by
    have : ψ v = 0 := by
      refine hT0.span (u - t) _ fun s h1 h2 a ha => ?_
      have := hv (s + t) (by omega) (by rw [hh]; omega) (φ a) (mem_image_of_mem _ (by rwa [add_sub_cancel_right]))
      rwa [hX, ← hφψ v, hB] at this
    rw [← hφψ v, this, map_zero]

/-- Covering in the window at `0`. -/
def Cov0 (G : Gal V) : Prop :=
  ∀ v : V, ∃ T : ℤ → Finset V, Clu G T ∧ ∃ k : ℕ → V → ℝ, (∀ n a, 0 ≤ k n a) ∧
    v = ∑ n ∈ range (G.h + 2), ∑ a ∈ T n, k n a • a

theorem Cov0.transport {G G' : Gal V} (φ ψ : V →ₗ[ℝ] V) (hψφ : ∀ v, ψ (φ v) = v) (hφψ : ∀ v, φ (ψ v) = v)
    (hB : ∀ u v, G.B (φ u) (φ v) = G'.B u v) (hc : ∀ v, φ (G'.c v) = G.c (φ v)) (hX : ∀ v, G.X (φ v) = φ (G'.X v))
    (hh : G.h = G'.h) (t : ℤ) (hF : ∀ s a, a ∈ G'.Fr s → φ a ∈ G.Fr (s + t)) (h0 : Cov0 G') (v : V) :
    ∃ T : ℤ → Finset V, Clu G T ∧ ∃ k : ℕ → V → ℝ, (∀ n a, 0 ≤ k n a) ∧
      v = ∑ n ∈ range (G.h + 2), ∑ a ∈ T (t + n), k n a • a := by
  classical
  obtain ⟨T0, hT0, k, hk, he⟩ := h0 (ψ v)
  refine ⟨_, hT0.transport φ ψ hψφ hφψ hB hc hX hh t hF, fun n a => k n (ψ a), fun n a => hk _ _, ?_⟩
  have h1 := congrArg φ he
  rw [hφψ, map_sum] at h1
  conv_lhs => rw [h1]
  rw [hh]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [add_sub_cancel_left, Finset.sum_image (fun a _ b _ h => by rw [← hψφ a, h, hψφ]), map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul]; simp only [hψφ]

end SGAL

namespace SGINST

open F1 F16 F74

open HXT41 (levIdx)

open HXT190 (gT frameB posSys)

set_option linter.unusedSectionVars false

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

local notation "V" => (B →₀ ℝ)

local notation "ρ" => CoxeterSystem.geometricRepresentation

local notation "gf" => CoxeterMatrix.geometricForm

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

theorem gal_h : (gal cs χ hM).h = χ.order := rfl

theorem gal_Fr (t : ℤ) : (gal cs χ hM).Fr t = Frm cs χ t := rfl

theorem gal_c : (gal cs χ hM).c = ρ cs (cox cs χ) := rfl

theorem gal_X (v : V) : (gal cs χ hM).X v = xv χ v := rfl

theorem gal_B (u v : V) : (gal cs χ hM).B u v = 2 * gf M u v := rfl

/-- The deck translations `(-c)^k`. -/
noncomputable def deck : SGAL.Deck (gal cs χ hM) where
  f k := ((-1 : ℝ) ^ k) • ρ cs (cox cs χ ^ k)
  zero v := by rw [zpow_zero, zpow_zero, one_smul, F16.Glue.geometricRepresentation_one_apply]
  add j k v := by
    rw [zpow_add₀ (by norm_num), zpow_add]
    simp only [LinearMap.smul_apply, map_smul, smul_smul]
    rw [F16.Glue.geometricRepresentation_mul_apply, mul_comm ((-1 : ℝ) ^ j)]
  one v := by
    rw [zpow_one, zpow_one, LinearMap.smul_apply, neg_one_smul]; rfl

theorem deck_neg_one (v : V) : (deck cs χ hM).f (-1) v = -ρ cs ((χ.prod true * χ.prod false)⁻¹) v := by
  change ((-1 : ℝ) ^ (-1 : ℤ)) • ρ cs (cox cs χ ^ (-1 : ℤ)) v = _
  rw [zpow_neg_one, zpow_neg_one, show ((-1 : ℝ))⁻¹ = -1 by norm_num, neg_one_smul]; rfl

/-- A cluster is a base cluster, with the level index. -/
theorem base_of_cluster {C : Finset V} (hC : IsCluster χ C) :
    SGAL.Base (gal cs χ hM) C (fun a => (levIdx χ a : ℤ)) := by
  have hsub := ((F16.CpfApi.mem_gammaC_iff χ C).mp hC.1).1
  have spec := fun a (ha : a ∈ C) => HXT41.levIdx_spec cs hM χ (hsub ha)
  refine ⟨fun a _ => Int.natCast_nonneg _, fun a ha => ?_, fun a ha => ?_, fun a ha b hb hab => ?_, fun v hv => ?_⟩
  · have := (spec a ha).1
    rw [gal_h]; omega
  · rw [gal_Fr, mem_Frm_iff, ← HXT190.lev_eq_frameB cs χ (F84.Plugs.hST cs hM χ) _ (spec a ha).1]
    exact (spec a ha).2
  · rw [gal_B, gal_X, F84.Plugs.hPW cs hM χ C hC b a hb ha (by rintro rfl; exact lt_irrefl _ hab) _ _ (spec b hb).1
      (by exact_mod_cast hab.le) (spec b hb).2 (spec a ha).2, mul_zero]
  · have hsp := F84.Plugs.clusterSpansAll B W M cs hM χ C hC
    by_contra hne
    have key : ∀ u : V, gf M u v = 0 := by
      intro u
      have hu : u ∈ Submodule.span ℝ (xv χ '' (C : Set V)) := by rw [hsp]; trivial
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        have := hv a ha
        rw [gal_B, gal_X] at this; linarith
      | zero => simp
      | add x y _ _ h1 h2 => rw [map_add, LinearMap.add_apply, h1, h2, add_zero]
      | smul r x _ h1 => rw [map_smul, LinearMap.smul_apply, h1, smul_zero]
    exact (F16.Glue.geometricForm_pos cs v hne).ne' (key v)

theorem cov0 : SGAL.Cov0 (gal cs χ hM) := by
  classical
  intro v
  obtain ⟨T, hT, w, hw, he⟩ := HXRF.U22tAux.gammaC_positive_expansion3
    (⟨B, M, W, cs, χ, hM⟩ : F18.CoxFactor) v
  obtain ⟨C, hTC, hCmax⟩ := (gammaC χ).exists_le_maximal hT
  have hC : IsCluster χ C := ⟨hCmax.prop, fun D hD hCD => le_antisymm hCD (hCmax.le_of_ge hD hCD)⟩
  have hB := base_of_cluster cs χ hM hC
  refine ⟨_, SGAL.Gal.clu_CL (deck cs χ hM) hB, fun _ a => if a ∈ T then w a else 0, fun _ a => ?_, ?_⟩
  · dsimp only; split_ifs with h
    · exact (hw a h).le
    · exact le_rfl
  · have e1 : v = ∑ a ∈ C, (if a ∈ T then w a else 0) • a := by
      rw [← he]
      refine Finset.sum_subset_zero_on_sdiff hTC (fun a ha => ?_) (fun a ha => ?_)
      · rw [ite_eq_right (mem_sdiff.mp ha).2, zero_smul]
      · rw [ite_eq_left ha]
    have hmaps : ∀ a ∈ C, levIdx χ a ∈ range ((gal cs χ hM).h + 2) := fun a ha => by
      have := hB.rng1 a ha; rw [mem_range]; exact_mod_cast this
    conv_lhs => rw [e1]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [mem_range] at hn
    have hset : SGAL.CL (deck cs χ hM) C (fun a => (levIdx χ a : ℤ)) (n : ℤ) = C.filter (fun a => levIdx χ a = n) := by
      ext a
      rw [SGAL.mem_CL hB.rng0 hB.rng1, mem_filter]
      constructor
      · rintro ⟨a0, ha0, k, h1, rfl⟩
        have hr0 := hB.rng0 a0 ha0
        have hr1 := hB.rng1 a0 ha0
        have hL := SGAL.Lpos (gal cs χ hM)
        have hk := (Int.ediv_emod_unique hL (a := (n : ℤ)) (r := (levIdx χ a0 : ℤ)) (q := k)).mpr
          ⟨by rw [h1]; ring, hr0, hr1⟩
        have hk0 : k = 0 := by rw [← hk.1]; exact Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast hn)
        subst hk0
        rw [(deck cs χ hM).zero]
        exact ⟨ha0, by rw [zero_mul, add_zero] at h1; exact_mod_cast h1.symm⟩
      · rintro ⟨ha, h1⟩
        exact ⟨a, ha, 0, by rw [h1]; ring, ((deck cs χ hM).zero a).symm⟩
    rw [hset]

/-- The other colouring. -/
def sw : Bicolouring cs := ⟨fun i => !χ.colour i, fun i j h => χ.comm i j (by simpa using h)⟩

theorem sw_prod (e : Bool) : (sw cs χ).prod e = χ.prod (!e) := by
  classical
  unfold Bicolouring.prod
  refine Finset.noncommProd_congr ?_ (fun _ _ => rfl) _
  ext i
  simp only [mem_filter, mem_univ, true_and, sw]
  cases h : χ.colour i <;> cases e <;> simp [h]

theorem sw_cox : cox cs (sw cs χ) = χ.prod false * χ.prod true := by
  unfold cox; rw [sw_prod, sw_prod]; rfl

theorem sw_order : (sw cs χ).order = χ.order := by
  have h2 := HXT190.colour_prod_inv cs χ true
  have e : cox cs (sw cs χ) = (χ.prod true) * cox cs χ * (χ.prod true)⁻¹ := by
    rw [sw_cox, h2]
    unfold cox
    rw [← mul_assoc (χ.prod true), HXT190.colour_prod_sq, one_mul]
  unfold Bicolouring.order
  change orderOf (cox cs (sw cs χ)) = orderOf (cox cs χ)
  rw [e]
  refine orderOf_eq_orderOf_iff.mpr fun n => ?_
  rw [conj_pow]
  constructor
  · intro h
    have := congrArg (fun x => (χ.prod true)⁻¹ * x * χ.prod true) h
    simpa [mul_assoc] using this
  · intro h; rw [h, mul_one, mul_inv_cancel]

theorem gT_sw (s : ℤ) : gT χ (s + 1) = χ.prod true * gT (sw cs χ) s := by
  have step : ∀ s : ℤ, gT χ (s + 1) = χ.prod true * gT (sw cs χ) s ↔
      gT χ (s + 1 + 1) = χ.prod true * gT (sw cs χ) (s + 1) := by
    intro s
    rw [gT_succ' cs χ (s + 1), gT_succ' cs (sw cs χ) s, sw_prod, tc_succ, ← mul_assoc]
    exact ⟨fun h => by rw [h], fun h => mul_right_cancel h⟩
  induction s using Int.induction_on with
  | zero =>
    have h1 : gT χ (0 + 1) = 1 := by norm_num [gT]
    have h2 : gT (sw cs χ) 0 = (cox cs (sw cs χ))⁻¹ * χ.prod false := by
      norm_num [gT, cox, sw_prod]
    rw [h1, h2, sw_cox, mul_inv_rev, HXT190.colour_prod_inv, HXT190.colour_prod_inv, mul_assoc,
      HXT190.colour_prod_sq, mul_one, HXT190.colour_prod_sq]
  | succ n ih => exact (step _).mp ih
  | pred n ih =>
    refine (step _).mpr ?_
    rw [sub_add_cancel]; exact ih

theorem gT_shift (u s : ℤ) : gT χ (s + 2 * u) = cox cs χ ^ u * gT χ s := by
  unfold gT
  rw [show (s + 2 * u) % 2 = s % 2 by omega, show (s + 2 * u - 1) / 2 = u + (s - 1) / 2 by omega, zpow_add, mul_assoc]
  rfl

theorem tc_shift (u s : ℤ) : tc (s + 2 * u) = tc s := by
  unfold tc; rw [show (s + 2 * u) % 2 = s % 2 by omega]

/-- `x_a` is carried by an element that intertwines the two Coxeter elements. -/
theorem xv_conj (χ' : Bicolouring cs) (w : W) (hw : w * cox cs χ' = cox cs χ * w) (v : V) :
    xv χ (ρ cs w v) = ρ cs w (xv χ' v) := by
  refine (F48.XApi.xv_eq_iff cs χ _ _).mpr ?_
  have h1 := F48.XApi.xv_spec cs χ' v
  change ρ cs w (xv χ' v) - ρ cs (cox cs χ) (ρ cs w (xv χ' v)) = _
  rw [← F16.Glue.geometricRepresentation_mul_apply, ← hw, F16.Glue.geometricRepresentation_mul_apply, ← map_sub]
  exact congrArg _ h1

/-- FOUNDATIONS 3: the covering in every window. -/
theorem cov : SGAL.Cov (gal cs χ hM) := by
  intro t v
  rcases Int.emod_two_eq_zero_or_one t with ht | ht
  · obtain ⟨u, rfl⟩ : ∃ u, t = 2 * u := ⟨t / 2, by omega⟩
    have hw : cox cs χ ^ u * cox cs χ = cox cs χ * cox cs χ ^ u := (Commute.refl _).zpow_left u
    refine SGAL.Cov0.transport (G := gal cs χ hM) (G' := gal cs χ hM) (ρ cs (cox cs χ ^ u)) (ρ cs (cox cs χ ^ u)⁻¹)
      (fun v => F16.Glue.geometricRepresentation_inv_apply_apply cs _ v)
      (fun v => F16.Glue.geometricRepresentation_apply_inv_apply cs _ v) (fun a b => B2_rep cs _ a b)
      (fun v => ?_) (fun v => xv_conj cs χ χ _ hw v) rfl (2 * u) (fun s a ha => ?_) (cov0 cs χ hM) v
    · change ρ cs _ (ρ cs (cox cs χ) v) = ρ cs (cox cs χ) (ρ cs _ v)
      rw [← F16.Glue.geometricRepresentation_mul_apply, hw, F16.Glue.geometricRepresentation_mul_apply]
    · obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp ha
      refine (mem_Frm cs χ).mpr ⟨i, by rw [tc_shift]; exact hi, ?_⟩
      unfold rt; rw [gT_shift, F16.Glue.geometricRepresentation_mul_apply]
  · obtain ⟨u, rfl⟩ : ∃ u, t = 2 * u + 1 := ⟨t / 2, by omega⟩
    set w := cox cs χ ^ u * χ.prod true with hwdef
    have hw : w * cox cs (sw cs χ) = cox cs χ * w := by
      have h1 : cox cs χ ^ u * cox cs χ = cox cs χ * cox cs χ ^ u := (Commute.refl _).zpow_left u
      have h2 : χ.prod true * cox cs (sw cs χ) = cox cs χ * χ.prod true := by
        rw [sw_cox]; unfold cox; rw [mul_assoc]
      rw [hwdef, mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
    refine SGAL.Cov0.transport (G := gal cs χ hM) (G' := gal cs (sw cs χ) hM) (ρ cs w) (ρ cs w⁻¹)
      (fun v => F16.Glue.geometricRepresentation_inv_apply_apply cs _ v)
      (fun v => F16.Glue.geometricRepresentation_apply_inv_apply cs _ v) (fun a b => B2_rep cs _ a b)
      (fun v => ?_) (fun v => xv_conj cs χ (sw cs χ) _ hw v) (sw_order cs χ).symm (2 * u + 1) (fun s a ha => ?_)
      (cov0 cs (sw cs χ) hM) v
    · change ρ cs _ (ρ cs (cox cs (sw cs χ)) v) = ρ cs (cox cs χ) (ρ cs _ v)
      rw [← F16.Glue.geometricRepresentation_mul_apply, hw, F16.Glue.geometricRepresentation_mul_apply]
    · obtain ⟨i, hi, rfl⟩ := (mem_Frm cs (sw cs χ)).mp ha
      refine (mem_Frm cs χ).mpr ⟨i, ?_, ?_⟩
      · rw [show s + (2 * u + 1) = (s + 1) + 2 * u by ring, tc_shift, tc_succ, ← hi]
        simp [sw]
      · unfold rt
        rw [show s + (2 * u + 1) = (s + 1) + 2 * u by ring, gT_shift, gT_sw, hwdef]
        simp only [F16.Glue.geometricRepresentation_mul_apply]

end SGINST

open Finset

namespace SGINST

open F1 F16 F74

open HXT41 (levIdx)

open HXT190 (gT frameB posSys)

set_option linter.unusedSectionVars false

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

local notation "V" => (B →₀ ℝ)

local notation "ρ" => CoxeterSystem.geometricRepresentation

local notation "gf" => CoxeterMatrix.geometricForm

theorem sin_mesh (x θ : ℝ) : Real.sin ((x - 1) * θ) + Real.sin ((x + 1) * θ) = 2 * Real.cos θ * Real.sin (x * θ) := by
  rw [sub_mul, add_mul, one_mul, Real.sin_sub, Real.sin_add]; ring

theorem sin_low {x θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ x) (h2 : x ≤ Real.pi - θ) : Real.sin θ ≤ Real.sin x := by
  have h := Real.sin_sub_sin x θ
  have h3 : 0 ≤ Real.sin ((x - θ) / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have h4 : 0 ≤ Real.cos ((x + θ) / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  nlinarith [mul_nonneg h3 h4]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

/-- The height of the node of a root of the frame `s`. -/
noncomputable def hgt (v : B → ℝ) (s : ℤ) (a : V) : ℝ := ∑ i, (ρ cs (gT χ s)⁻¹ a) i * v i

theorem hgt_rt (v : B → ℝ) (s : ℤ) (i : B) : hgt cs χ v s (rt cs χ s i) = v i := by
  classical
  unfold hgt rt
  rw [F16.Glue.geometricRepresentation_inv_apply_apply]
  simp [simpleRoot, Finsupp.single_apply]

/-- The angle `π / (h + 1)`. -/
noncomputable def θ1 : ℝ := Real.pi / ((χ.order : ℝ) + 1)

/-- The clock function. -/
noncomputable def clk (v : B → ℝ) (t s : ℤ) (a : V) : ℝ :=
  hgt cs χ v s a * Real.sin (((s - t + 1 : ℤ) : ℝ) * θ1 cs χ)

theorem θ1_pos : 0 < θ1 cs χ := by unfold θ1; positivity

theorem θ1_mul : ((χ.order : ℝ) + 1) * θ1 cs χ = Real.pi := by
  unfold θ1; field_simp

include hM in
theorem perron : ∃ v : B → ℝ, (∀ i, 0 < v i) ∧
    ∀ i, ∑ j, F9.cosMatrix M i j * v j = Real.cos (Real.pi / (χ.order : ℝ)) * v i := by
  obtain ⟨v, hv, he, -⟩ := F9.lemmaAW_perron cs ((F16.Glue.isIrreducible_iff_F9 M).mp hM) (F16.Glue.toF9 χ)
  refine ⟨v, hv, fun i => ?_⟩
  have := congrFun he i
  simpa [Matrix.mulVec, dotProduct, F16.Glue.order_eq_F9] using this

/-- CLOCK 2: the clock function has the properties used in the growth bound. -/
theorem clock : ∃ v : B → ℝ, ∃ δ Δ : ℝ,
    SGAL.Cost (gal cs χ hM) (clk cs χ v) (2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1))) δ Δ := by
  classical
  obtain ⟨v, hv, hper⟩ := perron cs χ hM
  haveI : Nonempty B := hM.1
  have h2 : 2 ≤ χ.order := two_le_order cs χ hM
  have h2r : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
  have hθ0 := θ1_pos cs χ
  have hθ1 := θ1_mul cs χ
  have hpi := Real.pi_pos
  have hθπ : θ1 cs χ ≤ Real.pi / 2 := by nlinarith
  have hsin : 0 < Real.sin (θ1 cs χ) := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hrange : ∀ k : ℤ, 0 ≤ k → k ≤ χ.order + 1 → 0 ≤ Real.sin ((k : ℝ) * θ1 cs χ) := fun k h0 h1 => by
    have h0' : (0 : ℝ) ≤ k := by exact_mod_cast h0
    have h1' : (k : ℝ) ≤ χ.order + 1 := by exact_mod_cast h1
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg h0' hθ0.le)
      (by rw [← hθ1]; exact mul_le_mul_of_nonneg_right h1' hθ0.le)
  have hin : ∀ k : ℤ, 1 ≤ k → k ≤ χ.order → Real.sin (θ1 cs χ) ≤ Real.sin ((k : ℝ) * θ1 cs χ) := fun k h0 h1 => by
    have h0' : (1 : ℝ) ≤ k := by exact_mod_cast h0
    have h1' : (k : ℝ) ≤ χ.order := by exact_mod_cast h1
    refine sin_low hθ0 (by nlinarith) ?_
    rw [← hθ1]; nlinarith
  obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image (univ : Finset B) v univ_nonempty
  refine ⟨v, v i0 * Real.sin (θ1 cs χ), ∑ i, v i, ?_⟩
  have m0 : 0 ≤ 2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1)) := by
    have : 0 ≤ Real.cos (θ1 cs χ) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθπ⟩
    change 0 ≤ 2 * Real.cos (θ1 cs χ); linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, mul_pos (hv i0) hsin, m0⟩
  ·
    intro t s h3 h4 a ha
    rw [gal_h] at h4
    obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp ha
    rw [gal_Fr, sum_Frm]
    have h1 : rt cs χ s i = -rt cs χ (s + 1) i := by rw [rt_succ cs χ s hi, neg_neg]
    set S := Real.sin (((s - t + 2 : ℤ) : ℝ) * θ1 cs χ) with hS
    have hSnn : 0 ≤ S := hrange _ (by omega) (by omega)
    have e1 : ∀ j ∈ univ.filter (fun j => χ.colour j = tc (s + 1)),
        (gal cs χ hM).B (rt cs χ s i) (rt cs χ (s + 1) j) * clk cs χ v t (s + 1) (rt cs χ (s + 1) j)
          = 2 * S * (F9.cosMatrix M i j * v j) := by
      intro j hj
      have hj' := (mem_filter.mp hj).2
      have hij : i ≠ j := by
        rintro rfl; rw [hi, tc_succ] at hj'; revert hj'; cases tc s <;> decide
      have h5 : (gal cs χ hM).B (rt cs χ s i) (rt cs χ (s + 1) j) = 2 * F9.cosMatrix M i j := by
        change B2 M _ _ = _
        rw [h1, map_neg, LinearMap.neg_apply]
        unfold rt
        rw [B2_rep, B2_apply, F16.Glue.geometricForm_simpleRoot_simpleRoot, F9.Plane.cosMatrix_apply,
          ite_eq_right hij]; ring
      rw [h5, clk, hgt_rt, show s + 1 - t + 1 = s - t + 2 by ring, ← hS]; ring
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
    have e2 : ∑ j ∈ univ.filter (fun j => χ.colour j = tc (s + 1)), F9.cosMatrix M i j * v j
        = Real.cos (Real.pi / (χ.order : ℝ)) * v i := by
      rw [← hper i]
      refine Finset.sum_subset (filter_subset _ _) fun j _ hj => ?_
      have hj' : χ.colour i = χ.colour j := by
        have : χ.colour j ≠ tc (s + 1) := fun h => hj (mem_filter.mpr ⟨mem_univ _, h⟩)
        rw [tc_succ] at this
        rw [hi]; revert this; cases χ.colour j <;> cases tc s <;> simp
      rw [F9.Plane.cosMatrix_eq_zero_of_colour_eq (F16.Glue.toF9 χ) hj', zero_mul]
    rw [e2]
    have e3 : clk cs χ v t s (rt cs χ s i) + clk cs χ v t (s + 2) ((gal cs χ hM).c (rt cs χ s i))
        = v i * (2 * Real.cos (θ1 cs χ) * S) := by
      rw [gal_c, ← rt_two, clk, clk, hgt_rt, hgt_rt, ← mul_add, hS, ← sin_mesh]
      congr 3 <;> · congr 1; push_cast; ring
    rw [e3]
    have hcos : Real.cos (Real.pi / (χ.order : ℝ)) ≤ Real.cos (θ1 cs χ) := by
      refine Real.cos_le_cos_of_nonneg_of_le_pi hθ0.le ?_ ?_
      · exact div_le_self hpi.le (by linarith)
      · unfold θ1; exact div_le_div_of_nonneg_left hpi.le (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_right hcos (mul_nonneg hSnn (hv i).le)
    nlinarith
  · intro t s a ha h3 h4
    rw [gal_h] at h4
    obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp ha
    rw [clk, hgt_rt]
    exact mul_le_mul (hi0 i (mem_univ i)) (hin _ (by omega) (by omega)) hsin.le (hv i).le
  · intro t s a ha h3 h4
    rw [gal_h] at h4
    obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp ha
    rw [clk, hgt_rt]
    calc v i * _ ≤ v i * 1 := mul_le_mul_of_nonneg_left (Real.sin_le_one _) (hv i).le
      _ = v i := mul_one _
      _ ≤ _ := Finset.single_le_sum (fun i _ => (hv i).le) (mem_univ i)
  · intro t a _
    rw [clk, gal_h, show t + (χ.order : ℤ) - t + 1 = (χ.order : ℤ) + 1 by ring]
    push_cast
    rw [hθ1, Real.sin_pi, mul_zero]
  · intro t a _
    rw [clk, show t - (t + 1) + 1 = 0 by ring]; simp
  · intro t s a ha h3 h4
    refine le_of_eq ?_
    unfold clk
    rw [← mul_add, add_comm (Real.sin _)]
    have := sin_mesh ((s - t + 1 : ℤ) : ℝ) (θ1 cs χ)
    change _ = 2 * Real.cos (θ1 cs χ) * _
    calc _ = hgt cs χ v s a * (Real.sin ((((s - t + 1 : ℤ) : ℝ) - 1) * θ1 cs χ)
          + Real.sin ((((s - t + 1 : ℤ) : ℝ) + 1) * θ1 cs χ)) := by
            congr 3 <;> · congr 1; push_cast; ring
      _ = _ := by rw [this]; ring

/-- All frames lie in one finite set of roots. -/
theorem finite_roots : ∃ Φ : Finset V, ∀ t, (gal cs χ hM).Fr t ⊆ Φ := by
  classical
  letI : Fintype W := Fintype.ofFinite W
  refine ⟨(univ : Finset (W × B)).image fun p => ρ cs p.1 (simpleRoot p.2), fun t a ha => ?_⟩
  obtain ⟨i, _, rfl⟩ := (mem_Frm cs χ).mp ha
  exact mem_image.mpr ⟨(gT χ t, i), mem_univ _, rfl⟩

include hM in
/-- THE SIGN LAW ON THE WHOLE INTERVAL `0 < ϑ < π / (h + 1)` (CONE 4). -/
theorem signAngle {ϑ : ℝ} (h0 : 0 < ϑ) (h1 : ϑ < Real.pi / ((χ.order : ℝ) + 1))
    (a a' : B → V) (ha : Function.Injective a) (ha' : Function.Injective a')
    (hC : IsCluster χ (univ.image a)) (hD : IsCluster χ (univ.image a')) (Gm : Matrix B B ℝ)
    (hG : ∀ j, a' j = ∑ i, Gm i j • F79.winLift χ (levIdx χ (a' j) + 1) (a i)) :
    SignType.sign (Matrix.det (Matrix.of fun i j =>
        Real.sin ((F79.elapsed χ (levIdx χ (a' j) + 1) (a i) : ℝ) * ϑ) * Gm i j)) = SignType.sign (Matrix.det Gm) := by
  let lev : V → ℤ := fun v => (levIdx χ v : ℤ)
  have hP : SGAL.Gal.Pair (deck cs χ hM) lev a a' Gm := by
    refine ⟨ha, ha', base_of_cluster cs χ hM hC, base_of_cluster cs χ hM hD, fun j => ?_⟩
    conv_lhs => rw [hG j]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    unfold F79.winLift
    by_cases h : levIdx χ (a i) ≤ levIdx χ (a' j) + 1
    · rw [ite_eq_left h, ite_eq_left (show lev (a i) ≤ lev (a' j) + 1 by simp only [lev]; exact_mod_cast h)]
    · rw [ite_eq_right h, ite_eq_right (show ¬ lev (a i) ≤ lev (a' j) + 1 by simp only [lev]; exact_mod_cast h),
        deck_neg_one]
  obtain ⟨v, δ, Δ, hc⟩ := clock cs χ hM
  obtain ⟨Φ, hΦ⟩ := finite_roots cs χ hM
  have h2 : 2 ≤ χ.order := two_le_order cs χ hM
  have h2r : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
  have hpi := Real.pi_pos
  have hφ2 : ϑ < Real.pi / 2 := h1.trans_le (div_le_div_of_nonneg_left hpi.le (by norm_num) (by linarith))
  have hsin : 0 < Real.sin ϑ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hcos : 0 < Real.cos ϑ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  have hm : 2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1)) < 2 * Real.cos ϑ := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le (div_le_self hpi.le (by linarith)) h1
    linarith
  have key := hP.sign (cov cs χ hM) hc Φ hΦ hm (by linarith)
  have hmat : (Matrix.of fun i j => Real.sin ((F79.elapsed χ (levIdx χ (a' j) + 1) (a i) : ℝ) * ϑ) * Gm i j)
      = Real.sin ϑ • SGAL.Gal.Nm (gal cs χ hM) lev a a' Gm (2 * Real.cos ϑ) 1 := by
    ext i j
    have hr := SGAL.Gal.Ew_range (G := gal cs χ hM) lev (hP.a0 i) (hP.a1 i) (hP.b0 j) (hP.b1 j)
    change Real.sin ((F79.elapsed χ (levIdx χ (a' j) + 1) (a i) : ℝ) * ϑ) * Gm i j
      = Real.sin ϑ * (SGAL.brk (2 * Real.cos ϑ) 1 (SGAL.Gal.Ew (gal cs χ hM) lev (a i) (a' j)).toNat * Gm i j)
    by_cases hfar : lev (a i) < lev (a' j) - (gal cs χ hM).h
    · rw [hP.G_far hfar, mul_zero, mul_zero, mul_zero]
    · rw [← mul_assoc, SGAL.brk_sin]
      congr 2
      have hE : F79.elapsed χ (levIdx χ (a' j) + 1) (a i) = SGAL.Gal.Ew (gal cs χ hM) lev (a i) (a' j) := by
        unfold F79.elapsed SGAL.Gal.Ew SGAL.Gal.kap
        rw [ite_eq_right hfar]
        by_cases h : levIdx χ (a i) ≤ levIdx χ (a' j) + 1
        · rw [ite_eq_left h, ite_eq_left (show lev (a i) ≤ lev (a' j) + 1 by simp only [lev]; exact_mod_cast h)]
          simp only [lev]; push_cast; ring
        · rw [ite_eq_right h, ite_eq_right (show ¬ lev (a i) ≤ lev (a' j) + 1 by simp only [lev]; exact_mod_cast h)]
          simp only [lev, gal_h]; push_cast; ring
      rw [hE]
      congr 1
      have := Int.toNat_of_nonneg hr.1
      exact_mod_cast this.symm
  rw [hmat, Matrix.det_smul, sign_mul, sign_pos (pow_pos hsin _), one_mul]
  exact key

include hM in
/-- THE SIGN LAW for every finite irreducible Coxeter system and every bicolouring, with no hypothesis. -/
theorem mSign : F79.MSign cs χ := by
  intro a a' ha ha' hC hD Gm hG
  have hpi := Real.pi_pos
  have key := signAngle cs χ hM (ϑ := Real.pi / ((χ.order : ℝ) + 2)) (by positivity)
    (div_lt_div_of_pos_left hpi (by positivity) (by linarith)) a a' ha ha' hC hD Gm hG
  rw [← key]
  congr 3
  ext i j
  change Real.sin _ * _ = Real.sin _ * _
  congr 2
  ring

end SGINST

theorem SGINST.sign1 : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), F16.IsIrreducible M → ∀ χ : F16.Bicolouring cs, F79.MSign cs χ :=
  fun _ _ _ _ _ _ _ cs hM χ => SGINST.mSign cs χ hM

theorem SIGN1GAL.unitProof_SIGN1GAL : SIGN1GAL.UNIT_SIGN1GAL :=
  ⟨SGINST.sign1, fun _ _ _ _ _ _ _ cs hM χ _ h0 h1 a a' ha ha' hC hD G hG =>
    SGINST.signAngle cs χ hM h0 h1 a a' ha ha' hC hD G hG⟩
