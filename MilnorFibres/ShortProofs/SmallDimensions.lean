/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorLevels.KeptFacets
import Library.MilnorLevels.ParabolicShapes

/-!
# Smaller dimensions in Theorem 10.2 and Corollary 10.3 

PRINTED TEXT (Theorem 10.2). "[...] For $H\in\mathcal H$ let $\ell(H)$ be the largest length $s$ of a chain $1=H_0\subsetneq H_1\subsetneq\dots\subsetneq H_s=H$ of subgroups. For all $H\in\mathcal H$ there are polytopes $P_H$ of dimension $d_0+\ell(H)\le d_0+\lfloor\log_2|H|\rfloor$ with more than $N$ vertices [...]"
PRINTED TEXT (Corollary 10.3). "[...] There are polytopes $P_X$ of dimension $d+\codim X$ with the following properties. [...]"

HAND PROOF

Let `δ` be a function on a set of nontrivial subgroups of `G = Aut(q)` with `δ >= 1` and `δ(H) < δ(K)` when `gHg^{-1}` is a subgroup of `K` for some `g` and `|H| < |K|`. By induction on `|K|` we find polytopes `P_K` of dimension `d_0 + δ(K)`. The polytopes that must be faces of `P_K` are `q` and the `P_H` with `gHg^{-1} < K`; all have dimension less than `d = d_0 + δ(K)`. As `δ(K) >= 1`, the map `diag(σ, det σ)`, with trivial coordinates added, embeds the normalizer of `K` in `O(d)` with no reflection in the image. So the construction of the printed proof (`CONN.node`) gives `P_K`, with the same space `M(q)^K` and the same free action on the index set.
For Theorem 10.2 take all nontrivial subgroups and `δ = l`. A strict chain from `1` to `H` goes over to a strict chain from `1` to `gHg^{-1}`, and a proper inclusion makes a chain longer by one. The orders in a strict chain at least double at each step, so `2^{l(H)} <= |H|`. For `H != 1` the chain `1 < H` gives `l(H) >= 1`.
For Corollary 10.3 take the subgroups `W_X`, and let `δ` be the codimension of the space that the subgroup fixes, which is `X`. If `g W_{X'} g^{-1} < W_X` is proper, then `X` is a proper subspace of `g X'`. So the codimension grows.

WHAT LEAN STATES

`marked_small` is Theorem 10.2. `q` is a polytope in dimension `r = d_0 >= 4` whose group of automorphisms embeds in `O(r)`; `Sb q` is the type of the subgroups `K != 1` of this group with `M(q)^K` not empty; `Nod N δ K` is a polytope in dimension `r + δ K` with more than `N` vertices, with the shape space `M(q)^K` (closed embedding `res` with this image) and the group `N(K)`, equivariantly; `Fcs` lists the marked faces with their restriction maps, their disjointness and the action of `N(K)` on them, as in `CONN.subgroup_diagram`. Here `δ K = len K`, the largest length of a strict chain from `1` to `K`. The second part says `1 <= l(K)` and `d_0 + l(K) <= d_0 + floor(log_2 |K|)`.
`parabolic_small` is Corollary 10.3: the statement of `CONN.parabolic` with one more clause, `dim P_X = d_0 + codim X` for each `X`.

DIFFERENCES. `Sb q` is the printed set of the subgroups `H != 1` with `M(P)^H` not empty. The hypotheses are those of `CONN.subgroup_diagram` and `CONN.parabolic`.

Reader verdicts:
- `CONN.Small.marked_small`: SAME, Theorem 10.2: The same hypotheses, the same index set, the parts (1) to (4) complete, the dimension d_0 + l(H), and d_0 + l(H) <= d_0 + floor(log_2 |H|). Extra: a regularity clause and l(H) >= 1.
- `CONN.Small.parabolic_small`: SAME, Corollary 10.3: The parts (1) to (3) complete, for each flat X other than 0 and V, in the dimension d + codim X; P and its identification with the Milnor fibre are hypotheses, as in the corollary (they come from Theorem 10.1). Extra: more than N vertices.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/

set_option linter.style.haveILetI false
noncomputable section
open Module Set
open PT4.G (Cls Cls0 cl cl0)
open PU6 (IsPolytope)
open PT4.Syd (Ed IsMirror)
open PT4.Grp (combAut)
open PT4.Mp (IsRes)
namespace CONN.Small

section Diagram
variable {I : Type} {r : ℕ} (q : I → Fin r → ℝ)

variable {q}
/-- the subgroups with the property `p` -/
abbrev Q (p : Sb q → Prop) : Type := {K : Sb q // p K}

variable (N : ℕ) (δ : Sb q → ℕ) (p : Sb q → Prop)
/-- a polytope for `K` of dimension `r + δ K`: its space is M(q)^K and its group is N(K) -/
structure Nod (K : Sb q) : Type 1 where
  V : Type
  fin : Fintype V
  v : V → Fin (r + δ K) → ℝ
  s : Nm K ≃* combAut v
  res : Cls v → Cls q
  big : N < Fintype.card V
  poly : IsPolytope v
  ce : Topology.IsClosedEmbedding res
  rng : Set.range res = {c | ∀ h ∈ K.1, h • c = c}
  eqv : ∀ (g : Nm K) c, res (s g • c) = g.1 • res c
  reg : RegRes res

variable {p}
/-- the marked faces of the polytope `y` of `K`: of the type `q` for each automorphism of `q`, and of the types of the polytopes `x` of the subgroups `H` with `p` for the automorphisms `g` with `gHg⁻¹ < K` -/
structure Fcs (K : Q p) (x : ∀ H : Q p, Nat.card H.1.1 < Nat.card K.1.1 → Nod N δ H.1) (y : Nod N δ K.1) : Type where
  e0 : combAut q → I → y.V
  e : ∀ (H : Q p) (a : Arr H.1 K.1), (x H a.2.1).V → y.V
  ρ : ∀ (H : Q p) (a : Arr H.1 K.1), Cls y.v → Cls (x H a.2.1).v
  r0 : ∀ g, IsRes q y.v (e0 g) fun c => g⁻¹ • y.res c
  r1 : ∀ H a, IsRes (x H a.2.1).v y.v (e H a) (ρ H a)
  c1 : ∀ H a c, (x H a.2.1).res (ρ H a c) = a.1⁻¹ • y.res c
  d0 : ∀ g g', g ≠ g' → Disjoint (Set.range (e0 g)) (Set.range (e0 g'))
  d1 : ∀ g H a, Disjoint (Set.range (e0 g)) (Set.range (e H a))
  d2 : ∀ (i j : Σ H : Q p, Arr H.1 K.1), i ≠ j → Disjoint (Set.range (e i.1 i.2)) (Set.range (e j.1 j.2))
  m0 : ∀ (n : Nm K.1) g i, e0 (n.1 * g) i = (y.s n : Equiv.Perm y.V) (e0 g i)
  m1 : ∀ (n : Nm K.1) H a i, e H (n • a) i = (y.s n : Equiv.Perm y.V) (e H a i)

/-- the kinds of the marked faces for `K` -/
abbrev Kd (K : Q p) : Type := Option {H : Q p // Nonempty (Arr H.1 K.1)}

theorem cd {K : Q p} (H : {H : Q p // Nonempty (Arr H.1 K.1)}) : Nat.card H.1.1.1 < Nat.card K.1.1 := H.2.elim fun a => a.2.1

theorem step [Finite I] (hr : 3 ≤ r) (hq : IsPolytope q) (emb : ∀ d, r < d → ∃ ρ : combAut q →* (Ed d ≃ₗᵢ[ℝ] Ed d), Function.Injective ρ ∧ ∀ g, ¬ IsMirror (ρ g)) 
    (h1 : ∀ K, p K → 1 ≤ δ K) (h2 : ∀ H K, p H → p K → Arr H K → δ H < δ K) (K : Q p) (x : ∀ H : Q p, Nat.card H.1.1 < Nat.card K.1.1 → Nod N δ H.1) :
    ∃ y : Nod N δ K.1, Nonempty (Fcs N δ K x y) := by
  classical
  haveI : Finite (combAut q) := inferInstance
  haveI : Finite (Subgroup (combAut q)) := inferInstance
  have hd : r < r + δ K.1 := by have := h1 K.1 K.2; omega
  obtain ⟨ρ, hρ, hm⟩ := emb (r + δ K.1) hd
  let Ik : Kd K → Type := fun k => Option.elim k I fun H => (x H.1 (cd H)).V
  let rk : Kd K → ℕ := fun k => Option.elim k r fun H => r + δ H.1.1
  let p : ∀ k : Kd K, Ik k → Fin (rk k) → ℝ := fun k => match k with
    | none => q
    | some H => (x H.1 (cd H)).v
  let R : ∀ k : Kd K, Cls (p k) → Cls q := fun k => match k with
    | none => id
    | some H => (x H.1 (cd H)).res
  let A : Kd K → Type := fun k => Option.elim k (combAut q) fun H => Arr H.1.1 K.1
  haveI fI : ∀ k, Finite (Ik k) := fun k => match k with
    | none => (inferInstance : Finite I)
    | some H => @Finite.of_fintype _ (x H.1 (cd H)).fin
  haveI fA : ∀ k, Finite (A k) := fun k => match k with
    | none => (inferInstance : Finite (combAut q))
    | some H => (inferInstance : Finite (Arr H.1.1 K.1))
  letI mA : ∀ k, MulAction (Nm K.1) (A k) := fun k => match k with
    | none => MulAction.compHom (combAut q) (Nm K.1).subtype
    | some H => arrA H.1.1 K.1
  let t : ∀ k, A k → combAut q := fun k => match k with
    | none => id
    | some H => Subtype.val
  obtain ⟨V, fV, v, s, e, ρ', res, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := node hq K.1.1 K.1.2.2 (d := r + δ K.1) (by omega) (Nm K.1) (Nm K.1).subtype (fun g h hh => by
      have h2 := (Subgroup.mem_normalizer_iff.1 ((Nm K.1).inv_mem g.2) h).1 hh
      simpa using h2) (ρ.comp (Nm K.1).subtype) (hρ.comp Subtype.val_injective) (fun g hg => absurd hg (hm g))
    (Kd K) Ik rk (fun k => match k with
      | none => hd
      | some H => by show r + δ H.1.1 < r + δ K.1; have := h2 H.1.1 K.1 H.1.2 K.2 H.2.some; omega) p (fun k => match k with
      | none => hq
      | some H => (x H.1 (cd H)).poly) R (fun k => match k with
      | none => Topology.IsClosedEmbedding.id
      | some H => (x H.1 (cd H)).ce) (fun k => match k with
      | none => regRes_id
      | some H => (x H.1 (cd H)).reg) A (fun k g a h => match k, a, h with
      | none, a, h => Subtype.ext (mul_eq_right.1 (@id (@HMul.hMul (combAut q) (combAut q) _ _ g.1 a = a) h))
      | some H, a, h => Subtype.ext (mul_eq_right.1 (congrArg Subtype.val h : g.1 * a.1 = a.1))) t (fun k g a => match k, a with
      | none, a => rfl
      | some H, a => rfl) (fun k a c hc => match k, a with
      | none, a => ⟨_, rfl⟩
      | some H, a => by
        show a.1⁻¹ • c ∈ Set.range (x H.1 (cd H)).res
        rw [(x H.1 (cd H)).rng]
        intro h hh
        have h1 := hc _ (a.2.2 h hh)
        rw [mul_smul, mul_smul] at h1
        exact (eq_inv_smul_iff.2 h1 : h • a.1⁻¹ • c = a.1⁻¹ • c)) N
  have hreg : RegRes res := by
    have h1 : res = ρ' none (1 : combAut q) := funext fun c => by
      have h2 := a6 none (1 : combAut q) c
      have h3 : ρ' none (1 : combAut q) c = (1 : combAut q)⁻¹ • res c := h2
      rw [h3, inv_one, one_smul]
    rw [h1]
    exact regRes_res hq a2 (a5 none (1 : combAut q))
  refine ⟨⟨V, fV, v, s, res, a1, a2, a7, a8, a9, hreg⟩, ⟨⟨fun g => e none g, fun H a => e (some ⟨H, ⟨a⟩⟩) a, fun H a => ρ' (some ⟨H, ⟨a⟩⟩) a, fun g => ?_, fun H a => a5 (some ⟨H, ⟨a⟩⟩) a, fun H a c => a6 (some ⟨H, ⟨a⟩⟩) a c, fun g g' h => ?_, fun g H a => ?_, fun i j h => ?_, fun n g i => a4 none n g i, fun n H a i => a4 (some ⟨H, ⟨a⟩⟩) n a i⟩⟩⟩
  · have h1 : ρ' none g = fun c => g⁻¹ • res c := funext fun c => a6 none g c
    have h2 := a5 none g
    rw [h1] at h2; exact h2
  · exact a3 ⟨none, g⟩ ⟨none, g'⟩ fun h1 => h (eq_of_heq (Sigma.mk.inj h1).2)
  · exact a3 ⟨none, g⟩ ⟨some ⟨H, ⟨a⟩⟩, a⟩ fun h1 => by cases (Sigma.mk.inj h1).1
  · refine a3 ⟨some ⟨i.1, ⟨i.2⟩⟩, i.2⟩ ⟨some ⟨j.1, ⟨j.2⟩⟩, j.2⟩ fun h1 => h ?_
    obtain ⟨H, a⟩ := i
    obtain ⟨H', a'⟩ := j
    have h2 := (Sigma.mk.inj h1).1
    have h3 : H = H' := congrArg Subtype.val (Option.some.inj h2)
    subst h3
    exact congrArg _ (eq_of_heq (Sigma.mk.inj h1).2)

/-- The diagram for the subgroups with the property `p` and the dimensions `r + δ K`, where `δ` is at least `1` and grows along proper inclusions of conjugates. -/
theorem nodes [Finite I] (hr : 3 ≤ r) (hq : IsPolytope q) (emb : ∀ d, r < d → ∃ ρ : combAut q →* (Ed d ≃ₗᵢ[ℝ] Ed d), Function.Injective ρ ∧ ∀ g, ¬ IsMirror (ρ g))
    (h1 : ∀ K, p K → 1 ≤ δ K) (h2 : ∀ H K, p H → p K → Arr H K → δ H < δ K) :
    ∃ x : ∀ K : Q p, Nod N δ K.1, ∀ K, Nonempty (Fcs N δ K (fun H _ => x H) (x K)) := by
  classical
  choose y hy using step N δ hr hq emb h1 h2
  let wf : WellFounded fun H K : Q p => Nat.card H.1.1 < Nat.card K.1.1 := (measure fun K : Q p => Nat.card K.1.1).wf
  let x : ∀ K : Q p, Nod N δ K.1 := wf.fix fun K z => y K z
  refine ⟨x, fun K => ?_⟩
  have h3 : x K = y K fun H _ => x H := wf.fix_eq _ K
  have h4 := hy K fun H _ => x H
  rw [← h3] at h4; exact h4
end Diagram

/-! ## The length of a subgroup -/
section Len
variable {G : Type} [Group G]

/-- `ℓ(H)`: the largest length `n` of a strict chain `1 = H_0 < H_1 < ... < H_n = H` of subgroups -/
def len (H : Subgroup G) : ℕ := sSup {n | ∃ c : Fin (n + 1) → Subgroup G, StrictMono c ∧ c 0 = ⊥ ∧ c (Fin.last n) = H}

variable [Finite G]

theorem two_mul_card {K H : Subgroup G} (h : K < H) : 2 * Nat.card K ≤ Nat.card H := by
  obtain ⟨t, ht⟩ := Subgroup.card_dvd_of_le h.le
  have hH : 0 < Nat.card H := Nat.card_pos
  rcases t with _ | _ | t
  · rw [ht] at hH; simp at hH
  · exact absurd (Subgroup.eq_of_le_of_card_ge h.le (by rw [ht]; simp)) h.ne
  · rw [ht, mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)

theorem chain_card {n : ℕ} {c : Fin (n + 1) → Subgroup G} (hc : StrictMono c) : ∀ (i : ℕ) (hi : i < n + 1), 2 ^ i ≤ Nat.card (c ⟨i, hi⟩)
  | 0, _ => Nat.card_pos
  | i + 1, hi => by
    have h1 := chain_card hc i (by omega)
    have h2 := two_mul_card (hc (show (⟨i, by omega⟩ : Fin (n + 1)) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i))
    rw [pow_succ]; omega

theorem le_log {H : Subgroup G} {n : ℕ} (h : ∃ c : Fin (n + 1) → Subgroup G, StrictMono c ∧ c 0 = ⊥ ∧ c (Fin.last n) = H) : n ≤ Nat.log 2 (Nat.card H) := by
  obtain ⟨c, hc, -, h1⟩ := h
  have := chain_card hc n (by omega)
  refine Nat.le_log_of_pow_le (by norm_num) ?_
  rw [← h1]; exact this

/-- `ℓ(H) ≤ log_2 |H|` -/
theorem len_le_log (H : Subgroup G) : len H ≤ Nat.log 2 (Nat.card H) := csSup_le' fun _ hn => le_log hn

theorem le_len {H : Subgroup G} {n : ℕ} (h : ∃ c : Fin (n + 1) → Subgroup G, StrictMono c ∧ c 0 = ⊥ ∧ c (Fin.last n) = H) : n ≤ len H := le_csSup ⟨_, fun _ hn => le_log hn⟩ h

theorem len_mem (H : Subgroup G) : ∃ c : Fin (len H + 1) → Subgroup G, StrictMono c ∧ c 0 = ⊥ ∧ c (Fin.last (len H)) = H := by
  refine Nat.sSup_mem (s := {n | ∃ c : Fin (n + 1) → Subgroup G, StrictMono c ∧ c 0 = ⊥ ∧ c (Fin.last n) = H}) ?_ ⟨_, fun _ hn => le_log hn⟩
  by_cases h : H = ⊥
  · exact ⟨0, fun _ => ⊥, Fin.strictMono_iff_lt_succ.mpr fun i => i.elim0, rfl, h.symm⟩
  · refine ⟨1, ![⊥, H], Fin.strictMono_iff_lt_succ.mpr fun i => ?_, rfl, rfl⟩
    obtain rfl := Subsingleton.elim i 0
    exact bot_lt_iff_ne_bot.mpr h

theorem len_lt {K H : Subgroup G} (h : K < H) : len K < len H := by
  obtain ⟨c, hc, h0, h1⟩ := len_mem K
  refine le_len (n := len K + 1) ⟨Fin.snoc c H, Fin.strictMono_iff_lt_succ.mpr fun i => ?_, ?_, Fin.snoc_last _ _⟩
  · rw [Fin.snoc_castSucc]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.succ_last, Fin.snoc_last, h1]; exact h
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc]; exact hc (Fin.castSucc_lt_succ)
  · have : (0 : Fin (len K + 1 + 1)) = Fin.castSucc 0 := rfl
    rw [this, Fin.snoc_castSucc, h0]

theorem len_map_le (f : G →* G) (hf : Function.Injective f) (H : Subgroup G) : len H ≤ len (H.map f) := by
  obtain ⟨c, hc, h0, h1⟩ := len_mem H
  exact le_len ⟨fun i => (c i).map f, ((show Monotone (Subgroup.map f) from fun _ _ h => Subgroup.map_mono h).strictMono_of_injective (Subgroup.map_injective hf)).comp hc, by simp [h0], by simp [h1]⟩
end Len

section Main
variable {I : Type} {r : ℕ} {q : I → Fin r → ℝ}

/-- the length grows along the arrows -/
theorem len_arr [Finite I] {H K : Sb q} (a : Arr H K) : len H.1 < len K.1 := by
  have : Finite (combAut q) := inferInstance
  have hi : Function.Injective (MulAut.conj a.1).toMonoidHom := (MulAut.conj a.1).injective
  refine (len_map_le _ hi H.1).trans_lt (len_lt (lt_of_le_of_ne ?_ fun h => ?_))
  · rintro _ ⟨h, hh, rfl⟩; exact a.2.2 h hh
  · have h1 := a.2.1
    rw [← h, Subgroup.card_map_of_injective hi] at h1
    exact lt_irrefl _ h1

/-- **Theorem 10.2 with `dim P_H = d_0 + ℓ(H)`.** -/
theorem marked_small [Finite I] (hr : 4 ≤ r) (hq : IsPolytope q) (h : ∃ ρ : combAut q →* (Ed r ≃ₗᵢ[ℝ] Ed r), Function.Injective ρ) (N : ℕ) :
    (∃ x : ∀ K : Q (fun _ : Sb q => True), Nod N (fun K => len K.1) K.1, ∀ K, Nonempty (Fcs N (fun K => len K.1) K (fun H _ => x H) (x K))) ∧
    ∀ K : Sb q, 1 ≤ len K.1 ∧ r + len K.1 ≤ r + Nat.log 2 (Nat.card K.1) := by
  have : Finite (combAut q) := inferInstance
  have h1 : ∀ K : Sb q, 1 ≤ len K.1 := fun K => (Nat.zero_le _).trans_lt (len_lt (bot_lt_iff_ne_bot.mpr K.2.1))
  exact ⟨nodes N _ (by omega) hq (lift_iso h) (fun K _ => h1 K) fun H K _ _ a => len_arr a, fun K => ⟨h1 K, Nat.add_le_add_left (len_le_log _) _⟩⟩
end Main

section Par
open F1 F16
open MvPolynomial (eval)
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {D : ℕ}
variable {d₁ : ℕ} {I : Type} {q : I → Fin d₁ → ℝ} (s₁ : MILROT.GG cs D ≃* combAut q)

/-- the vectors of `V` that the elements of `K` fix -/
def FS (K : Sb q) : Submodule ℝ (B →₀ ℝ) where
  carrier := {x | ∀ k ∈ K.1, F16.CoxeterSystem.geometricRepresentation cs (s₁.symm k).1 x = x}
  add_mem' hx hy k hk := by rw [map_add, hx k hk, hy k hk]
  zero_mem' k _ := map_zero _
  smul_mem' c x hx k hk := by rw [map_smul, hx k hk]

/-- the codimension of the fixed space -/
def cod (K : Sb q) : ℕ := Fintype.card B - finrank ℝ (FS s₁ K)

theorem FS_eq {K : Sb q} {X : Submodule ℝ (B →₀ ℝ)} (hX : IsFlatX cs X) (h : K.1 = kX s₁ X) : FS s₁ K = X := by
  ext x
  rw [mem_flat cs hX]
  constructor
  · intro hx w hw
    have := hx (s₁ (gw cs D w 1)) (by rw [h, mem_kX, MulEquiv.symm_apply_apply]; exact ⟨hw, rfl⟩)
    rwa [MulEquiv.symm_apply_apply] at this
  · intro hx k hk
    rw [h, mem_kX] at hk
    exact hx _ hk.1

theorem cod_eq {K : Sb q} {X : Submodule ℝ (B →₀ ℝ)} (hX : IsFlatX cs X) (h : K.1 = kX s₁ X) : cod s₁ K = Fintype.card B - finrank ℝ X := by rw [cod, FS_eq s₁ hX h]

/-- an arrow between the subgroups of two intersections of mirrors makes the dimension of the intersection larger -/
theorem arr_dim [Finite I] {H K : Sb q} {X' X : Submodule ℝ (B →₀ ℝ)} (hX' : IsFlatX cs X') (_hX : IsFlatX cs X) (h' : H.1 = kX s₁ X') (h : K.1 = kX s₁ X) (a : Arr H K) : finrank ℝ X < finrank ℝ X' := by
  have : Finite (combAut q) := inferInstance
  let ρ := F16.CoxeterSystem.geometricRepresentation cs
  let u : W := (s₁.symm a.1).1
  have inj : ∀ w, Function.Injective (ρ w) := fun w x y hxy => by
    have h1 := congrArg (ρ w⁻¹) hxy
    rwa [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one] at h1
  have huv : ∀ x, ρ u (ρ u⁻¹ x) = x := fun x => by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hle : X.map (ρ u⁻¹) ≤ X' := by
    rintro _ ⟨x, hx, rfl⟩
    refine (mem_flat cs hX' _).2 fun w hw => inj u ?_
    have h1 : s₁ (gw cs D w 1) ∈ H.1 := by rw [h', mem_kX, MulEquiv.symm_apply_apply]; exact ⟨hw, rfl⟩
    have h2 : a.1 * s₁ (gw cs D w 1) * a.1⁻¹ ∈ kX s₁ X := by rw [← h]; exact a.2.2 _ h1
    rw [mem_kX, map_mul, map_mul, MulEquiv.symm_apply_apply, map_inv] at h2
    have h3 : ρ (u * w * u⁻¹) x = x := h2.1 x hx
    rw [map_mul, map_mul] at h3
    show ρ u (ρ w (ρ u⁻¹ x)) = ρ u (ρ u⁻¹ x)
    rw [huv]; exact h3
  have hfr : finrank ℝ (X.map (ρ u⁻¹)) = finrank ℝ X := (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (ρ u⁻¹) (inj _) X)).symm
  rw [← hfr]
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle fun he => ?_)
  -- otherwise the two subgroups are conjugate
  have hmem : ∀ k ∈ K.1, a.1⁻¹ * k * a.1 ∈ H.1 := fun k hk => by
    rw [h, mem_kX] at hk
    suffices hs : a.1⁻¹ * k * a.1 ∈ kX s₁ X' by rw [← h'] at hs; exact hs
    rw [mem_kX, map_mul, map_mul, map_inv]
    refine ⟨fun y hy => ?_, ?_⟩
    · rw [← he] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      show ρ (u⁻¹ * (s₁.symm k).1 * u) (ρ u⁻¹ x) = ρ u⁻¹ x
      rw [map_mul, map_mul]
      show ρ u⁻¹ (ρ (s₁.symm k).1 (ρ u (ρ u⁻¹ x))) = _
      rw [huv]; exact congrArg _ (hk.1 x hx)
    · show (s₁.symm a.1).2⁻¹ * (s₁.symm k).2 * (s₁.symm a.1).2 = 1
      rw [hk.2, mul_one, inv_mul_cancel]
  refine absurd a.2.1 (not_lt.2 (Nat.card_le_card_of_injective (fun k : K.1 => (⟨a.1⁻¹ * k.1 * a.1, hmem k.1 k.2⟩ : H.1)) fun k k' hk => Subtype.ext ?_))
  exact mul_left_cancel (mul_right_cancel (congrArg Subtype.val hk))

/-- **Corollary 10.3 with `dim P_X = d_0 + codim X`.** -/
theorem parabolic_small {B W : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 2 ≤ m) {d₁ : ℕ} (hd : 4 ≤ d₁) (hdim : DimOK cs d₁)
    {I : Type} [Finite I] {q : I → Fin d₁ → ℝ} (hq : IsPolytope q) (s₁ : MILROT.GG cs (m * χ.order + 2) ≃* combAut q) {Q : MvPolynomial B ℂ} (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (Θ : Cls q ≃ₜ hQ.Lev)
    (hΘ : ∀ (g : MILROT.GG cs (m * χ.order + 2)) (c : Cls q), Θ (s₁ g • c) = g • Θ c) (N : ℕ) :
    ∃ P : ∀ X : Fl cs, ParP Q cs (m * χ.order + 2) N X.1, (∀ X : Fl cs, (P X).dim = d₁ + (Fintype.card B - finrank ℝ X.1)) ∧
      (∀ (X : Fl cs) (b : Bool), ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m b a),
        letI := a; haveI : N3REC.GInv (MILROT.GG cs (m * χ.order + 2)) (MILROT.Kx χ m) := ⟨h.inv⟩
        Nonempty (ContinuousMap.HomotopyEquiv (Cls (P X).v) {y : HXP3T95HT.R (MILROT.Kx χ m) // ∀ w ∈ WX cs X.1, gw cs (m * χ.order + 2) w 1 • y = y})) ∧
      (∀ X : Fl cs, ∃ (e : I → (P X).V) (res : Cls (P X).v → Cls q), IsRes q (P X).v e res ∧ ∀ c, (Θ (res c)).1 = ((P X).Φ c).1) ∧
      ∀ X X' : Fl cs, X.1 < X'.1 → ∃ (e : (P X').V → (P X).V) (res : Cls (P X).v → Cls (P X').v), IsRes (P X').v (P X).v e res ∧ ∀ c, ((P X').Φ (res c)).1 = ((P X).Φ c).1 := by
  classical
  haveI : Nonempty B := hM.1
  have hD : m * χ.order + 2 ≠ 0 := by omega
  haveI : NeZero (m * χ.order + 2) := ⟨hD⟩
  let p : Sb q → Prop := fun K => ∃ X : Fl cs, K.1 = kX s₁ X.1
  have hf0 : ∀ X : Fl cs, finrank ℝ X.1 < Fintype.card B := fun X => by
    have := Submodule.finrank_lt X.2.2.2
    rwa [finrank_finsupp_self] at this
  obtain ⟨x, hx⟩ := nodes N (cod s₁) (p := p) (by omega) hq (fun d hd' => by
    obtain ⟨r, hr, hm⟩ := embed cs (m * χ.order + 2) (d := d) (by rcases hdim with h | ⟨h, h'⟩; exacts [Or.inl (by omega), Or.inr ⟨h, by omega⟩])
    exact ⟨r.comp s₁.symm.toMonoidHom, hr.comp s₁.symm.injective, fun g => hm _⟩)
    (fun K ⟨X, hX⟩ => by rw [cod_eq s₁ X.2.1 hX]; have := hf0 X; omega)
    (fun H K ⟨X', hX'⟩ ⟨X, hX⟩ a => by
      rw [cod_eq s₁ X.2.1 hX, cod_eq s₁ X'.2.1 hX']
      have := arr_dim s₁ X'.2.1 X.2.1 hX' hX a; have := hf0 X; have := hf0 X'; omega)
  let K : Fl cs → Small.Q p := fun X => ⟨⟨kX s₁ X.1, kX_ok Θ hD hΘ X⟩, X, rfl⟩
  -- the point of a class of P_X
  let f : ∀ X : Fl cs, Cls (x (K X)).v → B → ℂ := fun X c => (Θ ((x (K X)).res c)).1
  have hf : ∀ X, Topology.IsEmbedding (f X) := fun X => Topology.IsEmbedding.subtypeVal.comp (Θ.isEmbedding.comp (x (K X)).ce.isEmbedding)
  have hr : ∀ X, Set.range (f X) = QX Q X.1 := fun X => by
    have h1 := (x (K X)).rng
    ext z; constructor
    · rintro ⟨c, rfl⟩
      have h2 : (x (K X)).res c ∈ Set.range (x (K X)).res := ⟨c, rfl⟩
      rw [h1] at h2
      exact ⟨(fix_iff Θ hΘ X.2.1 _).1 h2, (Θ _).2⟩
    · rintro ⟨h2, h3⟩
      have h4 : Θ.symm ⟨z, h3⟩ ∈ Set.range (x (K X)).res := by
        rw [h1]; exact (fix_iff Θ hΘ X.2.1 _).2 (by rw [Θ.apply_symm_apply]; exact h2)
      obtain ⟨c, hc⟩ := h4
      exact ⟨c, by show (Θ ((x (K X)).res c)).1 = z; rw [hc, Θ.apply_symm_apply]⟩
  let Φ : ∀ X : Fl cs, Cls (x (K X)).v ≃ₜ QX Q X.1 := fun X => (hf X).toHomeomorph.trans (Homeomorph.setCongr (hr X))
  have hΦ : ∀ X c, (Φ X c).1 = (Θ ((x (K X)).res c)).1 := fun X c => rfl
  let P : ∀ X : Fl cs, ParP Q cs (m * χ.order + 2) N X.1 := fun X =>
    { dim := d₁ + cod s₁ (K X).1, V := (x (K X)).V, fin := (x (K X)).fin, v := (x (K X)).v, s := (nmE s₁ X.1).trans (x (K X)).s, Φ := Φ X, big := (x (K X)).big, poly := (x (K X)).poly
      eqv := fun u ζ c => by
        rw [hΦ, hΦ]
        have h1 := (x (K X)).eqv (nmE s₁ X.1 (u, ζ)) c
        have h2 : (x (K X)).res (((nmE s₁ X.1).trans (x (K X)).s) (u, ζ) • c) = s₁ (gw cs _ u.1 ζ) • (x (K X)).res c := h1
        rw [h2, hΘ]; rfl }
  refine ⟨P, fun X => congrArg (d₁ + ·) (cod_eq s₁ X.2.1 (K := (K X).1) rfl), fun X b => ?_, fun X => ?_, fun X X' hXX => ?_⟩
  · obtain ⟨-, hall⟩ := PLZ1M.main_thm B W M cs hM χ m hm
    obtain ⟨a, h, h5⟩ := hall Q hQ b
    refine ⟨a, h, ?_⟩
    letI := a
    haveI : N3REC.GInv (MILROT.GG cs (m * χ.order + 2)) (MILROT.Kx χ m) := ⟨h.inv⟩
    have h6 : N3REC.GEquiv (MILROT.GG cs (m * χ.order + 2)) (HXP3T95HT.R (MILROT.Kx χ m)) hQ.Lev := h5
    obtain ⟨u⟩ := h6.symm.fxe (HX cs (m * χ.order + 2) X.1)
    have e1 : ∀ z : B → ℂ, z ∈ QX Q X.1 ↔ ∃ h : eval z Q = 1, (⟨z, h⟩ : hQ.Lev) ∈ N3REC.Fx (HX cs (m * χ.order + 2) X.1) hQ.Lev := fun z => by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, fun g hg => Subtype.ext ((HX_fix cs _ z).2 ((mem_XC cs X.2.1 z).1 h1) g hg)⟩
      · rintro ⟨h2, h1⟩
        exact ⟨(mem_XC cs X.2.1 z).2 ((HX_fix cs (m * χ.order + 2) z).1 fun g hg => congrArg Subtype.val (h1 g hg)), h2⟩
    let E : QX Q X.1 ≃ₜ N3REC.Fx (HX cs (m * χ.order + 2) X.1) hQ.Lev :=
      { toFun := fun z => ⟨⟨z.1, z.2.2⟩, ((e1 z.1).1 z.2).2⟩
        invFun := fun y => ⟨y.1.1, (e1 y.1.1).2 ⟨y.1.2, y.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    have e2 : N3REC.Fx (HX cs (m * χ.order + 2) X.1) (HXP3T95HT.R (MILROT.Kx χ m)) = {y | ∀ w ∈ WX cs X.1, gw cs (m * χ.order + 2) w 1 • y = y} := by
      ext y
      exact ⟨fun h w hw => h _ ((mem_HX cs _).2 ⟨hw, rfl⟩), fun h g hg => by
        obtain ⟨w, ζ⟩ := g
        obtain ⟨h1, h2⟩ := (mem_HX cs _).1 hg
        have h3 : ζ = 1 := h2
        subst h3; exact h w h1⟩
    exact ⟨(((Φ X).trans E).toHomotopyEquiv.trans u).trans (Homeomorph.setCongr e2).toHomotopyEquiv⟩
  · obtain ⟨F⟩ := hx (K X)
    refine ⟨F.e0 1, (x (K X)).res, ?_, fun c => rfl⟩
    have h1 := F.r0 1
    simpa using h1
  · obtain ⟨F⟩ := hx (K X)
    have h1 : WX cs X'.1 < WX cs X.1 := by
      refine lt_of_le_of_ne (fun w hw y hy => hw y (hXX.le hy)) fun h => hXX.ne ?_
      ext y; rw [mem_flat cs X.2.1, mem_flat cs X'.2.1, h]
    have h2 : (K X').1.1 < (K X).1.1 := by
      have h3 : (K X').1.1 ≤ (K X).1.1 := fun k hk => (mem_kX s₁).2 ⟨h1.le ((mem_kX s₁).1 hk).1, ((mem_kX s₁).1 hk).2⟩
      refine lt_of_le_of_ne h3 fun h => h1.not_ge fun w hw => ?_
      have h4 : s₁ (gw cs _ w 1) ∈ (K X).1.1 := (mem_kX s₁).2 (by rw [MulEquiv.symm_apply_apply]; exact ⟨hw, rfl⟩)
      rw [← h] at h4
      have h5 := ((mem_kX s₁).1 h4).1
      rwa [MulEquiv.symm_apply_apply] at h5
    let A : Arr (K X').1 (K X).1 := ⟨1, by
      have h3 : ((K X').1.1 : Set (combAut q)) ⊂ (K X).1.1 := h2
      exact Set.ncard_lt_ncard h3, fun h hh => by simpa using h2.le hh⟩
    refine ⟨F.e (K X') A, F.ρ (K X') A, F.r1 (K X') A, fun c => ?_⟩
    have h3 : (x (K X')).res (F.ρ (K X') A c) = (1 : combAut q)⁻¹ • (x (K X)).res c := F.c1 (K X') A c
    show (Θ ((x (K X')).res (F.ρ (K X') A c))).1 = (Θ ((x (K X)).res c)).1
    rw [h3, inv_one, one_smul]
end Par
end CONN.Small
end
#print axioms CONN.Small.marked_small
#print axioms CONN.Small.parabolic_small
