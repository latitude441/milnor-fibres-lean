/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Example 1.3, first part: the complex of `S_3` at level two is a graph with 24 vertices and 72 edges

From the paper on parking complexes and Milnor fibres of reflection groups. Let `W = S_3` and `m = 2`; then `n = 2`, `h = 3` and `D = 8`. The claim: the complex `CPF^(2)(W)` is a graph with 24 vertices and 72 edges, so its Euler characteristic is `-48`.

HAND PROOF. As `I = {0, 1}` and one index has each colour, a place is an integer `t`; its index is `t` modulo 2. The place `x[r]` is `t + 3r`, and the shift is `t ↦ t + 8`, so there are 8 labels. As `m` is even, `[sh x; y] = [x; y]`, so a vertex is a label and one of the vectors `y` of the orbit `W l_x`; the stabiliser of a
weight has order 2, so each orbit has 3 vectors, and there are `8 · 3 = 24` vertices. Two labels `i ≠ j` in `[0, 8)` are compatible if `⟨d_j, l_i⟩ = 0` for the lift of `j` in the window that ends at `i`. The table of these numbers has 12 pairs, and no three labels are pairwise compatible, and each label has a compatible one. So the clusters
are the 12 pairs. A facet `[C, u]` is a pair of vertices with different labels, so the complex is a graph. The stabiliser in `W` of the two vectors `l_a`, `l_b` of a cluster is trivial, so each cluster gives 6 facets, and there are `12 · 6 = 72` edges. The tables are finite, and `decide` computes them in the kernel. A change of the window by a
multiple of 8 changes `u` by a power of the Coxeter element; for the 8 windows that begin in `[0, 8)` the set of the facets is the same.

FIDELITY. The file has the definition of the complex by places from Section 2.2 of the paper, for `S_3` and `m = 2`, and nothing else: `W` permutes the coordinates of `ℚ³`; the simple roots are `(1,-1,0)` and `(0,1,-1)`, with square 2; the dual basis is `(2,-1,-1)/3` and `(1,1,-2)/3`; `omega3` and `l` are 3 times these vectors, to have
integers, which changes no clause. `F_t`, `d_x`, `l_x`, the shift, the labels, the compatibility, the clusters (maximal sets of pairwise compatible labels), the classes `[x; y]` and the facets `[C, u]` for a window `[s, s + 7]` are those of the text, and the laws of the text for them are proved (`F_zero`, `F_succ`, `br_one`, `sh_vec`). The
colours are `I_0 = {0}`, `I_1 = {1}`; the other colouring is the same after an exchange of the two indices, by the symmetry of the diagram. The faces of the complex are the subsets of the facets; all facets have two elements, so the edges are the facets. No other difference from the paper.

READER VERDICTS

* `complex_graph`: SAME as its part of the printed statement 1.3: 24 vertices, 72 edges, 24 - 72 = -48, for the printed definition by places written out for S_3 and m = 2. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
namespace MilnorFibres.RankTwoComplex

/-- the group `W = S_3` -/
abbrev W : Type := Equiv.Perm (Fin 3)
/-- the vectors of `V = {v ∈ ℚ³ : v_0 + v_1 + v_2 = 0}`, multiplied by 3 -/
abbrev Vec : Type := Fin 3 → ℤ
/-- `W` permutes the coordinates -/
def act (w : W) (v : Vec) : Vec := fun i => v (w⁻¹ i)
/-- the inner product, in the scale of the coroots and three times the weights -/
def dot (v w : Vec) : ℤ := ∑ i, v i * w i
/-- the simple reflections; the colours are `I_0 = {0}` and `I_1 = {1}` -/
def c (t : ℤ) : W := if t % 2 = 0 then Equiv.swap 0 1 else Equiv.swap 1 2
/-- the simple roots -/
def alpha (t : ℤ) : Vec := if t % 2 = 0 then ![1, -1, 0] else ![0, 1, -1]
/-- three times the dual basis -/
def omega3 (t : ℤ) : Vec := if t % 2 = 0 then ![2, -1, -1] else ![1, 1, -2]
/-- the Coxeter element -/
def gam : W := c 0 * c 1
/-- `F_t`, with `F_0 = 1` and `F_{t+1} = F_t c_t` (`F_zero`, `F_succ`) -/
def F (t : ℤ) : W := gam ^ (t / 2) * if t % 2 = 0 then 1 else c 0

theorem F_zero : F 0 = 1 := by decide
theorem F_two (t k : ℤ) : F (t + k * 2) = gam ^ k * F t := by
  unfold F
  rw [show (t + k * 2) / 2 = k + t / 2 by omega, show (t + k * 2) % 2 = t % 2 by omega, zpow_add, mul_assoc]
theorem c_two (t k : ℤ) : c (t + k * 2) = c t := by unfold c; rw [show (t + k * 2) % 2 = t % 2 by omega]
theorem F_succ (t : ℤ) : F (t + 1) = F t * c t := by
  have h : ∀ r : ℤ, 0 ≤ r → r < 2 → F (r + 1) = F r * c r := by
    intro r h0 h1; interval_cases r <;> decide
  obtain ⟨k, r, h0, h1, rfl⟩ : ∃ k r : ℤ, 0 ≤ r ∧ r < 2 ∧ t = r + k * 2 := ⟨t / 2, t % 2, by omega, by omega, by omega⟩
  rw [show r + k * 2 + 1 = (r + 1) + k * 2 by ring, F_two, F_two, c_two, h r h0 h1, mul_assoc]

/-- a place is a pair `(t, i)` with `i ∈ I_t`; here `i` is given by `t`, so a place is an integer -/
local notation "Place" => ℤ
/-- `d_x = F_t α_i` -/
def d (x : Place) : Vec := act (F x) (alpha x)
/-- `l_x = F_t ω_i`, multiplied by 3 -/
def l (x : Place) : Vec := act (F x) (omega3 x)

theorem d_two (t k : ℤ) : d (t + k * 2) = act (gam ^ k) (d t) := by
  have : alpha (t + k * 2) = alpha t := by unfold alpha; rw [show (t + k * 2) % 2 = t % 2 by omega]
  unfold d; rw [this, F_two]; funext i; simp [act]
theorem l_two (t k : ℤ) : l (t + k * 2) = act (gam ^ k) (l t) := by
  have : omega3 (t + k * 2) = omega3 t := by unfold omega3; rw [show (t + k * 2) % 2 = t % 2 by omega]
  unfold l; rw [this, F_two]; funext i; simp [act]
theorem dot_act (w : W) (u v : Vec) : dot (act w u) (act w v) = dot u v :=
  Equiv.sum_comp (w⁻¹ : W) fun i => u i * v i
theorem act_inj (w : W) : Function.Injective (act w) := fun u v h => funext fun i => by simpa [act] using congrFun h (w i)

/-- `x[r] = (t + 3r, i*)`; `h = 3`, and `(-1)^r` is the sign: `d_{x[r]} = (-1)^r d_x`, `l_{x[r]} = (-1)^r l_x` -/
theorem br_one (t : ℤ) : d (t + 3) = -d t ∧ l (t + 3) = -l t := by
  have h : ∀ r : ℤ, 0 ≤ r → r < 2 → d (r + 3) = -d r ∧ l (r + 3) = -l r := by
    intro r h0 h1; interval_cases r <;> decide
  obtain ⟨k, r, h0, h1, rfl⟩ : ∃ k r : ℤ, 0 ≤ r ∧ r < 2 ∧ t = r + k * 2 := ⟨t / 2, t % 2, by omega, by omega, by omega⟩
  rw [show r + k * 2 + 3 = (r + 3) + k * 2 by ring, d_two, d_two, l_two, l_two, (h r h0 h1).1, (h r h0 h1).2]
  exact ⟨rfl, rfl⟩
/-- the shift is the place two times after `x[2]`, that is `t ↦ t + 8`, and `d_{sh x} = γ d_x`, `l_{sh x} = γ l_x` -/
theorem sh_vec (t : ℤ) : d (t + 8) = act gam (d t) ∧ l (t + 8) = act gam (l t) := by
  have h : gam ^ (4 : ℤ) = gam := by decide
  have h1 := d_two t 4; have h2 := l_two t 4
  rw [h] at h1 h2
  exact ⟨h1, h2⟩
theorem sh_dot (x y k : ℤ) : dot (d (y + k * 8)) (l (x + k * 8)) = dot (d y) (l x) := by
  rw [show y + k * 8 = y + (4 * k) * 2 by ring, show x + k * 8 = x + (4 * k) * 2 by ring, d_two, l_two, dot_act]

/-- the `2`-labels: the orbits of the shift -/
def labS : Setoid Place where
  r x x' := ∃ k : ℤ, x' = x + k * 8
  iseqv := ⟨fun x => ⟨0, by ring⟩, fun {x x'} ⟨k, h⟩ => ⟨-k, by rw [h]; ring⟩, fun {x x' x''} ⟨k, h⟩ ⟨k', h'⟩ => ⟨k + k', by rw [h', h]; ring⟩⟩
def Label : Type := Quotient labS
def lab (x : Place) : Label := Quotient.mk labS x
/-- two different labels are compatible if `⟨d_y, l_x⟩ = 0` for lifts `x`, `y` with `0 ≤ t_x - t_y ≤ D - 1 = 7` -/
def Compat (L L' : Label) : Prop := L ≠ L' ∧ ∃ x y : Place, lab x = L ∧ lab y = L' ∧ 0 ≤ x - y ∧ x - y ≤ 7 ∧ dot (d y) (l x) = 0
/-- a `2`-cluster: a maximal set of pairwise compatible labels -/
def IsCluster (C : Set Label) : Prop := C.Pairwise Compat ∧ ∀ C' : Set Label, C'.Pairwise Compat → C ⊆ C' → C' = C

/-- the pairs of a place `x` and a vector `y ∈ W l_x` -/
abbrev Pair : Type := {p : Place × Vec // ∃ u : W, p.2 = act u (l p.1)}
/-- the relation given by `[sh x; (-1)^2 y] = [x; y]` -/
def verS : Setoid Pair where
  r p q := ∃ k : ℤ, q.1.1 = p.1.1 + k * 8 ∧ q.1.2 = p.1.2
  iseqv := ⟨fun p => ⟨0, by ring, rfl⟩, fun {p q} ⟨k, h, h'⟩ => ⟨-k, by rw [h]; ring, h'.symm⟩, fun {p q r} ⟨k, h, h'⟩ ⟨k', g, g'⟩ => ⟨k + k', by rw [g, h]; ring, g'.trans h'⟩⟩
/-- the vertices of `CPF^(2)(S_3)`: the classes `[x; y]` -/
def Vertex : Type := Quotient verS
def mk (p : Pair) : Vertex := Quotient.mk verS p
/-- the facet `[C, u] = {[a; u l_a] : a a lift in [s, s + 7] of a label of C}` -/
def facet (s : ℤ) (C : Set Label) (u : W) : Set Vertex := {v | ∃ a : Place, s ≤ a ∧ a ≤ s + 7 ∧ lab a ∈ C ∧ v = mk ⟨(a, act u (l a)), u, rfl⟩}

/-! ### the finite model: a label is a number modulo 8 -/

/-- the representative of a label in `[0, 8)` -/
def rep : Label → Fin 8 := Quotient.lift (s := labS) (fun x : ℤ => ⟨(x % 8).toNat, by omega⟩) fun x x' ⟨k, h⟩ => Fin.ext (by
  change (x % 8).toNat = (x' % 8).toNat; rw [h, Int.add_mul_emod_self_right])
def ofFin (i : Fin 8) : Label := lab (i : ℕ)
theorem lab_eq {x y : Place} : lab x = lab y ↔ ∃ k : ℤ, y = x + k * 8 := Quotient.eq (r := labS)
theorem rep_of (i : Fin 8) : rep (ofFin i) = i := Fin.ext (by change (((i : ℕ) : ℤ) % 8).toNat = _; omega)
theorem of_rep (L : Label) : ofFin (rep L) = L := by
  induction L using Quotient.inductionOn with
  | _ x => exact lab_eq.2 ⟨x / 8, by change x = (((x % 8).toNat : ℕ) : ℤ) + x / 8 * 8; omega⟩
def labE : Label ≃ Fin 8 := ⟨rep, ofFin, of_rep, rep_of⟩

/-- compatibility of numbers modulo 8 -/
def cmp (i j : Fin 8) : Bool := decide (i ≠ j) && decide (dot (d (((j : ℕ) : ℤ) - if j ≤ i then 0 else 8)) (l ((i : ℕ) : ℤ)) = 0)

theorem compat_iff (i j : Fin 8) : Compat (ofFin i) (ofFin j) ↔ cmp i j = true := by
  have hne : ofFin i ≠ ofFin j ↔ i ≠ j := not_congr labE.symm.injective.eq_iff
  unfold Compat cmp
  rw [hne, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  refine and_congr_right fun hij => ⟨?_, fun h => ⟨((i : ℕ) : ℤ), ((j : ℕ) : ℤ) - if j ≤ i then 0 else 8, rfl, ?_, ?_, ?_, h⟩⟩
  · rintro ⟨x, y, hx, hy, h0, h7, h⟩
    obtain ⟨k, hk⟩ := lab_eq.1 hx.symm
    obtain ⟨k', hk'⟩ := lab_eq.1 hy.symm
    have : y = (((j : ℕ) : ℤ) - if j ≤ i then 0 else 8) + k * 8 := by
      have h1 := i.2; have h2 := j.2
      split_ifs with h3
      · have h3 : (j : ℕ) ≤ i := h3; omega
      · have h3 : ¬ (j : ℕ) ≤ i := h3; omega
    rw [hk, this, sh_dot] at h; exact h
  · split_ifs
    · rw [sub_zero]; rfl
    · exact lab_eq.2 ⟨1, by ring⟩
  · have h1 := i.2; have h2 := j.2
    split_ifs with h3
    · have h3 : (j : ℕ) ≤ i := h3; omega
    · omega
  · have h1 := i.2; have h2 := j.2
    split_ifs with h3
    · omega
    · have h3 : ¬ (j : ℕ) ≤ i := h3; omega

theorem cmp_symm : ∀ i j, cmp i j = cmp j i := by decide
/-- there are no three pairwise compatible labels -/
theorem no_three : ∀ i j k, cmp i j = true → cmp j k = true → cmp i k = false := by decide
theorem has_two : ∀ i, ∃ j, cmp i j = true := by decide
theorem c_symm {L L' : Label} (h : Compat L L') : Compat L' L := by
  rw [← of_rep L, ← of_rep L', compat_iff] at h ⊢; rw [cmp_symm]; exact h

/-- the clusters are the pairs of compatible labels -/
theorem cluster_iff (C : Set Label) : IsCluster C ↔ ∃ L L', Compat L L' ∧ C = {L, L'} := by
  have two : ∀ L, ∃ L', Compat L L' := fun L => by
    obtain ⟨j, hj⟩ := has_two (rep L)
    exact ⟨ofFin j, by rw [← of_rep L, compat_iff]; exact hj⟩
  have three : ∀ {L L' L''}, Compat L L' → Compat L' L'' → ¬ Compat L L'' := fun {L L' L''} h h' h'' => by
    rw [← of_rep L, ← of_rep L', compat_iff] at h
    rw [← of_rep L', ← of_rep L'', compat_iff] at h'
    rw [← of_rep L, ← of_rep L'', compat_iff, no_three _ _ _ h h'] at h''
    exact Bool.false_ne_true h''
  have pw : ∀ {L L'}, Compat L L' → ({L, L'} : Set Label).Pairwise Compat := fun {L L'} h => by
    rintro a (rfl | rfl) b (rfl | rfl) hab
    exacts [absurd rfl hab, h, c_symm h, absurd rfl hab]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨L, hL⟩ : C.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; rintro rfl
      have := h2 {ofFin 0} (Set.pairwise_singleton _ _) (Set.empty_subset _)
      exact Set.singleton_ne_empty _ this
    by_cases h : ∃ L' ∈ C, L' ≠ L
    · obtain ⟨L', hL', hne⟩ := h
      refine ⟨L, L', h1 hL hL' hne.symm, Set.Subset.antisymm (fun a ha => ?_) ?_⟩
      · by_contra hn
        rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
        exact three (h1 hL hL' hne.symm) (h1 hL' ha (Ne.symm hn.2)) (h1 hL ha (Ne.symm hn.1))
      · rintro a (rfl | rfl)
        exacts [hL, hL']
    · push Not at h
      obtain ⟨L', hL'⟩ := two L
      have h3 := h2 _ (pw hL') fun a ha => Or.inl (h a ha)
      exact absurd (h L' (h3 ▸ Or.inr rfl)) (Ne.symm hL'.1)
  · rintro ⟨L, L', h, rfl⟩
    refine ⟨pw h, fun C' h1 h2 => Set.Subset.antisymm (fun a ha => ?_) h2⟩
    by_contra hn
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
    exact three h (h1 (h2 (Or.inr rfl)) ha (Ne.symm hn.2)) (h1 (h2 (Or.inl rfl)) ha (Ne.symm hn.1))

/-! ### the vertices -/

/-- a vertex is given by a number modulo 8 and a vector -/
def enc : Vertex → Fin 8 × Vec := Quotient.lift (s := verS) (fun p => (rep (lab p.1.1), p.1.2)) fun p q ⟨k, h, h'⟩ => Prod.ext
  (congrArg rep (lab_eq.2 ⟨k, h⟩)) h'.symm
theorem enc_mk (p : Pair) : enc (mk p) = (rep (lab p.1.1), p.1.2) := rfl
theorem enc_inj : Function.Injective enc := fun v v' h => by
  induction v using Quotient.inductionOn with
  | _ p => induction v' using Quotient.inductionOn with
    | _ q =>
      have h1 : lab p.1.1 = lab q.1.1 := labE.injective (congrArg Prod.fst h)
      obtain ⟨k, hk⟩ := lab_eq.1 h1
      exact Quotient.sound (s := verS) ⟨k, hk, (congrArg Prod.snd h).symm⟩
theorem l_sh (x k : ℤ) : l (x + k * 8) = act (gam ^ (4 * k)) (l x) := by rw [show x + k * 8 = x + (4 * k) * 2 by ring, l_two]
theorem act_mul (u v : W) (x : Vec) : act u (act v x) = act (u * v) x := by funext i; simp [act]
theorem rep_lab (x : ℤ) : ((rep (lab x) : ℕ) : ℤ) = x % 8 := by change (((x % 8).toNat : ℕ) : ℤ) = _; omega

/-- all vertices in the finite model -/
def vF : Finset (Fin 8 × Vec) := Finset.univ.image fun p : Fin 8 × W => (p.1, act p.2 (l ((p.1 : ℕ) : ℤ)))
theorem vF_card : vF.card = 24 := by decide +kernel
theorem enc_range : Set.range enc = vF := by
  ext ⟨i, y⟩
  simp only [vF, Set.mem_range, Finset.coe_image, Finset.coe_univ, Set.image_univ, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨v, hv⟩
    induction v using Quotient.inductionOn with
    | _ p =>
      obtain ⟨⟨x, z⟩, u, hu⟩ := p
      have h1 : rep (lab x) = i := congrArg Prod.fst hv
      have h2 : z = y := congrArg Prod.snd hv
      change z = act u (l x) at hu
      refine ⟨i, u * gam ^ (4 * (x / 8)), rfl, ?_⟩
      have h3 : x = ((i : ℕ) : ℤ) + (x / 8) * 8 := by rw [← h1, rep_lab]; omega
      rw [← h2, hu, ← act_mul, ← l_sh, ← h3]
  · rintro ⟨j, u, rfl, rfl⟩
    exact ⟨mk ⟨(((j : ℕ) : ℤ), act u (l ((j : ℕ) : ℤ))), u, rfl⟩, Prod.ext (rep_of j) rfl⟩

theorem vF_eq : vF = Finset.univ.image fun p : Fin 8 × W => (p.1, act p.2 (l ((p.1 : ℕ) : ℤ))) := rfl
attribute [irreducible] vF

/-! ### the facets -/

/-- the lift of the label `i` in the window `[s, s + 7]`, `0 ≤ s < 8` -/
def lift (s i : Fin 8) : ℤ := if s ≤ i then ((i : ℕ) : ℤ) else ((i : ℕ) : ℤ) + 8
def facF (s i j : Fin 8) (u : W) : Finset (Fin 8 × Vec) := {(i, act u (l (lift s i))), (j, act u (l (lift s j)))}
def FacF (s : Fin 8) : Finset (Finset (Fin 8 × Vec)) := (Finset.univ.filter fun p : (Fin 8 × Fin 8) × W => cmp p.1.1 p.1.2 = true).image fun p => facF s p.1.1 p.1.2 p.2
theorem FacF_all : ∀ s, FacF s = FacF 0 := by decide +kernel
theorem FacF_card : (FacF 0).card = 72 := by decide +kernel

theorem facF_two : ∀ f ∈ FacF 0, f.card = 2 := by decide +kernel
theorem facF_cov : ∀ v ∈ (Finset.univ.image fun p : Fin 8 × W => (p.1, act p.2 (l ((p.1 : ℕ) : ℤ)))), ∃ f ∈ FacF 0, v ∈ f := by decide +kernel
theorem mem_FacF {s : Fin 8} {f : Finset (Fin 8 × Vec)} : f ∈ FacF s ↔ ∃ i j u, cmp i j = true ∧ facF s i j u = f := by
  unfold FacF
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
attribute [irreducible] FacF

theorem facet_enc (s : ℤ) (i j : Fin 8) (u : W) :
    enc '' facet s {ofFin i, ofFin j} u = (facF ⟨(s % 8).toNat, by omega⟩ i j (u * gam ^ (4 * (s / 8))) : Set (Fin 8 × Vec)) := by
  have hl : ∀ i : Fin 8, s ≤ lift ⟨(s % 8).toNat, by omega⟩ i + s / 8 * 8 ∧ lift ⟨(s % 8).toNat, by omega⟩ i + s / 8 * 8 ≤ s + 7 ∧ lab (lift ⟨(s % 8).toNat, by omega⟩ i + s / 8 * 8) = ofFin i := fun i => by
    have h1 := i.2
    unfold lift
    split_ifs with h
    · have h : (s % 8).toNat ≤ (i : ℕ) := h
      exact ⟨by omega, by omega, lab_eq.2 ⟨-(s / 8), by ring⟩⟩
    · have h : ¬ (s % 8).toNat ≤ (i : ℕ) := h
      exact ⟨by omega, by omega, lab_eq.2 ⟨-(s / 8) - 1, by ring⟩⟩
  have hu : ∀ (i : Fin 8) (a : ℤ), s ≤ a → a ≤ s + 7 → lab a = ofFin i → a = lift ⟨(s % 8).toNat, by omega⟩ i + s / 8 * 8 := fun i a h1 h2 h3 => by
    obtain ⟨k, hk⟩ := lab_eq.1 (h3.trans (hl i).2.2.symm)
    have := hl i
    omega
  have hv : ∀ i : Fin 8, act u (l (lift ⟨(s % 8).toNat, by omega⟩ i + s / 8 * 8)) = act (u * gam ^ (4 * (s / 8))) (l (lift ⟨(s % 8).toNat, by omega⟩ i)) := fun i => by rw [l_sh, act_mul]
  ext p
  simp only [facF, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨a, h1, h2, h3, rfl⟩, rfl⟩
    rcases h3 with h3 | h3
    · left; rw [enc_mk]; exact Prod.ext ((congrArg rep h3).trans (rep_of i)) (by rw [← hv, ← hu i a h1 h2 h3])
    · right; rw [enc_mk]; exact Prod.ext ((congrArg rep h3).trans (rep_of j)) (by rw [← hv, ← hu j a h1 h2 h3])
  · rintro (rfl | rfl)
    · exact ⟨_, ⟨_, (hl i).1, (hl i).2.1, Or.inl (hl i).2.2, rfl⟩, Prod.ext ((congrArg rep (hl i).2.2).trans (rep_of i)) (hv i)⟩
    · exact ⟨_, ⟨_, (hl j).1, (hl j).2.1, Or.inr (hl j).2.2, rfl⟩, Prod.ext ((congrArg rep (hl j).2.2).trans (rep_of j)) (hv j)⟩

/-- the facets of `CPF^(2)(S_3)`, for the window that begins at `s` -/
def Facets (s : ℤ) : Set (Set Vertex) := {A | ∃ C u, IsCluster C ∧ A = facet s C u}

theorem facets_enc (s : ℤ) : (fun A => enc '' A) '' Facets s = (fun f : Finset (Fin 8 × Vec) => (f : Set (Fin 8 × Vec))) '' (FacF 0 : Set (Finset (Fin 8 × Vec))) := by
  rw [← FacF_all ⟨(s % 8).toNat, by omega⟩]
  ext A
  constructor
  · rintro ⟨_, ⟨C, u, hC, rfl⟩, rfl⟩
    obtain ⟨L, L', h, rfl⟩ := (cluster_iff C).1 hC
    rw [← of_rep L, ← of_rep L'] at h ⊢
    exact ⟨_, Finset.mem_coe.2 (mem_FacF.2 ⟨rep L, rep L', _, (compat_iff _ _).1 h, rfl⟩), (facet_enc s _ _ u).symm⟩
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨i, j, u, h1, rfl⟩ := mem_FacF.1 (Finset.mem_coe.1 hf)
    refine ⟨_, ⟨{ofFin i, ofFin j}, u * (gam ^ (4 * (s / 8)))⁻¹, (cluster_iff _).2 ⟨_, _, (compat_iff _ _).2 h1, rfl⟩, rfl⟩, ?_⟩
    change enc '' _ = _
    rw [facet_enc, inv_mul_cancel_right]

/-- **Example 1.3**, the complex `CPF^(2)(S_3)`: a graph with 24 vertices and 72 edges, of Euler characteristic `-48` -/
theorem complex_graph :
    -- `D = 2·3 + 2`; there are `24` vertices
    Nat.card Vertex = 24 ∧
    -- the set of the facets does not depend on the window; there are `72`, each is an edge, and each vertex is on an edge
    (∀ s, Facets s = Facets 0) ∧ (Facets 0).ncard = 72 ∧ (∀ A ∈ Facets 0, A.ncard = 2) ∧ (∀ v : Vertex, ∃ A ∈ Facets 0, v ∈ A) ∧
    (Nat.card Vertex : ℤ) - (Facets 0).ncard = -48 := by
  have hi : Function.Injective fun A : Set Vertex => enc '' A := Set.image_injective.2 enc_inj
  have hc : Function.Injective fun f : Finset (Fin 8 × Vec) => (f : Set (Fin 8 × Vec)) := Finset.coe_injective
  have h1 : Nat.card Vertex = 24 := by
    rw [Nat.card_congr (Equiv.ofInjective enc enc_inj), enc_range, Nat.card_coe_set_eq, Set.ncard_coe_finset, vF_card]
  have h2 : (Facets 0).ncard = 72 := by
    rw [← Set.ncard_image_of_injective _ hi, facets_enc, Set.ncard_image_of_injective _ hc, Set.ncard_coe_finset, FacF_card]
  refine ⟨h1, fun s => hi.image_injective ((facets_enc s).trans (facets_enc 0).symm), h2, fun A hA => ?_, fun v => ?_, by rw [h1, h2]; norm_num⟩
  · obtain ⟨f, hf, e⟩ : enc '' A ∈ (fun f : Finset (Fin 8 × Vec) => (f : Set (Fin 8 × Vec))) '' (FacF 0 : Set (Finset (Fin 8 × Vec))) := by
      rw [← facets_enc 0]; exact ⟨A, hA, rfl⟩
    rw [← Set.ncard_image_of_injective _ enc_inj, ← e, Set.ncard_coe_finset]
    exact facF_two f hf
  · have hv : enc v ∈ vF := by have : enc v ∈ Set.range enc := ⟨v, rfl⟩; rwa [enc_range] at this
    obtain ⟨f, hf, h⟩ := facF_cov _ (vF_eq ▸ hv)
    obtain ⟨A, hA, e⟩ : (f : Set (Fin 8 × Vec)) ∈ (fun A => enc '' A) '' Facets 0 := by rw [facets_enc]; exact ⟨f, hf, rfl⟩
    refine ⟨A, hA, ?_⟩
    have h3 : enc v ∈ enc '' A := by rw [show enc '' A = _ from e]; exact h
    exact (enc_inj.mem_set_image).1 h3
end MilnorFibres.RankTwoComplex
#print axioms MilnorFibres.RankTwoComplex.complex_graph
