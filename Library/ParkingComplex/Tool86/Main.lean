/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic

@[expose] public section

/-!
# Parabolic double cosets are convex in the Bruhat order

HAND PROOF. For a subset `J` of the generators let `x^J` be an element of `x W_J` with no right
descent in `J`. The named hypotheses are: the Bruhat order is kept by inversion; `x ↦ x^J` is
monotone; and a double coset `W_I x W_J` has only one element with no left descent in `I` and no
right descent in `J`.

(1) `projR_spec`: `x^J` exists: an element of `x W_J` of least length has no right descent in `J`.

(2) `bruhatLE_antisymm`: if `x ≤ y` and `y ≤ x`, the lengths are equal, so the subword is the whole
word and `x = y`.

(3) `noRightDescent_simple_mul`: if `z` has no right descent in `J` and `s z` is shorter than `z`,
then `s z` has no right descent in `J`. Else `s z s'` has the length `l(z) - 2` and `z s'` the
length `l(z) + 1`, but these two elements differ by one letter. By induction on the length one can
remove all left descents in `I` of an element without right descent in `J`, and there is still no
right descent in `J` (`hx86_strip`).

(4) `hx86_mu_spec`: let `μ(z)` be the element that we get from `z^J` by the projection on the left
side for `I`. It is in `W_I z W_J` and has no left descent in `I`. By the uniqueness with the empty
set on the right it is the element of (3), so it has no right descent in `J`. The map `μ` is
monotone (`hx86_mu_mono`).

(5) `dcoset_convex`: let `a, b` be in `W_I x W_J` and `a ≤ y ≤ b`. By the uniqueness `μ(a) = μ(b)`.
So `μ(a) ≤ μ(y) ≤ μ(a)`, and `μ(y) = μ(a)` by (2). So `y` is in the same double coset.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXT86

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Bruhat

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def bruhatLE (cs : CoxeterSystem M W) (x y : W) : Prop :=
  ∃ ws ws' : List B, cs.IsReduced ws ∧ cs.wordProd ws = y ∧ ws'.Sublist ws ∧ cs.wordProd ws' = x

/-- (`W^J`): `z` has no right descent in `J`. -/
def NoRightDescent (cs : CoxeterSystem M W) (J : Set B) (z : W) : Prop :=
  ∀ s ∈ J, cs.length z < cs.length (z * cs.simple s)

/-- (`^I W`): `z` has no left descent in `I`. -/
def NoLeftDescent (cs : CoxeterSystem M W) (I : Set B) (z : W) : Prop :=
  ∀ s ∈ I, cs.length z < cs.length (cs.simple s * z)

/-- (`x^J`, the least element of `x W_J`): an element of `x W_J` with no right descent in `J`, chosen by
`Classical.epsilon` (one exists: strip right descents in `J`; it is unique, Bjorner-Brenti Prop 2.4.4). -/
noncomputable def projR (cs : CoxeterSystem M W) (J : Set B) (x : W) : W :=
  Classical.epsilon (fun z : W => (∃ v ∈ parabolic cs J, x = z * v) ∧ NoRightDescent cs J z)

/-- `y` lies in the parabolic double coset `W_I x W_J`. -/
def InDCoset (cs : CoxeterSystem M W) (I J : Set B) (x y : W) : Prop :=
  ∃ u ∈ parabolic cs I, ∃ v ∈ parabolic cs J, y = u * x * v

end Bruhat

section NamedInputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def BruhatInv (cs : CoxeterSystem M W) : Prop :=
  ∀ x y : W, bruhatLE cs x y → bruhatLE cs x⁻¹ y⁻¹

def ProjMono (cs : CoxeterSystem M W) : Prop :=
  ∀ (J : Set B) (x y : W), bruhatLE cs x y → bruhatLE cs (projR cs J x) (projR cs J y)

def DCosetMinUnique (cs : CoxeterSystem M W) : Prop :=
  ∀ (I J : Set B) (z z' : W), NoLeftDescent cs I z → NoRightDescent cs J z → NoLeftDescent cs I z' →
    NoRightDescent cs J z' → InDCoset cs I J z z' → z = z'

end NamedInputs

section Convex

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- THE PROJECTION EXISTS (`x^J`): `projR cs J x` lies in `x W_J` and has no right descent in `J`.  Hand
proof: some `z ∈ x W_J` has no right descent in `J` (take `z ∈ x W_J` of least length: if `l(z s) < l(z)` with
`s ∈ J`, then `z s ∈ x W_J` is shorter; `parabolic` is a subgroup containing `cs.simple s`); then
`Classical.epsilon_spec`. -/
theorem projR_spec (cs : CoxeterSystem M W) (J : Set B) (x : W) :
    (∃ v ∈ parabolic cs J, x = projR cs J x * v) ∧ NoRightDescent cs J (projR cs J x) := by
  classical
  have hex : ∃ z : W, (∃ v ∈ parabolic cs J, x = z * v) ∧ NoRightDescent cs J z := by
    have hS : ∃ n, ∃ z : W, (∃ v ∈ parabolic cs J, x = z * v) ∧ cs.length z = n :=
      ⟨cs.length x, x, ⟨1, (parabolic cs J).one_mem, (mul_one x).symm⟩, rfl⟩
    obtain ⟨z, ⟨v, hv, hxz⟩, hzn⟩ := Nat.find_spec hS
    refine ⟨z, ⟨v, hv, hxz⟩, ?_⟩
    intro s hs
    rcases cs.length_mul_simple z s with h | h
    · omega
    · exfalso
      have hmem : cs.simple s ∈ parabolic cs J := Subgroup.subset_closure ⟨s, hs, rfl⟩
      have hle := Nat.find_min' hS ⟨z * cs.simple s, ⟨cs.simple s * v,
        (parabolic cs J).mul_mem hmem hv, by
          rw [hxz, mul_assoc, ← mul_assoc (cs.simple s), cs.simple_mul_simple_self, one_mul]⟩, rfl⟩
      omega
  exact Classical.epsilon_spec hex

/-- THE BRUHAT ORDER IS ANTISYMMETRIC.  Hand proof: `x ≤ y` gives `l(x) ≤ |ws'| ≤ |ws| = l(y)`
(`CoxeterSystem.length_wordProd_le`, `List.Sublist.length_le`, `ws` reduced); with `y ≤ x` all are equal, so
`ws' = ws` (`List.Sublist.eq_of_length`) and `x = y`. -/
theorem bruhatLE_antisymm (cs : CoxeterSystem M W) {x y : W} (hxy : bruhatLE cs x y) (hyx : bruhatLE cs y x) :
    x = y := by
  obtain ⟨ws, ws', hred, hy, hsub, hx⟩ := hxy
  obtain ⟨vs, vs', hred2, hx2, hsub2, hy2⟩ := hyx
  have e1 : cs.length (cs.wordProd ws) = ws.length := hred
  have e2 : cs.length (cs.wordProd vs) = vs.length := hred2
  have l1 := cs.length_wordProd_le ws'
  have l2 := cs.length_wordProd_le vs'
  have s1 := hsub.length_le
  have s2 := hsub2.length_le
  rw [hy] at e1
  rw [hx] at l1
  rw [hx2] at e2
  rw [hy2] at l2
  have heq : ws' = ws := hsub.eq_of_length (by omega)
  rw [← hx, ← hy, heq]

/-- THE ONE-LETTER LEMMA: stripping a left descent keeps `W^J`.  If `z` has no right descent in `J` and
`l(s z) < l(z)`, then `s z` has no right descent in `J`.  Hand proof: otherwise `l(s z s') < l(s z)` for some
`s' ∈ J`, so `l(s z s') = l(z) - 2` while `l(z s') = l(z) + 1`; but `s z s'` and `z s'` differ by one letter
(`CoxeterSystem.length_simple_mul`), so their lengths differ by one: impossible. -/
theorem noRightDescent_simple_mul (cs : CoxeterSystem M W) (J : Set B) {z : W} (s : B)
    (hz : NoRightDescent cs J z) (hs : cs.length (cs.simple s * z) < cs.length z) :
    NoRightDescent cs J (cs.simple s * z) := by
  intro s' hs'
  have h1 := hz s' hs'
  rcases cs.length_simple_mul z s with h | h
  · omega
  rcases cs.length_mul_simple z s' with h2 | h2
  · rcases cs.length_mul_simple (cs.simple s * z) s' with h3 | h3
    · omega
    · rcases cs.length_simple_mul (z * cs.simple s') s with h4 | h4 <;>
        (rw [← mul_assoc] at h4; omega)
  · omega

theorem hx86_simple_mem (cs : CoxeterSystem M W) {J : Set B} {s : B} (hs : s ∈ J) :
    cs.simple s ∈ parabolic cs J :=
  Subgroup.subset_closure ⟨s, hs, rfl⟩

theorem hx86_dcoset_symm (cs : CoxeterSystem M W) {I J : Set B} {x y : W} (h : InDCoset cs I J x y) :
    InDCoset cs I J y x := by
  obtain ⟨u, hu, v, hv, rfl⟩ := h
  exact ⟨u⁻¹, inv_mem hu, v⁻¹, inv_mem hv, by group⟩

theorem hx86_dcoset_trans (cs : CoxeterSystem M W) {I J : Set B} {x y z : W} (h1 : InDCoset cs I J x y)
    (h2 : InDCoset cs I J y z) : InDCoset cs I J x z := by
  obtain ⟨u, hu, v, hv, rfl⟩ := h1
  obtain ⟨u', hu', v', hv', rfl⟩ := h2
  exact ⟨u' * u, mul_mem hu' hu, v * v', mul_mem hv hv', by group⟩

theorem hx86_strip (cs : CoxeterSystem M W) (I J : Set B) :
    ∀ (n : ℕ) (w : W), cs.length w = n → NoRightDescent cs J w →
      ∃ w', (∃ u ∈ parabolic cs I, w' = u * w) ∧ NoLeftDescent cs I w' ∧ NoRightDescent cs J w' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hwn hw
    by_cases hL : NoLeftDescent cs I w
    · exact ⟨w, ⟨1, one_mem _, (one_mul w).symm⟩, hL, hw⟩
    · simp only [NoLeftDescent, not_forall] at hL
      obtain ⟨s, hs, hlt⟩ := hL
      have hdesc : cs.length (cs.simple s * w) < cs.length w := by
        rcases cs.length_simple_mul w s with h | h <;> omega
      obtain ⟨w', ⟨u, hu, hw'⟩, h1, h2⟩ :=
        ih _ (by omega) _ rfl (noRightDescent_simple_mul cs J s hw hdesc)
      exact ⟨w', ⟨u * cs.simple s, mul_mem hu (hx86_simple_mem cs hs), by rw [hw', mul_assoc]⟩, h1, h2⟩

theorem hx86_mu_spec (cs : CoxeterSystem M W) (hUniq : DCosetMinUnique cs) (I J : Set B) (z : W) :
    InDCoset cs I J z ((projR cs I ((projR cs J z)⁻¹))⁻¹) ∧
    NoLeftDescent cs I ((projR cs I ((projR cs J z)⁻¹))⁻¹) ∧
    NoRightDescent cs J ((projR cs I ((projR cs J z)⁻¹))⁻¹) := by
  obtain ⟨v, hv, hz⟩ := (projR_spec cs J z).1
  have hwJ := (projR_spec cs J z).2
  generalize projR cs J z = w at hz hwJ ⊢
  obtain ⟨u, hu, hwi⟩ := (projR_spec cs I w⁻¹).1
  have hpI := (projR_spec cs I w⁻¹).2
  generalize projR cs I w⁻¹ = p at hwi hpI ⊢
  have hp : p = w⁻¹ * u⁻¹ := by rw [hwi]; group
  have hmuw : p⁻¹ = u * w := by rw [hp]; group
  have hL : NoLeftDescent cs I p⁻¹ := by
    intro s hs
    have h := hpI s hs
    rw [cs.length_inv, ← cs.length_inv (cs.simple s * p⁻¹), mul_inv_rev, inv_inv, cs.inv_simple]
    exact h
  obtain ⟨w', ⟨u', hu', hw'⟩, hL', hR'⟩ := hx86_strip cs I J _ w rfl hwJ
  have heq : w' = p⁻¹ := hUniq I ∅ w' p⁻¹ hL' (fun s hs => by simp at hs) hL (fun s hs => by simp at hs)
    ⟨u * u'⁻¹, mul_mem hu (inv_mem hu'), 1, one_mem _, by rw [hmuw, hw']; group⟩
  refine ⟨⟨u, hu, v⁻¹, inv_mem hv, ?_⟩, hL, heq ▸ hR'⟩
  rw [hmuw, hz]; group

theorem hx86_mu_mono (cs : CoxeterSystem M W) (hInv : BruhatInv cs) (hMono : ProjMono cs) (I J : Set B)
    {x y : W} (h : bruhatLE cs x y) :
    bruhatLE cs ((projR cs I ((projR cs J x)⁻¹))⁻¹) ((projR cs I ((projR cs J y)⁻¹))⁻¹) :=
  hInv _ _ (hMono I _ _ (hInv _ _ (hMono J _ _ h)))

/-- STEP 2, LEMMA CONVEX: parabolic double cosets are convex in the Bruhat order.  If `a, b ∈ W_I x W_J` and
`a ≤ y ≤ b` then `y ∈ W_I x W_J`.  Hand proof: put `μ(z) := (projR cs I ((projR cs J z)⁻¹))⁻¹` (`^I(z^J)`: strip the
right descents in `J`, then the left descents in `I`).  `μ` is monotone (N2d, N2b, N2d, N2b).  `μ(z)` has no left
descent in `I` (`projR_spec`) and no right descent in `J`: the element of `W_I z^J` without left descent in `I`
obtained by stripping left descents one at a time keeps `W^J` (`noRightDescent_simple_mul`, induction on length),
and it equals `μ(z)` by N2e with `J := ∅` (`parabolic cs ∅` is trivial).  `μ(z) ∈ W_I z W_J`.  So `μ(a)`, `μ(b)` are
elements of `^I W ∩ W^J` in the double coset of `x`: by N2e, `μ(a) = μ(b) =: m`; monotonicity gives
`m ≤ μ(y) ≤ m`, so `μ(y) = m` (`bruhatLE_antisymm`) and `y ∈ W_I m W_J = W_I x W_J`.  (No finiteness is used.) -/
theorem dcoset_convex (cs : CoxeterSystem M W) (hInv : BruhatInv cs) (hMono : ProjMono cs)
    (hUniq : DCosetMinUnique cs) (I J : Set B) {x a b y : W} (ha : InDCoset cs I J x a) (hb : InDCoset cs I J x b)
    (hay : bruhatLE cs a y) (hyb : bruhatLE cs y b) :
    InDCoset cs I J x y := by
  have hA := hx86_mu_spec cs hUniq I J a
  have hB := hx86_mu_spec cs hUniq I J b
  have hY := hx86_mu_spec cs hUniq I J y
  have hab := hUniq I J _ _ hA.2.1 hA.2.2 hB.2.1 hB.2.2
    (hx86_dcoset_trans cs (hx86_dcoset_symm cs hA.1)
      (hx86_dcoset_trans cs (hx86_dcoset_symm cs ha) (hx86_dcoset_trans cs hb hB.1)))
  have hy1 := hx86_mu_mono cs hInv hMono I J hay
  have hy2 := hx86_mu_mono cs hInv hMono I J hyb
  rw [← hab] at hy2
  have hyeq := bruhatLE_antisymm cs hy1 hy2
  refine hx86_dcoset_trans cs ha (hx86_dcoset_trans cs hA.1 ?_)
  rw [hyeq]
  exact hx86_dcoset_symm cs hY.1

end Convex

end HXT86
