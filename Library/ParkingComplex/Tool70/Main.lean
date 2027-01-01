/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step72.Rot
public import Library.ParkingComplex.Step48.XApi
public import Library.ParkingComplex.Step73.Bridge

@[expose] public section

/-!
# How the two reflections act on the decoration and on the distance

HAND PROOF. A decoration `k` gives each almost positive root an element of `ℤ/2(h + 2)`, with a rule
for the rotation `R` and one for the reflection `S`: the value changes by the half turn `h + 2`
exactly when the vector of the vertex changes its sign.

(1) `tmapS_one`, `tmapSR_one`: on vertices the map `S` keeps the vector for the negative simple
roots of the first colour and changes its sign for all other roots; `SR` does the same with the
second colour.

(2) `k_sphi`: a vector `x_a` is not `0`, so it is different from `-x_a`, and (1) decides which case
of the rule for `S` occurs: `k(S a) = -k(a)`, plus `h + 2` if the sign changes. `k_srphi`: the same
for `S R`, from the two rules together: `k(S R b) = -k(b) - 2`, plus `h + 2` if the sign changes.
The proof is by the cases of the two signs.

(3) The distance is `|dk| = min(z, 2(h + 2) - z)` for the residue `z` of `k(b) + 1 - k(a)`. It does
not change for `-z`, and it becomes `h + 2 - |dk|` for `z + (h + 2)`. With (2) this gives
`absDk_tmap`: the distance of the image pair is `|dk|` if both signs or no sign change, and `h + 2 -
|dk|` if exactly one changes.

(4) `absDk_flip_range`: by hypothesis `|dk|` is the absolute value of (level of `b`) + 1 - (level of
`a`). If exactly one of "`a` has level `0`" and "`b` has level `h + 1`" is true, then the number is
between `1` and `h + 1`. `absDk_even_iff`: it is even exactly if the two levels have different
parities.

(5) `eq_of_smul_omega`: if `g ω_i = t ω_j` with `t > 0`, both vectors are in the closed chamber,
which meets each orbit once, so they are equal and `i = j`. `colour_label`: the vector of a vertex
over a root of even level is, by hypothesis, a positive multiple of a translate of some `ω_j` with
`j` of the first colour, and of the second colour for an odd level. So `g y = t ω_i` gives `i = j`,
and the colour of `i` is the parity of the level.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXT70

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Decoration

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

def Twist {n : ℕ} (m : ℕ) (y' y : B →₀ ℝ) (k' k : ZMod n) : Prop :=
  (y' = y ∧ k' = k) ∨ (y' = -y ∧ k' = k + (m : ZMod n))

def IsDecoration [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  (∀ i, χ.colour i = false → k (-simpleRoot i) = 0) ∧
    (∀ j, χ.colour j = true → k (simpleRoot j) = 1) ∧
    (∀ a ∈ aPos cs, Twist (χ.order + 2) (Rx χ ⟨a, xv χ a⟩).pt (xv χ a) (k (Rphi χ a)) (k a + 2)) ∧
    ∀ a ∈ aPos cs, Twist (χ.order + 2) (Sx χ ⟨a, xv χ a⟩).pt (xv χ a) (k (Sphi χ a)) (-k a)

end Decoration

structure XiVtx (B : Type) where
  /-- `false` = the copy `X+`, `true` = the copy `X-`. -/
  half : Bool
  /-- The vertex of `CPF(W)`. -/
  vtx : CPFVtx B

@[instance_reducible]
noncomputable def XiVtx.linearOrder (B : Type) : LinearOrder (XiVtx B) :=
  IsWellOrder.linearOrder WellOrderingRel

attribute [local instance] XiVtx.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def absDk [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (v w : CPFVtx B) : ℕ :=
  min (k w.root + 1 - k v.root).val (2 * (χ.order + 2) - (k w.root + 1 - k v.root).val)

end Xi

section Witness

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
noncomputable def levIdx [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : ℕ :=
  if h : ∃ i, i ≤ χ.order + 1 ∧ a ∈ lev χ i then Nat.find h else 0

end Witness

section Theorems

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
theorem tmapS_one [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {v : CPFVtx B}
    (hv : v ∈ verts (cpf cs χ)) :
    Tmap χ Refl.S 1 v =
      ⟨Sphi χ v.root, if ∃ i, χ.colour i = false ∧ v.root = -simpleRoot i then v.pt else -v.pt⟩ := by
  have hact : act cs 1 v = v := by
    cases v
    simp only [act, Glue.geometricRepresentation_one_apply]
  simpa only [Tmap, Fx, hact] using F44.sx_eq cs χ v hv

open Classical in
theorem tmapSR_one [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    {w : CPFVtx B} (hw : w ∈ verts (cpf cs χ)) :
    Tmap χ Refl.SR 1 w =
      ⟨Sphi χ (Rphi χ w.root), if ∃ j, χ.colour j = true ∧ w.root = -simpleRoot j then w.pt else -w.pt⟩ := by
  have hact : act cs 1 w = w := by
    cases w
    simp only [act, Glue.geometricRepresentation_one_apply]
  simpa only [Tmap, Fx, hact] using (F44.rx_eq cs χ (F72.Rot.levelsL1_of cs hirr χ) w hw).2

lemma base_vertex [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : (⟨a, xv χ a⟩ : CPFVtx B) ∈ verts (cpf cs χ) := by
  simpa only [Glue.geometricRepresentation_one_apply] using F44.Vert.mk_mem_verts cs χ ha 1

lemma xv_ne_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : xv χ a ≠ -xv χ a := by
  intro hh
  have hz : xv χ a = 0 := neg_eq_self.mp hh.symm
  have hs := F48.XApi.xv_spec cs χ a
  rw [hz, map_zero, sub_self] at hs
  exact Glue.root_ne_zero cs (F44.Vert.mem_roots_of_mem_aPos cs ha) hs.symm

lemma half_neg (N : ℕ) : -(N : ZMod (2 * N)) = (N : ZMod (2 * N)) := by
  have hh : (N : ZMod (2 * N)) + N = 0 := by
    rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  exact neg_eq_iff_add_eq_zero.mpr hh

open Classical in
/-- RULE (S) SOLVED (ANY decoration): `k(S a) = -k(a) + (h + 2) σ`, `σ = [a ∉ -Π_w]`. -/
theorem k_sphi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    k (Sphi χ a) = -k a +
      (if ∃ i, χ.colour i = false ∧ a = -simpleRoot i then 0
        else ((χ.order + 2 : ℕ) : ZMod (2 * (χ.order + 2)))) := by
  classical
  have htw := hk.2.2.2 a ha
  have hs := congrArg CPFVtx.pt (F44.sx_eq cs χ _ (base_vertex cs χ ha))
  change (Sx χ ⟨a, xv χ a⟩).pt =
    (if ∃ i, χ.colour i = false ∧ a = -simpleRoot i then xv χ a else -xv χ a) at hs
  rw [Twist, hs] at htw
  have hn := xv_ne_neg cs χ ha
  by_cases hneg : ∃ i, χ.colour i = false ∧ a = -simpleRoot i
  · simp only [if_pos hneg, add_zero] at htw ⊢
    exact htw.elim (fun h => h.2) (fun h => (hn h.1).elim)
  · simp only [if_neg hneg] at htw ⊢
    exact htw.elim (fun h => (hn h.1.symm).elim) (fun h => h.2)

open Classical in
/-- RULES (R) AND (S) COMBINED (ANY decoration): `k(S R b) = -k(b) - 2 + (h + 2) σ'`,
`σ' = [b ∉ -Π_b]`. -/
theorem k_srphi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {b : B →₀ ℝ} (hb : b ∈ aPos cs) :
    k (Sphi χ (Rphi χ b)) = -k b - 2 +
      (if ∃ j, χ.colour j = true ∧ b = -simpleRoot j then 0
        else ((χ.order + 2 : ℕ) : ZMod (2 * (χ.order + 2)))) := by
  classical
  have hRb : Rphi χ b ∈ aPos cs := (F44.Bridge.rphi_bijOn cs χ).mapsTo hb
  have hRv : Rx χ ⟨b, xv χ b⟩ ∈ verts (cpf cs χ) :=
    F44.Vert.mk_mem_verts cs χ hRb (chooseU χ b (xv χ b) * kappa χ b)
  have hs := k_sphi cs χ hk hRb
  have hS := congrArg CPFVtx.pt (F44.sx_eq cs χ _ hRv)
  change (SRx χ ⟨b, xv χ b⟩).pt =
    (if ∃ i, χ.colour i = false ∧ Rphi χ b = -simpleRoot i then (Rx χ ⟨b, xv χ b⟩).pt
      else -(Rx χ ⟨b, xv χ b⟩).pt) at hS
  have hSR := congrArg CPFVtx.pt
    (F44.rx_eq cs χ (F72.Rot.levelsL1_of cs hirr χ) _ (base_vertex cs χ hb)).2
  have hpoint := hS.symm.trans hSR
  change (if ∃ i, χ.colour i = false ∧ Rphi χ b = -simpleRoot i then (Rx χ ⟨b, xv χ b⟩).pt
      else -(Rx χ ⟨b, xv χ b⟩).pt) =
    (if ∃ j, χ.colour j = true ∧ b = -simpleRoot j then xv χ b else -xv χ b) at hpoint
  have hn := xv_ne_neg cs χ hb
  have hn' : -xv χ b ≠ xv χ b := Ne.symm hn
  rcases hk.2.2.1 b hb with ⟨hy, hkR⟩ | ⟨hy, hkR⟩
  all_goals rw [hy] at hpoint
  all_goals rw [hkR] at hs
  all_goals by_cases hRw : ∃ i, χ.colour i = false ∧ Rphi χ b = -simpleRoot i
  all_goals by_cases hB : ∃ j, χ.colour j = true ∧ b = -simpleRoot j
  all_goals simp only [hRw, hB, ite_true, ite_false, neg_neg] at hpoint hs ⊢
  all_goals first
    | exact (hn hpoint).elim
    | exact (hn' hpoint).elim
    | solve | rw [hs]; abel
    | rw [hs]; simp only [neg_add, half_neg]; abel

lemma distance_neg (N : ℕ) (hN : 0 < N) (z : ZMod (2 * N)) :
    min (-z).val (2 * N - (-z).val) = min z.val (2 * N - z.val) := by
  letI : NeZero (2 * N) := ⟨by omega⟩
  by_cases hz : z = 0
  · simp [hz]
  · rw [ZMod.neg_val, if_neg hz]
    have hl := ZMod.val_lt z
    omega

lemma distance_shift (N : ℕ) (hN : 0 < N) (z : ZMod (2 * N)) :
    min (z + N).val (2 * N - (z + N).val) = N - min z.val (2 * N - z.val) := by
  letI : NeZero (2 * N) := ⟨by omega⟩
  have hn : (N : ZMod (2 * N)).val = N := ZMod.val_natCast_of_lt (by omega)
  have hl := ZMod.val_lt z
  by_cases hz : z.val + N < 2 * N
  · have hh := ZMod.val_add_of_lt (a := z) (b := (N : ZMod (2 * N))) (by rwa [hn])
    rw [hh, hn]
    omega
  · have hh := ZMod.val_add_of_le (a := z) (b := (N : ZMod (2 * N))) (by rw [hn]; omega)
    rw [hh, hn]
    omega

open Classical in
/-- THE TRANSFORMATION LAW (H1; ANY decoration): `|dk|` of `(T_S v, T_SR w)` is `|dk|` of `(v, w)`
when the two signs agree (`a ∈ -Π_w` iff `b ∈ -Π_b`) and `(h + 2) - |dk|` when exactly one flips. -/
theorem absDk_tmap [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {v w : CPFVtx B}
    (hv : v.root ∈ aPos cs) (hw : w.root ∈ aPos cs) :
    absDk χ k (Tmap χ Refl.S 1 v) (Tmap χ Refl.SR 1 w) =
      if ((∃ i, χ.colour i = false ∧ v.root = -simpleRoot i) ↔ ∃ j, χ.colour j = true ∧ w.root = -simpleRoot j)
      then absDk χ k v w else χ.order + 2 - absDk χ k v w := by
  classical
  let d := k w.root + 1 - k v.root
  have hd : k (Sphi χ (Rphi χ w.root)) + 1 - k (Sphi χ v.root) =
      if ((∃ i, χ.colour i = false ∧ v.root = -simpleRoot i) ↔
          ∃ j, χ.colour j = true ∧ w.root = -simpleRoot j)
      then -d else -d + ((χ.order + 2 : ℕ) : ZMod (2 * (χ.order + 2))) := by
    rw [k_sphi cs χ hk hv, k_srphi cs hirr χ hk hw]
    by_cases hW : ∃ i, χ.colour i = false ∧ v.root = -simpleRoot i
    all_goals by_cases hB : ∃ j, χ.colour j = true ∧ w.root = -simpleRoot j
    all_goals simp only [hW, hB, iff_self, true_iff, iff_true, not_true_eq_false,
      false_iff, iff_false, not_false_eq_true, ite_true, ite_false]
    all_goals first | solve | dsimp [d]; ring
                    | dsimp [d]; simp only [sub_eq_add_neg, neg_add, half_neg]; ring
  unfold absDk
  change min (k (Sphi χ (Rphi χ w.root)) + 1 - k (Sphi χ v.root)).val
    (2 * (χ.order + 2) - (k (Sphi χ (Rphi χ w.root)) + 1 - k (Sphi χ v.root)).val) = _
  rw [hd]
  split_ifs
  · exact distance_neg (χ.order + 2) (by omega) d
  · rw [distance_shift (χ.order + 2) (by omega), distance_neg (χ.order + 2) (by omega)]

/-- THE RANGE (H1 RANGE): when exactly one of the two signs flips,
`1 ≤ |dk| ≤ h + 1`. -/
theorem absDk_flip_range [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))}
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hLEV : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p)
    (hABS : ∀ {v w : CPFVtx B}, v.root ∈ aPos cs → w.root ∈ aPos cs →
      absDk χ k v w = ((levIdx χ w.root : ℤ) + 1 - (levIdx χ v.root : ℤ)).natAbs)
    {v w : CPFVtx B} (hv : v.root ∈ aPos cs) (hw : w.root ∈ aPos cs)
    (hflip : ¬((∃ i, χ.colour i = false ∧ v.root = -simpleRoot i) ↔
      ∃ j, χ.colour j = true ∧ w.root = -simpleRoot j)) :
    1 ≤ absDk χ k v w ∧ absDk χ k v w ≤ χ.order + 1 := by
  have hvS := hSPEC hv
  have hwS := hSPEC hw
  have hW : (∃ i, χ.colour i = false ∧ v.root = -simpleRoot i) ↔ levIdx χ v.root = 0 := by
    constructor
    · intro hh
      exact hLEV (by omega) ((F44.Bridge.mem_lev_zero χ v.root).mpr hh)
    · intro hh
      apply (F44.Bridge.mem_lev_zero χ v.root).mp
      simpa only [hh] using hvS.2
  have htop := (F44.top_levels cs χ (F72.Rot.levelsL1_of cs hirr χ)).2
  have hB : (∃ j, χ.colour j = true ∧ w.root = -simpleRoot j) ↔ levIdx χ w.root = χ.order + 1 := by
    constructor
    · intro hh
      apply hLEV (by omega)
      rwa [htop]
    · intro hh
      have hm := hwS.2
      rwa [hh, htop] at hm
  rw [hW, hB] at hflip
  rw [hABS hv hw]
  have hcases : (levIdx χ v.root = 0 ∧ levIdx χ w.root ≠ χ.order + 1) ∨
      (levIdx χ v.root ≠ 0 ∧ levIdx χ w.root = χ.order + 1) := by tauto
  rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have he : ((levIdx χ w.root : ℤ) + 1 - (levIdx χ v.root : ℤ)).natAbs =
        levIdx χ w.root + 1 := by
      rw [ha]
      simpa only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one] using
        Int.natAbs_natCast (levIdx χ w.root + 1)
    rw [he]
    omega
  · have he : (levIdx χ w.root : ℤ) + 1 - (levIdx χ v.root : ℤ) =
        ((χ.order + 2 - levIdx χ v.root : ℕ) : ℤ) := by omega
    rw [he]
    simp only [Int.natAbs_natCast]
    omega

/-- THE PARITY OF `|dk|`: `|dk|` is even iff the levels of `a` and `b` have different parities. -/
theorem absDk_even_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))}
    (hABS : ∀ {v w : CPFVtx B}, v.root ∈ aPos cs → w.root ∈ aPos cs →
      absDk χ k v w = ((levIdx χ w.root : ℤ) + 1 - (levIdx χ v.root : ℤ)).natAbs)
    {v w : CPFVtx B} (hv : v.root ∈ aPos cs) (hw : w.root ∈ aPos cs) :
    Even (absDk χ k v w) ↔ ¬(Even (levIdx χ v.root) ↔ Even (levIdx χ w.root)) := by
  rw [hABS hv hw, Int.natAbs_even, Int.even_iff, Nat.even_iff, Nat.even_iff]
  omega

theorem eq_of_smul_omega [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (g : W) {i j : B} {t : ℝ} (ht : 0 < t)
    (h : CoxeterSystem.geometricRepresentation cs g (ω i) = t • ω j) : i = j := by
  have hleft : ∀ l, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot l) (ω i) := by
    intro l
    rw [hω i l]
    split_ifs <;> norm_num
  have hright : ∀ l, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot l)
      (CoxeterSystem.geometricRepresentation cs g (ω i)) := by
    intro l
    rw [h, map_smul, hω j l]
    split_ifs <;> simp_all <;> linarith
  have he := F73.Bridge.eq_of_mem_closedChamber cs hleft hright
  have hh := congrArg (CoxeterMatrix.geometricForm M (simpleRoot i)) he
  rw [h, map_smul, hω j i, hω i i] at hh
  by_contra hij
  simp [hij] at hh

/-- THE PARITY LEMMA (H3): if `(a, y)` is a vertex of `X` and `σ(g) y = t ω_i` with
`t > 0`, then `i` is white iff the level of `a` is even. -/
theorem colour_label [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hEVEN : ∀ {m : ℕ}, 2 * m ≤ χ.order + 1 → ∀ {a : B →₀ ℝ}, a ∈ lev χ (2 * m) →
      ∃ i, χ.colour i = false ∧
        a = CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (-simpleRoot i) ∧
        xv χ a = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
          ((χ.prod true * χ.prod false) ^ m * χ.prod false) (ω i))
    (hODD : ∀ {m : ℕ}, 2 * m + 1 ≤ χ.order + 1 → ∀ {a : B →₀ ℝ}, a ∈ lev χ (2 * m + 1) →
      ∃ j, χ.colour j = true ∧
        a = CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (simpleRoot j) ∧
        xv χ a = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
          ((χ.prod true * χ.prod false) ^ m) (ω j))
    {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) (g : W) {i : B} {t : ℝ} (ht : 0 < t)
    (h : CoxeterSystem.geometricRepresentation cs g v.pt = t • ω i) :
    χ.colour i = false ↔ Even (levIdx χ v.root) := by
  obtain ⟨ha, u, hy⟩ := (F44.Vert.mem_verts_cpf cs χ v).mp hv
  obtain ⟨hp, hap⟩ := hSPEC ha
  have hindex (j : B) (z : W) (hx : xv χ v.root =
      (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs z (ω j)) : j = i := by
    apply eq_of_smul_omega cs hω (g * u * z) (t := 2 * t) (by positivity)
    have hh := congrArg (fun a : B →₀ ℝ => (2 : ℝ) • a) h
    rw [hy, hx] at hh
    simp only [map_smul, smul_smul] at hh
    norm_num at hh
    simpa only [Glue.geometricRepresentation_mul_apply] using hh
  by_cases he : Even (levIdx χ v.root)
  · have hm : levIdx χ v.root = 2 * (levIdx χ v.root / 2) := by
      rw [Nat.even_iff] at he
      omega
    obtain ⟨j, hj, _, hx⟩ := hEVEN (m := levIdx χ v.root / 2) (by omega) (by rwa [← hm])
    have hji := hindex j _ hx
    subst j
    simp only [hj, he, iff_self]
  · have hm : levIdx χ v.root = 2 * (levIdx χ v.root / 2) + 1 := by
      rw [Nat.even_iff] at he
      omega
    obtain ⟨j, hj, _, hx⟩ := hODD (m := levIdx χ v.root / 2) (by omega) (by rwa [← hm])
    have hji := hindex j _ hx
    subst j
    simp only [hj, Bool.true_eq_false, he, iff_self]

end Theorems

end HXT70
