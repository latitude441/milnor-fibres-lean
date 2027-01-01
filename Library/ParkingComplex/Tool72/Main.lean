/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step44.OptApi

@[expose] public section

/-!
# The adjacency of a pair of vertices is kept by the pair of reflections

HAND PROOF. Two vertices `v`, `w` are adjacent if for some `g ∈ W` and `t, s > 0` we have `g v = t
ω_i` and `g w = s u ω_j`, where `u` is the alternating word of length `L = |dk| - 2` that starts
with the colour of `i`. The theorem `mixedAdj_tmap` says that `S v` and `S R w` are then adjacent.
The facts on the two maps, on the distance, on the colours and on the longest element `w₀` are named
hypotheses; other files of the folder prove them. Let `ι` be the involution with `w₀ ω_i = -ω_(ι i)`
and `d = |dk|`. The map `S` keeps or negates the vector of `v`, and `S R` keeps or negates that of
`w`, so there are four cases.

(1) Both vectors are kept. Then the distance is `d`, and the same `g`, `i`, `j` serve.

(2) Only the vector of `w` is negated. The new distance is `h + 2 - d`, and `1 ≤ d ≤ h + 1`. Take
`t_(!e) g`, where `e` is the colour of `i`, with `i` and `ι j`. The factor fixes `ω_i`, and `t_(!e)
u^e_L = u^e_(h - L - 1) w₀`, so the second vector goes to a word of length `h - L - 1` applied to
`ω_(ι j)`.

(3) Only the vector of `v` is negated. Take `t w₀ g` with `ι i` and `j`, where `t` is the class of
the colour that `ι i` does not have, and use `w₀ u^e_L = t u_(h - L - 1)`.

(4) Both are negated. The distance is `d`. Take `w₀ g` with `ι i` and `ι j`, and use `w₀ u^e_L w₀ =
u_L` with the colour of `ι i` as the first letter.

In (2) and (3) the word must have the length `h - d`, which is one less than `h - L - 1` for `2 ≤ d
≤ h`. The parity of `d` says whether `i` and `j` have the same colour, so the last letter fixes the
vector and can be omitted (`trim_word`, with the parity count `complement_parity`). For `d = 1` and
`d = h + 1` the two lengths are equal.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXT72

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Decoration

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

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

def mixedAdj [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (v w : CPFVtx B) : Prop :=
  ∃ (g : W) (i j : B) (t s : ℝ), 0 < t ∧ 0 < s ∧
    CoxeterSystem.geometricRepresentation cs g v.pt = t • ω i ∧
    CoxeterSystem.geometricRepresentation cs g w.pt =
      s • CoxeterSystem.geometricRepresentation cs
        (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (absDk χ k v w - 2)) (ω j)

end Xi

section Witness

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
noncomputable def levIdx [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : ℕ :=
  if h : ∃ i, i ≤ χ.order + 1 ∧ a ∈ lev χ i then Nat.find h else 0

end Witness

section Theorems

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

lemma complement_parity (h d : ℕ) (a b : Bool) (hd : d ≤ h)
    (hp : Even d ↔ a ≠ b) :
    (Even (h - d) ↔ (if h % 2 = 0 then b else !b) ≠ a) ∧
    (Even (h - d) ↔ b ≠ (if h % 2 = 0 then a else !a)) := by
  simp only [Nat.even_iff] at *
  by_cases hh : h % 2 = 0 <;> cases a <;> cases b <;> simp_all <;> omega

lemma trim_word [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ)
    (hRED : ∀ (e : Bool) (L : ℕ) {j : B}, (Even L ↔ χ.colour j ≠ e) →
      CoxeterSystem.geometricRepresentation cs (altProd (χ.prod e) (χ.prod (!e)) (L + 1)) (ω j) =
        CoxeterSystem.geometricRepresentation cs (altProd (χ.prod e) (χ.prod (!e)) L) (ω j))
    (e : Bool) (j : B) (d : ℕ) (hd : 1 ≤ d ∧ d ≤ χ.order + 1)
    (hp : d ≤ χ.order → (Even (χ.order - d) ↔ χ.colour j ≠ e)) :
    CoxeterSystem.geometricRepresentation cs
      (altProd (χ.prod e) (χ.prod (!e)) (χ.order - (d - 2) - 1)) (ω j) =
    CoxeterSystem.geometricRepresentation cs
      (altProd (χ.prod e) (χ.prod (!e)) (χ.order + 2 - d - 2)) (ω j) := by
  by_cases h1 : d = 1
  · have he : χ.order - (d - 2) - 1 = χ.order + 2 - d - 2 := by omega
    rw [he]
  by_cases htop : d = χ.order + 1
  · have he : χ.order - (d - 2) - 1 = χ.order + 2 - d - 2 := by omega
    rw [he]
  have hmid : d ≤ χ.order := by omega
  have hleft : χ.order - (d - 2) - 1 = χ.order - d + 1 := by omega
  have hright : χ.order + 2 - d - 2 = χ.order - d := by omega
  rw [hleft, hright]
  exact hRED e (χ.order - d) (hp hmid)

open Classical in
/-- THE PAIR LEMMA (H5): for all vertices `v`, `w` of `X = CPF(W)`, `mixedAdj v w` implies
`mixedAdj (T_S v) (T_SR w)` (`T_S = Tmap χ Refl.S 1`, `T_SR = Tmap χ Refl.SR 1`). -/
theorem mixedAdj_tmap [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hTS : ∀ {v : CPFVtx B}, v ∈ verts (cpf cs χ) →
      Tmap χ Refl.S 1 v =
        ⟨Sphi χ v.root, if ∃ i, χ.colour i = false ∧ v.root = -simpleRoot i then v.pt else -v.pt⟩)
    (hTSR : ∀ {w : CPFVtx B}, w ∈ verts (cpf cs χ) →
      Tmap χ Refl.SR 1 w =
        ⟨Sphi χ (Rphi χ w.root), if ∃ j, χ.colour j = true ∧ w.root = -simpleRoot j then w.pt else -w.pt⟩)
    (hDK : ∀ {v w : CPFVtx B}, v.root ∈ aPos cs → w.root ∈ aPos cs →
      absDk χ k (Tmap χ Refl.S 1 v) (Tmap χ Refl.SR 1 w) =
        if ((∃ i, χ.colour i = false ∧ v.root = -simpleRoot i) ↔ ∃ j, χ.colour j = true ∧ w.root = -simpleRoot j)
        then absDk χ k v w else χ.order + 2 - absDk χ k v w)
    (hRANGE : ∀ {v w : CPFVtx B}, v.root ∈ aPos cs → w.root ∈ aPos cs →
      ¬((∃ i, χ.colour i = false ∧ v.root = -simpleRoot i) ↔
        ∃ j, χ.colour j = true ∧ w.root = -simpleRoot j) →
      1 ≤ absDk χ k v w ∧ absDk χ k v w ≤ χ.order + 1)
    (hPAR : ∀ {v w : CPFVtx B}, v.root ∈ aPos cs → w.root ∈ aPos cs →
      (Even (absDk χ k v w) ↔ ¬(Even (levIdx χ v.root) ↔ Even (levIdx χ w.root))))
    (hCOL : ∀ {v : CPFVtx B}, v ∈ verts (cpf cs χ) → ∀ (g : W) {i : B} {t : ℝ}, 0 < t →
      CoxeterSystem.geometricRepresentation cs g v.pt = t • ω i → (χ.colour i = false ↔ Even (levIdx χ v.root)))
    (hW0W0 : longest cs Set.univ * longest cs Set.univ = 1)
    (hW0OM : ∀ i : B,
      CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (ω i) = -ω (opp cs Set.univ i))
    (hCONJ : ∀ (e : Bool) (L : ℕ),
      longest cs Set.univ * altProd (χ.prod e) (χ.prod (!e)) L * longest cs Set.univ =
        altProd (χ.prod (if χ.order % 2 = 0 then e else !e)) (χ.prod (!(if χ.order % 2 = 0 then e else !e))) L)
    (hRIGHT : ∀ (e : Bool) {L : ℕ}, L + 1 ≤ χ.order →
      altProd (χ.prod e) (χ.prod (!e)) L * longest cs Set.univ =
        χ.prod (!e) * altProd (χ.prod e) (χ.prod (!e)) (χ.order - L - 1))
    (hLEFT : ∀ (e : Bool) {L : ℕ}, L + 1 ≤ χ.order →
      longest cs Set.univ * altProd (χ.prod e) (χ.prod (!e)) L =
        χ.prod (!(if χ.order % 2 = 0 then e else !e)) *
          altProd (χ.prod (if χ.order % 2 = 0 then e else !e)) (χ.prod (!(if χ.order % 2 = 0 then e else !e)))
            (χ.order - L - 1))
    (hFIX : ∀ (e : Bool) {j : B}, χ.colour j ≠ e →
      CoxeterSystem.geometricRepresentation cs (χ.prod e) (ω j) = ω j)
    (hRED : ∀ (e : Bool) (L : ℕ) {j : B}, (Even L ↔ χ.colour j ≠ e) →
      CoxeterSystem.geometricRepresentation cs (altProd (χ.prod e) (χ.prod (!e)) (L + 1)) (ω j) =
        CoxeterSystem.geometricRepresentation cs (altProd (χ.prod e) (χ.prod (!e)) L) (ω j))
    {v w : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) (hw : w ∈ verts (cpf cs χ)) (hadj : mixedAdj cs χ ω k v w) :
    mixedAdj cs χ ω k (Tmap χ Refl.S 1 v) (Tmap χ Refl.SR 1 w) := by
  classical
  obtain ⟨g, i, j, t, s, ht, hs, hgy, hgz⟩ := hadj
  let σ := CoxeterSystem.geometricRepresentation cs
  let U := fun e L => altProd (χ.prod e) (χ.prod (!e)) L
  let w0 := longest cs Set.univ
  let I := opp cs Set.univ
  let d := absDk χ k v w
  let L := d - 2
  have hmul (a b : W) (x : B →₀ ℝ) : σ (a * b) x = σ a (σ b x) :=
    F16.Glue.geometricRepresentation_mul_apply cs a b x
  have hsq : w0 * w0 = 1 := hW0W0
  have hneg (i : B) : σ w0 (ω i) = -ω (I i) := hW0OM i
  have hva := ((F44.Vert.mem_verts_cpf cs χ v).mp hv).1
  have hwa := ((F44.Vert.mem_verts_cpf cs χ w).mp hw).1
  have hci : χ.colour (I i) = if χ.order % 2 = 0 then χ.colour i else !χ.colour i :=
    F44.OptApi.l1_colour_opp cs hirr χ i
  have hcj : χ.colour (I j) = if χ.order % 2 = 0 then χ.colour j else !χ.colour j :=
    F44.OptApi.l1_colour_opp cs hirr χ j
  change σ g v.pt = t • ω i at hgy
  change σ g w.pt = s • σ (U (χ.colour i) L) (ω j) at hgz
  have hgw : σ ((U (χ.colour i) L)⁻¹ * g) w.pt = s • ω j := by
    rw [hmul, hgz, map_smul]
    exact congrArg (s • ·) (F16.Glue.geometricRepresentation_inv_apply_apply cs _ _)
  have hc1 := hCOL hv g ht hgy
  have hc2 := hCOL hw ((U (χ.colour i) L)⁻¹ * g) hs hgw
  have hpar : Even d ↔ χ.colour i ≠ χ.colour j := by
    rw [show d = absDk χ k v w from rfl, hPAR hva hwa, ← hc1, ← hc2]
    cases χ.colour i <;> cases χ.colour j <;> simp
  have hpflip (hd : d ≤ χ.order) :
      (Even (χ.order - d) ↔ χ.colour (I j) ≠ χ.colour i) ∧
      (Even (χ.order - d) ↔ χ.colour j ≠ χ.colour (I i)) := by
    rw [hci, hcj]
    exact complement_parity χ.order d (χ.colour i) (χ.colour j) hd hpar
  have horder : 1 ≤ χ.order := by
    exact orderOf_pos _
  have hfixi : σ (χ.prod (!χ.colour i)) (ω i) = ω i :=
    hFIX _ (by cases χ.colour i <;> decide)
  have hfixI : σ (χ.prod (!χ.colour (I i))) (ω (I i)) = ω (I i) :=
    hFIX _ (by cases χ.colour (I i) <;> decide)
  by_cases hP : ∃ a, χ.colour a = false ∧ v.root = -simpleRoot a
  · by_cases hQ : ∃ b, χ.colour b = true ∧ w.root = -simpleRoot b
    · have hd1 : absDk χ k (Tmap χ Refl.S 1 v) (Tmap χ Refl.SR 1 w) = d := by
        simp [hDK hva hwa, hP, hQ, d]
      unfold mixedAdj
      rw [hd1]
      simp only [hTS hv, hTSR hw, ite_eq_left hP, ite_eq_left hQ]
      exact ⟨g, i, j, t, s, ht, hs, hgy, hgz⟩
    · have hd : 1 ≤ d ∧ d ≤ χ.order + 1 := hRANGE hva hwa (by simp [hP, hQ])
      have hbound : L + 1 ≤ χ.order := by dsimp [L]; omega
      have hright : U (χ.colour i) L * w0 =
          χ.prod (!χ.colour i) * U (χ.colour i) (χ.order - L - 1) :=
        hRIGHT _ hbound
      have hprod : χ.prod (!χ.colour i) * U (χ.colour i) L =
          U (χ.colour i) (χ.order - L - 1) * w0 := by
        calc
          _ = χ.prod (!χ.colour i) * (U (χ.colour i) L * w0) * w0 := by
            simp only [mul_assoc, hsq, mul_one]
          _ = χ.prod (!χ.colour i) *
              (χ.prod (!χ.colour i) * U (χ.colour i) (χ.order - L - 1)) * w0 := by
            rw [hright]
          _ = _ := by rw [← mul_assoc, F44.Bridge.prod_mul_self cs χ, one_mul]
      have hshort : σ (U (χ.colour i) (χ.order - L - 1)) (ω (I j)) =
          σ (U (χ.colour i) (χ.order + 2 - d - 2)) (ω (I j)) :=
        trim_word cs χ ω hRED _ _ d hd (fun hm => (hpflip hm).1)
      have hz : σ (χ.prod (!χ.colour i)) (σ (U (χ.colour i) L) (ω j)) =
          -σ (U (χ.colour i) (χ.order + 2 - d - 2)) (ω (I j)) := by
        rw [← hmul, hprod, hmul, hneg, map_neg, hshort]
      have hd1 : absDk χ k (Tmap χ Refl.S 1 v) (Tmap χ Refl.SR 1 w) = χ.order + 2 - d := by
        simp [hDK hva hwa, hP, hQ, d]
      unfold mixedAdj
      rw [hd1]
      simp only [hTS hv, hTSR hw, ite_eq_left hP, ite_eq_right hQ]
      refine ⟨χ.prod (!χ.colour i) * g, i, I j, t, s, ht, hs, ?_, ?_⟩
      · change σ (χ.prod (!χ.colour i) * g) v.pt = t • ω i
        rw [hmul, hgy, map_smul, hfixi]
      · change σ (χ.prod (!χ.colour i) * g) (-w.pt) =
          s • σ (U (χ.colour i) (χ.order + 2 - d - 2)) (ω (I j))
        rw [hmul, map_neg, hgz, map_neg, map_smul, hz, smul_neg, neg_neg]
  · by_cases hQ : ∃ b, χ.colour b = true ∧ w.root = -simpleRoot b
    · have hd : 1 ≤ d ∧ d ≤ χ.order + 1 := hRANGE hva hwa (by simp [hP, hQ])
      have hbound : L + 1 ≤ χ.order := by dsimp [L]; omega
      have hleft : w0 * U (χ.colour i) L =
          χ.prod (!χ.colour (I i)) * U (χ.colour (I i)) (χ.order - L - 1) := by
        simpa only [hci] using hLEFT (χ.colour i) hbound
      have hprod : (χ.prod (!χ.colour (I i)) * w0) * U (χ.colour i) L =
          U (χ.colour (I i)) (χ.order - L - 1) := by
        rw [mul_assoc, hleft, ← mul_assoc, F44.Bridge.prod_mul_self cs χ, one_mul]
      have hshort : σ (U (χ.colour (I i)) (χ.order - L - 1)) (ω j) =
          σ (U (χ.colour (I i)) (χ.order + 2 - d - 2)) (ω j) :=
        trim_word cs χ ω hRED _ _ d hd (fun hm => (hpflip hm).2)
      have hz : σ (χ.prod (!χ.colour (I i)) * w0) (σ (U (χ.colour i) L) (ω j)) =
          σ (U (χ.colour (I i)) (χ.order + 2 - d - 2)) (ω j) := by
        rw [← hmul, hprod, hshort]
      have hd1 : absDk χ k (Tmap χ Refl.S 1 v) (Tmap χ Refl.SR 1 w) = χ.order + 2 - d := by
        simp [hDK hva hwa, hP, hQ, d]
      unfold mixedAdj
      rw [hd1]
      simp only [hTS hv, hTSR hw, ite_eq_right hP, ite_eq_left hQ]
      refine ⟨(χ.prod (!χ.colour (I i)) * w0) * g, I i, j, t, s, ht, hs, ?_, ?_⟩
      · change σ ((χ.prod (!χ.colour (I i)) * w0) * g) (-v.pt) = t • ω (I i)
        rw [hmul, map_neg, hgy, hmul, map_neg, map_smul, hneg,
          smul_neg, neg_neg, map_smul, hfixI]
      · change σ ((χ.prod (!χ.colour (I i)) * w0) * g) w.pt =
          s • σ (U (χ.colour (I i)) (χ.order + 2 - d - 2)) (ω j)
        rw [hmul, hgz, map_smul, hz]
    · have hc : w0 * U (χ.colour i) L * w0 = U (χ.colour (I i)) L := by
        simpa only [hci] using hCONJ (χ.colour i) L
      have heq : w0 * U (χ.colour i) L = U (χ.colour (I i)) L * w0 := by
        calc
          _ = (w0 * U (χ.colour i) L * w0) * w0 := by
            simp only [mul_assoc, hsq, mul_one]
          _ = _ := by rw [hc]
      have hz : σ w0 (σ (U (χ.colour i) L) (ω j)) =
          -σ (U (χ.colour (I i)) L) (ω (I j)) := by
        rw [← hmul, heq, hmul, hneg, map_neg]
      have hd1 : absDk χ k (Tmap χ Refl.S 1 v) (Tmap χ Refl.SR 1 w) = d := by
        simp [hDK hva hwa, hP, hQ, d]
      unfold mixedAdj
      rw [hd1]
      simp only [hTS hv, hTSR hw, ite_eq_right hP, ite_eq_right hQ]
      refine ⟨w0 * g, I i, I j, t, s, ht, hs, ?_, ?_⟩
      · change σ (w0 * g) (-v.pt) = t • ω (I i)
        rw [hmul, map_neg, hgy, map_neg, map_smul, hneg, smul_neg, neg_neg]
      · change σ (w0 * g) (-w.pt) = s • σ (U (χ.colour (I i)) L) (ω (I j))
        rw [hmul, map_neg, hgz, map_neg, map_smul, hz, smul_neg, neg_neg]

end Theorems

end HXT72
