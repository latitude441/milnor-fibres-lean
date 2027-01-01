/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ColOmOther
public import Library.MilnorTools.BiUnionMapAtomEmb
public import Library.MilnorTools.ZtZtNe
public import Library.ParkingComplex.Step78.FanPlug
public import Library.MilnorTools.ShiftNeg
public import Library.MilnorTools.ReflEl
public import Library.MilnorTools.DetFlip
public import Library.MilnorTools.GGinv

@[expose] public section

/-!
# The doubled fan of the m-cluster complex, and orbit complexes without a fan hypothesis

HAND PROOF. The file proves `unitProof_FUSSFAN` for W finite and irreducible: m ≥ 2 for the fan and m ≥ 1 for the statements on labels.
(1) The vertices are described by classes of places and by vectors, for each m ≥ 1 (`mdl_ex`). This is a translation between two notations. It uses the identities for conjugation in the group of places (`conj_zp`).
(2) The relation "linked" (`LK`) is invariant under W, under the rotation (v,v') → (v',Rv) and under conjugation (`LK_act`, `LK_rot`, `LK_con`). The vertices of one facet are linked (`LK_self`).
(3) The complex `Xi` has as faces the subsets of the linked pairs of facets, one facet in each copy. Its facets are the linked pairs (`fac_iff`).
(4) The rays of a linked pair are independent (`ind_pair`, `ind`). Rotate each coordinate by its angle. The claim is then that a matrix with entries (number) × (sine of an angle difference) has a nonzero determinant, and this is an earlier theorem. At each wall there is exactly one other facet (`wall_ex`). It is on the other side, by an earlier theorem on the sign of the determinant and the exchanged column (`sep_pair`, `wall_sep`). Multiplication by ζ reduces the walls in the first copy to those in the second copy (`wall`).
(5) Let p₀ be the sum of the fundamental weights of one chamber. A cone that contains p₀ contains the n real rays of these weights, and its other rays are weights times ζ or ζ⁻¹ (`star`). To see this, write p₀ as a combination of the rays with coefficients at least 0. An earlier theorem shows that each ray with a positive coefficient has angle 0 or π, so it is real. These real rays are pairwise in one chamber. The lemma on chambers applies: if a positive combination of weights that are pairwise in one chamber is equal to p₀, then all its terms are fundamental weights (`chamberQ`). The fundamental weights are independent, so each of them occurs. So a general point near p₀ is in exactly one cone (`one_cone`).
(6) The certificate theorem (all walls paired, one general point covered once) gives a complete simplicial fan (`cert`, `p_fan`). It is invariant under W, the rotation, conjugation and ζ.
(7) Earlier reduction theorems now apply without the fan hypothesis. The orbit complexes of the rotations are pure and Cohen-Macaulay of the stated dimension (`p_rot`). The duality for the two reflections follows also (`p_refl`).
(8) Each face of the m-cluster complex is in a face with n labels (`gam_pure`). Two compatible labels are in one m-cluster (`two_lbl`).
(9) An exchange of the two colours corresponds to v ↦ −v on the points (`cpfL_eq`, `p_bridge`). This carries (7) to the other convention (`p_rotm`, `p_reflm`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace FUSSFAN

open F1 F16 F74 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSRED FUSSA1

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

/-- **(1) THE FAN.** For `m ≥ 2` the two copies of `CPF^(m)(W)` with the rays `FUSSRAY.ray` are in one complete simplicial fan `Φ` in `V ⊗ ℂ`: `Φ` is an invariant Fuss fan
(`FUSSRED.IsFussFan`: a complete simplicial fan, the faces in each copy are the faces of `CPF^(m)(W)`, and `W` and `R` keep `Φ`); complex conjugation (`FUSSRED.ConjInv`) and the
multiplication by `ζ = exp(πi/L)`, `L = mh + 2` (`FUSSA1.zt`), also keep `Φ`. THE STAR: let `w_i` be the fundamental weights of the chamber `gC`, `g ∈ W` (the basis dual to the
simple roots `g α_i`, `2 (g α_i, w_j) = δ_ij`), for one `g` that the proof gives; as `W` keeps `Φ`, the same is true for each `g`. Each maximal cone of `Φ` that contains the point `Σ w_i`
has the `n` rays `w_i`, and each of its rays is one of `w_i`, `ζ w_i`, `ζ⁻¹ w_i`. -/
def FAN : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → ∃ Φ, IsFussFan cs χ m Φ ∧ ConjInv χ m Φ ∧ (∀ c ∈ Φ, c.image (zt χ m) ∈ Φ) ∧
      ∃ w : Module.Basis B ℝ (B →₀ ℝ),
        (∃ g : W, ∀ i j, 2 * M.geometricForm (F16.CoxeterSystem.geometricRepresentation cs g (simpleRoot i)) (w j) = if i = j then 1 else 0) ∧
        ∀ c ∈ facets Φ, ((∑ i, w i, 0) : (B →₀ ℝ) × (B →₀ ℝ)) ∈ coneOf (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) c →
        (∀ i, ∃ a ∈ c, ray χ m a.cp a.vx = (w i, 0)) ∧
        ∀ a ∈ c, ∃ i, ray χ m a.cp a.vx = (w i, 0) ∨ ray χ m a.cp a.vx = rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (w i, 0) ∨
          ray χ m a.cp a.vx = rotL B (-(Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2))) (w i, 0)

/-- **(2) ROTATIONS, with no hypothesis on a fan**: `FUSSRED.ROTRED` for `m ≥ 2` without its fan hypothesis. For every set `D ⊆ W`, with `Y` the space of the points that `D` fixes,
and every set `H` of pairs `(j, w)`, the orbit complex of the maps `R^j w`, `(j, w) ∈ H`, on the part of `CPF^(m)(W)` over `Y` is pure and Cohen-Macaulay over `ℤ`, and its
dimension is `s - 1`, where `2s` is the real dimension of the space of the `z ∈ Y ⊗ ℂ` with `w z = exp(2πi j/L) z` for all `(j, w) ∈ H`. -/
def ROT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → ∀ (D : Set W) (H : Set (ℕ × W)),
      IsPure (orbitS (cpfmOn cs χ m (fixSet cs D)) (rotT χ m '' H)) ∧ IsCM (orbitS (cpfmOn cs χ m (fixSet cs D)) (rotT χ m '' H)) ∧
        2 * (dim (orbitS (cpfmOn cs χ m (fixSet cs D)) (rotT χ m '' H)) + 1) = (Module.finrank ℝ (eigS χ m (fixSet cs D) H) : ℤ)

/-- **(3) REFLECTIONS, with no hypothesis on a fan**: `FUSSRED.REFRED` for `m ≥ 2` without its fan hypothesis. For `D`, `Y` as before and `w ∈ W` let `K₁`, `K₂` be the orbit
complexes of `S₁ w` and of `S₂ w` on the part of `CPF^(m)(W)` over `Y`, and `d = dim (Y ∩ ker(w - 1)) + dim (Y ∩ ker(w + 1))`. Then `H̃_i(K₁; ℤ) ≅ H̃^(d-2-i)(K₂; ℤ)` for each
integer `i`. If `w` maps `Y` into `Y`, then `d = dim (Y ∩ ker(w² - 1))`. -/
def REFL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → ∀ (D : Set W) (w : W),
      let Y := fixSet cs D
      let g := F16.CoxeterSystem.geometricRepresentation cs w
      let d := Module.finrank ℝ ↥(Y ⊓ LinearMap.ker (g - 1)) + Module.finrank ℝ ↥(Y ⊓ LinearMap.ker (g + 1))
      (∀ i : ℤ, Nonempty (homology (orbitS (cpfmOn cs χ m Y) {fun v => S12 χ m false (fuAct cs w v)}) i ≃ₗ[ℤ]
        cohomology (orbitS (cpfmOn cs χ m Y) {fun v => S12 χ m true (fuAct cs w v)}) ((d : ℤ) - 2 - i))) ∧
      ((∀ y ∈ Y, g y ∈ Y) → d = Module.finrank ℝ ↥(Y ⊓ LinearMap.ker (g * g - 1)))

def LABELS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      (∀ f ∈ gammaM χ m, ∃ C ∈ gammaM χ m, f ⊆ C ∧ C.card = Fintype.card B) ∧
      ∀ x x', FUSSP1.IsLbl cs χ m x → FUSSP1.IsLbl cs χ m x' → x.1 ≤ x'.1 → M.geometricForm x.2 (FUSSP1.lw χ x') = 0 →
        ∃ z, FUSSP1.Lst cs χ m z ∧ (∃ i, z i = x) ∧ ∃ i, z i = x'

/-- the exchange of the two colours -/
def exch {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Bicolouring cs where
  colour i := !χ.colour i
  comm i j h := χ.comm i j (by cases hi : χ.colour i <;> cases hj : χ.colour j <;> simp_all)

/-- the vertex map `(b, k, p) ↦ (b, k, -p)` -/
noncomputable def mir {B : Type} (v : FussVtx B) : FussVtx B := ⟨v.root, v.colour, -v.pt⟩

open Classical in
/-- the part of `FUSS.cpfM` over a real subspace `Y` of `V`: the faces with all points in `Y` -/
noncomputable def cpfMOn {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Y : Submodule ℝ (B →₀ ℝ)) :
    Finset (Finset (FussVtx B)) := (cpfM cs χ m).filter fun t => ∀ v ∈ t, v.pt ∈ Y

def BRIDGE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → gammaP (exch χ) m = gammaM χ m ∧ cpfL cs (exch χ) m = (cpfM cs χ m).image (fun s => s.image mir) ∧
      Function.Injective (mir (B := B)) ∧
      ∀ v, fuR (exch χ) m (mir v) = mir (fuR (exch χ) m v) ∧ fuS (exch χ) m (mir v) = mir (fuS (exch χ) m v) ∧ ∀ w, fuAct cs w (mir v) = mir (fuAct cs w v)

def ROTM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → ∀ (D : Set W) (H : Set (ℕ × W)),
      IsPure (orbitS (cpfMOn cs χ m (fixSet cs D)) (rotT (exch χ) m '' H)) ∧ IsCM (orbitS (cpfMOn cs χ m (fixSet cs D)) (rotT (exch χ) m '' H)) ∧
        2 * (dim (orbitS (cpfMOn cs χ m (fixSet cs D)) (rotT (exch χ) m '' H)) + 1) = (Module.finrank ℝ (eigS (exch χ) m (fixSet cs D) H) : ℤ)

def REFLM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → ∀ (D : Set W) (w : W),
      let Y := fixSet cs D
      let g := F16.CoxeterSystem.geometricRepresentation cs w
      let d := Module.finrank ℝ ↥(Y ⊓ LinearMap.ker (g - 1)) + Module.finrank ℝ ↥(Y ⊓ LinearMap.ker (g + 1))
      ∀ i : ℤ, Nonempty (homology (orbitS (cpfMOn cs χ m Y) {fun v => S12 (exch χ) m false (fuAct cs w v)}) i ≃ₗ[ℤ]
        cohomology (orbitS (cpfMOn cs χ m Y) {fun v => S12 (exch χ) m true (fuAct cs w v)}) ((d : ℤ) - 2 - i))

def UNIT_FUSSFAN : Prop := FAN ∧ ROT ∧ REFL ∧ LABELS ∧ BRIDGE ∧ ROTM ∧ REFLM

end FUSSFAN

namespace FUSSFAN

open F1 F16 F74 FUSSP1 FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Mdl

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => (B →₀ ℝ)

local notation "ρ" => CoxeterSystem.geometricRepresentation

/-- the reflection of the places: the time `-t`, and `l` moved by `c_K c_J c_K` -/
noncomputable def cnj (x : ℤ × V) : ℤ × V :=
  (-x.1, ρ cs (χ.prod false * χ.prod true * χ.prod false) (lw χ x) - ρ cs (SGINST.cox cs χ) (ρ cs (χ.prod false * χ.prod true * χ.prod false) (lw χ x)))

/-- `vt` is a model of the vertices of `CPF^(m)(W)` by the classes `[x; y]`, `x` a place and `y ∈ W l_x`. -/
structure Mdl (m : ℕ) (vt : ℤ × V → V → FUSS.FussVtx B) : Prop where
  ray : ∀ x, IsPl cs χ x → ∀ (g : W) (b : Bool), ray χ m b (vt x (ρ cs g (lw χ x))) =
    ROTCM.rotL B (Real.pi * ((m : ℝ) * (x.1 : ℝ) + if b then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2)) (ρ cs g (lw χ x), 0)
  vert : ∀ v, v ∈ verts (P1OF.cpfL cs χ m) ↔ ∃ x, ∃ g : W, IsLbl cs χ m x ∧ v = vt x (ρ cs g (lw χ x))
  eqv : ∀ x x', IsPl cs χ x → IsPl cs χ x' → ∀ g g' : W, vt x (ρ cs g (lw χ x)) = vt x' (ρ cs g' (lw χ x')) ↔
    SameV cs χ m (x, ρ cs g (lw χ x)) (x', ρ cs g' (lw χ x'))
  act : ∀ x, IsPl cs χ x → ∀ g w : W, R3EVEN.fuAct cs w (vt x (ρ cs g (lw χ x))) = vt x (ρ cs (w * g) (lw χ x))
  rot : ∀ x, IsPl cs χ x → ∀ g : W, R3EVEN.fuR χ m (vt x (ρ cs g (lw χ x))) = vt (x.1 + χ.order, -x.2) (ρ cs g (lw χ (x.1 + (χ.order : ℤ), -x.2)))
  con : ∀ x, IsPl cs χ x → ∀ g : W, S12 χ m false (vt x (ρ cs g (lw χ x))) = vt (cnj cs χ x) (ρ cs g (lw χ x))
  cpl : ∀ x, IsPl cs χ x → IsPl cs χ (cnj cs χ x) ∧ lw χ (cnj cs χ x) = ρ cs (χ.prod false * χ.prod true * χ.prod false) (lw χ x)
  full : ∀ f, (f ∈ P1OF.cpfL cs χ m ∧ f.card = Fintype.card B) ↔ ∃ (x : B → ℤ × V) (u : W), Lst cs χ m x ∧
    f = Finset.univ.image fun i => vt (x i) (ρ cs u (lw χ (x i)))
  win : ∀ (C : Finset (ℤ × V)) (s : ℤ) (g : W), (∀ x ∈ C, IsPl cs χ x ∧ s ≤ x.1 ∧ x.1 < s + per χ m) →
    (∀ x ∈ C, ∀ x' ∈ C, x ≠ x' → x.1 ≤ x'.1 → M.geometricForm x.2 (lw χ x') = 0) → C.image (fun x => vt x (ρ cs g (lw χ x))) ∈ P1OF.cpfL cs χ m
  pure : ∀ f ∈ P1OF.cpfL cs χ m, ∃ f' ∈ P1OF.cpfL cs χ m, f ⊆ f' ∧ f'.card = Fintype.card B

theorem conj_zp {G : Type} [Group G] {a b : G} (hb : b * b = 1) (s : ℤ) : b * (b * a) ^ s * b = (a * b) ^ s := by
  have h : b⁻¹ = b := inv_eq_of_mul_eq_one_left hb
  have h1 : (a * b) = b * (b * a) * b⁻¹ := by rw [h, ← mul_assoc, hb, one_mul]
  rw [h1, conj_zpow, h]

theorem conj_zp' {G : Type} [Group G] {a b : G} (hb : b * b = 1) (s : ℤ) : b * (a * b) ^ s * b = (b * a) ^ s := by
  have h : b⁻¹ = b := inv_eq_of_mul_eq_one_left hb
  have h1 : (b * a) = b * (a * b) * b⁻¹ := by rw [h, mul_assoc, mul_assoc, hb, mul_one]
  rw [h1, conj_zpow, h]

theorem gT_F (t : ℤ) : HXT190.gT χ t = χ.prod false * FUSSPL.Fw χ t := by
  have hJ := HXT190.colour_prod_sq cs χ true
  have hK := HXT190.colour_prod_sq cs χ false
  unfold HXT190.gT FUSSPL.Fw
  rcases Int.emod_two_eq_zero_or_one t with h | h
  · rw [ite_eq_left h, ite_eq_left h, mul_one, show (t - 1) / 2 = t / 2 - 1 by omega, zpow_sub_one, ← conj_zp hK]
    have : χ.prod false * (χ.prod true * χ.prod false)⁻¹ * χ.prod true = 1 := by
      rw [mul_inv_rev, HXT190.colour_prod_inv, HXT190.colour_prod_inv, ← mul_assoc, hK, one_mul, hJ]
    simp only [mul_assoc] at this ⊢
    rw [this, mul_one]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_one, show (t - 1) / 2 = t / 2 by omega, ← mul_assoc]
    exact (conj_zp hK _).symm

variable (hM : IsIrreducible M)

include hM in
theorem xv_of {z d : V} (h : z - ρ cs (SGINST.cox cs χ) z = d) : xv χ d = z := by
  have h1 := (SGINST.gal cs χ hM).X_sub z
  have h2 := (SGINST.gal cs χ hM).cX z
  change (SGINST.gal cs χ hM).X d = z
  rw [← h]
  change (SGINST.gal cs χ hM).X (z - (SGINST.gal cs χ hM).c z) = z
  rw [map_sub, h2]; exact h1

end Mdl

section Ex

open Classical F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSPL

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ} (hm : 1 ≤ m)

local notation "ρ" => CoxeterSystem.geometricRepresentation

noncomputable def pp (χ : Bicolouring Q.cs) (x : ℤ × Q.B) : ℤ × (Q.B →₀ ℝ) := (x.1, SGINST.rt Q.cs χ x.1 x.2)

include hχ in
theorem pp_eq (x : ℤ × Q.B) : pp Q χ x = (x.1, col Q true (dq Q x)) := by
  unfold pp SGINST.rt
  rw [gT_F, Fw_eq Q hχ, pr_K Q hχ, F16.Glue.geometricRepresentation_mul_apply]; rfl

theorem pp_inj {x x' : ℤ × Q.B} (h : pp Q χ x = pp Q χ x') : x = x' := by
  unfold pp at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp only at h1 h2
  rw [h1] at h2
  exact Prod.ext h1 (SGINST.rt_inj Q.cs χ _ h2)

include hχ in
theorem pl_iff (y : ℤ × (Q.B →₀ ℝ)) : FUSSP1.IsPl Q.cs χ y ↔ ∃ x, PlQ Q x ∧ y = pp Q χ x := by
  constructor
  · rintro ⟨i, h1, h2⟩
    exact ⟨(y.1, i), (Pl_iff Q hχ _).1 h1, Prod.ext rfl h2⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2, (Pl_iff Q hχ x).2 hx, rfl⟩

include hχ in
theorem lw_pp {x : ℤ × Q.B} (hx : PlQ Q x) : lw χ (pp Q χ x) = col Q true (lq Q x) := by
  unfold lw
  refine xv_of Q.cs χ Q.irr ?_
  rw [pp_eq Q hχ]
  dsimp only
  rw [d_l Q hx, l_gam Q x, map_sub]
  congr 1
  unfold SGINST.cox
  change _ = ρ Q.cs (Q.chi.prod true) (ρ Q.cs (Q.chi.prod true * Q.chi.prod false) (lq Q x))
  change ρ Q.cs _ (ρ Q.cs (Q.chi.prod true) (lq Q x)) = _
  rw [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply, pr_K Q hχ, pr_J Q hχ]
  congr 2
  rw [mul_assoc, ← mul_assoc (Q.chi.prod true), HXT190.colour_prod_sq, mul_one, one_mul]

theorem sgv_zp (m : ℕ) (k : ℤ) (y : Q.B →₀ ℝ) : (((-1 : ℝ) ^ m) ^ k) • y = sgv (m * k) y := by
  rw [← zpow_natCast, ← zpow_mul]
  by_cases h : Even ((m : ℤ) * k)
  · rw [h.neg_one_zpow, one_smul, sgv_even h]
  · rw [(Int.not_even_iff_odd.1 h).neg_one_zpow, neg_one_smul, sgv_odd h]

include hχ in
theorem sh_pp (k : ℤ) (x : ℤ × Q.B) : sh Q.cs χ m k (pp Q χ x) = pp Q χ (shQ Q m k x) := by
  have hho := hh_order Q hχ
  rw [pp_eq Q hχ, pp_eq Q hχ, sh_d]
  unfold sh per
  refine Prod.ext ?_ ?_
  · dsimp only; rw [sh_fst, hho]
  · dsimp only
    rw [sgv_zp, sgv_map]
    congr 1
    change ρ Q.cs _ (ρ Q.cs _ _) = ρ Q.cs _ (ρ Q.cs _ _)
    rw [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply]
    congr 2
    unfold SGINST.cox
    rw [pr_K Q hχ, pr_J Q hχ, ← conj_zp (HXT190.colour_prod_sq Q.cs Q.chi true), mul_assoc, HXT190.colour_prod_sq, mul_one]

/-- the node of a place -/
noncomputable def nd (χ : Bicolouring Q.cs) (y : ℤ × (Q.B →₀ ℝ)) : ℤ × Q.B := @Classical.epsilon _ ⟨(0, Classical.choice Q.irr.1)⟩ fun x => y = pp Q χ x

theorem nd_pp (x : ℤ × Q.B) : nd Q χ (pp Q χ x) = x :=
  (pp_inj Q (Classical.epsilon_spec (p := fun z => pp Q χ x = pp Q χ z) ⟨x, rfl⟩)).symm

/-- the vertex of a place and a vector -/
noncomputable def vq (χ : Bicolouring Q.cs) (m : ℕ) (y : ℤ × (Q.B →₀ ℝ)) (p : Q.B →₀ ℝ) : FUSS.FussVtx Q.B := VV Q χ m (nd Q χ y) p

include hχ in
theorem vq_pp {x : ℤ × Q.B} (hx : PlQ Q x) (g : Q.G) : vq Q χ m (pp Q χ x) (ρ Q.cs g (lw χ (pp Q χ x))) = VV Q χ m x (grp Q (g * Q.chi.prod true) (lq Q x)) := by
  unfold vq
  rw [nd_pp, lw_pp Q hχ hx, grp_mul]; rfl

include hχ in
theorem lbl_iff (y : ℤ × (Q.B →₀ ℝ)) : IsLbl Q.cs χ m y ↔ ∃ x, PlQ Q x ∧ 0 ≤ x.1 ∧ x.1 ≤ (m : ℤ) * (hh Q : ℤ) + 1 ∧ y = pp Q χ x := by
  unfold IsLbl per
  rw [pl_iff Q hχ, ← hh_order Q hχ]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h1, h2⟩
    exact ⟨x, hx, h1, Int.lt_add_one_iff.1 (by linarith [show (pp Q χ x).1 = x.1 from rfl]), rfl⟩
  · rintro ⟨x, hx, h1, h2, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, h1, by change x.1 < _; linarith⟩

include hχ in
/-- the pairing of two places in the two languages -/
theorem pair_pp {x y : ℤ × Q.B} (hy : PlQ Q y) : F16.CoxeterMatrix.geometricForm Q.M (pp Q χ x).2 (lw χ (pp Q χ y)) = bf Q (dq Q x) (lq Q y) := by
  rw [lw_pp Q hχ hy, pp_eq Q hχ]
  exact (bf_col Q true (dq Q x) (col Q true (lq Q y))).trans (by rw [col_col])

include hχ in
/-- a family of places with all labels in the window is an m-cluster in both languages -/
theorem lst_iff (z : Q.B → ℤ × Q.B) : Lst Q.cs χ m (fun i => pp Q χ (z i)) ↔ Function.Injective z ∧ CQ Q m 0 (Finset.univ.image z) := by
  have hho := hh_order Q hχ
  constructor
  · intro h
    have hinj : Function.Injective z := fun i j e => h.inj (congrArg (pp Q χ) e)
    have hpl : ∀ i, PlQ Q (z i) ∧ 0 ≤ (z i).1 ∧ (z i).1 ≤ (m : ℤ) * (hh Q : ℤ) + 1 := fun i => by
      obtain ⟨x, h1, h2, h3, h4⟩ := (lbl_iff Q hχ _).1 (h.lbl i)
      rw [pp_inj Q h4]; exact ⟨h1, h2, h3⟩
    refine ⟨hinj, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨(hpl i).1, (hpl i).2.1, by linarith [(hpl i).2.2]⟩
    · intro x hx y hy hne hle
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      have h1 := h.cpt j i (fun e => hne (by rw [e])) 0
      rw [sh_pp Q hχ, sh_zero, pair_pp Q hχ (hpl j).1] at h1
      refine h1 (by change 0 ≤ (z j).1 - (z i).1; linarith) ?_
      change (z j).1 - (z i).1 < _
      unfold per; rw [← hho]; linarith [(hpl i).2.1, (hpl j).2.2]
  · rintro ⟨hinj, h1, h2⟩
    have hpl : ∀ i, PlQ Q (z i) ∧ 0 ≤ (z i).1 ∧ (z i).1 ≤ (m : ℤ) * (hh Q : ℤ) + 1 := fun i => by
      have := h1 (z i) (Finset.mem_image_of_mem z (Finset.mem_univ i))
      exact ⟨this.1, this.2.1, by linarith [this.2.2]⟩
    have h3 : ∀ i j, i ≠ j → (z i).1 ≤ (z j).1 → bf Q (dq Q (z i)) (lq Q (z j)) = 0 := fun i j hij hle =>
      h2 _ (Finset.mem_image_of_mem z (Finset.mem_univ i)) _ (Finset.mem_image_of_mem z (Finset.mem_univ j)) (fun e => hij (hinj e)) hle
    refine ⟨fun i => (lbl_iff Q hχ _).2 ⟨z i, (hpl i).1, (hpl i).2.1, (hpl i).2.2, rfl⟩, fun i j e => hinj (pp_inj Q e), fun i j hij k h4 h5 => ?_⟩
    rw [sh_pp Q hχ, pair_pp Q hχ (sh_pl Q (hpl i).1 k)]
    rw [sh_pp Q hχ] at h4 h5
    change 0 ≤ (shQ Q m k (z i)).1 - (z j).1 at h4
    change (shQ Q m k (z i)).1 - (z j).1 < _ at h5
    rw [sh_fst] at h4 h5
    unfold per at h5; rw [← hho] at h5
    have hN : (0 : ℤ) ≤ (m : ℤ) * (hh Q : ℤ) := by positivity
    have a1 := hpl i
    have a2 := hpl j
    have hk : k = 0 ∨ k = 1 := by
      have b1 : -1 < k := by nlinarith
      have b2 : k < 2 := by nlinarith
      omega
    rcases hk with rfl | rfl
    · rw [sh_zero]; exact h3 j i hij.symm (by linarith)
    · refine (pair_sh Q (hpl i).1 (hpl j).1).2 (h3 i j hij (by linarith))

include hχ hm in
theorem vq_face {x : ℤ × Q.B} (hx : PlQ Q x) (g : Q.G) : VV Q χ m x (grp Q g (lq Q x)) = vq Q χ m (pp Q χ x) (ρ Q.cs (g * Q.chi.prod true) (lw χ (pp Q χ x))) := by
  rw [vq_pp Q hχ hx, mul_assoc, HXT190.colour_prod_sq, mul_one]

include hχ hm in
theorem full (f : Finset (FUSS.FussVtx Q.B)) : (f ∈ P1OF.cpfL Q.cs χ m ∧ f.card = Fintype.card Q.B) ↔ ∃ (x : Q.B → ℤ × (Q.B →₀ ℝ)) (u : Q.G), Lst Q.cs χ m x ∧
    f = Finset.univ.image fun i => vq Q χ m (x i) (ρ Q.cs u (lw χ (x i))) := by
  constructor
  · rintro ⟨hf, hc⟩
    obtain ⟨C, g, hC, rfl⟩ := (face_zero Q hχ hm f).1 hf
    have h1 : C.card = Fintype.card Q.B := by
      rw [← hc, Finset.card_image_of_injOn]
      exact fun x hx x' hx' h => face_inj Q hχ hm hC g (Finset.mem_coe.1 hx) (Finset.mem_coe.1 hx') h
    have h2 : Fintype.card Q.B = Fintype.card C := by rw [Fintype.card_coe, h1]
    let e : Q.B ≃ C := Fintype.equivOfCardEq h2
    have h3 : Finset.univ.image (fun i => ((e i : C) : ℤ × Q.B)) = C := by
      ext x; rw [Finset.mem_image]
      exact ⟨fun ⟨i, _, h⟩ => h ▸ (e i).2, fun hx => ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, by rw [e.apply_symm_apply]⟩⟩
    refine ⟨fun i => pp Q χ (e i), g * Q.chi.prod true, (lst_iff Q hχ _).2 ⟨fun i j h => e.injective (Subtype.ext h), by rw [h3]; exact hC⟩, ?_⟩
    conv_lhs => rw [← h3]
    rw [Finset.image_image]
    exact Finset.image_congr fun i _ => vq_face Q hχ hm (hC.1 _ (e i).2).1 g
  · rintro ⟨x, u, hx, rfl⟩
    choose z hz1 hz2 hz3 hz using fun i => (lbl_iff Q hχ _).1 (hx.lbl i)
    obtain rfl : x = fun i => pp Q χ (z i) := funext hz
    obtain ⟨h1, h2⟩ := (lst_iff Q hχ z).1 hx
    have h3 : (Finset.univ.image fun i => vq Q χ m (pp Q χ (z i)) (ρ Q.cs u (lw χ (pp Q χ (z i))))) =
        (Finset.univ.image z).image fun x => VV Q χ m x (grp Q (u * Q.chi.prod true) (lq Q x)) := by
      rw [Finset.image_image]
      exact Finset.image_congr fun i _ => vq_pp Q hχ (hz1 i) u
    rw [h3]
    refine ⟨(face_zero Q hχ hm _).2 ⟨_, _, h2, rfl⟩, ?_⟩
    rw [Finset.card_image_of_injOn, Finset.card_image_of_injective _ h1, Finset.card_univ]
    exact fun x hx x' hx' h => face_inj Q hχ hm h2 _ (Finset.mem_coe.1 hx) (Finset.mem_coe.1 hx') h

include hχ hm in
theorem pure' (f : Finset (FUSS.FussVtx Q.B)) (hf : f ∈ P1OF.cpfL Q.cs χ m) : ∃ f' ∈ P1OF.cpfL Q.cs χ m, f ⊆ f' ∧ f'.card = Fintype.card Q.B := by
  obtain ⟨g, z, hg, rfl⟩ := (mem_cpfL_d Q m (rl Q hχ) hm f).1 hf
  obtain ⟨C, hC, hc, hs⟩ := P1MK.pure Q m hm g.card true g hg rfl
  refine ⟨_, (mem_cpfL_d Q m (rl Q hχ) hm _).2 ⟨C, z, hC, rfl⟩, Finset.image_subset_image hs, ?_⟩
  rw [Finset.card_image_of_injOn, hc]
  intro c h c' h' e
  unfold cv at e
  obtain ⟨e1, e2, -⟩ := FUSS.FussVtx.mk.inj e
  exact icode_inj_d (hC.1 c h) (hC.1 c' h') (Prod.ext e1 e2)

theorem lq_neg {x : ℤ × Q.B} (hx : PlQ Q x) : lq Q (-x.1, x.2) = grp Q (Q.chi.prod false) (lq Q x) := by
  have hK := HXT190.colour_prod_sq Q.cs Q.chi true
  have hJ := HXT190.colour_prod_sq Q.cs Q.chi false
  have h4 : ∀ s : ℤ, (Q.chi.prod false * Q.chi.prod true) ^ s = (Q.chi.prod true * Q.chi.prod false) ^ (-s) := fun s => by
    rw [zpow_neg, ← inv_zpow, mul_inv_rev, HXT190.colour_prod_inv, HXT190.colour_prod_inv]
  unfold PlQ at hx
  unfold lq FZ
  dsimp only
  rw [← grp_mul]
  rcases Int.emod_two_eq_zero_or_one x.1 with h | h
  · rw [ite_eq_left h, ite_eq_left (by omega), mul_one, mul_one]
    rw [decide_eq_true h] at hx
    have h1 : col Q false (om Q x.2) = om Q x.2 := col_om_other Q (by rw [hx]; decide)
    conv_rhs => rw [← h1]
    change _ = grp Q _ (grp Q (Q.chi.prod false) _)
    rw [← grp_mul, conj_zp' hJ, h4, show -x.1 / 2 = -(x.1 / 2) by omega]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [decide_eq_false (by omega)] at hx
    have h1 : col Q true (om Q x.2) = om Q x.2 := col_om_other Q (by rw [hx]; decide)
    rw [grp_mul]
    change grp Q _ (col Q true _) = _
    rw [h1]
    congr 1
    have h5 := conj_zp' (a := Q.chi.prod true) hJ (x.1 / 2)
    have h6 : Q.chi.prod false * ((Q.chi.prod true * Q.chi.prod false) ^ (x.1 / 2) * Q.chi.prod true) = (Q.chi.prod false * Q.chi.prod true) ^ (x.1 / 2) * (Q.chi.prod false * Q.chi.prod true) := by
      rw [← h5]
      simp only [mul_assoc]
      rw [← mul_assoc (Q.chi.prod false) (Q.chi.prod false), hJ, one_mul]
    rw [h6, ← zpow_add_one, h4, show -x.1 / 2 = -(x.1 / 2 + 1) by omega]

include hχ hm in
theorem mdl : Mdl Q.cs χ m (vq Q χ m) := by
  have hho := hh_order Q hχ
  have hrot : ∀ x, PlQ Q x → pp Q χ (x.1 + hh Q, pe Q x.2) = ((pp Q χ x).1 + (χ.order : ℤ), -(pp Q χ x).2) := fun x hx => by
    rw [pp_eq Q hχ, pp_eq Q hχ, up_d, map_neg, hho]
  have hcnj : ∀ x, PlQ Q x → PlQ Q (-x.1, x.2) ∧ lw χ (pp Q χ (-x.1, x.2)) = ρ Q.cs (χ.prod false * χ.prod true * χ.prod false) (lw χ (pp Q χ x)) ∧
      pp Q χ (-x.1, x.2) = cnj Q.cs χ (pp Q χ x) := by
    intro x hx
    have h1 : PlQ Q (-x.1, x.2) := by unfold PlQ at hx ⊢; dsimp only; rw [hx]; exact decide_eq_decide.2 (by omega)
    have h2 : lw χ (pp Q χ (-x.1, x.2)) = ρ Q.cs (χ.prod false * χ.prod true * χ.prod false) (lw χ (pp Q χ x)) := by
      rw [lw_pp Q hχ h1, lw_pp Q hχ hx, pr_K Q hχ, pr_J Q hχ]
      change ρ Q.cs _ _ = ρ Q.cs _ (ρ Q.cs _ _)
      rw [← F16.Glue.geometricRepresentation_mul_apply, mul_assoc, HXT190.colour_prod_sq, mul_one, F16.Glue.geometricRepresentation_mul_apply]
      exact congrArg _ (lq_neg Q hx)
    refine ⟨h1, h2, ?_⟩
    unfold cnj
    refine Prod.ext rfl ?_
    dsimp only
    rw [← h2]
    exact ((SGINST.gal Q.cs χ Q.irr).X_sub _).symm
  have hcov : ∀ {P : ℤ × (Q.B →₀ ℝ) → Prop}, (∀ x, PlQ Q x → P (pp Q χ x)) → ∀ y, FUSSP1.IsPl Q.cs χ y → P y := fun h y hy => by
    obtain ⟨x, hx, rfl⟩ := (pl_iff Q hχ y).1 hy; exact h x hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hcov fun x hx g b => ?_
    have h := VV_spec Q hχ hm hx (g * Q.chi.prod true)
    rw [vq_pp Q hχ hx]
    have h2 : ray χ m b (VV Q χ m x (grp Q (g * Q.chi.prod true) (lq Q x))) = phv (m * hh Q) (m * x.1 + bt b) (grp Q (g * Q.chi.prod true) (lq Q x)) := by
      cases b
      · rw [h.2]; exact phv_same (by simp [bt]) _
      · rw [ray_tt Q hχ, h.2, rotL_phv]; exact phv_same (by simp [bt]) _
    refine h2.trans ?_
    rw [lw_pp Q hχ hx, ROTCM.rotL_apply]
    have e1 : ρ Q.cs g (col Q true (lq Q x)) = grp Q (g * Q.chi.prod true) (lq Q x) := by rw [grp_mul]; rfl
    rw [e1]
    unfold phv
    dsimp only
    have e : (((m * x.1 + bt b : ℤ)) : ℝ) = (m : ℝ) * (x.1 : ℝ) + if b = true then 1 else 0 := by unfold bt; cases b <;> simp
    rw [e, smul_zero, smul_zero, sub_zero, _root_.add_zero, hho]
    push_cast
    rfl
  · intro v
    constructor
    · intro hv
      obtain ⟨⟨c, p⟩, hc, ⟨g, hg⟩, rfl⟩ := (mem_verts Q hχ hm v).1 hv
      dsimp only at hc hg
      subst hg
      obtain ⟨x, hx⟩ := PC_sur Q (m := m) hc
      have h3 := pos_le Q m hc
      have h4 := hx.2.2.1
      refine ⟨pp Q χ x, g * Q.chi.prod true, (lbl_iff Q hχ _).2 ⟨x, hx.2.1, by omega, by rw [← h4]; exact_mod_cast h3, rfl⟩, ?_⟩
      rw [← vq_face Q hχ hm hx.2.1]
      exact (PC_VV Q hχ hm hx g).symm
    · rintro ⟨y, g, hy, rfl⟩
      obtain ⟨x, hx, -, -, rfl⟩ := (lbl_iff Q hχ _).1 hy
      rw [vq_pp Q hχ hx]
      exact (VV_spec Q hχ hm hx _).1
  · intro y y' hy hy' g g'
    obtain ⟨x, hx, rfl⟩ := (pl_iff Q hχ y).1 hy
    obtain ⟨x', hx', rfl⟩ := (pl_iff Q hχ y').1 hy'
    rw [vq_pp Q hχ hx, vq_pp Q hχ hx', VV_fib Q hχ hm hx hx']
    have e1 : ∀ (x : ℤ × Q.B) (_ : PlQ Q x) (g : Q.G), ρ Q.cs g (lw χ (pp Q χ x)) = grp Q (g * Q.chi.prod true) (lq Q x) := fun x hx g => by
      rw [lw_pp Q hχ hx, grp_mul]; rfl
    unfold SameV
    dsimp only
    rw [e1 x hx, e1 x' hx']
    refine exists_congr fun k => ?_
    rw [sh_pp Q hχ, sgv_zp]
    exact and_congr ⟨fun h => by rw [h], fun h => pp_inj Q h⟩ Iff.rfl
  · refine hcov fun x hx g w => ?_
    rw [vq_pp Q hχ hx, vq_pp Q hχ hx, (VV_grp Q hχ hm hx _).1, ← grp_mul, mul_assoc]
  · refine hcov fun x hx g => ?_
    have h1 := up_pl Q hx
    rw [← hrot x hx, vq_pp Q hχ hx, vq_pp Q hχ h1, (VV_grp Q hχ hm hx _).2.1, up_l, map_neg]
  · refine hcov fun x hx g => ?_
    obtain ⟨h1, h2, h3⟩ := hcnj x hx
    change (R3EVEN.fuR χ m)^[m * χ.order + 2 - m] (R3EVEN.fuS χ m _) = _
    rw [vq_pp Q hχ hx, (VV_grp Q hχ hm hx _).2.2, ← h3]
    unfold vq
    rw [nd_pp, lw_pp Q hχ hx, grp_mul]; rfl
  · refine hcov fun x hx => ?_
    obtain ⟨h1, h2, h3⟩ := hcnj x hx
    rw [← h3]
    exact ⟨(pl_iff Q hχ _).2 ⟨_, h1, rfl⟩, h2⟩
  · exact full Q hχ hm
  · intro C s w h1 h2
    have h0 : ∀ y : ℤ × (Q.B →₀ ℝ), ∃ x : ℤ × Q.B, FUSSP1.IsPl Q.cs χ y → PlQ Q x ∧ y = pp Q χ x := fun y => by
      by_cases h : FUSSP1.IsPl Q.cs χ y
      · obtain ⟨x, hx⟩ := (pl_iff Q hχ y).1 h; exact ⟨x, fun _ => hx⟩
      · exact ⟨(0, Classical.choice Q.irr.1), fun h' => absurd h' h⟩
    choose q hq using h0
    have hq1 : ∀ y ∈ C, PlQ Q (q y) := fun y hy => (hq y (h1 y hy).1).1
    have hq2 : ∀ y ∈ C, y = pp Q χ (q y) := fun y hy => (hq y (h1 y hy).1).2
    have hq3 : ∀ y ∈ C, (q y).1 = y.1 := fun y hy => (congrArg Prod.fst (hq2 y hy)).symm
    refine (face_all Q hχ hm s _).2 ⟨C.image q, w * Q.chi.prod true, ⟨?_, ?_⟩, ?_⟩
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨-, a1, a2⟩ := h1 y hy
      unfold per at a2; rw [← hho] at a2
      rw [hq3 y hy]
      exact ⟨hq1 y hy, a1, by linarith⟩
    · intro z hz z' hz' hne hle
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hz'
      rw [hq3 y hy, hq3 y' hy'] at hle
      have h3 := h2 y hy y' hy' (fun e => hne (by rw [e])) hle
      rw [hq2 y hy, hq2 y' hy', pair_pp Q hχ (hq1 y' hy')] at h3
      exact h3
    · rw [Finset.image_image]
      refine Finset.image_congr fun y hy => ?_
      have := vq_pp Q hχ (m := m) (hq1 y hy) w
      rw [← hq2 y hy] at this
      exact this
  · exact pure' Q hχ hm

end Ex

/-- **the bridge**: the model exists for every finite irreducible `W` and every `m ≥ 1` -/
theorem mdl_ex {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) : ∃ vt, Mdl cs χ m vt := by
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM
  exact ⟨_, mdl Q (χ := χ) rfl hm⟩

end FUSSFAN

namespace FUSSFAN

open F1 F16 F74 FUSSP1 FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Lk

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => (B →₀ ℝ)

local notation "ρ" => CoxeterSystem.geometricRepresentation

/-- The linking relation: lifts `x`, `x'` with `0 ≤ t' - t ≤ mh + 1` and one `w ∈ W` with `v = [x; w l_x]`, `v' = [x'; w l_x']`, and `t' - t ≤ h` or `⟨d_x, l_x'⟩ = 0`. -/
def LK (m : ℕ) (vt : ℤ × V → V → FUSS.FussVtx B) (v v' : FUSS.FussVtx B) : Prop :=
  ∃ (x x' : ℤ × V) (w : W), IsPl cs χ x ∧ IsPl cs χ x' ∧ 0 ≤ x'.1 - x.1 ∧ x'.1 - x.1 < per χ m ∧
    (x'.1 - x.1 ≤ χ.order ∨ M.geometricForm x.2 (lw χ x') = 0) ∧ v = vt x (ρ cs w (lw χ x)) ∧ v' = vt x' (ρ cs w (lw χ x'))

variable (hM : IsIrreducible M) {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B}

local notation "GG" => SGINST.gal cs χ hM

local notation "gg" => SGINST.cox cs χ

theorem fr_iff {x : ℤ × V} : IsPl cs χ x ↔ x.2 ∈ (GG).Fr x.1 := (SGINST.mem_Frm cs χ).symm

include hM in
theorem sh_pl {x : ℤ × V} (hx : IsPl cs χ x) (k : ℤ) : IsPl cs χ (sh cs χ m k x) :=
  (fr_iff cs χ hM).2 ((tw cs χ hM m).mem ((fr_iff cs χ hM).1 hx) k)

include hM in
theorem lw_sh (k : ℤ) (x : ℤ × V) : lw χ (sh cs χ m k x) = (((-1 : ℝ) ^ m) ^ k) • ρ cs (gg ^ k) (lw χ x) := X_S cs χ hM m k x.2

include hM in
theorem up_pl {x : ℤ × V} (hx : IsPl cs χ x) : IsPl cs χ (x.1 + (χ.order : ℤ), -x.2) := by
  rw [fr_iff cs χ hM] at hx ⊢
  exact ((GG).neg_mem (t := x.1) (a := -x.2)).2 (by rw [neg_neg]; exact hx)

include hM in
theorem lw_up (x : ℤ × V) : lw χ (x.1 + (χ.order : ℤ), -x.2) = -lw χ x := map_neg (GG).X x.2

include hM in
theorem f_eu (a b : V) : M.geometricForm a (ρ cs gg (xv χ b)) = -M.geometricForm b (xv χ a) := by
  have h := (GG).euler a b
  rw [B_eq, B_eq] at h
  change 2 * M.geometricForm a (ρ cs gg (xv χ b)) = -(2 * M.geometricForm (xv χ a) b) at h
  rw [F16.Glue.geometricForm_comm b]; linarith

variable (hV : Mdl cs χ m vt)

include hM hV

/-- the vertex of a shifted place -/
theorem vt_sh {x : ℤ × V} (hx : IsPl cs χ x) (g g' : W) (k : ℤ) (h : ρ cs g' (ρ cs (gg ^ k) (lw χ x)) = ρ cs g (lw χ x)) :
    vt x (ρ cs g (lw χ x)) = vt (sh cs χ m k x) (ρ cs g' (lw χ (sh cs χ m k x))) := by
  rw [hV.eqv x _ hx (sh_pl cs χ hM hx k)]
  refine ⟨k, rfl, ?_⟩
  dsimp only
  rw [lw_sh cs χ hM, map_smul, h]

/-- the key step: the lifts can be changed over a pair with product 0 -/
theorem wrap {a b : ℤ × V} (ha : IsPl cs χ a) (hb : IsPl cs χ b) (h1 : 0 < b.1 - a.1) (h2 : b.1 - a.1 < per χ m)
    (h3 : M.geometricForm a.2 (lw χ b) = 0) (w : W) : LK cs χ m vt (vt b (ρ cs w (lw χ b))) (vt a (ρ cs w (lw χ a))) := by
  obtain ⟨s, hs⟩ := refl_el cs χ hM ((fr_iff cs χ hM).1 ha)
  have e1 : ρ cs s (lw χ b) = lw χ b := by rw [hs, B_eq, h3, mul_zero, zero_smul, sub_zero]
  have e2 : ρ cs s (ρ cs gg (lw χ a)) = lw χ a := by
    have h4 : (GG).B a.2 (ρ cs gg (lw χ a)) = -1 := by
      have := (GG).euler a.2 a.2
      rw [(GG).wt_self ((fr_iff cs χ hM).1 ha)] at this
      exact this
    rw [hs, h4, neg_one_smul, sub_neg_eq_add]
    have := (GG).X_sub a.2
    change lw χ a - ρ cs gg (lw χ a) = a.2 at this
    rw [← this]; abel
  refine ⟨b, sh cs χ m 1 a, w * s, hb, sh_pl cs χ hM ha 1, ?_, ?_, Or.inr ?_, ?_, ?_⟩
  · change 0 ≤ (a.1 + 1 * per χ m) - b.1; linarith
  · change (a.1 + 1 * per χ m) - b.1 < _; linarith
  · rw [lw_sh cs χ hM, map_smul, zpow_one, zpow_one]
    have := f_eu cs χ hM b.2 a.2
    change M.geometricForm b.2 (ρ cs gg (lw χ a)) = -M.geometricForm a.2 (lw χ b) at this
    rw [this, h3, neg_zero, smul_zero]
  · rw [rmul, e1]
  · refine vt_sh cs χ hM hV ha w (w * s) 1 ?_
    rw [zpow_one, rmul, e2]

/-- one step of the rotation -/
theorem swp (hm : 1 ≤ m) {a b : ℤ × V} (ha : IsPl cs χ a) (hb : IsPl cs χ b) (h1 : 0 ≤ b.1 - a.1) (h2 : b.1 - a.1 < per χ m)
    (h3 : b.1 - a.1 ≤ χ.order ∨ M.geometricForm a.2 (lw χ b) = 0) (w : W) :
    LK cs χ m vt (vt b (ρ cs w (lw χ b))) (vt (a.1 + (χ.order : ℤ), -a.2) (ρ cs w (lw χ (a.1 + (χ.order : ℤ), -a.2)))) := by
  have ho : (0 : ℤ) ≤ χ.order := by positivity
  have hp := per_pos cs χ m
  by_cases h : b.1 - a.1 ≤ χ.order
  · refine ⟨b, _, w, hb, up_pl cs χ hM ha, ?_, ?_, Or.inl ?_, rfl, rfl⟩
    · dsimp only; linarith
    · dsimp only
      unfold per
      have : (χ.order : ℤ) ≤ m * χ.order := by
        have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
        nlinarith
      linarith
    · dsimp only; linarith
  · have h4 := h3.resolve_left h
    refine wrap cs χ hM hV (up_pl cs χ hM ha) hb ?_ ?_ ?_ w
    · dsimp only; linarith
    · dsimp only; linarith
    · dsimp only; rw [map_neg, LinearMap.neg_apply, h4, neg_zero]

/-- the linking relation is invariant under `W` -/
theorem LK_act {v v' : FUSS.FussVtx B} (h : LK cs χ m vt v v') (g : W) : LK cs χ m vt (R3EVEN.fuAct cs g v) (R3EVEN.fuAct cs g v') := by
  obtain ⟨x, x', w, h1, h2, h3, h4, h5, rfl, rfl⟩ := h
  exact ⟨x, x', g * w, h1, h2, h3, h4, h5, hV.act x h1 w g, hV.act x' h2 w g⟩

/-- the linking relation and the rotation: `(v, v')` goes to `(v', R v)` -/
theorem LK_rot (hm : 1 ≤ m) {v v' : FUSS.FussVtx B} (h : LK cs χ m vt v v') : LK cs χ m vt v' (R3EVEN.fuR χ m v) := by
  obtain ⟨x, x', w, h1, h2, h3, h4, h5, rfl, rfl⟩ := h
  rw [hV.rot x h1]
  exact swp cs χ hM hV hm h1 h2 h3 h4 h5 w

omit hM hV in
theorem inv_c (z : V) : ρ cs (χ.prod false * χ.prod true * χ.prod false) (ρ cs (χ.prod false * χ.prod true * χ.prod false) z) = z := by
  have hJ := HXT190.colour_prod_sq cs χ true
  have hK := HXT190.colour_prod_sq cs χ false
  rw [← rmul, show χ.prod false * χ.prod true * χ.prod false * (χ.prod false * χ.prod true * χ.prod false) = 1 by
    calc _ = χ.prod false * χ.prod true * (χ.prod false * χ.prod false) * χ.prod true * χ.prod false := by simp only [mul_assoc]
      _ = 1 := by rw [hK, mul_one, mul_assoc (χ.prod false), hJ, mul_one, hK], rone]

omit hV in
/-- the pairing of two reflected places -/
theorem form_cnj {a b : ℤ × V} (h : M.geometricForm a.2 (lw χ b) = 0) (hb' : lw χ (cnj cs χ b) = ρ cs (χ.prod false * χ.prod true * χ.prod false) (lw χ b))
    (ha' : lw χ (cnj cs χ a) = ρ cs (χ.prod false * χ.prod true * χ.prod false) (lw χ a)) : M.geometricForm (cnj cs χ b).2 (lw χ (cnj cs χ a)) = 0 := by
  set c := χ.prod false * χ.prod true * χ.prod false
  have hJ := HXT190.colour_prod_sq cs χ true
  have hK := HXT190.colour_prod_sq cs χ false
  have hcc : c * c = 1 := by
    change χ.prod false * χ.prod true * χ.prod false * (χ.prod false * χ.prod true * χ.prod false) = 1
    calc _ = χ.prod false * χ.prod true * (χ.prod false * χ.prod false) * χ.prod true * χ.prod false := by simp only [mul_assoc]
      _ = 1 := by rw [hK, mul_one, mul_assoc (χ.prod false), hJ, mul_one, hK]
  have hgc : c * (gg * c) = gg⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    change χ.prod false * χ.prod true * χ.prod false * (χ.prod true * χ.prod false * (χ.prod false * χ.prod true * χ.prod false)) * (χ.prod true * χ.prod false) = 1
    calc _ = χ.prod false * χ.prod true * χ.prod false * χ.prod true * (χ.prod false * χ.prod false) * χ.prod true * (χ.prod false * (χ.prod true * χ.prod false)) := by
            simp only [mul_assoc]
      _ = χ.prod false * χ.prod true * χ.prod false * (χ.prod true * χ.prod true) * (χ.prod false * (χ.prod true * χ.prod false)) := by rw [hK, mul_one]; simp only [mul_assoc]
      _ = χ.prod false * χ.prod true * (χ.prod false * χ.prod false) * (χ.prod true * χ.prod false) := by rw [hJ, mul_one]; simp only [mul_assoc]
      _ = χ.prod false * (χ.prod true * χ.prod true) * χ.prod false := by rw [hK, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hJ, mul_one, hK]
  have hB : ∀ (w : W) (u v : V), M.geometricForm (ρ cs w u) (ρ cs w v) = M.geometricForm u v := fun w u v => by
    have := B_rep cs χ hM w u v
    rw [B_eq, B_eq] at this; linarith
  have h1 : (cnj cs χ b).2 = ρ cs c (lw χ b) - ρ cs gg (ρ cs c (lw χ b)) := rfl
  have h2 : ρ cs gg (ρ cs c (lw χ b)) = ρ cs c (ρ cs gg⁻¹ (lw χ b)) := by
    rw [← rmul, ← rmul, ← hgc, ← mul_assoc c c, hcc, one_mul]
  have h3 : lw χ a - ρ cs gg (lw χ a) = a.2 := (GG).X_sub a.2
  have h4 : M.geometricForm (ρ cs gg⁻¹ (lw χ b)) (lw χ a) = M.geometricForm (lw χ b) (ρ cs gg (lw χ a)) := by
    rw [← hB gg, rinv']
  rw [h1, ha', h2, map_sub, LinearMap.sub_apply, hB, hB, h4, ← map_sub, h3, F16.Glue.geometricForm_comm]
  exact h

/-- the linking relation and complex conjugation -/
theorem LK_con (hm : 1 ≤ m) {v v' : FUSS.FussVtx B} (h : LK cs χ m vt v v') : LK cs χ m vt (S12 χ m false v) (S12 χ m true v') := by
  obtain ⟨x, x', w, h1, h2, h3, h4, h5, rfl, rfl⟩ := h
  obtain ⟨p1, q1⟩ := hV.cpl x h1
  obtain ⟨p2, q2⟩ := hV.cpl x' h2
  set c := χ.prod false * χ.prod true * χ.prod false with hc
  have e1 : ∀ y : ℤ × V, lw χ (cnj cs χ y) = ρ cs c (lw χ y) → ρ cs w (lw χ y) = ρ cs (w * c) (lw χ (cnj cs χ y)) := fun y hy => by rw [hy, rmul, inv_c]
  have e2 : S12 χ m true (vt x' (ρ cs w (lw χ x'))) = R3EVEN.fuR χ m (S12 χ m false (vt x' (ρ cs w (lw χ x')))) := by
    change (R3EVEN.fuR χ m)^[_ + 1] _ = _
    rw [Function.iterate_succ_apply']; rfl
  rw [e2, hV.con x h1, hV.con x' h2, e1 x q1, e1 x' q2, hV.rot _ p2]
  refine swp cs χ hM hV hm p2 p1 ?_ ?_ ?_ (w * c)
  · change 0 ≤ -x.1 - -x'.1; linarith
  · change -x.1 - -x'.1 < _; linarith
  · rcases h5 with h5 | h5
    · left; change -x.1 - -x'.1 ≤ _; linarith
    · right; exact form_cnj cs χ hM h5 q2 q1

omit hM hV in
theorem lpr {x : B → ℤ × V} (hx : Lst cs χ m x) {i j : B} (hij : i ≠ j) (h : (x i).1 ≤ (x j).1) : M.geometricForm (x i).2 (lw χ (x j)) = 0 := by
  have h0 := hx.cpt j i hij.symm 0
  have hs : sh cs χ m 0 (x j) = x j := by
    unfold sh; rw [zero_mul, add_zero, zpow_zero, zpow_zero, one_smul, F16.Glue.geometricRepresentation_one_apply]
  rw [hs] at h0
  exact h0 (by linarith) (by have := (hx.lbl i).2.1; have := (hx.lbl j).2.2; linarith)

/-- two vertices of one facet are linked -/
theorem LK_self {x : B → ℤ × V} (hx : Lst cs χ m x) (u : W) (i j : B) : LK cs χ m vt (vt (x i) (ρ cs u (lw χ (x i)))) (vt (x j) (ρ cs u (lw χ (x j)))) := by
  have a1 := hx.lbl i
  have a2 := hx.lbl j
  have ho : (0 : ℤ) ≤ χ.order := by positivity
  by_cases hij : i = j
  · subst hij
    exact ⟨x i, x i, u, a1.1, a1.1, by rw [sub_self], by rw [sub_self]; exact per_pos cs χ m, Or.inl (by rw [sub_self]; exact ho), rfl, rfl⟩
  rcases le_or_gt (x i).1 (x j).1 with h | h
  · exact ⟨x i, x j, u, a1.1, a2.1, by linarith, by linarith [a1.2.1, a2.2.2], Or.inr (lpr cs χ hx hij h), rfl, rfl⟩
  · exact wrap cs χ hM hV a2.1 a1.1 (by linarith) (by linarith [a1.2.2, a2.2.1]) (lpr cs χ hx (Ne.symm hij) h.le) u

omit hM in
theorem edge {x x' : ℤ × V} (hx : IsPl cs χ x) (hx' : IsPl cs χ x') (h1 : 0 < x'.1 - x.1) (h2 : x'.1 - x.1 < per χ m)
    (h3 : M.geometricForm x.2 (lw χ x') = 0) (w : W) :
    ({vt x (ρ cs w (lw χ x)), vt x' (ρ cs w (lw χ x'))} : Finset (FUSS.FussVtx B)) ∈ P1OF.cpfL cs χ m := by
  have h := hV.win {x, x'} x.1 w ?_ ?_
  · rwa [Finset.image_insert, Finset.image_singleton] at h
  · intro z hz
    rcases (by simpa using hz : z = x ∨ z = x') with rfl | rfl
    · exact ⟨hx, le_rfl, by linarith⟩
    · exact ⟨hx', by linarith, by linarith⟩
  · intro z hz z' hz' hne hle
    have k1 : z = x ∨ z = x' := by simpa using hz
    have k2 : z' = x ∨ z' = x' := by simpa using hz'
    rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2 <;> rw [k1, k2] at hne hle ⊢
    · exact absurd rfl hne
    · exact h3
    · linarith
    · exact absurd rfl hne

theorem lkd_of (hm : 1 ≤ m) {a b : ℤ × V} (ha : IsPl cs χ a) (hb : IsPl cs χ b) {g : W}
    (h : LK cs χ m vt (vt a (lw χ a)) (vt b (ρ cs g (lw χ b)))) : Lkd cs χ m (a, lw χ a) (b, ρ cs g (lw χ b)) := by
  obtain ⟨x, x', w, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have k1 := (hV.eqv a x ha h1 1 w).1 (by rw [rone]; exact h6)
  rw [rone] at k1
  have k2 := (hV.eqv b x' hb h2 g w).1 h7
  have ho : (0 : ℤ) < χ.order := by have := two_le_ord cs χ hM; exact_mod_cast (by omega : 0 < χ.order)
  by_cases h : x'.1 - x.1 ≤ χ.order
  · exact Or.inr ⟨x, x', w, h1, h2, h3, h, k1, k2⟩
  · left; right
    have hE := edge cs χ hV h1 h2 (by linarith) h4 (h5.resolve_left h) w
    obtain ⟨f, hf, hs, hc⟩ := hV.pure _ hE
    obtain ⟨e, u, he, rfl⟩ := (hV.full f).1 ⟨hf, hc⟩
    have key : ∀ {z : ℤ × V} {p : V} {g' : W}, IsPl cs χ z → p = ρ cs g' (lw χ z) → vt z p ∈ (Finset.univ.image fun i => vt (e i) (ρ cs u (lw χ (e i)))) →
        InFac cs χ m e u (z, p) := by
      rintro z p g' hz rfl hmem
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
      exact ⟨i, (hV.eqv z (e i) hz (he.lbl i).1 g' u).1 hi.symm⟩
    refine ⟨e, u, he, key (g' := 1) ha (rone cs _).symm ?_, key hb rfl ?_⟩
    · rw [h6]; exact hs (Finset.mem_insert_self _ _)
    · rw [h7]; exact hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

theorem of_lkW {x y : ℤ × V} (hx : IsPl cs χ x) (hy : IsPl cs χ y) {g : W} (h : LkW cs χ m x y (ρ cs g (lw χ y))) :
    LK cs χ m vt (vt x (lw χ x)) (vt y (ρ cs g (lw χ y))) := by
  obtain ⟨h1, k, w, h2, h3, h4, h5⟩ := h
  refine ⟨x, sh cs χ m k y, w, hx, sh_pl cs χ hM hy k, h2, h3, ?_, by rw [h4], vt_sh cs χ hM hV hy g w k h5⟩
  by_cases h : (sh cs χ m k y).1 - x.1 ≤ χ.order
  · exact Or.inl h
  · exact Or.inr (h1 k (by linarith) h3)

end Lk

end FUSSFAN

namespace FUSSFAN

open F1 F16 F74 FUSSP1 FUSSRAY FUSSRED Matrix

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Al

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) {m : ℕ}

local notation "V" => (B →₀ ℝ)

local notation "ρ" => CoxeterSystem.geometricRepresentation

local notation "GG" => SGINST.gal cs χ hM

local notation "gg" => SGINST.cox cs χ

/-- the angle of a place in the copy `b` -/
noncomputable def ang (χ : Bicolouring cs) (m : ℕ) (b : Bool) (t : ℤ) : ℝ := Real.pi * ((m : ℝ) * (t : ℝ) + if b then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2)

/-- the ray of a class `[x; p]` in the copy `b` -/
noncomputable def rr (m : ℕ) (b : Bool) (x : ℤ × (B →₀ ℝ)) (p : B →₀ ℝ) : (B →₀ ℝ) × (B →₀ ℝ) := ROTCM.rotL B (ang cs χ m b x.1) (p, 0)

theorem rr_eq (b : Bool) (x : ℤ × V) (p : V) : rr cs χ m b x p = (Real.cos (ang cs χ m b x.1) • p, Real.sin (ang cs χ m b x.1) • p) := by
  unfold rr; rw [ROTCM.rotL_apply]; dsimp only; rw [smul_zero, smul_zero, sub_zero, add_zero]

include hM in
theorem bas {x : B → ℤ × V} (hx : Lst cs χ m x) : ∃ b : Module.Basis B ℝ V, ∀ i, b i = lw χ (x i) := by
  have h : ⊤ ≤ Submodule.span ℝ (Set.range fun i => lw χ (x i)) := fun v _ => by
    obtain ⟨c, hc⟩ := hx.coords cs χ hM v
    rw [hc]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨basisOfTopLeSpanOfCardEqFinrank _ h (by rw [Module.finrank_finsupp_self]), fun i => by rw [coe_basisOfTopLeSpanOfCardEqFinrank]⟩

/-- the coordinates of a point after the rotation by `-θ_i` -/
noncomputable def pr1 (b : Module.Basis B ℝ (B →₀ ℝ)) (θ : B → ℝ) (s : B → ℝ) (c : B → ℝ) : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] (B → ℝ) :=
  LinearMap.pi fun i => s i • ((Finsupp.lapply i ∘ₗ b.repr.toLinearMap) ∘ₗ LinearMap.fst ℝ (B →₀ ℝ) (B →₀ ℝ)) + c i • ((Finsupp.lapply i ∘ₗ b.repr.toLinearMap) ∘ₗ LinearMap.snd ℝ (B →₀ ℝ) (B →₀ ℝ))

theorem pr1_apply (b : Module.Basis B ℝ V) (θ s c : B → ℝ) (z : V × V) (i : B) : pr1 b θ s c z i = s i * b.repr z.1 i + c i * b.repr z.2 i := rfl

theorem ang_sub (t t' : ℤ) : ang cs χ m true t' - ang cs χ m false t = ((m : ℝ) * ((t' : ℝ) - (t : ℝ)) + 1) * Real.pi / ((m : ℝ) * χ.order + 2) := by
  unfold ang; simp only [if_true, Bool.false_eq_true, if_false]; ring

variable {x y : B → ℤ × (B →₀ ℝ)} (hm : 2 ≤ m) (hx : Lst cs χ m x) (hy : Lst cs χ m y) {u : W}
  (hl : ∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y j, ρ cs u (lw χ (y j))))

include hM hm hx hy hl

/-- the rays of a linked pair of facets are independent -/
theorem ind_pair {p q : B → ℝ} (h : ∑ i, p i • rr cs χ m false (x i) (lw χ (x i)) + ∑ j, q j • rr cs χ m true (y j) (ρ cs u (lw χ (y j))) = 0) :
    p = 0 ∧ q = 0 := by
  obtain ⟨b, hb⟩ := bas cs χ hM hx
  let P : Matrix B B ℝ := Matrix.of fun i j => b.repr (ρ cs u (lw χ (y j))) i
  have hP : ∀ j, ρ cs u (lw χ (y j)) = ∑ i, P i j • lw χ (x i) := fun j => by
    conv_lhs => rw [← b.sum_repr (ρ cs u (lw χ (y j)))]
    exact Finset.sum_congr rfl fun i _ => by rw [hb]; rfl
  have hdet := (unitProof_FUSSP1 B W M cs hM χ m hm x y hx hy u hl P hP).2.1
  let θ : B → ℝ := fun i => ang cs χ m false (x i).1
  have hdel : ∀ i i', b.repr (lw χ (x i')) i = if i' = i then 1 else 0 := fun i i' => by rw [← hb, b.repr_self, Finsupp.single_apply]
  have hq : q = 0 := by
    have h1 := congrArg (pr1 b θ (fun i => -Real.sin (θ i)) (fun i => Real.cos (θ i))) h
    have h2 : fsM χ m x y P *ᵥ q = 0 := by
      funext i
      have h3 := congrFun h1 i
      rw [map_add, map_sum, map_sum, Pi.add_apply, Finset.sum_apply, Finset.sum_apply, map_zero, Pi.zero_apply, Finset.sum_eq_zero, zero_add] at h3
      · rw [Pi.zero_apply, ← h3]
        unfold Matrix.mulVec dotProduct
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, Pi.smul_apply, pr1_apply, rr_eq, smul_eq_mul]
        dsimp only
        rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
        change P i j * Real.sin _ * q j = q j * (-Real.sin (θ i) * (Real.cos _ * P i j) + Real.cos (θ i) * (Real.sin _ * P i j))
        rw [← ang_sub cs χ, Real.sin_sub]; ring
      · intro i' _
        rw [map_smul, Pi.smul_apply, pr1_apply, rr_eq]
        dsimp only
        rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, hdel]
        split_ifs with h4
        · subst h4; simp only [smul_eq_mul, mul_one]; change p i' * (-Real.sin (θ i') * Real.cos (θ i') + Real.cos (θ i') * Real.sin (θ i')) = 0; ring
        · simp
    have h3 : IsUnit (fsM χ m x y P).det := isUnit_iff_ne_zero.2 hdet
    have h4 := congrArg (fun v => (fsM χ m x y P)⁻¹ *ᵥ v) h2
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h3] using h4
  refine ⟨?_, hq⟩
  have h1 := congrArg (pr1 b θ (fun i => Real.cos (θ i)) (fun i => Real.sin (θ i))) h
  funext i
  have h3 := congrFun h1 i
  rw [hq] at h3
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, map_zero] at h3
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i] at h3
  · rw [map_smul, Pi.smul_apply, pr1_apply, rr_eq] at h3
    dsimp only at h3
    rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, hdel, if_pos rfl] at h3
    simp only [smul_eq_mul, mul_one] at h3
    change p i * (Real.cos (θ i) * Real.cos (θ i) + Real.sin (θ i) * Real.sin (θ i)) = 0 at h3
    rw [show Real.cos (θ i) * Real.cos (θ i) + Real.sin (θ i) * Real.sin (θ i) = 1 by nlinarith [Real.sin_sq_add_cos_sq (θ i)], mul_one] at h3
    exact h3
  · intro i' _ hne
    rw [map_smul, Pi.smul_apply, pr1_apply, rr_eq]
    dsimp only
    rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, hdel, if_neg hne]
    simp
  · intro h; exact absurd (Finset.mem_univ i) h

/-- the functional of a wall: it is 1 at the removed ray, 0 at the other rays, and `< 0` at the new ray of the other facet at the wall -/
theorem sep_pair (j0 : B) : ∃ ℓ : (V × V) →ₗ[ℝ] ℝ, (∀ i, ℓ (rr cs χ m false (x i) (lw χ (x i))) = 0) ∧
    (∀ j, ℓ (rr cs χ m true (y j) (ρ cs u (lw χ (y j)))) = if j = j0 then 1 else 0) ∧
    ∀ (y' : B → ℤ × V) (u' : W), Lst cs χ m y' → (∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y' j, ρ cs u' (lw χ (y' j)))) →
      (∀ i, i ≠ j0 → y' i = y i) → y' j0 ≠ y j0 → ℓ (rr cs χ m true (y' j0) (ρ cs u' (lw χ (y' j0)))) < 0 := by
  obtain ⟨b, hb⟩ := bas cs χ hM hx
  let PP : (B → ℤ × V) → W → Matrix B B ℝ := fun y u => Matrix.of fun i j => b.repr (ρ cs u (lw χ (y j))) i
  have hP : ∀ y u j, ρ cs u (lw χ (y j)) = ∑ i, PP y u i j • lw χ (x i) := fun y u j => by
    conv_lhs => rw [← b.sum_repr (ρ cs u (lw χ (y j)))]
    exact Finset.sum_congr rfl fun i _ => by rw [hb]; rfl
  have hdet := (unitProof_FUSSP1 B W M cs hM χ m hm x y hx hy u hl _ (hP y u)).2.1
  let θ : B → ℝ := fun i => ang cs χ m false (x i).1
  have hdel : ∀ i i', b.repr (lw χ (x i')) i = if i' = i then 1 else 0 := fun i i' => by rw [← hb, b.repr_self, Finsupp.single_apply]
  set F := fsM χ m x y (PP y u) with hF
  let ψ := pr1 b θ (fun i => -Real.sin (θ i)) (fun i => Real.cos (θ i))
  have hψ0 : ∀ i, ψ (rr cs χ m false (x i) (lw χ (x i))) = 0 := fun i' => by
    funext i
    change pr1 b θ _ _ _ i = 0
    rw [pr1_apply, rr_eq]
    dsimp only
    rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, hdel]
    split_ifs with h4
    · subst h4; simp only [smul_eq_mul, mul_one]; change -Real.sin (θ i') * Real.cos (θ i') + Real.cos (θ i') * Real.sin (θ i') = 0; ring
    · simp
  have hψ1 : ∀ (y : B → ℤ × V) (u : W) j, ψ (rr cs χ m true (y j) (ρ cs u (lw χ (y j)))) = fun i => fsM χ m x y (PP y u) i j := fun y u j => by
    funext i
    change pr1 b θ _ _ _ i = _
    rw [pr1_apply, rr_eq]
    dsimp only
    rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    change -Real.sin (θ i) * (Real.cos _ * PP y u i j) + Real.cos (θ i) * (Real.sin _ * PP y u i j) = PP y u i j * Real.sin _
    rw [← ang_sub cs χ, Real.sin_sub]; ring
  refine ⟨LinearMap.proj j0 ∘ₗ (Matrix.toLin' F⁻¹) ∘ₗ ψ, fun i => ?_, fun j => ?_, fun y' u' hy' hl' h1 h2 => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hψ0, map_zero, map_zero]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hψ1, Matrix.toLin'_apply]
    have h3 : IsUnit F.det := isUnit_iff_ne_zero.2 hdet
    have h4 := congrFun (congrFun (Matrix.nonsing_inv_mul F h3) j0) j
    rw [Matrix.one_apply] at h4
    rw [show (if j = j0 then (1 : ℝ) else 0) = if j0 = j then 1 else 0 by simp only [eq_comm], ← h4]
    rfl
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hψ1, Matrix.toLin'_apply]
    have hf := unitProof_FUSSFLIP B W M cs hM χ m hm x y y' hx hy hy' u u' hl hl' j0 h1 h2 _ _ (hP y u) (hP y' u')
    have h5 : fsM χ m x y' (PP y' u') = F.updateCol j0 fun i => fsM χ m x y' (PP y' u') i j0 := by
      ext i j
      by_cases hj : j = j0
      · subst hj; rw [Matrix.updateCol_self]
      · rw [Matrix.updateCol_ne hj, hF]
        change PP y' u' i j * Real.sin _ = PP y u i j * Real.sin _
        have h6 : ρ cs u' (lw χ (y' j)) = ρ cs u (lw χ (y j)) := vec_eq cs χ hM hm hx hy hy' hl hl' (h1 j hj)
        have h7 : PP y' u' i j = PP y u i j := congrArg (fun v => b.repr v i) h6
        rw [h7, h1 j hj]
    change (F⁻¹ *ᵥ fun i => fsM χ m x y' (PP y' u') i j0) j0 < 0
    rw [h5, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec] at hf
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    have h8 : F.det⁻¹ * (F.adjugate *ᵥ fun i => fsM χ m x y' (PP y' u') i j0) j0 = (F.det * (F.adjugate *ᵥ fun i => fsM χ m x y' (PP y' u') i j0) j0) * (F.det⁻¹ * F.det⁻¹) := by
      field_simp
    rw [h8]
    exact mul_neg_of_neg_of_pos hf (mul_self_pos.2 (inv_ne_zero hdet))

end Al

end FUSSFAN

namespace FUSSFAN

open F1 F16 F74 FUSSP1 FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Cx

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => (B →₀ ℝ)

local notation "ρ" => CoxeterSystem.geometricRepresentation

local notation "Vx" => FUSS.FussVtx B

/-- a maximal face of `CPF^(m)(W)` -/
def Fa (m : ℕ) (A : Finset (FUSS.FussVtx B)) : Prop := A ∈ P1OF.cpfL cs χ m ∧ A.card = Fintype.card B

/-- the vertex set of a pair of faces, one in each copy -/
noncomputable def cc (A A' : Finset (FUSS.FussVtx B)) : Finset (Cop Bool (FUSS.FussVtx B)) := A.image (Cop.mk false) ∪ A'.image (Cop.mk true)

/-- a linked pair of maximal faces -/
def Pr (m : ℕ) (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) (A A' : Finset (FUSS.FussVtx B)) : Prop :=
  Fa cs χ m A ∧ Fa cs χ m A' ∧ ∀ v ∈ A, ∀ v' ∈ A', LK cs χ m vt v v'

open Classical in
/-- **the complex**: all subsets of the vertex sets of the linked pairs -/
noncomputable def Xi (m : ℕ) (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) : Finset (Finset (Cop Bool (FUSS.FussVtx B))) :=
  ((P1OF.cpfL cs χ m ×ˢ P1OF.cpfL cs χ m).filter fun p => Pr cs χ m vt p.1 p.2).biUnion fun p => (cc p.1 p.2).powerset

variable {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B}

theorem mem_Xi {c : Finset (Cop Bool Vx)} : c ∈ Xi cs χ m vt ↔ ∃ A A', Pr cs χ m vt A A' ∧ c ⊆ cc A A' := by
  classical
  unfold Xi
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨A, A'⟩, h, hc⟩
    exact ⟨A, A', (Finset.mem_filter.1 h).2, Finset.mem_powerset.1 hc⟩
  · rintro ⟨A, A', h, hc⟩
    exact ⟨(A, A'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h.1.1, h.2.1.1⟩, h⟩, Finset.mem_powerset.2 hc⟩

omit [Fintype B] [DecidableEq B] in
theorem mem_cc {A A' : Finset Vx} {a : Cop Bool Vx} : a ∈ cc A A' ↔ (a.cp = false ∧ a.vx ∈ A) ∨ (a.cp = true ∧ a.vx ∈ A') := by
  unfold cc
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  obtain ⟨b, v⟩ := a
  constructor
  · rintro (⟨w, h, e⟩ | ⟨w, h, e⟩)
    · obtain ⟨e1, e2⟩ := Cop.mk.inj e; exact Or.inl ⟨e1.symm, e2 ▸ h⟩
    · obtain ⟨e1, e2⟩ := Cop.mk.inj e; exact Or.inr ⟨e1.symm, e2 ▸ h⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨v, h2, by rw [← h1]⟩
    · exact Or.inr ⟨v, h2, by rw [← h1]⟩

omit [Fintype B] [DecidableEq B] in
theorem cc_sub {A A' C C' : Finset Vx} : cc A A' ⊆ cc C C' ↔ A ⊆ C ∧ A' ⊆ C' := by
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · rcases mem_cc.1 (h (mem_cc.2 (Or.inl ⟨rfl, hv⟩) : (⟨false, v⟩ : Cop Bool Vx) ∈ _)) with h | h
      · exact h.2
      · exact absurd h.1 (by simp)
    · rcases mem_cc.1 (h (mem_cc.2 (Or.inr ⟨rfl, hv⟩) : (⟨true, v⟩ : Cop Bool Vx) ∈ _)) with h | h
      · exact absurd h.1 (by simp)
      · exact h.2
  · rintro ⟨h1, h2⟩ a ha
    rcases mem_cc.1 ha with h | h
    · exact mem_cc.2 (Or.inl ⟨h.1, h1 h.2⟩)
    · exact mem_cc.2 (Or.inr ⟨h.1, h2 h.2⟩)

omit [Fintype B] [DecidableEq B] in
theorem cc_card (A A' : Finset Vx) : (cc A A').card = A.card + A'.card := by
  unfold cc
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (mk_inj _), Finset.card_image_of_injective _ (mk_inj _)]
  rw [Finset.disjoint_left]
  intro a h1 h2
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨w, -, h⟩ := Finset.mem_image.1 h2
  exact absurd (Cop.mk.inj h).1 (by simp)

omit [Fintype B] [DecidableEq B] in
theorem cc_sum {E : Type*} [AddCommMonoid E] (A A' : Finset Vx) (F : Cop Bool Vx → E) :
    ∑ a ∈ cc A A', F a = ∑ v ∈ A, F ⟨false, v⟩ + ∑ v ∈ A', F ⟨true, v⟩ := by
  unfold cc
  rw [Finset.sum_union, Finset.sum_image fun _ _ _ _ h => mk_inj _ h, Finset.sum_image fun _ _ _ _ h => mk_inj _ h]
  rw [Finset.disjoint_left]
  intro a h1 h2
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨w, -, h⟩ := Finset.mem_image.1 h2
  exact absurd (Cop.mk.inj h).1 (by simp)

theorem cc_eq {A A' C C' : Finset Vx} (h : Pr cs χ m vt A A') (h' : Pr cs χ m vt C C') (hs : cc A A' ⊆ cc C C') : A = C ∧ A' = C' := by
  obtain ⟨h1, h2⟩ := cc_sub.1 hs
  exact ⟨Finset.eq_of_subset_of_card_le h1 (by rw [h.1.2, h'.1.2]), Finset.eq_of_subset_of_card_le h2 (by rw [h.2.1.2, h'.2.1.2])⟩

/-- the facets are the pairs -/
theorem fac_iff {c : Finset (Cop Bool Vx)} : c ∈ facets (Xi cs χ m vt) ↔ ∃ A A', Pr cs χ m vt A A' ∧ c = cc A A' := by
  rw [F1.Glue.mem_facets_iff]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨A, A', h, hc⟩ := (mem_Xi cs χ).1 h1
    exact ⟨A, A', h, h2 _ ((mem_Xi cs χ).2 ⟨A, A', h, le_rfl⟩) hc⟩
  · rintro ⟨A, A', h, rfl⟩
    refine ⟨(mem_Xi cs χ).2 ⟨A, A', h, le_rfl⟩, fun t ht hs => ?_⟩
    obtain ⟨C, C', h', hc⟩ := (mem_Xi cs χ).1 ht
    obtain ⟨rfl, rfl⟩ := cc_eq cs χ h h' (hs.trans hc)
    exact Finset.Subset.antisymm hs hc

variable (hM : IsIrreducible M) (hV : Mdl cs χ m vt) (hm : 1 ≤ m)

include hM hV hm

theorem vfacts {v : Vx} (hv : v ∈ verts (P1OF.cpfL cs χ m)) :
    R3EVEN.fuR χ m v ∈ verts (P1OF.cpfL cs χ m) ∧ (R3EVEN.fuR χ m)^[m * χ.order + 2] v = v ∧
    ROTCM.rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ray χ m false v) = ray χ m true v ∧
    ROTCM.rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ray χ m true (R3EVEN.fuR χ m v)) = ray χ m false v := by
  have h := unitProof_FUSSRAY B W M cs hM χ m hm
  have h1 := h.1 v hv
  exact ⟨h1.2.1, (h.2.2.2.1 v hv).1, h1.2.2.2.1, h1.2.2.2.2.1⟩

theorem cpx : IsComplex (P1OF.cpfL cs χ m) := by
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM
  exact FUSSRAY.cpf_cx Q rfl hm

theorem fa_vert {A : Finset Vx} (hA : A ∈ P1OF.cpfL cs χ m) {v : Vx} (hv : v ∈ A) : v ∈ verts (P1OF.cpfL cs χ m) := by
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM
  exact FUSSRAY.face_vert Q rfl hm hA hv

omit hM hm in
/-- a list of places in one window with products 0 gives a maximal face -/
theorem win_fa {z : B → ℤ × V} {s : ℤ} {g : W} (h1 : ∀ i, IsPl cs χ (z i) ∧ s ≤ (z i).1 ∧ (z i).1 < s + per χ m)
    (h2 : ∀ i j, z i ≠ z j → (z i).1 ≤ (z j).1 → M.geometricForm (z i).2 (lw χ (z j)) = 0) :
    (Finset.univ.image fun i => vt (z i) (ρ cs g (lw χ (z i)))) ∈ P1OF.cpfL cs χ m := by
  have h := hV.win (Finset.univ.image z) s g ?_ ?_
  · rwa [Finset.image_image] at h
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact h1 i
  · intro x hx x' hx' hne hle
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx'
    exact h2 i j hne hle

theorem R_inj {v v' : Vx} (hv : v ∈ verts (P1OF.cpfL cs χ m)) (hv' : v' ∈ verts (P1OF.cpfL cs χ m)) (h : R3EVEN.fuR χ m v = R3EVEN.fuR χ m v') : v = v' := by
  rw [← (vfacts cs χ hM hV hm hv).2.1, ← (vfacts cs χ hM hV hm hv').2.1, Function.iterate_succ_apply, Function.iterate_succ_apply _ _ v', h]

/-- the rotation keeps the maximal faces -/
theorem Fa_R {A : Finset Vx} (hA : Fa cs χ m A) : Fa cs χ m (A.image (R3EVEN.fuR χ m)) := by
  constructor
  · obtain ⟨x, u, hx, rfl⟩ := (hV.full A).1 hA
    rw [Finset.image_image]
    have h := win_fa cs χ hV (z := fun i => ((x i).1 + (χ.order : ℤ), -(x i).2)) (s := χ.order) (g := u) (fun i => ⟨up_pl cs χ hM (hx.lbl i).1, ?_, ?_⟩) ?_
    · convert h using 1
      exact Finset.image_congr fun i _ => hV.rot (x i) (hx.lbl i).1 u
    · dsimp only; linarith [(hx.lbl i).2.1]
    · dsimp only; linarith [(hx.lbl i).2.2]
    · intro i j hne hle
      dsimp only at hle ⊢
      rw [lw_up cs χ hM, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
      exact lpr cs χ hx (fun e => hne (by rw [e])) (by linarith)
  · rw [Finset.card_image_of_injOn, hA.2]
    intro v hv v' hv' h
    exact R_inj cs χ hM hV hm (fa_vert cs χ hM hV hm hA.1 hv) (fa_vert cs χ hM hV hm hA.1 hv') h

theorem Fa_Rit {A : Finset Vx} (hA : Fa cs χ m A) (k : ℕ) : Fa cs χ m (A.image (R3EVEN.fuR χ m)^[k]) := by
  induction k with
  | zero => simpa using hA
  | succ k ih =>
    have := Fa_R cs χ hM hV hm ih
    rw [Finset.image_image, ← Function.iterate_succ'] at this
    exact this

omit hM in
/-- the group keeps the maximal faces -/
theorem Fa_W {A : Finset Vx} (hA : Fa cs χ m A) (w : W) : Fa cs χ m (A.image (R3EVEN.fuAct cs w)) := by
  obtain ⟨x, u, hx, rfl⟩ := (hV.full A).1 hA
  refine (hV.full _).2 ⟨x, w * u, hx, ?_⟩
  rw [Finset.image_image]
  exact Finset.image_congr fun i _ => hV.act (x i) (hx.lbl i).1 u w

/-- the linking relation goes from `(v, v')` to `(R^(L-1) v', v)` -/
theorem LK_zt {v v' : Vx} (hv : v ∈ verts (P1OF.cpfL cs χ m)) (h : LK cs χ m vt v v') : LK cs χ m vt ((R3EVEN.fuR χ m)^[m * χ.order + 1] v') v := by
  have h1 : ∀ k : ℕ, LK cs χ m vt ((R3EVEN.fuR χ m)^[k] v) ((R3EVEN.fuR χ m)^[k] v') := fun k => by
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact LK_rot cs χ hM hV hm (LK_rot cs χ hM hV hm ih)
  have h2 := LK_rot cs χ hM hV hm (h1 (m * χ.order + 1))
  rw [← Function.iterate_succ_apply' (R3EVEN.fuR χ m), (vfacts cs χ hM hV hm hv).2.1] at h2
  exact h2

omit [Fintype B] [DecidableEq B] [Finite W] hM hV hm in
theorem im_cc [Fintype B] (A A' : Finset Vx) : (cc A A').image (FUSSA1.zt χ m) = cc (A'.image (R3EVEN.fuR χ m)^[m * χ.order + 1]) A := by
  unfold cc
  rw [Finset.image_union, Finset.image_image, Finset.image_image, Finset.image_image, Finset.union_comm]
  rfl

omit [DecidableEq B] [Finite W] hM hV hm in
theorem im_lft (T : Bool → Vx → Vx) (A A' : Finset Vx) : (cc A A').image (lft T) = cc (A.image (T false)) (A'.image (T true)) := by
  unfold cc
  rw [Finset.image_union, Finset.image_image, Finset.image_image, Finset.image_image, Finset.image_image]
  rfl

theorem Pr_zt {A A' : Finset Vx} (h : Pr cs χ m vt A A') : Pr cs χ m vt (A'.image (R3EVEN.fuR χ m)^[m * χ.order + 1]) A := by
  refine ⟨Fa_Rit cs χ hM hV hm h.2.1 _, h.1, fun v hv v' hv' => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
  exact LK_zt cs χ hM hV hm (fa_vert cs χ hM hV hm h.1.1 hv') (h.2.2 _ hv' _ hw)

theorem Pr_R {A A' : Finset Vx} (h : Pr cs χ m vt A A') : Pr cs χ m vt (A.image (R3EVEN.fuR χ m)) (A'.image (R3EVEN.fuR χ m)) := by
  refine ⟨Fa_R cs χ hM hV hm h.1, Fa_R cs χ hM hV hm h.2.1, fun v hv v' hv' => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hv'
  exact LK_rot cs χ hM hV hm (LK_rot cs χ hM hV hm (h.2.2 _ hw _ hw'))

omit hM in
theorem Pr_W {A A' : Finset Vx} (h : Pr cs χ m vt A A') (g : W) : Pr cs χ m vt (A.image (R3EVEN.fuAct cs g)) (A'.image (R3EVEN.fuAct cs g)) := by
  refine ⟨Fa_W cs χ hV hm h.1 g, Fa_W cs χ hV hm h.2.1 g, fun v hv v' hv' => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hv'
  obtain ⟨x, x', w, h1, h2, h3, h4, h5, rfl, rfl⟩ := h.2.2 _ hw _ hw'
  exact ⟨x, x', g * w, h1, h2, h3, h4, h5, hV.act x h1 w g, hV.act x' h2 w g⟩

/-- conjugation keeps the maximal faces -/
theorem Fa_S {A : Finset Vx} (hA : Fa cs χ m A) : Fa cs χ m (A.image (S12 χ m false)) := by
  have hR := unitProof_FUSSRAY B W M cs hM χ m hm
  constructor
  · obtain ⟨x, u, hx, rfl⟩ := (hV.full A).1 hA
    rw [Finset.image_image]
    have h := win_fa cs χ hV (z := fun i => cnj cs χ (x i)) (s := 1 - per χ m) (g := u * (χ.prod false * χ.prod true * χ.prod false))
      (fun i => ⟨(hV.cpl _ (hx.lbl i).1).1, ?_, ?_⟩) ?_
    · convert h using 1
      refine Finset.image_congr fun i _ => ?_
      dsimp only [Function.comp_apply]
      rw [hV.con (x i) (hx.lbl i).1 u, (hV.cpl _ (hx.lbl i).1).2, rmul, inv_c]
    · change 1 - per χ m ≤ -(x i).1; linarith [(hx.lbl i).2.2]
    · change -(x i).1 < 1 - per χ m + per χ m; linarith [(hx.lbl i).2.1]
    · intro i j hne hle
      change -(x i).1 ≤ -(x j).1 at hle
      exact form_cnj cs χ hM (lpr cs χ hx (fun e => hne (by rw [e])) (by linarith)) (hV.cpl _ (hx.lbl i).1).2 (hV.cpl _ (hx.lbl j).1).2
  · rw [Finset.card_image_of_injOn, hA.2]
    intro v hv v' hv' h
    have k1 := fa_vert cs χ hM hV hm hA.1 hv
    have k2 := fa_vert cs χ hM hV hm hA.1 hv'
    have e1 := (hR.1 v k1).2.2.2.2.2.1
    have e2 := (hR.1 v' k2).2.2.2.2.2.1
    change cj _ = ray χ m false (S12 χ m false v) at e1
    change cj _ = ray χ m false (S12 χ m false v') at e2
    rw [h, ← e2] at e1
    have e3 : ray χ m false v = ray χ m false v' := by
      have := congrArg cj e1
      unfold cj at this; simpa using this
    exact ((hR.2.1 v k1 false).2 v' k2 false 1 one_pos (by rw [one_smul]; exact e3)).2

theorem Pr_S {A A' : Finset Vx} (h : Pr cs χ m vt A A') : Pr cs χ m vt (A.image (S12 χ m false)) (A'.image (S12 χ m true)) := by
  have e : A'.image (S12 χ m true) = (A'.image (S12 χ m false)).image (R3EVEN.fuR χ m) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun v _ => ?_
    change (R3EVEN.fuR χ m)^[_ + 1] _ = _
    rw [Function.iterate_succ_apply']; rfl
  refine ⟨Fa_S cs χ hM hV hm h.1, by rw [e]; exact Fa_R cs χ hM hV hm (Fa_S cs χ hM hV hm h.2.1), fun v hv v' hv' => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hv'
  exact LK_con cs χ hM hV hm (h.2.2 _ hw _ hw')

/-- the faces in one copy are the faces of `CPF^(m)(W)` -/
theorem halves (b : Bool) (s : Finset Vx) : s.image (Cop.mk b) ∈ Xi cs χ m vt ↔ s ∈ P1OF.cpfL cs χ m := by
  rw [mem_Xi]
  constructor
  · rintro ⟨A, A', h, hs⟩
    have h1 : s ⊆ if b then A' else A := fun v hv => by
      rcases mem_cc.1 (hs (Finset.mem_image_of_mem _ hv)) with h | h
      · dsimp only at h; rw [h.1]; exact h.2
      · dsimp only at h; rw [h.1]; exact h.2
    cases b
    · exact (cpx cs χ hM hV hm).2 _ h.1.1 _ h1
    · exact (cpx cs χ hM hV hm).2 _ h.2.1.1 _ h1
  · intro hs
    obtain ⟨f, hf, h1, h2⟩ := hV.pure s hs
    obtain ⟨x, u, hx, rfl⟩ := (hV.full f).1 ⟨hf, h2⟩
    refine ⟨_, _, ⟨⟨hf, h2⟩, ⟨hf, h2⟩, fun v hv v' hv' => ?_⟩, fun a ha => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv'
      exact LK_self cs χ hM hV hx u i j
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
      cases b
      · exact mem_cc.2 (Or.inl ⟨rfl, h1 hv⟩)
      · exact mem_cc.2 (Or.inr ⟨rfl, h1 hv⟩)

end Cx

end FUSSFAN

namespace FUSSFAN

open F1 F16 F74 FUSSP1 FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Wl

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => (B →₀ ℝ)

local notation "ρ" => CoxeterSystem.geometricRepresentation

local notation "Vx" => FUSS.FussVtx B

variable {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B}

/-- the vertices of a list, moved by `g` -/
noncomputable def vl (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) (g : W) (x : B → ℤ × (B →₀ ℝ)) (i : B) : FUSS.FussVtx B := vt (x i) (ρ cs g (lw χ (x i)))

theorem wL_rr (g : W) (b : Bool) (x : ℤ × V) (p : V) : wL cs g (rr cs χ m b x p) = rr cs χ m b x (ρ cs g p) := by
  rw [rr_eq, rr_eq]; unfold wL; rw [LinearMap.prodMap_apply, map_smul, map_smul]

theorem wL_inj (g : W) {z z' : V × V} (h : wL cs g z = wL cs g z') : z = z' := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  unfold wL at h1 h2
  rw [LinearMap.prodMap_apply, LinearMap.prodMap_apply] at h1 h2
  dsimp only at h1 h2
  refine Prod.ext ?_ ?_
  · rw [← rinv cs g z.1, h1, rinv]
  · rw [← rinv cs g z.2, h2, rinv]

variable (hM : IsIrreducible M) (hV : Mdl cs χ m vt)

include hV

theorem ray_vl {x : B → ℤ × V} (hx : Lst cs χ m x) (g : W) (b : Bool) (i : B) : ray χ m b (vl cs χ vt g x i) = rr cs χ m b (x i) (ρ cs g (lw χ (x i))) :=
  hV.ray (x i) (hx.lbl i).1 g b

theorem vl_eq {x y : B → ℤ × V} (hx : Lst cs χ m x) (hy : Lst cs χ m y) {g g' : W} {i j : B} (h : vl cs χ vt g x i = vl cs χ vt g' y j) :
    y j = x i ∧ ρ cs g' (lw χ (y j)) = ρ cs g (lw χ (x i)) := by
  obtain ⟨k, h1, h2⟩ := (hV.eqv (x i) (y j) (hx.lbl i).1 (hy.lbl j).1 g g').1 h
  dsimp only at h1 h2
  obtain ⟨rfl, h3⟩ := same_lbl cs χ m (hx.lbl i) (hy.lbl j) h1
  refine ⟨h3, ?_⟩
  rw [zpow_zero, one_smul] at h2
  exact h2

theorem vl_inj {x : B → ℤ × V} (hx : Lst cs χ m x) (g : W) : Function.Injective (vl cs χ vt g x) :=
  fun i j h => (hx.inj (vl_eq cs χ hV hx hx h).1).symm

include hM in
theorem nf (hm : 1 ≤ m) {x y : B → ℤ × V} (hx : Lst cs χ m x) (hy : Lst cs χ m y) {g g' : W} (hl : ∀ i j, LK cs χ m vt (vl cs χ vt g x i) (vl cs χ vt g' y j)) (i j : B) :
    Lkd cs χ m (x i, lw χ (x i)) (y j, ρ cs (g⁻¹ * g') (lw χ (y j))) := by
  refine lkd_of cs χ hM hV hm (hx.lbl i).1 (hy.lbl j).1 ?_
  have h := LK_act cs χ hM hV (hl i j) g⁻¹
  unfold vl at h
  rw [hV.act _ (hx.lbl i).1, hV.act _ (hy.lbl j).1, inv_mul_cancel, rone] at h
  exact h

/-- a second maximal face at a wall, with a list that agrees with the first list off the wall -/
theorem align {y : B → ℤ × V} (hy : Lst cs χ m y) {g : W} {C : Finset Vx} (hC : Fa cs χ m C) (j0 : B)
    (hs : (Finset.univ.image (vl cs χ vt g y)).erase (vl cs χ vt g y j0) ⊆ C) :
    ∃ (z : B → ℤ × V) (g' : W), Lst cs χ m z ∧ C = Finset.univ.image (vl cs χ vt g' z) ∧ ∀ i, i ≠ j0 → vl cs χ vt g' z i = vl cs χ vt g y i := by
  classical
  obtain ⟨x, u, hx, rfl⟩ := (hV.full C).1 hC
  have h1 : ∀ i, ∃ k, i ≠ j0 → vl cs χ vt u x k = vl cs χ vt g y i := fun i => by
    by_cases hi : i = j0
    · exact ⟨i, fun h => absurd hi h⟩
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (hs (Finset.mem_erase.2 ⟨fun h => hi (vl_inj cs χ hV hy g h), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩))
      exact ⟨k, fun _ => hk⟩
  choose f hf using h1
  obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq (α := B) (β := B) (t := Finset.univ) (by rw [Finset.card_univ]) (s := Finset.univ.erase j0) (f := f)
    (Finset.subset_univ _) (fun i hi j hj h => by
      have hi' := Finset.ne_of_mem_erase (Finset.mem_coe.1 hi)
      have hj' := Finset.ne_of_mem_erase (Finset.mem_coe.1 hj)
      exact vl_inj cs χ hV hy g (by rw [← hf i hi', ← hf j hj', h]))
  refine ⟨fun i => x (e i), u, ⟨fun i => hx.lbl _, fun i j h => e.injective (Subtype.ext (hx.inj h)), fun i j h k => hx.cpt _ _ (fun h' => h (e.injective (Subtype.ext h'))) k⟩, ?_, fun i hi => ?_⟩
  · ext v
    rw [Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨k, -, rfl⟩
      exact ⟨e.symm ⟨k, Finset.mem_univ k⟩, Finset.mem_univ _, by unfold vl; dsimp only; rw [e.apply_symm_apply]⟩
    · rintro ⟨k, -, rfl⟩
      exact ⟨e k, Finset.mem_univ _, rfl⟩
  · have h := he i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
    rw [← hf i hi, ← h]; rfl

theorem im_eq {y z : B → ℤ × V} {g g' : W} (h : ∀ i, vl cs χ vt g' z i = vl cs χ vt g y i) : Finset.univ.image (vl cs χ vt g' z) = Finset.univ.image (vl cs χ vt g y) :=
  Finset.image_congr fun i _ => h i

variable (hm : 2 ≤ m)

include hM hm

/-- the rays of a pair are independent -/
theorem ind {A A' : Finset Vx} (h : Pr cs χ m vt A A') (l : Cop Bool Vx → ℝ) (h0 : ∑ a ∈ cc A A', l a • ray χ m a.cp a.vx = 0) : ∀ a ∈ cc A A', l a = 0 := by
  obtain ⟨hA, hA', hl⟩ := h
  obtain ⟨x, g, hx, rfl⟩ := (hV.full A).1 hA
  obtain ⟨y, g', hy, rfl⟩ := (hV.full A').1 hA'
  have hl' := nf cs χ hM hV (by omega) hx hy (g := g) (g' := g') fun i j => hl _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  change ∑ a ∈ cc (Finset.univ.image (vl cs χ vt g x)) (Finset.univ.image (vl cs χ vt g' y)), l a • ray χ m a.cp a.vx = 0 at h0
  rw [cc_sum, Finset.sum_image fun _ _ _ _ h => vl_inj cs χ hV hx g h, Finset.sum_image fun _ _ _ _ h => vl_inj cs χ hV hy g' h] at h0
  have h1 : wL cs g (∑ i, l ⟨false, vl cs χ vt g x i⟩ • rr cs χ m false (x i) (lw χ (x i)) + ∑ j, l ⟨true, vl cs χ vt g' y j⟩ • rr cs χ m true (y j) (ρ cs (g⁻¹ * g') (lw χ (y j)))) = wL cs g 0 := by
    rw [map_zero, map_add, map_sum, map_sum, ← h0]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, wL_rr, ray_vl cs χ hV hx]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, wL_rr, ray_vl cs χ hV hy, ← rmul, mul_inv_cancel_left]
  obtain ⟨h2, h3⟩ := ind_pair cs χ hM hm hx hy hl' (wL_inj cs g h1)
  intro a ha
  obtain ⟨b, v⟩ := a
  rcases mem_cc.1 ha with ⟨rfl, h4⟩ | ⟨rfl, h4⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h4; exact congrFun h2 i
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h4; exact congrFun h3 i

/-- **the second facet at a wall** in the second copy: there is exactly one -/
theorem wall_ex {A A' : Finset Vx} (h : Pr cs χ m vt A A') {v : Vx} (hv : v ∈ A') : ∃! C, Pr cs χ m vt A C ∧ C ≠ A' ∧ A'.erase v ⊆ C := by
  obtain ⟨hA, hA', hl⟩ := h
  obtain ⟨x, g, hx, rfl⟩ := (hV.full A).1 hA
  obtain ⟨y, g', hy, rfl⟩ := (hV.full A').1 hA'
  obtain ⟨j0, -, rfl⟩ := Finset.mem_image.1 hv
  have hl' := nf cs χ hM hV (by omega) hx hy (g := g) (g' := g') fun i j => hl _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  obtain ⟨y', u', hy', h1, h2, h3, h4⟩ := unitProof_FUSSSEC B W M cs hM χ m hm x y hx hy _ hl' j0
  have h5 : ∀ i, i ≠ j0 → vl cs χ vt (g * u') y' i = vl cs χ vt g' y i := fun i hi => by
    unfold vl
    rw [rmul, h3 i hi, h1 i hi, ← rmul, mul_inv_cancel_left]
  have hex : Pr cs χ m vt (Finset.univ.image (vl cs χ vt g x)) (Finset.univ.image (vl cs χ vt (g * u') y')) ∧ Finset.univ.image (vl cs χ vt (g * u') y') ≠ Finset.univ.image (vl cs χ vt g' y) ∧
      (Finset.univ.image (vl cs χ vt g' y)).erase (vl cs χ vt g' y j0) ⊆ Finset.univ.image (vl cs χ vt (g * u') y') := by
   refine ⟨⟨hA, (hV.full _).2 ⟨y', g * u', hy', rfl⟩, ?_⟩, ?_, ?_⟩
   · intro v hv v' hv'
     obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
     obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv'
     have h6 := LK_act cs χ hM hV (of_lkW cs χ hM hV (hx.lbl i).1 (hy'.lbl j).1 (h4 i j)) g
     have h7 : vt (x i) (lw χ (x i)) = vt (x i) (ρ cs 1 (lw χ (x i))) := by rw [rone]
     rw [h7, hV.act _ (hx.lbl i).1, hV.act _ (hy'.lbl j).1, mul_one] at h6
     exact h6
   · intro he
     have h6 : vl cs χ vt (g * u') y' j0 ∈ Finset.univ.image (vl cs χ vt g' y) := by
       rw [show Finset.univ.image (vl cs χ vt g' y) = _ from he.symm]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
     obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h6
     have h7 := (vl_eq cs χ hV hy hy' hk).1
     by_cases hkj : k = j0
     · rw [hkj] at h7; exact h2 h7
     · rw [← h1 k hkj] at h7; exact hkj (hy'.inj h7).symm
   · intro v hv
     obtain ⟨h6, h7⟩ := Finset.mem_erase.1 hv
     obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h7
     have hi : i ≠ j0 := fun e => h6 (by rw [e])
     change vl cs χ vt g' y i ∈ _
     rw [← h5 i hi]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨_, hex, ?_⟩
  ·
    have key : ∀ C, Pr cs χ m vt (Finset.univ.image (vl cs χ vt g x)) C → C ≠ Finset.univ.image (vl cs χ vt g' y) →
        (Finset.univ.image (vl cs χ vt g' y)).erase (vl cs χ vt g' y j0) ⊆ C → ∃ (z : B → ℤ × V) (k : W), Lst cs χ m z ∧ C = Finset.univ.image (vl cs χ vt k z) ∧
        (∀ i, i ≠ j0 → vl cs χ vt k z i = vl cs χ vt g' y i) ∧ (∀ i, i ≠ j0 → z i = y i) ∧
        (∀ i j, Lkd cs χ m (x i, lw χ (x i)) (z j, ρ cs (g⁻¹ * k) (lw χ (z j)))) ∧ vl cs χ vt k z j0 ≠ vl cs χ vt g' y j0 := by
      intro C hC hne hs
      obtain ⟨z, k, hz, rfl, h6⟩ := align cs χ hV hy hC.2.1 j0 hs
      refine ⟨z, k, hz, rfl, h6, fun i hi => (vl_eq cs χ hV hy hz (h6 i hi).symm).1, ?_, ?_⟩
      · exact nf cs χ hM hV (by omega) hx hz fun i j => hC.2.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      · intro h7
        refine hne (im_eq cs χ hV fun i => ?_)
        by_cases hi : i = j0
        · rw [hi]; exact h7
        · exact h6 i hi
    have back : ∀ {z z' : B → ℤ × V} {k k' : W}, z j0 = z' j0 → ρ cs (g⁻¹ * k) (lw χ (z j0)) = ρ cs (g⁻¹ * k') (lw χ (z' j0)) → vl cs χ vt k z j0 = vl cs χ vt k' z' j0 := by
      intro z z' k k' e1 e2
      have e3 := congrArg (ρ cs g) e2
      rw [← rmul, ← rmul, mul_inv_cancel_left, mul_inv_cancel_left] at e3
      unfold vl; rw [e3, e1]
    have fin : ∀ C C', (Pr cs χ m vt (Finset.univ.image (vl cs χ vt g x)) C ∧ C ≠ Finset.univ.image (vl cs χ vt g' y) ∧ (Finset.univ.image (vl cs χ vt g' y)).erase (vl cs χ vt g' y j0) ⊆ C) →
        (Pr cs χ m vt (Finset.univ.image (vl cs χ vt g x)) C' ∧ C' ≠ Finset.univ.image (vl cs χ vt g' y) ∧ (Finset.univ.image (vl cs χ vt g' y)).erase (vl cs χ vt g' y j0) ⊆ C') → C = C' := by
      rintro C C' ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
      obtain ⟨z, k, hz, rfl, p1, p2, p3, p4⟩ := key C a1 a2 a3
      obtain ⟨z', k', hz', rfl, q1, q2, q3, q4⟩ := key C' b1 b2 b3
      rcases (unitProof_FUSSWALL B W M cs hM χ m hm x y hx hy _ hl' j0).2.2 z z' _ _ hz hz' p2 q2 p3 q3 with h | h | h
      · exact absurd (back h.1 h.2) p4
      · exact absurd (back h.1 h.2) q4
      · refine im_eq cs χ hV fun i => ?_
        by_cases hi : i = j0
        · rw [hi]; exact (back h.1 h.2).symm
        · rw [p1 i hi, q1 i hi]
    intro C hC
    exact fin _ _ hC hex

/-- **the functional of a wall** in the second copy -/
theorem wall_sep {A A' C : Finset Vx} (h : Pr cs χ m vt A A') {v : Vx} (hv : v ∈ A') (hC : Pr cs χ m vt A C) (hne : C ≠ A') (hs : A'.erase v ⊆ C) :
    ∃ ℓ : (V × V) →ₗ[ℝ] ℝ, ℓ (ray χ m true v) = 1 ∧ (∀ w ∈ A, ℓ (ray χ m false w) = 0) ∧ (∀ w ∈ A'.erase v, ℓ (ray χ m true w) = 0) ∧
      ∀ w ∈ C, w ∉ A' → ℓ (ray χ m true w) < 0 := by
  obtain ⟨hA, hA', hl⟩ := h
  obtain ⟨x, g, hx, rfl⟩ := (hV.full A).1 hA
  obtain ⟨y, g', hy, rfl⟩ := (hV.full A').1 hA'
  obtain ⟨j0, -, rfl⟩ := Finset.mem_image.1 hv
  have hl' := nf cs χ hM hV (by omega) hx hy (g := g) (g' := g') fun i j => hl _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  obtain ⟨z, k, hz, rfl, h6⟩ := align cs χ hV hy hC.2.1 j0 hs
  have hl2 := nf cs χ hM hV (by omega) hx hz (g := g) (g' := k) fun i j => hC.2.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have h7 : ∀ i, i ≠ j0 → z i = y i := fun i hi => (vl_eq cs χ hV hy hz (h6 i hi).symm).1
  have h8 : z j0 ≠ y j0 := fun e => by
    have h9 := vec_eq cs χ hM hm hx hy hz hl' hl2 e
    refine hne (im_eq cs χ hV fun i => ?_)
    by_cases hi : i = j0
    · rw [hi]
      have e3 := congrArg (ρ cs g) h9
      rw [← rmul, ← rmul, mul_inv_cancel_left, mul_inv_cancel_left] at e3
      unfold vl; rw [e3, e]
    · exact h6 i hi
  obtain ⟨ℓ, l1, l2, l3⟩ := sep_pair cs χ hM hm hx hy hl' j0
  have hr : ∀ (b : Bool) (y : B → ℤ × V) (_ : Lst cs χ m y) (k : W) (j : B), wL cs g⁻¹ (ray χ m b (vl cs χ vt k y j)) = rr cs χ m b (y j) (ρ cs (g⁻¹ * k) (lw χ (y j))) := fun b y hy k j => by
    rw [ray_vl cs χ hV hy, wL_rr, ← rmul]
  refine ⟨ℓ ∘ₗ wL cs g⁻¹, ?_, ?_, ?_, ?_⟩
  · rw [LinearMap.comp_apply]
    change ℓ (wL cs g⁻¹ (ray χ m true (vl cs χ vt g' y j0))) = 1
    rw [hr _ _ hy, l2, if_pos rfl]
  · intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    rw [LinearMap.comp_apply]
    change ℓ (wL cs g⁻¹ (ray χ m false (vl cs χ vt g x i))) = 0
    rw [hr _ _ hx, inv_mul_cancel, rone, l1]
  · intro w hw
    obtain ⟨h9, h10⟩ := Finset.mem_erase.1 hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h10
    rw [LinearMap.comp_apply]
    change ℓ (wL cs g⁻¹ (ray χ m true (vl cs χ vt g' y i))) = 0
    rw [hr _ _ hy, l2, if_neg (fun e => h9 (by rw [e]))]
  · intro w hw hnw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    have hi : i = j0 := by
      by_contra hi
      exact hnw (by rw [h6 i hi]; exact Finset.mem_image_of_mem (vl cs χ vt g' y) (Finset.mem_univ i))
    subst hi
    rw [LinearMap.comp_apply, hr _ _ hz]
    exact l3 z _ hz hl2 h7 h8

end Wl

end FUSSFAN

namespace FUSSFAN

open F1 F16 F74 FUSSP1 FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section ChQ

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

open Classical F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSPL

variable (Q : CoxFactor)

/-- for a fixed vector `g⁻¹ α_k` all products with the weights have one sign -/
theorem one_sign (g : Q.G) (k : Q.B) : (∀ i, 0 ≤ bf Q (simpleRoot k) (grp Q g (om Q i))) ∨ (∀ i, bf Q (simpleRoot k) (grp Q g (om Q i)) ≤ 0) := by
  have h1 : ∀ i, bf Q (simpleRoot k) (grp Q g (om Q i)) = (1 / 2) * (grp Q g⁻¹ (simpleRoot k)) i := fun i => by
    have h2 : bf Q (simpleRoot k) (grp Q g (om Q i)) = bf Q (grp Q g⁻¹ (simpleRoot k)) (om Q i) := by
      have h3 : simpleRoot k = grp Q g (grp Q g⁻¹ (simpleRoot k)) := by rw [← grp_mul, mul_inv_cancel]; exact (U09b3Aux.one_apply Q _).symm
      conv_lhs => rw [h3]
      exact F16.Glue.geometricForm_geometricRepresentation Q.cs g _ _
    rw [h2]
    generalize grp Q g⁻¹ (simpleRoot k) = r
    have h4 : r = ∑ j, r j • simpleRoot j := by
      ext l
      simp [simpleRoot, Finsupp.single_apply]
    conv_lhs => rw [h4]
    unfold bf
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single i]
    · rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have := bf_om Q i i
      unfold bf at this
      rw [this, if_pos rfl]; ring
    · intro j _ hj
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have := bf_om Q j i
      unfold bf at this
      rw [this, if_neg hj, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  rcases (F8.root_nonneg_or_nonpos Q.cs (grp Q g⁻¹ (simpleRoot k)) ⟨g⁻¹, k, rfl⟩).1 with h | h
  · exact Or.inl fun i => by rw [h1]; exact mul_nonneg (by norm_num) (h i)
  · exact Or.inr fun i => by rw [h1]; exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (h i)

/-- **the chamber lemma**: a positive combination of weights, pairwise in one chamber, that is the sum of the fundamental weights, has only fundamental weights as terms -/
theorem chamberQ {ι : Type} (S : Finset ι) (l : ι → ℝ) (i : ι → Q.B) (y : ι → Q.B →₀ ℝ) (hl : ∀ a ∈ S, 0 < l a)
    (hp : ∀ a ∈ S, ∀ b ∈ S, ∃ g : Q.G, y a = grp Q g (om Q (i a)) ∧ y b = grp Q g (om Q (i b))) (hs : ∑ a ∈ S, l a • y a = ∑ j, om Q j) :
    ∀ a ∈ S, y a = om Q (i a) := by
  have h1 : ∀ k, ∑ a ∈ S, l a * bf Q (simpleRoot k) (y a) = 1 / 2 := fun k => by
    have h2 := congrArg (bf Q (simpleRoot k)) hs
    unfold bf at h2 ⊢
    rw [map_sum, map_sum] at h2
    rw [show (1 / 2 : ℝ) = ∑ j, Q.M.geometricForm (simpleRoot k) (om Q j) by
      rw [Finset.sum_eq_single k]
      · have := bf_om Q k k; unfold bf at this; rw [this, if_pos rfl]
      · intro j _ hj; have := bf_om Q k j; unfold bf at this; rw [this, if_neg (Ne.symm hj)]
      · intro h; exact absurd (Finset.mem_univ k) h, ← h2]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
  have h3 : ∀ k, ∀ a ∈ S, 0 ≤ bf Q (simpleRoot k) (y a) := fun k a ha => by
    by_contra hneg
    push Not at hneg
    have h4 : ∀ b ∈ S, l b * bf Q (simpleRoot k) (y b) ≤ 0 := fun b hb => by
      obtain ⟨g, e1, e2⟩ := hp a ha b hb
      rcases one_sign Q g k with h | h
      · rw [e1] at hneg; exact absurd (h (i a)) (not_le.2 hneg)
      · rw [e2]; exact mul_nonpos_of_nonneg_of_nonpos (hl b hb).le (h _)
    have := h1 k
    have := Finset.sum_nonpos h4
    linarith
  intro a ha
  obtain ⟨g, e1, -⟩ := hp a ha a ha
  rw [e1]
  refine dom_uniq Q (fun k => by rw [bf_om]; split_ifs <;> norm_num) fun k => ?_
  rw [← e1]; exact h3 k a ha

theorem lq_t0 {x : ℤ × Q.B} (hx : PlQ Q x) (h : x.1 = 0 ∨ x.1 = 1) : lq Q x = om Q x.2 := by
  unfold lq FZ
  unfold PlQ at hx
  rcases h with h | h
  · rw [h, if_pos (by norm_num), Int.zero_ediv, zpow_zero, mul_one]; exact U09b3Aux.one_apply Q _
  · rw [h] at hx ⊢
    rw [if_neg (by norm_num), show (1 : ℤ) / 2 = 0 by norm_num, zpow_zero, one_mul]
    exact col_om_other Q (by rw [hx]; decide)

end ChQ

section St

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => (B →₀ ℝ)

local notation "ρ" => CoxeterSystem.geometricRepresentation

local notation "Vx" => FUSS.FussVtx B

variable {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B}

/-- the weights of the chamber of the point -/
noncomputable def w0 (i : B) : B →₀ ℝ := lw χ (x0 cs χ i)

/-- the chamber lemma for the weights `w0` -/
theorem chamber (hM : IsIrreducible M) {ι : Type} (S : Finset ι) (l : ι → ℝ) (i : ι → B) (y : ι → V) (hl : ∀ a ∈ S, 0 < l a)
    (hp : ∀ a ∈ S, ∀ b ∈ S, ∃ g : W, y a = ρ cs g (w0 cs χ (i a)) ∧ y b = ρ cs g (w0 cs χ (i b))) (hs : ∑ a ∈ S, l a • y a = ∑ j, w0 cs χ j) :
    ∀ a ∈ S, y a = w0 cs χ (i a) := by
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM
  let c : W := Q.chi.prod true
  have hc : c * c = 1 := HXT190.colour_prod_sq Q.cs Q.chi true
  have hcc : ∀ z : V, ρ cs c (ρ cs c z) = z := fun z => by rw [← rmul, hc, rone]
  have h1 : ∀ j, w0 cs χ j = ρ cs c (om Q j) := fun j => by
    have h2 : FUSSPL.PlQ Q (t0 cs χ j, j) := (FUSSPL.Pl_iff Q rfl _).1 (col_t0 cs χ j)
    have h3 := lw_pp Q (χ := χ) rfl h2
    rw [lq_t0 Q h2 (by unfold t0; dsimp only; split_ifs <;> simp)] at h3
    exact h3
  have h2 := chamberQ Q S l i (fun a => ρ cs c (y a)) hl (fun a ha b hb => ?_) ?_
  · intro a ha
    have h3 := h2 a ha
    rw [h1, ← h3, hcc]
  · obtain ⟨g, e1, e2⟩ := hp a ha b hb
    refine ⟨c * g * c, ?_, ?_⟩
    · rw [e1, h1]
      change _ = ρ cs (c * g * c) _
      rw [rmul, rmul]
    · rw [e2, h1]
      change _ = ρ cs (c * g * c) _
      rw [rmul, rmul]
  · have h3 := congrArg (ρ cs c) hs
    rw [map_sum, map_sum] at h3
    refine Eq.trans (Finset.sum_congr rfl fun a _ => (map_smul _ _ _).symm) (h3.trans (Finset.sum_congr rfl fun j _ => ?_))
    rw [h1, hcc]

/-- `⌊(m+1)/2⌋` -/
def k0 (m : ℕ) : ℕ := (m + 1) / 2

/-- the labels of the facet of the point: `(0, i)` for one colour, `(T, i)`, `T = ⌊(m+1)/2⌋ h + 1`, for the other -/
noncomputable def a0 (m : ℕ) (i : B) : ℤ × (B →₀ ℝ) := if χ.colour i then (1 + (k0 m : ℤ) * χ.order, ((-1 : ℝ) ^ k0 m) • (x0 cs χ i).2) else x0 cs χ i

/-- the copy in which the vertex `i` is real -/
def ka (m : ℕ) (i : B) : Bool := χ.colour i && decide (m % 2 = 1)

theorem x0_t {i : B} : (x0 cs χ i).1 = if χ.colour i then 1 else 0 := rfl

variable (hM : IsIrreducible M)

include hM

theorem upk {x : ℤ × V} (hx : IsPl cs χ x) (k : ℕ) : IsPl cs χ (x.1 + (k : ℤ) * χ.order, ((-1 : ℝ) ^ k) • x.2) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have h := up_pl cs χ hM ih
    convert h using 1
    refine Prod.ext ?_ ?_
    · dsimp only; push_cast; ring
    · dsimp only; rw [pow_succ, mul_neg_one, neg_smul]

theorem dnk {x : ℤ × V} (k : ℕ) (hx : IsPl cs χ (x.1 + (k : ℤ) * χ.order, ((-1 : ℝ) ^ k) • x.2)) : IsPl cs χ x := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    refine ih ?_
    rw [fr_iff cs χ hM] at hx ⊢
    dsimp only at hx ⊢
    rw [pow_succ, mul_neg_one, neg_smul, show x.1 + ((k + 1 : ℕ) : ℤ) * (χ.order : ℤ) = (x.1 + (k : ℤ) * χ.order) + χ.order by push_cast; ring] at hx
    have := (SGINST.gal cs χ hM).neg_mem.1 hx
    rwa [neg_neg] at this

/-- a list with products 0 in the order of the times is a list of an m-cluster -/
theorem mk_lst {z : B → ℤ × V} (h1 : ∀ i, IsLbl cs χ m (z i)) (h2 : Function.Injective z)
    (h3 : ∀ i j, i ≠ j → (z i).1 ≤ (z j).1 → M.geometricForm (z i).2 (lw χ (z j)) = 0) : Lst cs χ m z := by
  refine ⟨h1, h2, fun i j hij k a1 a2 => ?_⟩
  have b1 := (h1 i).2; have b2 := (h1 j).2
  have hp := per_pos cs χ m
  change 0 ≤ (z i).1 + k * per χ m - (z j).1 at a1
  change (z i).1 + k * per χ m - (z j).1 < per χ m at a2
  have k1 : -1 < k := by by_contra h; push Not at h; nlinarith
  have k2 : k < 2 := by by_contra h; push Not at h; nlinarith
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · rw [lw_sh cs χ hM, zpow_zero, zpow_zero, one_smul, rone]
    exact h3 j i hij.symm (by linarith)
  · rw [lw_sh cs χ hM, zpow_one, zpow_one, map_smul]
    have := f_eu cs χ hM (z j).2 (z i).2
    change M.geometricForm (z j).2 (ρ cs (SGINST.cox cs χ) (lw χ (z i))) = -M.geometricForm (z i).2 (lw χ (z j)) at this
    rw [this, h3 i j hij (by linarith), neg_zero, smul_zero]

theorem a0_t (i : B) : (a0 cs χ m i).1 = if χ.colour i then 1 + (k0 m : ℤ) * χ.order else 0 := by
  unfold a0; split_ifs with h
  · rfl
  · rw [x0_t]; simp [h]

theorem lw_a0 (i : B) : lw χ (a0 cs χ m i) = (if χ.colour i then (-1 : ℝ) ^ k0 m else 1) • w0 cs χ i := by
  unfold a0 w0; split_ifs with h
  · exact map_smul (SGINST.gal cs χ hM).X _ _
  · rw [one_smul]

/-- **the labels of the facet of the point** are an m-cluster -/
theorem lst_a0 (hm : 1 ≤ m) : Lst cs χ m (a0 cs χ m) := by
  have hx := lst_x0 cs χ hM m hm
  have ho := two_le_ord cs χ hM
  have hk : (k0 m : ℤ) ≤ m := by unfold k0; omega
  have hk1 : (1 : ℤ) ≤ k0 m := by unfold k0; omega
  have hh2 : (2 : ℤ) ≤ χ.order := by exact_mod_cast ho
  have hkh : (k0 m : ℤ) * χ.order ≤ m * χ.order := by nlinarith
  have hk2 : (2 : ℤ) ≤ (k0 m : ℤ) * χ.order := by nlinarith
  refine mk_lst cs χ hM (fun i => ⟨?_, ?_, ?_⟩) ?_ ?_
  · unfold a0; split_ifs with h
    · have h1 := upk cs χ hM (hx.lbl i).1 (k0 m)
      rw [x0_t, if_pos h] at h1; exact h1
    · exact (hx.lbl i).1
  · rw [a0_t cs χ hM]; split_ifs <;> linarith
  · rw [a0_t cs χ hM]; unfold per; split_ifs <;> linarith
  · intro i j h
    have h1 := congrArg Prod.fst h
    rw [a0_t cs χ hM, a0_t cs χ hM] at h1
    have h2 := congrArg (lw χ) h
    rw [lw_a0 cs χ hM, lw_a0 cs χ hM] at h2
    have h3 : w0 cs χ i = w0 cs χ j := by
      by_cases hi : χ.colour i <;> by_cases hj : χ.colour j
      · rw [if_pos hi, if_pos hj] at h2; exact smul_right_injective _ (pow_ne_zero _ (by norm_num)) h2
      · rw [if_pos hi, if_neg hj] at h1; linarith
      · rw [if_neg hi, if_pos hj] at h1; linarith
      · rw [if_neg hi, if_neg hj, one_smul, one_smul] at h2; exact h2
    obtain ⟨b, hb⟩ := bas cs χ hM hx
    exact b.injective (by rw [hb, hb]; exact h3)
  · intro i j hij hle
    rw [a0_t cs χ hM, a0_t cs χ hM] at hle
    have h0 : (x0 cs χ i).1 ≤ (x0 cs χ j).1 := by
      rw [x0_t, x0_t]
      by_cases hi : χ.colour i <;> by_cases hj : χ.colour j
      · rw [if_pos hi, if_pos hj]
      · rw [if_pos hi, if_neg hj] at hle; linarith
      · rw [if_neg hi, if_pos hj]; norm_num
      · rw [if_neg hi, if_neg hj]
    have h1 := lpr cs χ hx hij h0
    rw [lw_a0 cs χ hM, map_smul]
    have h2 : (a0 cs χ m i).2 = (if χ.colour i then (-1 : ℝ) ^ k0 m else 1) • (x0 cs χ i).2 := by unfold a0; split_ifs <;> simp
    rw [h2, map_smul, LinearMap.smul_apply]
    unfold w0; rw [h1, smul_zero, smul_zero]

/-- a place at the time 0 or `T` is a label of the facet of the point -/
theorem ex_a0 {x : ℤ × V} (hx : IsPl cs χ x) : (x.1 = 0 → ∃ i, x = a0 cs χ m i ∧ χ.colour i = false) ∧ (x.1 = 1 + (k0 m : ℤ) * χ.order → ∃ i, x = a0 cs χ m i ∧ χ.colour i = true) := by
  constructor
  · intro h
    obtain ⟨i, h1, h2⟩ := hx
    rw [h] at h1 h2
    have h3 : χ.colour i = false := by rw [h1]; unfold SGINST.tc; decide
    refine ⟨i, ?_, h3⟩
    unfold a0; rw [h3, if_neg (by simp)]
    refine Prod.ext ?_ ?_
    · rw [h, x0_t, h3]; simp
    · rw [h2]; unfold x0 t0; rw [h3]; simp
  · intro h
    have h4 : IsPl cs χ (1, ((-1 : ℝ) ^ k0 m) • x.2) := by
      refine dnk cs χ hM (k0 m) ?_
      dsimp only
      rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, ← h]; exact hx
    obtain ⟨i, h1, h2⟩ := h4
    dsimp only at h1 h2
    have h3 : χ.colour i = true := by rw [h1]; unfold SGINST.tc; decide
    refine ⟨i, ?_, h3⟩
    unfold a0; rw [h3, if_pos rfl]
    refine Prod.ext h ?_
    dsimp only
    have h5 : (x0 cs χ i).2 = ((-1 : ℝ) ^ k0 m) • x.2 := by rw [h2]; unfold x0 t0; rw [h3]; simp
    rw [h5, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- the real vertices -/
theorem real_t (hm : 2 ≤ m) {t : ℤ} (h0 : 0 ≤ t) (h1 : t < per χ m) (b : Bool) (h : Real.sin (ang cs χ m b t) = 0) :
    (t = 0 ∧ b = false) ∨ (t = 1 + (k0 m : ℤ) * χ.order ∧ b = decide (m % 2 = 1)) := by
  have ho := two_le_ord cs χ hM
  rw [Real.sin_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  have hp : (0 : ℝ) < (m : ℝ) * (χ.order : ℝ) + 2 := by positivity
  unfold ang at hn
  rw [eq_div_iff hp.ne'] at hn
  have h2 : (n : ℝ) * ((m : ℝ) * (χ.order : ℝ) + 2) = (m : ℝ) * (t : ℝ) + if b then 1 else 0 := by
    have := Real.pi_pos.ne'
    apply mul_left_cancel₀ this
    linarith
  have h3 : n * ((m : ℤ) * (χ.order : ℤ) + 2) = (m : ℤ) * t + if b then 1 else 0 := by
    have : ((n * ((m : ℤ) * (χ.order : ℤ) + 2) : ℤ) : ℝ) = (((m : ℤ) * t + if b then 1 else 0 : ℤ) : ℝ) := by
      push_cast; rw [h2]
    exact_mod_cast this
  unfold per at h1
  have hm' : (2 : ℤ) ≤ m := by exact_mod_cast hm
  have hh2 : (2 : ℤ) ≤ χ.order := by exact_mod_cast ho
  have hb : (0 : ℤ) ≤ (if b then 1 else 0) ∧ (if b then (1 : ℤ) else 0) ≤ 1 := by cases b <;> simp
  have hP : (0 : ℤ) < (m : ℤ) * (χ.order : ℤ) + 2 := by positivity
  set e : ℤ := if b then 1 else 0 with he
  have hn0 : 0 ≤ n := by
    by_contra hh; push Not at hh
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ m) h0]
  have hn1 : n < m := by
    by_contra hh; push Not at hh
    have : (m : ℤ) * t ≤ m * (m * χ.order + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h5 : (m : ℤ) * (m * χ.order + 2) ≤ n * (m * χ.order + 2) := mul_le_mul_of_nonneg_right hh hP.le
    nlinarith
  have h4 : (m : ℤ) * (t - n * χ.order) = 2 * n - e := by linarith [h3, mul_sub (m : ℤ) t (n * χ.order)]
  have h5 : t - n * χ.order = 0 ∨ t - n * χ.order = 1 := by
    have a1 : -1 < t - n * χ.order := by by_contra hh; push Not at hh; nlinarith
    have a2 : t - n * χ.order < 2 := by by_contra hh; push Not at hh; nlinarith
    omega
  rcases h5 with h5 | h5
  · left
    rw [h5, mul_zero] at h4
    have : e = 0 := by omega
    have hn2 : n = 0 := by omega
    refine ⟨by rw [hn2] at h5; linarith, ?_⟩
    cases b
    · rfl
    · simp [he] at this
  · right
    rw [h5, mul_one] at h4
    have h6 : n = (k0 m : ℤ) := by unfold k0; push_cast; omega
    refine ⟨by rw [← h6]; linarith, ?_⟩
    cases b
    · have : e = 0 := by simp [he]
      symm; rw [decide_eq_false_iff_not]; omega
    · have : e = 1 := by simp [he]
      symm; rw [decide_eq_true_iff]; omega

end St

end FUSSFAN

namespace FUSSFAN

open F1 F16 F74 FUSSP1 FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Sr

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => (B →₀ ℝ)

local notation "ρ" => CoxeterSystem.geometricRepresentation

local notation "Vx" => FUSS.FussVtx B

variable {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B}

variable (hM : IsIrreducible M) (hV : Mdl cs χ m vt)

include hM hV

/-- two linked vertices with base times in order have one common `w` over the base labels -/
theorem common {a b : ℤ × V} (ha : IsLbl cs χ m a) (hb : IsLbl cs χ m b) (hle : a.1 ≤ b.1) {G G' : W}
    (h : LK cs χ m vt (vt a (ρ cs G (lw χ a))) (vt b (ρ cs G' (lw χ b)))) :
    ∃ H : W, ρ cs G (lw χ a) = ρ cs H (lw χ a) ∧ ρ cs G' (lw χ b) = ρ cs H (lw χ b) := by
  obtain ⟨x, x', w, h1, h2, h3, h4, -, h6, h7⟩ := h
  obtain ⟨k, e1, e2⟩ := (hV.eqv a x ha.1 h1 G w).1 h6
  obtain ⟨k', f1, f2⟩ := (hV.eqv b x' hb.1 h2 G' w).1 h7
  dsimp only at e1 e2 f1 f2
  have hp := per_pos cs χ m
  have t1 : x.1 = a.1 + k * per χ m := by rw [e1]; rfl
  have t2 : x'.1 = b.1 + k' * per χ m := by rw [f1]; rfl
  have a1 := ha.2; have b1 := hb.2
  have hk : k = k' := by
    rw [t1, t2] at h3 h4
    have k1 : -1 < k' - k := by by_contra h; push Not at h; nlinarith
    have k2 : k' - k < 1 := by by_contra h; push Not at h; nlinarith
    omega
  subst hk
  have he : (((-1 : ℝ) ^ m) ^ k) ≠ 0 := zpow_ne_zero _ (pow_ne_zero _ (by norm_num))
  refine ⟨w * SGINST.cox cs χ ^ k, ?_, ?_⟩
  · rw [e1, lw_sh cs χ hM, map_smul] at e2
    rw [rmul]; exact (smul_right_injective _ he e2).symm
  · rw [f1, lw_sh cs χ hM, map_smul] at f2
    rw [rmul]; exact (smul_right_injective _ he f2).symm

theorem eqv1 {a : ℤ × V} (ha : IsLbl cs χ m a) {G G' : W} (h : LK cs χ m vt (vt a (ρ cs G (lw χ a))) (vt a (ρ cs G' (lw χ a)))) :
    ρ cs G (lw χ a) = ρ cs G' (lw χ a) := by
  obtain ⟨H, h1, h2⟩ := common cs χ hM hV ha ha le_rfl h
  rw [h1, h2]

theorem eqv2 {a b : ℤ × V} (ha : IsLbl cs χ m a) (hb : IsLbl cs χ m b) (hab : b = (a.1 + (χ.order : ℤ), -a.2)) {G G' : W}
    (h : LK cs χ m vt (vt a (ρ cs G (lw χ a))) (vt b (ρ cs G' (lw χ b)))) :
    R3EVEN.fuR χ m (vt a (ρ cs G (lw χ a))) = vt b (ρ cs G' (lw χ b)) := by
  obtain ⟨H, h1, h2⟩ := common cs χ hM hV ha hb (by rw [hab]; dsimp only; have : (0 : ℤ) ≤ χ.order := by positivity
                                                    linarith) h
  have h3 : lw χ b = -lw χ a := by rw [hab]; exact lw_up cs χ hM a
  rw [hV.rot a ha.1, ← hab, h2, h3, map_neg, map_neg, h1]

/-- the vertices of the facet of the point -/
noncomputable def vv (χ : Bicolouring cs) (m : ℕ) (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) (i : B) : FUSS.FussVtx B := vt (a0 cs χ m i) (lw χ (a0 cs χ m i))

omit hM hV in
theorem vv_eq (i : B) : vv cs χ m vt i = vt (a0 cs χ m i) (ρ cs 1 (lw χ (a0 cs χ m i))) := by unfold vv; rw [rone]

omit hV in
theorem lbl_re (hm : 2 ≤ m) {a : ℤ × V} (ha : IsLbl cs χ m a) {b : Bool} (h : Real.sin (ang cs χ m b a.1) = 0) : ∃ i, a = a0 cs χ m i ∧ b = ka cs χ m i := by
  rcases real_t cs χ hM hm ha.2.1 ha.2.2 b h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨i, h3, h4⟩ := (ex_a0 (m := m) cs χ hM ha.1).1 h1
    exact ⟨i, h3, by unfold ka; rw [h2, h4]; rfl⟩
  · obtain ⟨i, h3, h4⟩ := (ex_a0 (m := m) cs χ hM ha.1).2 h1
    exact ⟨i, h3, by unfold ka; rw [h2, h4, Bool.true_and]⟩

variable (hm : 2 ≤ m)

include hm

/-- the rays of the real vertices -/
theorem ray_re (i : B) (G : W) : ray χ m (ka cs χ m i) (vt (a0 cs χ m i) (ρ cs G (lw χ (a0 cs χ m i)))) = (ρ cs G (w0 cs χ i), 0) := by
  have h1 := hV.ray (a0 cs χ m i) ((lst_a0 cs χ hM (by omega)).lbl i).1 G (ka cs χ m i)
  rw [h1, ROTCM.rotL_apply, lw_a0 cs χ hM]
  dsimp only
  have hp : (0 : ℝ) < (m : ℝ) * (χ.order : ℝ) + 2 := by positivity
  by_cases h : χ.colour i
  · have h2 : Real.pi * ((m : ℝ) * (((a0 cs χ m i).1 : ℤ) : ℝ) + if ka cs χ m i then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2) = (k0 m : ℕ) * Real.pi := by
      rw [div_eq_iff hp.ne', a0_t cs χ hM, if_pos h]
      have h3 : ((m : ℤ) + if ka cs χ m i then 1 else 0) = 2 * (k0 m : ℤ) := by
        unfold ka k0; rw [h, Bool.true_and]
        by_cases h4 : m % 2 = 1
        · rw [decide_eq_true h4, if_pos rfl]; push_cast; omega
        · rw [decide_eq_false h4, if_neg (by simp)]; push_cast; omega
      have h4 : (m : ℝ) + (if ka cs χ m i then 1 else 0) = 2 * (k0 m : ℝ) := by
        have := congrArg (Int.cast (R := ℝ)) h3
        push_cast at this
        exact this
      push_cast
      linear_combination Real.pi * h4
    rw [h2, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, if_pos h, map_smul, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    simp
  · have h2 : ka cs χ m i = false := by unfold ka; simp [h]
    rw [h2, a0_t cs χ hM, if_neg h, if_neg h, one_smul]
    simp

theorem ray_v (i : B) : ray χ m (ka cs χ m i) (vv cs χ m vt i) = (w0 cs χ i, 0) := by
  rw [vv_eq, ray_re cs χ hM hV hm, rone]

theorem vv_vert (i : B) : vv cs χ m vt i ∈ verts (P1OF.cpfL cs χ m) :=
  (hV.vert _).2 ⟨_, 1, (lst_a0 cs χ hM (by omega)).lbl i, vv_eq cs χ i⟩

/-- `1/L` of a half turn -/
noncomputable def th (χ : Bicolouring cs) (m : ℕ) : ℝ := Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)

/-- the rays next to the real rays -/
def NR (m : ℕ) (a : Cop Bool (FUSS.FussVtx B)) : Prop := ∃ (i : B) (τ : Bool), ray χ m a.cp a.vx = ROTCM.rotL B ((if τ then 1 else -1) * th cs χ m) (w0 cs χ i, 0)

omit [Fintype B] [DecidableEq B] [Finite W] hM hV hm in
theorem rot_back (θ : ℝ) {z z' : V × V} (h : ROTCM.rotL B θ z = z') : z = ROTCM.rotL B (-1 * θ) z' := by
  rw [← h, ← ROTCM.rotL_add, neg_one_mul, neg_add_cancel, ROTCM.rotL_apply]; simp

/-- **the star of the point**: if a cone of the complex contains the point `Σ w_i`, it has all `n` real vertices of the facet of the point, and each other ray is
`ζ w_i` or `ζ⁻¹ w_i` -/
theorem star {A A' : Finset Vx} (h : Pr cs χ m vt A A') (l : Cop Bool Vx → ℝ) (hl : ∀ a ∈ cc A A', 0 ≤ l a)
    (hs : ∑ a ∈ cc A A', l a • ray χ m a.cp a.vx = (∑ j, w0 cs χ j, 0)) :
    (∀ i, (⟨ka cs χ m i, vv cs χ m vt i⟩ : Cop Bool Vx) ∈ cc A A') ∧ ∀ a ∈ cc A A', (∃ i, ray χ m a.cp a.vx = (w0 cs χ i, 0)) ∨ NR cs χ m a := by
  classical
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hA, hA', hlk⟩ := h
  obtain ⟨x, g, hx, rfl⟩ := (hV.full A).1 hA
  obtain ⟨y, g', hy, rfl⟩ := (hV.full A').1 hA'
  change ∀ v ∈ Finset.univ.image (vl cs χ vt g x), ∀ v' ∈ Finset.univ.image (vl cs χ vt g' y), LK cs χ m vt v v' at hlk
  change ∑ a ∈ cc (Finset.univ.image (vl cs χ vt g x)) (Finset.univ.image (vl cs χ vt g' y)), _ = _ at hs
  change ∀ a ∈ cc (Finset.univ.image (vl cs χ vt g x)) (Finset.univ.image (vl cs χ vt g' y)), _ at hl
  change (∀ i, _ ∈ cc (Finset.univ.image (vl cs χ vt g x)) (Finset.univ.image (vl cs χ vt g' y))) ∧ ∀ a ∈ cc (Finset.univ.image (vl cs χ vt g x)) (Finset.univ.image (vl cs χ vt g' y)), _
  have mx : ∀ i, vl cs χ vt g x i ∈ Finset.univ.image (vl cs χ vt g x) := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have my : ∀ i, vl cs χ vt g' y i ∈ Finset.univ.image (vl cs χ vt g' y) := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hl' := nf cs χ hM hV hm1 hx hy (g := g) (g' := g') fun i j => hlk _ (mx i) _ (my j)
  have ha0 := lst_a0 cs χ hM (m := m) hm1
  set c := cc (Finset.univ.image (vl cs χ vt g x)) (Finset.univ.image (vl cs χ vt g' y)) with hc
  have hpt : (∀ i, l ⟨false, vl cs χ vt g x i⟩ * Real.sin (ang cs χ m false (x i).1) = 0) ∧ ∀ j, l ⟨true, vl cs χ vt g' y j⟩ * Real.sin (ang cs χ m true (y j).1) = 0 := by
    have h1 := congrArg (wL cs g⁻¹) hs
    rw [hc, cc_sum, Finset.sum_image fun _ _ _ _ h => vl_inj cs χ hV hx g h, Finset.sum_image fun _ _ _ _ h => vl_inj cs χ hV hy g' h, map_add, map_sum, map_sum] at h1
    have h2 := congrArg Prod.snd h1
    rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum] at h2
    have h3 : (wL cs g⁻¹ (∑ j, w0 cs χ j, 0)).2 = 0 := map_zero (ρ cs g⁻¹)
    rw [h3] at h2
    have e1 : ∀ t : ℤ, (m : ℝ) * (t : ℝ) * Real.pi / ((m : ℝ) * χ.order + 2) = ang cs χ m false t := fun t => by unfold ang; simp; ring
    have e2 : ∀ t : ℤ, ((m : ℝ) * (t : ℝ) + 1) * Real.pi / ((m : ℝ) * χ.order + 2) = ang cs χ m true t := fun t => by unfold ang; simp; ring
    have h4 := unitProof_FUSSPT B W M cs hM χ m hm x y hx hy _ hl' (fun i => l ⟨false, vl cs χ vt g x i⟩) (fun j => l ⟨true, vl cs χ vt g' y j⟩)
      (fun i => hl _ (mem_cc.2 (Or.inl ⟨rfl, mx i⟩))) (fun j => hl _ (mem_cc.2 (Or.inr ⟨rfl, my j⟩))) ?_
    · simp only [e1, e2] at h4; exact h4
    · rw [← h2]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, ray_vl cs χ hV hx, wL_rr, ← rmul, inv_mul_cancel, rone, rr_eq, e1, Prod.smul_snd, smul_smul]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, ray_vl cs χ hV hy, wL_rr, ← rmul, rr_eq, e2, Prod.smul_snd, smul_smul]
  let S := c.filter fun a => 0 < l a
  have hS : ∀ a : Cop Bool Vx, ∃ (i : B) (G : W), a ∈ S → a = ⟨ka cs χ m i, vt (a0 cs χ m i) (ρ cs G (lw χ (a0 cs χ m i)))⟩ := by
    intro a
    by_cases ha : a ∈ S
    · obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
      obtain ⟨b, v⟩ := a
      rcases mem_cc.1 ha1 with ⟨rfl, h4⟩ | ⟨rfl, h4⟩
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h4
        obtain ⟨i, h5, h6⟩ := lbl_re cs χ hM hm (hx.lbl k) ((mul_eq_zero.1 (hpt.1 k)).resolve_left ha2.ne')
        exact ⟨i, g, fun _ => by rw [← h6, ← h5]; rfl⟩
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h4
        obtain ⟨i, h5, h6⟩ := lbl_re cs χ hM hm (hy.lbl k) ((mul_eq_zero.1 (hpt.2 k)).resolve_left ha2.ne')
        exact ⟨i, g', fun _ => by rw [← h6, ← h5]; rfl⟩
    · exact ⟨Classical.choice hM.1, 1, fun h => absurd h ha⟩
  choose ix G hG using hS
  have hcom : ∀ (i j : B) (G G' : W), (⟨ka cs χ m i, vt (a0 cs χ m i) (ρ cs G (lw χ (a0 cs χ m i)))⟩ : Cop Bool Vx) ∈ c → (⟨ka cs χ m j, vt (a0 cs χ m j) (ρ cs G' (lw χ (a0 cs χ m j)))⟩ : Cop Bool Vx) ∈ c →
      ∃ H : W, ρ cs G (lw χ (a0 cs χ m i)) = ρ cs H (lw χ (a0 cs χ m i)) ∧ ρ cs G' (lw χ (a0 cs χ m j)) = ρ cs H (lw χ (a0 cs χ m j)) := by
    intro i j G G' h1 h2
    have cro : ∀ (i j : B) (G G' : W), ka cs χ m i = false → ka cs χ m j = true → vt (a0 cs χ m i) (ρ cs G (lw χ (a0 cs χ m i))) ∈ Finset.univ.image (vl cs χ vt g x) →
        vt (a0 cs χ m j) (ρ cs G' (lw χ (a0 cs χ m j))) ∈ Finset.univ.image (vl cs χ vt g' y) → ∃ H : W, ρ cs G (lw χ (a0 cs χ m i)) = ρ cs H (lw χ (a0 cs χ m i)) ∧ ρ cs G' (lw χ (a0 cs χ m j)) = ρ cs H (lw χ (a0 cs χ m j)) := by
      intro i j G G' k1 k2 h1 h2
      refine common cs χ hM hV (ha0.lbl i) (ha0.lbl j) ?_ (hlk _ h1 _ h2)
      unfold ka at k1 k2
      rw [Bool.and_eq_true] at k2
      rw [k2.2, Bool.and_true] at k1
      rw [a0_t cs χ hM, k1, if_neg (by simp)]
      exact (ha0.lbl j).2.1
    have sa : ∀ (z : B → ℤ × V) (_ : Lst cs χ m z) (g : W) (i : B) (G : W), vt (a0 cs χ m i) (ρ cs G (lw χ (a0 cs χ m i))) ∈ Finset.univ.image (vl cs χ vt g z) → ρ cs G (lw χ (a0 cs χ m i)) = ρ cs g (lw χ (a0 cs χ m i)) := by
      intro z hz g i G h
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
      obtain ⟨e1, e2⟩ := vl_eq cs χ hV hz ha0 (g := g) (g' := G) (i := k) (j := i) hk
      rw [e2, e1]
    rcases mem_cc.1 h1 with ⟨k1, h3⟩ | ⟨k1, h3⟩ <;> rcases mem_cc.1 h2 with ⟨k2, h4⟩ | ⟨k2, h4⟩
    · exact ⟨g, sa x hx g i G h3, sa x hx g j G' h4⟩
    · exact cro i j G G' k1 k2 h3 h4
    · obtain ⟨H, e1, e2⟩ := cro j i G' G k2 k1 h4 h3
      exact ⟨H, e2, e1⟩
    · exact ⟨g', sa y hy g' i G h3, sa y hy g' j G' h4⟩
  have hsg : ∀ i, (if χ.colour i then (-1 : ℝ) ^ k0 m else 1) ≠ 0 := fun i => by split_ifs; exacts [pow_ne_zero _ (by norm_num), one_ne_zero]
  have hun : ∀ (i : B) (G H : W), ρ cs G (lw χ (a0 cs χ m i)) = ρ cs H (lw χ (a0 cs χ m i)) ↔ ρ cs G (w0 cs χ i) = ρ cs H (w0 cs χ i) := fun i G H => by
    rw [lw_a0 cs χ hM, map_smul, map_smul]
    exact ⟨fun h => smul_right_injective _ (hsg i) h, fun h => by rw [h]⟩
  have hSc : ∀ a ∈ S, a ∈ c := fun a ha => (Finset.mem_filter.1 ha).1
  have hyS : ∀ a ∈ S, ray χ m a.cp a.vx = (ρ cs (G a) (w0 cs χ (ix a)), 0) := fun a ha => by
    have := hG a ha
    conv_lhs => rw [this]
    exact ray_re cs χ hM hV hm _ _
  have hsS : ∑ a ∈ S, l a • (ray χ m a.cp a.vx).1 = ∑ j, w0 cs χ j := by
    have h1 := congrArg Prod.fst hs
    rw [Prod.fst_sum] at h1
    refine Eq.trans ?_ h1
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hna => ?_
    change l a • (ray χ m a.cp a.vx).1 = 0
    have : l a = 0 := le_antisymm (not_lt.1 fun h => hna (Finset.mem_filter.2 ⟨ha, h⟩)) (hl a ha)
    rw [this, zero_smul]
  have hch := chamber cs χ hM S l ix (fun a => (ray χ m a.cp a.vx).1) (fun a ha => (Finset.mem_filter.1 ha).2) (fun a ha b hb => by
    have ha' := hG a ha; have hb' := hG b hb
    obtain ⟨H, e1, e2⟩ := hcom (ix a) (ix b) (G a) (G b) (by rw [← ha']; exact hSc a ha) (by rw [← hb']; exact hSc b hb)
    refine ⟨H, ?_, ?_⟩
    · rw [hyS a ha]; exact (hun _ _ _).1 e1
    · rw [hyS b hb]; exact (hun _ _ _).1 e2) hsS
  have hall : ∀ i, (⟨ka cs χ m i, vv cs χ m vt i⟩ : Cop Bool Vx) ∈ c := by
    intro j
    obtain ⟨b, hb⟩ := bas cs χ hM (lst_x0 cs χ hM m hm1)
    have h1 : ∃ a ∈ S, ix a = j := by
      by_contra hne
      push Not at hne
      have h2 := congrArg (fun v => b.repr v j) hsS
      rw [map_sum, map_sum] at h2
      have hw : ∀ i, b.repr (w0 cs χ i) j = if i = j then 1 else 0 := fun i => by unfold w0; rw [← hb, b.repr_self, Finsupp.single_apply]
      have h3 : (∑ a ∈ S, b.repr (l a • (ray χ m a.cp a.vx).1)) j = 0 := by
        rw [Finset.sum_apply']
        refine Finset.sum_eq_zero fun a ha => ?_
        have h4 := hch a ha
        rw [map_smul, Finsupp.smul_apply, h4, hw, if_neg (hne a ha), smul_zero]
      rw [h3, Finset.sum_apply', Finset.sum_eq_single j (fun i _ hi => by rw [hw, if_neg hi]) (fun h => absurd (Finset.mem_univ j) h), hw, if_pos rfl] at h2
      exact zero_ne_one h2
    obtain ⟨a, ha, rfl⟩ := h1
    have h2 := hch a ha
    rw [hyS a ha] at h2
    have h3 : ρ cs (G a) (lw χ (a0 cs χ m (ix a))) = ρ cs 1 (lw χ (a0 cs χ m (ix a))) := (hun _ _ _).2 (by rw [rone]; exact h2)
    rw [vv_eq, ← h3, ← hG a ha]
    exact hSc a ha
  refine ⟨hall, ?_⟩
  have hin : ∀ i, ka cs χ m i = false → vv cs χ m vt i ∈ Finset.univ.image (vl cs χ vt g x) := fun i hi => by
    rcases mem_cc.1 (hall i) with h | h
    · exact h.2
    · rw [show ka cs χ m i = true from h.1] at hi; exact absurd hi (by simp)
  have hin' : ∀ i, ka cs χ m i = true → vv cs χ m vt i ∈ Finset.univ.image (vl cs χ vt g' y) := fun i hi => by
    rcases mem_cc.1 (hall i) with h | h
    · rw [show ka cs χ m i = false from h.1] at hi; exact absurd hi (by simp)
    · exact h.2
  have hlab : ∀ (z : B → ℤ × V) (_ : Lst cs χ m z) (g : W) (i : B), vv cs χ m vt i ∈ Finset.univ.image (vl cs χ vt g z) → ∃ k, z k = a0 cs χ m i := by
    intro z hz g i h
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
    rw [vv_eq] at hk
    exact ⟨k, (vl_eq cs χ hV hz ha0 (g := g) (g' := 1) (i := k) (j := i) hk).1.symm⟩
  have hkT : ((m : ℤ) + 1) / 2 = (k0 m : ℤ) := by unfold k0; push_cast; rfl
  obtain ⟨t1, t2⟩ := unitProof_FUSSSTAR B W M cs hM χ m hm x y hx hy _ hl' (1 + (k0 m : ℤ) * χ.order) (by rw [hkT]; ring)
    (fun a ha h0 => by
      obtain ⟨i, rfl, h1⟩ := (ex_a0 (m := m) cs χ hM ha).1 h0
      exact hlab x hx g i (hin i (by unfold ka; rw [h1]; rfl)))
    (fun he a ha h0 => by
      obtain ⟨i, rfl, h1⟩ := (ex_a0 (m := m) cs χ hM ha).2 h0
      exact hlab x hx g i (hin i (by unfold ka; rw [decide_eq_false (by have := Nat.even_iff.1 he; omega), Bool.and_false])))
    (fun ho a ha h0 => by
      obtain ⟨i, rfl, h1⟩ := (ex_a0 (m := m) cs χ hM ha).2 h0
      exact hlab y hy g' i (hin' i (by unfold ka; rw [h1, decide_eq_true (Nat.odd_iff.1 ho)]; rfl)))
  have hre : ∀ (i : B) (G : W) (b : Bool), b = ka cs χ m i → (⟨b, vt (a0 cs χ m i) (ρ cs G (lw χ (a0 cs χ m i)))⟩ : Cop Bool Vx) ∈ c →
      ∃ j, ray χ m b (vt (a0 cs χ m i) (ρ cs G (lw χ (a0 cs χ m i)))) = (w0 cs χ j, 0) := fun i G b hb hmem => by
    have h1 := hall i
    rw [vv_eq] at h1
    rw [hb] at hmem ⊢
    obtain ⟨H, e1, e2⟩ := hcom i i G 1 hmem h1
    exact ⟨i, by rw [e1, ← e2, ← vv_eq (m := m) (vt := vt) cs χ i, ray_v cs χ hM hV hm]⟩
  have vf := fun i => vfacts cs χ hM hV hm1 (vv_vert cs χ hM hV hm i)
  rintro ⟨b, v⟩ ha
  rcases mem_cc.1 ha with ⟨hb, h4⟩ | ⟨hb, h4⟩
  · dsimp only at hb h4 ⊢
    subst hb
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h4
    have hvl : vl cs χ vt g x k = vt (x k) (ρ cs g (lw χ (x k))) := rfl
    rcases t1 k with h5 | h5 | ⟨h6, h5⟩
    · obtain ⟨i, h7, h8⟩ := (ex_a0 (m := m) cs χ hM (hx.lbl k).1).1 h5
      left; rw [hvl, h7] at ha ⊢; exact hre i g false (by unfold ka; rw [h8]; rfl) ha
    · obtain ⟨i, h7, h8⟩ := (ex_a0 (m := m) cs χ hM (hx.lbl k).1).2 h5
      by_cases hp : m % 2 = 1
      · right
        have hk : ka cs χ m i = true := by unfold ka; rw [h8, decide_eq_true hp]; rfl
        have h9 := hlk _ h4 _ (hin' i hk)
        rw [hvl, h7, vv_eq] at h9
        have h10 := eqv1 cs χ hM hV (ha0.lbl i) h9
        refine ⟨i, false, ?_⟩
        rw [hvl, h7, h10, ← vv_eq (m := m) (vt := vt) cs χ i]
        have h11 := ray_v cs χ hM hV hm i
        rw [hk] at h11
        rw [if_neg (by simp), ← h11]
        exact rot_back _ (vf i).2.2.1
      · left; rw [hvl, h7] at ha ⊢; exact hre i g false (by unfold ka; rw [decide_eq_false hp, Bool.and_false]) ha
    · right
      have h12 := up_pl cs χ hM (hx.lbl k).1
      obtain ⟨i, h7, h8⟩ := (ex_a0 (m := m) cs χ hM h12).2 (by dsimp only; rw [h5]; ring)
      have hk : ka cs χ m i = true := by unfold ka; rw [h8, decide_eq_true (Nat.odd_iff.1 h6)]; rfl
      have h9 := hlk _ h4 _ (hin' i hk)
      rw [hvl, vv_eq] at h9
      have h10 := eqv2 cs χ hM hV (hx.lbl k) (ha0.lbl i) h7.symm h9
      refine ⟨i, true, ?_⟩
      have h11 := ray_v cs χ hM hV hm i
      rw [hk] at h11
      rw [if_pos rfl, one_mul, ← h11, vv_eq, ← h10]
      exact ((vfacts cs χ hM hV hm1 (fa_vert cs χ hM hV hm1 hA.1 (Finset.mem_image_of_mem _ (Finset.mem_univ k)))).2.2.2).symm
  · dsimp only at hb h4 ⊢
    subst hb
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h4
    have hvl : vl cs χ vt g' y k = vt (y k) (ρ cs g' (lw χ (y k))) := rfl
    have q1 : ∀ i, y k = a0 cs χ m i → ka cs χ m i = false → NR cs χ m ⟨true, vl cs χ vt g' y k⟩ := fun i h7 hk => by
      have h9 := hlk _ (hin i hk) _ h4
      rw [hvl, h7, vv_eq] at h9
      have h10 := eqv1 cs χ hM hV (ha0.lbl i) h9
      refine ⟨i, true, ?_⟩
      dsimp only
      rw [hvl, h7, ← h10, ← vv_eq (m := m) (vt := vt) cs χ i]
      have h11 := ray_v cs χ hM hV hm i
      rw [hk] at h11
      rw [if_pos rfl, one_mul, ← h11]
      exact (vf i).2.2.1.symm
    have q2 : ∀ i, y k = ((a0 cs χ m i).1 + (χ.order : ℤ), -(a0 cs χ m i).2) → ka cs χ m i = false → NR cs χ m ⟨true, vl cs χ vt g' y k⟩ := fun i h7 hk => by
      have h9 := hlk _ (hin i hk) _ h4
      rw [hvl, vv_eq] at h9
      have h10 := eqv2 cs χ hM hV (ha0.lbl i) (hy.lbl k) h7 h9
      refine ⟨i, false, ?_⟩
      dsimp only
      rw [hvl, ← h10, ← vv_eq (m := m) (vt := vt) cs χ i]
      have h11 := ray_v cs χ hM hV hm i
      rw [hk] at h11
      rw [if_neg (by simp), ← h11]
      exact rot_back _ (vf i).2.2.2
    have dn : IsPl cs χ ((y k).1 - χ.order, -(y k).2) := by
      refine dnk cs χ hM 1 ?_
      convert (hy.lbl k).1 using 1
      refine Prod.ext ?_ ?_
      · dsimp only; push_cast; ring
      · dsimp only; rw [pow_one, neg_one_smul, neg_neg]
    have up : ∀ i, ((y k).1 - (χ.order : ℤ), -(y k).2) = a0 cs χ m i → y k = ((a0 cs χ m i).1 + (χ.order : ℤ), -(a0 cs χ m i).2) := fun i h => by
      rw [← h]
      refine Prod.ext ?_ ?_
      · dsimp only; ring
      · dsimp only; rw [neg_neg]
    rcases t2 k with h5 | h5 | h5 | ⟨h6, h5⟩
    · obtain ⟨i, h7, h8⟩ := (ex_a0 (m := m) cs χ hM (hy.lbl k).1).1 h5
      exact Or.inr (q1 i h7 (by unfold ka; rw [h8]; rfl))
    · obtain ⟨i, h7, h8⟩ := (ex_a0 (m := m) cs χ hM dn).1 (by dsimp only; rw [h5]; ring)
      exact Or.inr (q2 i (up i h7) (by unfold ka; rw [h8]; rfl))
    · obtain ⟨i, h7, h8⟩ := (ex_a0 (m := m) cs χ hM (hy.lbl k).1).2 h5
      by_cases hp : m % 2 = 1
      · left; rw [hvl, h7] at ha ⊢; exact hre i g' true (by unfold ka; rw [h8, decide_eq_true hp]; rfl) ha
      · exact Or.inr (q1 i h7 (by unfold ka; rw [decide_eq_false hp, Bool.and_false]))
    · obtain ⟨i, h7, h8⟩ := (ex_a0 (m := m) cs χ hM dn).2 (by dsimp only; rw [h5]; ring)
      exact Or.inr (q2 i (up i h7) (by unfold ka; rw [decide_eq_false (by have := Nat.even_iff.1 h6; omega), Bool.and_false]))

end Sr

end FUSSFAN

namespace FUSSFAN

open F1 F16 F74 FUSSP1 FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Ce

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => (B →₀ ℝ)

local notation "ρ" => CoxeterSystem.geometricRepresentation

local notation "Vx" => FUSS.FussVtx B

variable {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B}

set_option quotPrecheck false in
local notation "RR" => fun a : Cop Bool (FUSS.FussVtx B) => ray χ m a.cp a.vx

variable (hM : IsIrreducible M) (hV : Mdl cs χ m vt) (hm : 2 ≤ m)

include hM hV hm

/-- the facet of the point -/
noncomputable def A0 (χ : Bicolouring cs) (m : ℕ) (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) : Finset (FUSS.FussVtx B) := Finset.univ.image (vv cs χ m vt)

theorem Pr0 : Pr cs χ m vt (A0 cs χ m vt) (A0 cs χ m vt) := by
  have ha0 := lst_a0 cs χ hM (m := m) (by omega)
  have h1 : Fa cs χ m (A0 cs χ m vt) := (hV.full _).2 ⟨_, 1, ha0, Finset.image_congr fun i _ => vv_eq cs χ i⟩
  refine ⟨h1, h1, fun v hv v' hv' => ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv'
  rw [vv_eq, vv_eq]
  exact LK_self cs χ hM hV ha0 1 i j

theorem vv_inj : Function.Injective (vv cs χ m vt) := fun i j h => by
  have ha0 := lst_a0 cs χ hM (m := m) (by omega)
  rw [vv_eq, vv_eq] at h
  exact vl_inj cs χ hV ha0 1 h

/-- the ray of the other copy of a real vertex -/
theorem ray_im (i : B) : ray χ m (!ka cs χ m i) (vv cs χ m vt i) = ROTCM.rotL B ((if ka cs χ m i then -1 else 1) * th cs χ m) (w0 cs χ i, 0) := by
  have h := ray_v cs χ hM hV hm i
  have h2 := (vfacts cs χ hM hV (by omega) (vv_vert cs χ hM hV hm i)).2.2.1
  cases hk : ka cs χ m i
  · rw [hk] at h
    rw [if_neg (by simp), one_mul, ← h]; exact h2.symm
  · rw [hk] at h
    rw [if_pos rfl, ← h]; exact rot_back _ h2

theorem th_pos : 0 < Real.sin (th cs χ m) := by
  have hp : (2 : ℝ) ≤ (m : ℝ) * (χ.order : ℝ) + 2 := by have : (0 : ℝ) ≤ (m : ℝ) * (χ.order : ℝ) := by positivity
                                                        linarith
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith)) ?_
  unfold th
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [Real.pi_pos]

/-- the base point -/
noncomputable def p0 (χ : Bicolouring cs) : V × V := (∑ j, w0 cs χ j, 0)

/-- the direction: the sum of the other rays of the facet of the point -/
noncomputable def dr (χ : Bicolouring cs) (m : ℕ) (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) : V × V := ∑ i, ray χ m (!ka cs χ m i) (vv cs χ m vt i)

/-- **one cone**: a cone of the complex that contains `p0` and `p0 + ε d`, `ε > 0`, is the cone of the facet of the point -/
theorem one_cone {A A' : Finset Vx} (h : Pr cs χ m vt A A') (h0 : p0 cs χ ∈ coneOf RR (cc A A')) {ε : ℝ} (hε : 0 < ε)
    (h1 : p0 cs χ + ε • dr cs χ m vt ∈ coneOf RR (cc A A')) : cc A A' = cc (A0 cs χ m vt) (A0 cs χ m vt) := by
  classical
  obtain ⟨l, hl, hs⟩ := h0
  obtain ⟨l', hl', hs'⟩ := h1
  obtain ⟨hall, hst⟩ := star cs χ hM hV hm h l hl hs.symm
  have hs0 := th_pos cs χ hM hV hm
  obtain ⟨b, hb⟩ := bas cs χ hM (lst_x0 cs χ hM m (by omega))
  have hw : ∀ i j, b.repr (w0 cs χ i) j = if i = j then 1 else 0 := fun i j => by unfold w0; rw [← hb, b.repr_self, Finsupp.single_apply]
  have hvA : ∀ a ∈ cc A A', a.vx ∈ verts (P1OF.cpfL cs χ m) := fun a ha => by
    rcases mem_cc.1 ha with h2 | h2
    · exact fa_vert cs χ hM hV (by omega) h.1.1 h2.2
    · exact fa_vert cs χ hM hV (by omega) h.2.1.1 h2.2
  have key : ∀ j, (⟨!ka cs χ m j, vv cs χ m vt j⟩ : Cop Bool Vx) ∈ cc A A' := by
    intro j
    by_contra hne
    let σ : ℝ := if ka cs χ m j then -1 else 1
    let φ : V × V → ℝ := fun z => σ * b.repr z.2 j
    have hφs : ∀ (s : Finset (Cop Bool Vx)) (F : Cop Bool Vx → V × V), φ (∑ a ∈ s, F a) = ∑ a ∈ s, φ (F a) := fun s F => by
      change σ * b.repr (∑ a ∈ s, F a).2 j = ∑ a ∈ s, σ * b.repr (F a).2 j
      rw [Prod.snd_sum, map_sum, Finset.sum_apply', Finset.mul_sum]
    have hφr : ∀ (t : ℝ) (i : B), φ (ROTCM.rotL B (t * th cs χ m) (w0 cs χ i, 0)) = σ * (Real.sin (t * th cs χ m) * if i = j then 1 else 0) := fun t i => by
      change σ * b.repr (ROTCM.rotL B (t * th cs χ m) (w0 cs χ i, 0)).2 j = _
      rw [ROTCM.rotL_apply]
      dsimp only
      rw [smul_zero, add_zero, map_smul, Finsupp.smul_apply, hw, smul_eq_mul]
    have hle : ∀ a ∈ cc A A', φ (l' a • ray χ m a.cp a.vx) ≤ 0 := fun a ha => by
      have e1 : φ (l' a • ray χ m a.cp a.vx) = l' a * φ (ray χ m a.cp a.vx) := by
        change σ * b.repr (l' a • ray χ m a.cp a.vx).2 j = l' a * (σ * b.repr (ray χ m a.cp a.vx).2 j)
        rw [Prod.smul_snd, map_smul, Finsupp.smul_apply, smul_eq_mul]; ring
      rw [e1]
      refine mul_nonpos_of_nonneg_of_nonpos (hl' a ha) ?_
      rcases hst a ha with ⟨i, h2⟩ | ⟨i, τ, h2⟩
      · change σ * b.repr (ray χ m a.cp a.vx).2 j ≤ 0
        rw [h2]; simp
      · rw [h2, hφr]
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, mul_one]
          by_cases hτ : τ = !ka cs χ m i
          · exfalso
            refine hne ?_
            have h3 := ray_im cs χ hM hV hm i
            have h4 : ray χ m a.cp a.vx = (1 : ℝ) • ray χ m (!ka cs χ m i) (vv cs χ m vt i) := by
              rw [one_smul, h2, h3, hτ]; cases ka cs χ m i <;> simp
            obtain ⟨e2, e3⟩ := ((unitProof_FUSSRAY B W M cs hM χ m (by omega)).2.1 _ (hvA a ha) a.cp).2 _ (vv_vert cs χ hM hV hm i) _ 1 one_pos h4
            have e4 : a = ⟨!ka cs χ m i, vv cs χ m vt i⟩ := by obtain ⟨u, v⟩ := a; dsimp only at e2 e3; rw [e2, e3]
            rw [← e4]; exact ha
          · have hτ' : τ = ka cs χ m i := by cases τ <;> cases hk : ka cs χ m i <;> simp_all
            change (if ka cs χ m i then (-1 : ℝ) else 1) * Real.sin ((if τ then 1 else -1) * th cs χ m) ≤ 0
            rw [hτ']
            cases ka cs χ m i
            · rw [if_neg (by simp), if_neg (by simp), neg_one_mul, Real.sin_neg]; linarith
            · rw [if_pos rfl, if_pos rfl, one_mul]; linarith
        · rw [if_neg hij, mul_zero, mul_zero]
    have h5 : φ (p0 cs χ + ε • dr cs χ m vt) ≤ 0 := by
      rw [hs', hφs]; exact Finset.sum_nonpos hle
    have h6 : φ (p0 cs χ + ε • dr cs χ m vt) = ε * Real.sin (th cs χ m) := by
      change σ * b.repr (0 + ε • (dr cs χ m vt).2) j = _
      unfold dr
      rw [zero_add, map_smul, Finsupp.smul_apply, Prod.snd_sum, map_sum, Finset.sum_apply', Finset.sum_eq_single j]
      · have h7 : φ (ray χ m (!ka cs χ m j) (vv cs χ m vt j)) = Real.sin (th cs χ m) := by
          rw [ray_im cs χ hM hV hm, hφr, if_pos rfl, mul_one]
          change (if ka cs χ m j then (-1 : ℝ) else 1) * _ = _
          cases ka cs χ m j
          · rw [if_neg (by simp), one_mul, one_mul]
          · rw [if_pos rfl, neg_one_mul, neg_one_mul, Real.sin_neg, neg_neg]
        change σ * b.repr (ray χ m (!ka cs χ m j) (vv cs χ m vt j)).2 j = _ at h7
        rw [← h7, smul_eq_mul]; ring
      · intro i _ hij
        have h7 : φ (ray χ m (!ka cs χ m i) (vv cs χ m vt i)) = 0 := by
          rw [ray_im cs χ hM hV hm, hφr, if_neg hij, mul_zero, mul_zero]
        have h8 : σ ≠ 0 := by change (if ka cs χ m j then (-1 : ℝ) else 1) ≠ 0; split_ifs <;> norm_num
        exact (mul_eq_zero.1 h7).resolve_left h8
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [h6] at h5
    exact absurd (mul_pos hε hs0) (not_lt.2 h5)
  have hsub : cc (A0 cs χ m vt) (A0 cs χ m vt) ⊆ cc A A' := by
    rintro ⟨u, v⟩ ha
    have hv : v ∈ A0 cs χ m vt := by rcases mem_cc.1 ha with h | h <;> exact h.2
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    by_cases hu : u = ka cs χ m i
    · rw [hu]; exact hall i
    · have : u = !ka cs χ m i := by cases u <;> cases hk : ka cs χ m i <;> simp_all
      rw [this]; exact key i
  obtain ⟨e1, e2⟩ := cc_eq cs χ (Pr0 cs χ hM hV hm) h hsub
  rw [e1] at e2 ⊢
  rw [← e2]

/-- the coefficients of the point on the facet of the point -/
theorem pt_mem {ε : ℝ} (hε : 0 < ε) : ∃ l : Cop Bool Vx → ℝ, (∀ a, 0 < l a) ∧ p0 cs χ + ε • dr cs χ m vt = ∑ a ∈ cc (A0 cs χ m vt) (A0 cs χ m vt), l a • ray χ m a.cp a.vx := by
  classical
  let l : Cop Bool Vx → ℝ := fun a => if ∃ i, a = ⟨ka cs χ m i, vv cs χ m vt i⟩ then 1 else ε
  have h1 : ∀ i, l ⟨ka cs χ m i, vv cs χ m vt i⟩ = 1 := fun i => if_pos ⟨i, rfl⟩
  have h2 : ∀ i, l ⟨!ka cs χ m i, vv cs χ m vt i⟩ = ε := fun i => if_neg (by
    rintro ⟨j, hj⟩
    obtain ⟨e1, e2⟩ := Cop.mk.inj hj
    rw [vv_inj cs χ hM hV hm e2] at e1
    cases h : ka cs χ m j <;> rw [h] at e1 <;> simp at e1)
  refine ⟨l, fun a => ?_, ?_⟩
  · change 0 < if _ then (1 : ℝ) else ε
    split_ifs
    · exact one_pos
    · exact hε
  · unfold A0
    rw [cc_sum, Finset.sum_image fun _ _ _ _ h => vv_inj cs χ hM hV hm h, Finset.sum_image fun _ _ _ _ h => vv_inj cs χ hM hV hm h, ← Finset.sum_add_distrib]
    have h3 : ∀ i, l ⟨false, vv cs χ m vt i⟩ • ray χ m false (vv cs χ m vt i) + l ⟨true, vv cs χ m vt i⟩ • ray χ m true (vv cs χ m vt i) =
        (w0 cs χ i, 0) + ε • ray χ m (!ka cs χ m i) (vv cs χ m vt i) := fun i => by
      have a1 := h1 i; have a2 := h2 i; have a3 := ray_v cs χ hM hV hm i
      cases hk : ka cs χ m i <;> rw [hk] at a1 a2 a3
      · rw [← a3, a1, one_smul]; change _ + l ⟨!false, _⟩ • _ = _; rw [a2]; rfl
      · rw [← a3, a1, one_smul, add_comm]; change _ + l ⟨!true, _⟩ • _ = _; rw [a2]; rfl
    rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_add_distrib, ← Finset.smul_sum]
    unfold dr p0
    congr 1
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
    · rw [Prod.snd_sum]; simp

end Ce

section Ct

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => (B →₀ ℝ)

local notation "Vx" => FUSS.FussVtx B

variable {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B}

set_option quotPrecheck false in
local notation "RR" => fun a : Cop Bool (FUSS.FussVtx B) => ray χ m a.cp a.vx

variable (hM : IsIrreducible M) (hV : Mdl cs χ m vt) (hm : 2 ≤ m)

include hM hV hm

/-- back: `(A', A.image R)` is linked if `(A, A')` is -/
theorem Pr_zt' {A A' : Finset Vx} (h : Pr cs χ m vt A A') : Pr cs χ m vt A' (A.image (R3EVEN.fuR χ m)) := by
  refine ⟨h.2.1, Fa_R cs χ hM hV (by omega) h.1, fun v hv v' hv' => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv'
  exact LK_rot cs χ hM hV (by omega) (h.2.2 _ hw _ hv)

theorem im_back {A : Finset Vx} (hA : Fa cs χ m A) : (A.image (R3EVEN.fuR χ m)^[m * χ.order + 1]).image (R3EVEN.fuR χ m) = A := by
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := A)]
  refine Finset.image_congr fun v hv => ?_
  have := (vfacts cs χ hM hV (by omega) (fa_vert cs χ hM hV (by omega) hA.1 hv)).2.1
  rw [Function.iterate_succ_apply'] at this
  exact this

theorem Pr_iff {A A' : Finset Vx} (hA' : Fa cs χ m A') : Pr cs χ m vt A A' ↔ Pr cs χ m vt (A'.image (R3EVEN.fuR χ m)^[m * χ.order + 1]) A := by
  refine ⟨Pr_zt cs χ hM hV (by omega), fun h => ?_⟩
  have := Pr_zt' cs χ hM hV hm h
  rwa [im_back cs χ hM hV hm hA'] at this

omit [Fintype B] [DecidableEq B] [Finite W] hM hV hm in
theorem er_t (A A' : Finset Vx) (v : Vx) : (cc A A').erase ⟨true, v⟩ = cc A (A'.erase v) := by
  ext ⟨u, w⟩
  rw [Finset.mem_erase, mem_cc, mem_cc, Finset.mem_erase]
  dsimp only
  constructor
  · rintro ⟨h1, h | h⟩
    · exact Or.inl h
    · exact Or.inr ⟨h.1, fun e => h1 (by rw [h.1, e]), h.2⟩
  · rintro (h | h)
    · exact ⟨fun e => absurd (h.1.symm.trans (Cop.mk.inj e).1) (by simp), Or.inl h⟩
    · exact ⟨fun e => h.2.1 (Cop.mk.inj e).2, Or.inr ⟨h.1, h.2.2⟩⟩

omit [Fintype B] [DecidableEq B] [Finite W] hM hV hm in
theorem er_f (A A' : Finset Vx) (v : Vx) : (cc A A').erase ⟨false, v⟩ = cc (A.erase v) A' := by
  ext ⟨u, w⟩
  rw [Finset.mem_erase, mem_cc, mem_cc, Finset.mem_erase]
  dsimp only
  constructor
  · rintro ⟨h1, h | h⟩
    · exact Or.inl ⟨h.1, fun e => h1 (by rw [h.1, e]), h.2⟩
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨fun e => h.2.1 (Cop.mk.inj e).2, Or.inl ⟨h.1, h.2.2⟩⟩
    · exact ⟨fun e => absurd (h.1.symm.trans (Cop.mk.inj e).1) (by simp), Or.inr h⟩

/-- the walls of the complex, in both copies -/
theorem wall {A A' : Finset Vx} (h : Pr cs χ m vt A A') {a : Cop Bool Vx} (ha : a ∈ cc A A') :
    (∃! c', c' ∈ facets (Xi cs χ m vt) ∧ c' ≠ cc A A' ∧ (cc A A').erase a ⊆ c') ∧
    ∀ c' ∈ facets (Xi cs χ m vt), c' ≠ cc A A' → (cc A A').erase a ⊆ c' →
      ∃ ℓ : (V × V) →ₗ[ℝ] ℝ, ℓ (ray χ m a.cp a.vx) = 1 ∧ (∀ b ∈ (cc A A').erase a, ℓ (ray χ m b.cp b.vx) = 0) ∧ ∀ b ∈ c', b ∉ cc A A' → ℓ (ray χ m b.cp b.vx) < 0 := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨u, v⟩ := a
  rcases mem_cc.1 ha with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> dsimp only at hu hv <;> subst hu
  ·
    set D := A'.image (R3EVEN.fuR χ m)^[m * χ.order + 1] with hD
    have hP := Pr_zt cs χ hM hV hm1 h
    obtain ⟨C, ⟨c1, c2, c3⟩, c4⟩ := wall_ex cs χ hM hV hm hP hv
    have red : ∀ c', c' ∈ facets (Xi cs χ m vt) ∧ c' ≠ cc A A' ∧ (cc A A').erase ⟨false, v⟩ ⊆ c' → ∃ E, c' = cc E A' ∧ Pr cs χ m vt D E ∧ E ≠ A ∧ A.erase v ⊆ E := by
      rintro c' ⟨h1, h2, h3⟩
      obtain ⟨E, E', h4, rfl⟩ := (fac_iff cs χ).1 h1
      rw [er_f] at h3
      obtain ⟨h5, h6⟩ := cc_sub.1 h3
      obtain rfl := Finset.eq_of_subset_of_card_le h6 (by rw [h.2.1.2, h4.2.1.2])
      exact ⟨E, rfl, (Pr_iff cs χ hM hV hm h.2.1).1 h4, fun e => h2 (by rw [e]), h5⟩
    refine ⟨⟨cc C A', ⟨(fac_iff cs χ).2 ⟨C, A', (Pr_iff cs χ hM hV hm h.2.1).2 c1, rfl⟩, fun e => c2 (Finset.Subset.antisymm (cc_sub.1 e.le).1 (cc_sub.1 e.ge).1), ?_⟩, ?_⟩, ?_⟩
    · rw [er_f]; exact cc_sub.2 ⟨c3, le_rfl⟩
    · intro c' hc'
      obtain ⟨E, rfl, h1, h2, h3⟩ := red c' hc'
      rw [c4 E ⟨h1, h2, h3⟩]
    · intro c' h1 h2 h3
      obtain ⟨E, rfl, h4, h5, h6⟩ := red c' ⟨h1, h2, h3⟩
      obtain ⟨ℓ, l1, l2, l3, l4⟩ := wall_sep cs χ hM hV hm hP hv h4 h5 h6
      have rf : ∀ w ∈ verts (P1OF.cpfL cs χ m), ROTCM.rotL B (th cs χ m) (ray χ m false w) = ray χ m true w := fun w hw => (vfacts cs χ hM hV hm1 hw).2.2.1
      refine ⟨ℓ ∘ₗ ROTCM.rotL B (th cs χ m), ?_, ?_, ?_⟩
      · rw [LinearMap.comp_apply]; dsimp only
        rw [rf v (fa_vert cs χ hM hV hm1 h.1.1 hv)]; exact l1
      · rintro ⟨u, w⟩ hb
        rw [er_f] at hb
        rw [LinearMap.comp_apply]
        rcases mem_cc.1 hb with ⟨hu, hw⟩ | ⟨hu, hw⟩ <;> dsimp only at hu hw ⊢ <;> subst hu
        · rw [rf w (fa_vert cs χ hM hV hm1 h.1.1 (Finset.mem_of_mem_erase hw))]; exact l3 w hw
        · have hwv := fa_vert cs χ hM hV hm1 h.2.1.1 hw
          have hz : (R3EVEN.fuR χ m)^[m * χ.order + 1] w ∈ D := Finset.mem_image_of_mem _ hw
          have h7 := (vfacts cs χ hM hV hm1 (fa_vert cs χ hM hV hm1 hP.1.1 hz)).2.2.2
          rw [← Function.iterate_succ_apply' (R3EVEN.fuR χ m), (vfacts cs χ hM hV hm1 hwv).2.1] at h7
          change ℓ (ROTCM.rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) _) = 0
          rw [h7]; exact l2 _ hz
      · rintro ⟨u, w⟩ hb hnb
        rw [LinearMap.comp_apply]
        rcases mem_cc.1 hb with ⟨hu, hw⟩ | ⟨hu, hw⟩ <;> dsimp only at hu hw ⊢ <;> subst hu
        · rw [rf w (fa_vert cs χ hM hV hm1 h4.2.1.1 hw)]
          exact l4 w hw fun hh => hnb (mem_cc.2 (Or.inl ⟨rfl, hh⟩))
        · exact absurd (mem_cc.2 (Or.inr ⟨rfl, hw⟩)) hnb
  · obtain ⟨C, ⟨c1, c2, c3⟩, c4⟩ := wall_ex cs χ hM hV hm h hv
    have red : ∀ c', c' ∈ facets (Xi cs χ m vt) ∧ c' ≠ cc A A' ∧ (cc A A').erase ⟨true, v⟩ ⊆ c' → ∃ E, c' = cc A E ∧ Pr cs χ m vt A E ∧ E ≠ A' ∧ A'.erase v ⊆ E := by
      rintro c' ⟨h1, h2, h3⟩
      obtain ⟨E', E, h4, rfl⟩ := (fac_iff cs χ).1 h1
      rw [er_t] at h3
      obtain ⟨h5, h6⟩ := cc_sub.1 h3
      obtain rfl := Finset.eq_of_subset_of_card_le h5 (by rw [h.1.2, h4.1.2])
      exact ⟨E, rfl, h4, fun e => h2 (by rw [e]), h6⟩
    refine ⟨⟨cc A C, ⟨(fac_iff cs χ).2 ⟨A, C, c1, rfl⟩, fun e => c2 (Finset.Subset.antisymm (cc_sub.1 e.le).2 (cc_sub.1 e.ge).2), ?_⟩, ?_⟩, ?_⟩
    · rw [er_t]; exact cc_sub.2 ⟨le_rfl, c3⟩
    · intro c' hc'
      obtain ⟨E, rfl, h1, h2, h3⟩ := red c' hc'
      rw [c4 E ⟨h1, h2, h3⟩]
    · intro c' h1 h2 h3
      obtain ⟨E, rfl, h4, h5, h6⟩ := red c' ⟨h1, h2, h3⟩
      obtain ⟨ℓ, l1, l2, l3, l4⟩ := wall_sep cs χ hM hV hm h hv h4 h5 h6
      refine ⟨ℓ, l1, ?_, ?_⟩
      · rintro ⟨u, w⟩ hb
        rw [er_t] at hb
        rcases mem_cc.1 hb with ⟨hu, hw⟩ | ⟨hu, hw⟩ <;> dsimp only at hu hw ⊢ <;> subst hu
        · exact l2 w hw
        · exact l3 w hw
      · rintro ⟨u, w⟩ hb hnb
        rcases mem_cc.1 hb with ⟨hu, hw⟩ | ⟨hu, hw⟩ <;> dsimp only at hu hw ⊢ <;> subst hu
        · exact absurd (mem_cc.2 (Or.inl ⟨rfl, hw⟩)) hnb
        · exact l4 w hw fun hh => hnb (mem_cc.2 (Or.inr ⟨rfl, hh⟩))

theorem ind' {A A' : Finset Vx} (h : Pr cs χ m vt A A') : LinearIndependent ℝ (fun a : cc A A' => RR (a : Cop Bool Vx)) := by
  have h1 : LinearIndepOn ℝ RR (↑(cc A A') : Set (Cop Bool Vx)) := linearIndepOn_finset_iff.2 (ind cs χ hM hV hm h)
  exact h1

theorem crd {A A' : Finset Vx} (h : Pr cs χ m vt A A') : (cc A A').card = Module.finrank ℝ (V × V) := by
  rw [cc_card, h.1.2, h.2.1.2, Module.finrank_prod, Module.finrank_finsupp_self]

theorem cert : Nonempty (F76.FanCert (⊤ : Submodule ℝ (V × V)) RR (Xi cs χ m vt)) := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hfr : Module.finrank ℝ (⊤ : Submodule ℝ (V × V)) = Module.finrank ℝ (V × V) := finrank_top ℝ (V × V)
  obtain ⟨ε₀, he0, he⟩ := F76.Coord.eps_avoid (ρ := RR) (Φ := (facets (Xi cs χ m vt)).filter fun c => p0 cs χ ∉ coneOf RR c) (p0 cs χ) (dr cs χ m vt)
    (fun c hc => by obtain ⟨A, A', h, rfl⟩ := (fac_iff cs χ).1 (Finset.mem_filter.1 hc).1; exact ind' cs χ hM hV hm h)
    (fun c hc => by obtain ⟨A, A', h, rfl⟩ := (fac_iff cs χ).1 (Finset.mem_filter.1 hc).1; exact crd cs χ hM hV hm h)
    (fun c hc => (Finset.mem_filter.1 hc).2)
  have hε : 0 < ε₀ / 2 := by linarith
  have h2 := he (ε₀ / 2) hε (by linarith)
  obtain ⟨l, hl, hls⟩ := pt_mem cs χ hM hV hm hε
  set c0 := cc (A0 cs χ m vt) (A0 cs χ m vt) with hc0
  have hP0 := Pr0 cs χ hM hV hm
  have huni : ∀ c ∈ facets (Xi cs χ m vt), p0 cs χ + (ε₀ / 2) • dr cs χ m vt ∈ coneOf RR c → c = c0 := by
    intro c hc hp
    obtain ⟨A, A', h, rfl⟩ := (fac_iff cs χ).1 hc
    by_cases h3 : p0 cs χ ∈ coneOf RR (cc A A')
    · exact one_cone cs χ hM hV hm h h3 hε hp
    · exact absurd hp (h2 _ (Finset.mem_filter.2 ⟨hc, h3⟩))
  exact ⟨{
    complex := ⟨(mem_Xi cs χ).2 ⟨_, _, hP0, Finset.empty_subset _⟩, fun s hs t ht => by
      obtain ⟨A, A', h, h3⟩ := (mem_Xi cs χ).1 hs
      exact (mem_Xi cs χ).2 ⟨A, A', h, ht.trans h3⟩⟩
    card_eq := fun c hc => by
      obtain ⟨A, A', h, rfl⟩ := (fac_iff cs χ).1 hc
      rw [hfr]; exact crd cs χ hM hV hm h
    indep := fun c hc => by
      obtain ⟨A, A', h, rfl⟩ := (fac_iff cs χ).1 hc
      exact ind' cs χ hM hV hm h
    mem := fun _ _ _ _ => Submodule.mem_top
    closed := fun c hc a ha => by
      obtain ⟨A, A', h, rfl⟩ := (fac_iff cs χ).1 hc
      exact (wall cs χ hM hV hm h ha).1
    sep := fun c hc a ha c' hc' hne hs => by
      obtain ⟨A, A', h, rfl⟩ := (fac_iff cs χ).1 hc
      exact (wall cs χ hM hV hm h ha).2 c' hc' hne hs
    p := p0 cs χ + (ε₀ / 2) • dr cs χ m vt
    p_mem := Submodule.mem_top
    p_generic := fun c hc s hs hp => by
      have h3 := huni c hc (F76.Coord.coneOf_mono hs.1 hp)
      subst h3
      obtain ⟨l', hl', hs'⟩ := hp
      obtain ⟨a, ha, hna⟩ := Finset.exists_of_ssubset hs
      have h4 : ∑ b ∈ c0, (l b - if b ∈ s then l' b else 0) • ray χ m b.cp b.vx = 0 := by
        have e1 : ∀ b : Cop Bool Vx, (l b - if b ∈ s then l' b else 0) • ray χ m b.cp b.vx = l b • ray χ m b.cp b.vx - if b ∈ s then l' b • ray χ m b.cp b.vx else 0 := fun b => by
          split_ifs
          · exact sub_smul (l b) (l' b) (ray χ m b.cp b.vx)
          · rw [sub_zero, sub_zero]
        have e2 : p0 cs χ + (ε₀ / 2) • dr cs χ m vt = ∑ b ∈ s, l' b • ray χ m b.cp b.vx := hs'
        rw [Finset.sum_congr rfl fun b _ => e1 b, Finset.sum_sub_distrib, ← hls, e2, Finset.sum_ite_mem, Finset.inter_eq_right.2 hs.1, sub_self]
      have h5 := ind cs χ hM hV hm hP0 _ h4 a ha
      rw [if_neg hna, sub_zero] at h5
      exact absurd h5 (hl a).ne'
    cover := ⟨c0, ⟨(fac_iff cs χ).2 ⟨_, _, hP0, rfl⟩, l, fun a _ => (hl a).le, hls⟩, fun c hc => huni c hc.1 hc.2⟩ }⟩

end Ct

end FUSSFAN

namespace FUSSFAN

open F1 F16 F74 FUSSP1 FUSSRAY FUSSRED ROTCM

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

theorem mir_mir {B : Type} (v : FUSS.FussVtx B) : mir (mir v) = v := by unfold mir; simp

theorem mir_inj {B : Type} : Function.Injective (mir (B := B)) := fun v w h => by rw [← mir_mir v, h, mir_mir]

section BrQ

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

open F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux

variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ} (hm : 1 ≤ m)

include hχ hm

/-- the point of a label in the two complexes -/
theorem pt_eq (a : (Q.B →₀ ℝ) × ℕ) (z : Q.G) : grp Q z (P1OF.lamL χ a) = -grp Q (z * cw Q) (xv Q.chi a.1) := by
  have h1 : P1OF.lamL χ a = L Q true a.1 := (HXR3EVENAux.L_lam Q hχ a.1 hm).symm
  rw [h1]
  unfold L P1MK.sg
  rw [if_pos rfl, neg_one_smul, map_neg, grp_mul]
  rfl

theorem cpfL_Q : P1OF.cpfL Q.cs χ m = (FUSS.cpfM Q.cs Q.chi m).image fun s => s.image mir := by
  classical
  let _ : Fintype Q.G := Fintype.ofFinite Q.G
  have hg : P1OF.gammaP χ m = FUSS.gammaM Q.chi m := by rw [hχ]; exact P1MKB.gammaP_eq_gammaM_swap χ m
  ext t
  unfold P1OF.cpfL FUSS.cpfM
  rw [Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨⟨f, z⟩, hp, rfl⟩
    have hf := (Finset.mem_product.1 hp).1
    refine ⟨_, Finset.mem_image.2 ⟨(f, z * cw Q), Finset.mem_product.2 ⟨by rw [← hg]; exact hf, Finset.mem_univ _⟩, rfl⟩, ?_⟩
    dsimp only
    unfold P1OF.pf
    rw [Finset.image_image]
    refine Finset.image_congr fun a _ => ?_
    change FUSS.FussVtx.mk a.1 a.2 (-grp Q (z * cw Q) (xv Q.chi a.1)) = FUSS.FussVtx.mk a.1 a.2 (grp Q z (P1OF.lamL χ a))
    rw [pt_eq Q hχ hm]
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨⟨f, u⟩, hp, rfl⟩ := Finset.mem_image.1 hs
    have hf := (Finset.mem_product.1 hp).1
    refine ⟨(f, u * (cw Q)⁻¹), Finset.mem_product.2 ⟨by rw [hg]; exact hf, Finset.mem_univ _⟩, ?_⟩
    dsimp only
    unfold P1OF.pf
    rw [Finset.image_image]
    refine Finset.image_congr fun a _ => ?_
    change FUSS.FussVtx.mk a.1 a.2 (grp Q (u * (cw Q)⁻¹) (P1OF.lamL χ a)) = FUSS.FussVtx.mk a.1 a.2 (-grp Q u (xv Q.chi a.1))
    rw [pt_eq Q hχ hm, inv_mul_cancel_right]

end BrQ

section Br

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

omit [Fintype B] [DecidableEq B] [Finite W] in
theorem swap_swap (χ : Bicolouring cs) : P1MKB.swapC (P1MKB.swapC χ) = χ := by
  obtain ⟨c, h⟩ := χ
  have e : (fun i => !!c i) = c := funext fun i => Bool.not_not _
  unfold P1MKB.swapC
  congr 1

/-- **the bridge**: `CPF^(m)(W)` is `FUSS.cpfM` of the exchanged colouring, with the sign of the points changed -/
theorem cpfL_eq (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) :
    P1OF.cpfL cs χ m = (FUSS.cpfM cs (P1MKB.swapC χ) m).image fun s => s.image mir := by
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM
  exact cpfL_Q Q (χ := χ) rfl hm

/-- **each face of the m-cluster complex is in an m-cluster with `n` labels** -/
theorem gam_pure (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {f : Finset ((B →₀ ℝ) × ℕ)} (hf : f ∈ FUSS.gammaM χ m) :
    ∃ C ∈ FUSS.gammaM χ m, f ⊆ C ∧ C.card = Fintype.card B := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨vt, hV⟩ := mdl_ex cs hM (P1MKB.swapC χ) hm
  have hg : P1OF.gammaP (P1MKB.swapC χ) m = FUSS.gammaM χ m := by
    have := P1MKB.gammaP_eq_gammaM_swap (P1MKB.swapC χ) m
    rwa [swap_swap] at this
  have hin : P1OF.pf (P1MKB.swapC χ) f (1 : W) ∈ P1OF.cpfL cs (P1MKB.swapC χ) m := by
    unfold P1OF.cpfL
    exact Finset.mem_image.2 ⟨(f, 1), Finset.mem_product.2 ⟨by rw [hg]; exact hf, Finset.mem_univ _⟩, rfl⟩
  obtain ⟨g, hg1, hg2, hg3⟩ := hV.pure _ hin
  unfold P1OF.cpfL at hg1
  obtain ⟨⟨C, z⟩, hp, rfl⟩ := Finset.mem_image.1 hg1
  have hC := (Finset.mem_product.1 hp).1
  dsimp only at hC hg2 hg3
  refine ⟨C, by rw [← hg]; exact hC, fun a ha => ?_, ?_⟩
  · have h1 : (⟨a.1, a.2, CoxeterSystem.geometricRepresentation cs 1 (P1OF.lamL (P1MKB.swapC χ) a)⟩ : FUSS.FussVtx B) ∈ P1OF.pf (P1MKB.swapC χ) C z :=
      hg2 (Finset.mem_image_of_mem _ ha)
    obtain ⟨b, hb, e⟩ := Finset.mem_image.1 h1
    obtain ⟨e1, e2, -⟩ := FUSS.FussVtx.mk.inj e
    rw [← Prod.ext e1 e2]; exact hb
  · rw [← hg3]
    unfold P1OF.pf
    rw [Finset.card_image_of_injective]
    intro a b e
    obtain ⟨e1, e2, -⟩ := FUSS.FussVtx.mk.inj e
    exact Prod.ext e1 e2

/-- **two compatible labels are in one m-cluster** (places) -/
theorem two_lbl (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {x x' : ℤ × (B →₀ ℝ)} (hx : IsLbl cs χ m x) (hx' : IsLbl cs χ m x')
    (hle : x.1 ≤ x'.1) (h : M.geometricForm x.2 (lw χ x') = 0) : ∃ z, Lst cs χ m z ∧ (∃ i, z i = x) ∧ ∃ i, z i = x' := by
  obtain ⟨vt, hV⟩ := mdl_ex cs hM χ hm
  have h1 := hV.win {x, x'} 0 1 ?_ ?_
  · obtain ⟨f, hf, hs, hc⟩ := hV.pure _ h1
    obtain ⟨z, u, hz, rfl⟩ := (hV.full f).1 ⟨hf, hc⟩
    have key : ∀ y ∈ ({x, x'} : Finset (ℤ × (B →₀ ℝ))), IsLbl cs χ m y → ∃ i, z i = y := fun y hy hl => by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hs (Finset.mem_image_of_mem _ hy))
      obtain ⟨k, e1, -⟩ := (hV.eqv y (z i) hl.1 (hz.lbl i).1 1 u).1 hi.symm
      exact ⟨i, (same_lbl cs χ m hl (hz.lbl i) e1).2⟩
    exact ⟨z, hz, key x (by simp) hx, key x' (by simp) hx'⟩
  · intro y hy
    rcases (by simpa using hy : y = x ∨ y = x') with rfl | rfl
    · exact ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩
    · exact ⟨hx'.1, hx'.2.1, by linarith [hx'.2.2]⟩
  · intro y hy y' hy' hne hle'
    have k1 : y = x ∨ y = x' := by simpa using hy
    have k2 : y' = x ∨ y' = x' := by simpa using hy'
    rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2 <;> rw [k1, k2] at hne hle' ⊢
    · exact absurd rfl hne
    · exact h
    · have ht : x.1 = x'.1 := le_antisymm hle hle'
      have a1 := (fr_iff cs χ hM).1 hx.1
      have a2 := (fr_iff cs χ hM).1 hx'.1
      rw [ht] at a1
      have h5 := (SGINST.gal cs χ hM).wt_orth a1 a2 (fun e => hne (Prod.ext ht.symm e.symm))
      rw [B_eq] at h5
      change 2 * M.geometricForm (lw χ x) x'.2 = 0 at h5
      rw [F16.Glue.geometricForm_comm] at h5
      linarith
    · exact absurd rfl hne

end Br

section Tr

variable {V : Type} [LinearOrder V] {X : Finset (Finset V)} {𝒮 : Set (V → V)} {ν : V → V} (hν : Function.Injective ν) (hc : ∀ T ∈ 𝒮, ∀ v, T (ν v) = ν (T v))

/-- the map of the atoms -/
noncomputable def em {ν : V → V} (hν : Function.Injective ν) : AtomOf V ↪ AtomOf V := ⟨fun a => ⟨a.val.image ν⟩, fun a b h => by
  have := Finset.image_injective hν (AtomOf.mk.inj h)
  obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; dsimp only at this; rw [this]⟩

include hν hc

theorem inv_im {s : Finset V} : Inv 𝒮 (s.image ν) ↔ Inv 𝒮 s := by
  have h : ∀ T ∈ 𝒮, (s.image ν).image T = (s.image T).image ν := fun T hT => by
    rw [Finset.image_image, Finset.image_image]; exact Finset.image_congr fun v _ => hc T hT v
  exact ⟨fun hi T hT => Finset.image_injective hν (by rw [← h T hT]; exact hi T hT), fun hi T hT => by rw [h T hT, hi T hT]⟩

theorem mem_im {s : Finset V} : s.image ν ∈ X.image (fun t => t.image ν) ↔ s ∈ X := by
  rw [Finset.mem_image]
  exact ⟨fun ⟨t, ht, e⟩ => Finset.image_injective hν e ▸ ht, fun h => ⟨s, h, rfl⟩⟩

theorem atoms_im {a : Finset V} : a ∈ atomsS (X.image fun t => t.image ν) 𝒮 ↔ ∃ s ∈ atomsS X 𝒮, s.image ν = a := by
  constructor
  · intro ha
    obtain ⟨h1, h2, h3, h4⟩ := mem_atomsS.1 ha
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h1
    refine ⟨s, mem_atomsS.2 ⟨hs, Finset.image_nonempty.1 h2, (inv_im hν hc).1 h3, fun t ht hts htn hti => ?_⟩, rfl⟩
    exact Finset.image_injective hν (h4 _ ((mem_im hν hc).2 ht) (Finset.image_subset_image hts) (htn.image _) ((inv_im hν hc).2 hti))
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := mem_atomsS.1 hs
    refine mem_atomsS.2 ⟨(mem_im hν hc).2 h1, h2.image _, (inv_im hν hc).2 h3, fun t ht hts htn hti => ?_⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 ht
    rw [h4 r hr ((Finset.image_subset_image_iff hν).1 hts) (Finset.image_nonempty.1 htn) ((inv_im hν hc).1 hti)]

theorem un_im (A : Finset (AtomOf V)) : (A.map (em hν)).biUnion AtomOf.val = (A.biUnion AtomOf.val).image ν := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hv⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨w, ⟨a, ha, hw⟩, rfl⟩
  · rintro ⟨w, ⟨a, ha, hw⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, Finset.mem_image_of_mem _ hw⟩

theorem orbit_im : orbitS (X.image fun t => t.image ν) 𝒮 = (orbitS X 𝒮).image (Finset.map (em hν)) := by
  classical
  ext A
  refine Iff.trans mem_orbitS (Iff.trans ?_ Finset.mem_image.symm)
  constructor
  · rintro ⟨h1, h2⟩
    have hA : (((atomsS X 𝒮).map (AtomOf.emb V)).filter fun a => em hν a ∈ A).map (em hν) = A := by
      ext x
      rw [Finset.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact (Finset.mem_filter.1 ha).2
      · intro hx
        obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 (h1 hx)
        obtain ⟨s, hs, rfl⟩ := (atoms_im hν hc).1 ht
        exact ⟨⟨s⟩, Finset.mem_filter.2 ⟨Finset.mem_map_of_mem _ hs, hx⟩, rfl⟩
    refine ⟨_, mem_orbitS.2 ⟨Finset.filter_subset _ _, ?_⟩, hA⟩
    rw [← hA, un_im hν hc] at h2
    exact (mem_im hν hc).1 h2
  · rintro ⟨A', hA', rfl⟩
    obtain ⟨h1, h2⟩ := mem_orbitS.1 hA'
    refine ⟨fun x hx => ?_, by rw [un_im hν hc]; exact (mem_im hν hc).2 h2⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 (h1 ha)
    exact Finset.mem_map.2 ⟨_, (atoms_im hν hc).2 ⟨t, ht, rfl⟩, rfl⟩

theorem orbit_iso (hX : IsComplex X) : SimpIso (orbitS X 𝒮) (orbitS (X.image fun t => t.image ν) 𝒮) := by
  rw [orbit_im hν hc]
  exact (Glue.simpIso_iff_F11 _ _).2 (F11.Iso.simpIso_image (em hν) (orbitS X 𝒮) (orbitS_isComplex hX))

omit hν hc in
theorem dim_map {U : Type} [LinearOrder U] (e : V ↪ U) (Y : Finset (Finset V)) : dim (Y.image (Finset.map e)) = dim Y ∧ (IsPure (Y.image (Finset.map e)) → IsPure Y) := by
  have h1 : dim (Y.image (Finset.map e)) = dim Y := by
    unfold dim
    rw [Finset.sup_image]
    congr 2
    exact Finset.sup_congr rfl fun s _ => Finset.card_map _
  refine ⟨h1, fun h s hs => ?_⟩
  obtain ⟨h2, h3⟩ := F1.Glue.mem_facets_iff.1 hs
  have h4 := h (s.map e) (F1.Glue.mem_facets_iff.2 ⟨Finset.mem_image_of_mem _ h2, fun t ht hst => by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 ht
    rw [h3 r hr (Finset.map_subset_map.1 hst)]⟩)
  rwa [Finset.card_map, h1] at h4

end Tr

end FUSSFAN

namespace FUSSFAN

open F1 F16 F74 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Du

open FUSSP1

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- the vectors `w_i` are the fundamental weights of one chamber -/
theorem w0_dual {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) :
    ∃ g : W, ∀ i j, 2 * M.geometricForm (F16.CoxeterSystem.geometricRepresentation cs g (simpleRoot i)) (w0 cs χ j) = if i = j then 1 else 0 := by
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM
  let c : W := Q.chi.prod true
  have h1 : ∀ j, w0 cs χ j = F16.CoxeterSystem.geometricRepresentation cs c (om Q j) := fun j => by
    have h2 : FUSSPL.PlQ Q (t0 cs χ j, j) := (FUSSPL.Pl_iff Q rfl _).1 (col_t0 cs χ j)
    have h3 := lw_pp Q (χ := χ) rfl h2
    rw [lq_t0 Q h2 (by unfold t0; dsimp only; split_ifs <;> simp)] at h3
    exact h3
  refine ⟨c, fun i j => ?_⟩
  have h2 : M.geometricForm (simpleRoot i) (om Q j) = if i = j then 1 / 2 else 0 := bf_om Q i j
  rw [h1, F16.Glue.geometricForm_geometricRepresentation, h2]
  split_ifs <;> norm_num

end Du

theorem p_fan : FAN := by
  intro B W _ _ M _ _ cs hM χ m hm
  have hm1 : 1 ≤ m := by omega
  obtain ⟨vt, hV⟩ := mdl_ex cs hM χ hm1
  obtain ⟨hc⟩ := cert cs χ hM hV hm
  have key : ∀ (T : Cop Bool (FussVtx B) → Cop Bool (FussVtx B)), (∀ A A', Pr cs χ m vt A A' → ∃ C C', Pr cs χ m vt C C' ∧ (cc A A').image T = cc C C') →
      ∀ c ∈ Xi cs χ m vt, c.image T ∈ Xi cs χ m vt := fun T hT c hc => by
    obtain ⟨A, A', h, h1⟩ := (mem_Xi cs χ).1 hc
    obtain ⟨C, C', h2, h3⟩ := hT A A' h
    exact (mem_Xi cs χ).2 ⟨C, C', h2, h3 ▸ Finset.image_subset_image h1⟩
  refine ⟨Xi cs χ m vt, ⟨?_, halves cs χ hM hV hm1, fun w => key _ fun A A' h => ?_, key _ fun A A' h => ?_⟩, key _ fun A A' h => ?_, key _ fun A A' h => ?_, ?_⟩
  · exact F76.CertSound.fanCertSound_core F78.FanPlug.fanCert_plug.1 F78.FanPlug.fanCert_plug.2.1 F78.FanPlug.fanCert_plug.2.2 _ _ _ _ _ hc
  · exact ⟨_, _, Pr_W cs χ hV hm1 h w, im_lft _ _ _⟩
  · exact ⟨_, _, Pr_R cs χ hM hV hm1 h, im_lft _ _ _⟩
  · exact ⟨_, _, Pr_S cs χ hM hV hm1 h, im_lft _ _ _⟩
  · exact ⟨_, _, Pr_zt cs χ hM hV hm1 h, im_cc cs χ _ _⟩
  · obtain ⟨b, hb⟩ := bas cs χ hM (FUSSP1.lst_x0 cs χ hM m hm1)
    have hb' : ∀ i, b i = w0 cs χ i := hb
    obtain ⟨g, hg⟩ := w0_dual cs χ hM
    refine ⟨b, ⟨g, fun i j => by rw [hb']; exact hg i j⟩, fun c hc hp => ?_⟩
    obtain ⟨A, A', h, rfl⟩ := (fac_iff cs χ).1 hc
    obtain ⟨l, hl, hs⟩ := hp
    simp only [hb'] at hs ⊢
    obtain ⟨h1, h2⟩ := star cs χ hM hV hm h l hl hs.symm
    refine ⟨fun i => ⟨_, h1 i, ray_v cs χ hM hV hm i⟩, fun a ha => ?_⟩
    rcases h2 a ha with ⟨i, h3⟩ | ⟨i, τ, h3⟩
    · exact ⟨i, Or.inl h3⟩
    · cases τ
      · refine ⟨i, Or.inr (Or.inr ?_)⟩
        rw [h3, if_neg (by simp), neg_one_mul]; rfl
      · refine ⟨i, Or.inr (Or.inl ?_)⟩
        rw [h3, if_pos rfl, one_mul]; rfl

theorem p_rot : ROT := by
  intro B W _ _ M _ _ cs hM χ m hm D H
  obtain ⟨Φ, h1, -⟩ := p_fan B W M cs hM χ m hm
  exact unitProof_FUSSRED.1 B W M cs hM χ m (by omega) Φ h1 D H

theorem p_refl : REFL := by
  intro B W _ _ M _ _ cs hM χ m hm D w
  obtain ⟨Φ, h1, h2, -⟩ := p_fan B W M cs hM χ m hm
  exact unitProof_FUSSRED.2.1 B W M cs hM χ m (by omega) Φ h1 h2 D w

theorem p_labels : LABELS := by
  intro B W _ _ M _ _ cs hM χ m hm
  exact ⟨fun f hf => gam_pure cs hM χ hm hf, fun x x' hx hx' hle h => two_lbl cs hM χ hm hx hx' hle h⟩

section Co

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

omit [DecidableEq B] [Finite W] in
theorem mir_R (χ : Bicolouring cs) (m : ℕ) (v : FussVtx B) : fuR χ m (mir v) = mir (fuR χ m v) := by
  unfold fuR mir; dsimp only; split_ifs <;> simp

omit [DecidableEq B] [Finite W] in
theorem mir_S (χ : Bicolouring cs) (m : ℕ) (v : FussVtx B) : fuS χ m (mir v) = mir (fuS χ m v) := by
  unfold fuS mir; dsimp only; split_ifs <;> simp

omit [DecidableEq B] [Finite W] in
theorem mir_W (w : W) (v : FussVtx B) : fuAct cs w (mir v) = mir (fuAct cs w v) := by
  unfold fuAct mir; dsimp only; rw [map_neg]

omit [DecidableEq B] [Finite W] in
theorem mir_Rit (χ : Bicolouring cs) (m k : ℕ) (v : FussVtx B) : (fuR χ m)^[k] (mir v) = mir ((fuR χ m)^[k] v) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, mir_R]

theorem on_eq (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) (Y : Submodule ℝ (B →₀ ℝ)) :
    cpfmOn cs (exch χ) m Y = (cpfMOn cs χ m Y).image fun s => s.image mir := by
  classical
  have h := cpfL_eq cs hM (exch χ) hm
  have h' : cpfL cs (exch χ) m = (cpfM cs χ m).image fun s => s.image mir := by
    rw [h]; congr 2; exact swap_swap cs χ
  ext t
  unfold cpfmOn cpfMOn
  rw [Finset.mem_filter, Finset.mem_image, h', Finset.mem_image]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, h2⟩
    exact ⟨s, Finset.mem_filter.2 ⟨hs, fun v hv => neg_mem_iff.1 (h2 _ (Finset.mem_image_of_mem _ hv))⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
    refine ⟨⟨s, h1, rfl⟩, fun v hv => ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    exact neg_mem_iff.2 (h2 u hu)

theorem onM_cx (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) (Y : Submodule ℝ (B →₀ ℝ)) : IsComplex (cpfMOn cs χ m Y) := by
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC (exch χ)) hM
  have h1 : IsComplex (cpfmOn cs (exch χ) m Y) := FUSSRAY.on_cx Q rfl hm Y
  rw [on_eq cs hM χ hm] at h1
  refine ⟨?_, fun s hs t ht => ?_⟩
  · obtain ⟨s, hs, e⟩ := Finset.mem_image.1 h1.1
    rwa [Finset.image_eq_empty.1 e] at hs
  · obtain ⟨r, hr, e⟩ := Finset.mem_image.1 (h1.2 _ (Finset.mem_image_of_mem _ hs) (t.image mir) (Finset.image_subset_image ht))
    rwa [← Finset.image_injective mir_inj e]

end Co

theorem p_bridge : BRIDGE := by
  intro B W _ _ M _ _ cs hM χ m hm
  refine ⟨?_, ?_, mir_inj, fun v => ⟨mir_R cs _ m v, mir_S cs _ m v, fun w => mir_W cs w v⟩⟩
  · have := P1MKB.gammaP_eq_gammaM_swap (exch χ) m
    exact this.trans (congrArg (fun c => gammaM c m) (swap_swap cs χ))
  · exact (cpfL_eq cs hM (exch χ) hm).trans (by congr 2; exact swap_swap cs χ)

theorem p_rotm : ROTM := by
  intro B W _ _ M _ _ cs hM χ m hm D H
  obtain ⟨h1, h2, h3⟩ := p_rot B W M cs hM (exch χ) m hm D H
  have hc : ∀ T ∈ rotT (exch χ) m '' H, ∀ v, T (mir v) = mir (T v) := by
    rintro _ ⟨p, -, rfl⟩ v
    unfold rotT
    rw [mir_W, mir_Rit]
  rw [on_eq cs hM χ (by omega)] at h1 h2 h3
  have h4 := orbit_iso mir_inj hc (onM_cx cs hM χ (m := m) (by omega) (fixSet cs D))
  have h5 := orbit_im (X := cpfMOn cs χ m (fixSet cs D)) mir_inj hc
  have h6 := dim_map (em mir_inj) (orbitS (cpfMOn cs χ m (fixSet cs D)) (rotT (exch χ) m '' H))
  rw [← h5] at h6
  exact ⟨h6.2 h1, (F16.Glue.simpIso_isCM _ _ h4).2 h2, by rw [← h6.1]; exact h3⟩

theorem p_reflm : REFLM := by
  intro B W _ _ M _ _ cs hM χ m hm D w Y g d i
  obtain ⟨h1, -⟩ := p_refl B W M cs hM (exch χ) m hm D w
  obtain ⟨e⟩ := h1 i
  have hS : ∀ (b : Bool) (v : FussVtx B), S12 (exch χ) m b (mir v) = mir (S12 (exch χ) m b v) := fun b v => by
    cases b
    · change (fuR (exch χ) m)^[_] (fuS (exch χ) m _) = _
      rw [mir_S, mir_Rit]; rfl
    · change (fuR (exch χ) m)^[_] (fuS (exch χ) m _) = _
      rw [mir_S, mir_Rit]; rfl
  have hc : ∀ b : Bool, ∀ T ∈ ({fun v => S12 (exch χ) m b (fuAct cs w v)} : Set (FussVtx B → FussVtx B)), ∀ v, T (mir v) = mir (T v) := by
    rintro b _ rfl v
    dsimp only
    rw [mir_W, hS]
  rw [on_eq cs hM χ (by omega)] at e
  have i1 := orbit_iso mir_inj (hc false) (onM_cx cs hM χ (m := m) (by omega) Y)
  have i2 := orbit_iso mir_inj (hc true) (onM_cx cs hM χ (m := m) (by omega) Y)
  obtain ⟨f1⟩ := (F16.Glue.simpIso_homIso _ _ i1).2 i
  obtain ⟨f2⟩ := FUSSRED.simpIso_cohomology i2 ((d : ℤ) - 2 - i)
  exact ⟨(f1.trans e).trans f2.symm⟩

theorem unitProof_FUSSFAN : UNIT_FUSSFAN := ⟨p_fan, p_rot, p_refl, p_labels, p_bridge, p_rotm, p_reflm⟩

end FUSSFAN
