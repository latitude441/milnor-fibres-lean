/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LColFalse
public import Mathlib
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step16.OrbitApi
public import Library.MilnorTools.OsignInsertDelete
public import Library.MilnorTools.SubsingletonHomologyHigh

@[expose] public section

/-!
# The complex of level m: rotation, group action and shellability

HAND PROOF. (1) For `m = 1` the rotation of a label is two half steps, by the cases of the label (`RR_one`). (2) The opposition involution keeps the form `E`,
so it keeps faces (`eo_face`). (3) `RR_placed`: for `m ≥ 2` a face in place is the image of a face under `h` half steps. One group element carries all the
vectors of that face (`Hl_face`). The rotation is this map, followed by the opposition and the longest element, so the image is again a face. For `m = 1` use
(1). (4) So the rotation (`R_face`) and left multiplication (`W_face`) keep the faces of the complex; `rot_face` follows by induction on the number of
rotations. (5) `shell`: the keys of the facets of the coded cluster complex, together with the sheets of the group, satisfy the interval criterion for
shellings, so the complex is shellable of dimension `n - 1`. (6) `rot_inj`: a power of the rotation, followed by a group element, acts on the rays of the
vertices by an injective linear map, and different vertices have different rays. So it is injective on the vertices.

FIDELITY. Support file. It states no printed result of the paper.
-/

namespace FCHSIXW

open F1 F16 F18 FUSS P1OF FUSSRAY

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

open Classical in
/-- The vertex set of `CPF^(m)(W)`. -/
noncomputable def vts (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) : Finset (FussVtx Q.B) := (cpfL Q.cs χ m).biUnion id

/-- The vertex type of `CPF^(m)(W)`. -/
abbrev Vt (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) : Type := {v : FussVtx Q.B // v ∈ vts Q χ m}

noncomputable instance instFintypeVt (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) : Fintype (Vt Q χ m) := Fintype.ofFinite _

noncomputable instance instLinearOrderVt (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) : LinearOrder (Vt Q χ m) := Subtype.instLinearOrder _

end FCHSIXW

namespace FCHSIXW

open F1 F16 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux FUSSRAY

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section RFace

open Classical

variable (Q : CoxFactor) {m : ℕ}

/-- For `m = 1` the rotation is two half-steps. -/
theorem RR_one {d : Bool} {v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)} (hv : Lab Q 1 d v.1) : RR Q 1 d v = hit Q 1 2 d v := by
  obtain ⟨⟨b, c⟩, p⟩ := v
  change _ = HS Q 1 (!d) (HS Q 1 d ((b, c), p))
  rcases hv with ⟨hb, h1, h2⟩ | ⟨h0, i, hi, he⟩ | ⟨h0, j, hj, he⟩
  · dsimp only at hb h1 h2
    obtain rfl : c = 1 := by omega
    by_cases hf : P1MK.Fst Q d b
    · obtain ⟨j, hj, rfl⟩ := hf
      rw [RR_fst_m ⟨j, hj, rfl⟩ le_rfl, HS_fst hj le_rfl, ite_eq_right (by omega), HS_zero]
    · rw [RR_ord_m hf le_rfl, HS_ord hf le_rfl]
      by_cases hs : Sn Q d (col Q (!d) b)
      · rw [ite_eq_left hs]
        obtain ⟨i, hi, he⟩ := hs
        rw [he, HS_fst (by rw [hi]; cases d <;> simp) le_rfl, ite_eq_right (by omega)]
      · rw [ite_eq_right hs, HS_ord (fun h => hs (fst_bb.1 h)) le_rfl, Bool.not_not]
  · dsimp only at h0 he
    subst h0 he
    rw [RR_zero, HS_zero, HS_fst (by rw [hi]; cases d <;> simp) (by omega), ite_eq_right (by omega)]
  · dsimp only at h0 he
    subst h0 he
    rw [RR_fst_last ⟨j, hj, rfl⟩, HS_fst hj (by omega), ite_eq_right (by omega), HS_ord _ (by omega), Bool.not_not]
    rintro ⟨k, hk, he⟩
    rw [simple_inj Q he] at hj
    exact hk (ne_iff.1 hj)

/-- The opposition involution keeps the faces. -/
theorem eo_face {d : Bool} {g : Finset ((Q.B →₀ ℝ) × ℕ)} (hg : Face Q m d g) : Face Q m (fr d (hh Q)) (g.image fun x => (eo Q x.1, x.2)) := by
  constructor
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact RO_lab (v := (x, 0)) (hg.1 x hx)
  · intro y hy y' hy' hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hy'
    have h := hg.2 x hx x' hx' (fun h => hne (by rw [h]))
    unfold P1MK.Rel at h ⊢
    simp only [eo_E]
    exact h

/-- The rotation of a placed face, frame by frame. -/
theorem RR_placed (hm : 1 ≤ m) {d : Bool} {g : Finset ((Q.B →₀ ℝ) × ℕ)} (hg : Face Q m d g) (z : Q.G) :
    ∃ g' z', Face Q m d g' ∧ g.image (fun y => RR Q m d (y, grp Q z (vec Q m d y))) = g'.image fun y => (y, grp Q z' (vec Q m d y)) := by
  rcases Nat.lt_or_ge 1 m with h2 | h2
  · obtain ⟨e, he⟩ : ∃ e, fr e (hh Q) = d := ⟨fr d (hh Q), fr_fr _ _⟩
    subst he
    obtain ⟨h, hh1, rfl⟩ := Hl_surj Q m (hh Q) e g hg
    obtain ⟨-, Ξ, hΞ⟩ := Hl_face Q m hm (hh Q) e h hh1
    refine ⟨h.image fun x => (eo Q x.1, x.2), z * Ξ * (W0 Q)⁻¹, eo_face Q hh1, ?_⟩
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun x hx => ?_
    simp only [Function.comp_apply]
    have h3 : (Hl Q m (hh Q) e x, grp Q z (vec Q m (fr e (hh Q)) (Hl Q m (hh Q) e x))) = hit Q m (hh Q) e (x, grp Q (z * Ξ) (vec Q m e x)) := by
      rw [hit_eq, hΞ x hx, map_smul, grp_mul]
    rw [h3, RHh' h2 (hh1.1 x hx)]
    unfold RO
    refine Prod.ext rfl ?_
    dsimp only
    have h4 : vec Q m (fr e (hh Q)) (eo Q x.1, x.2) = eo Q (vec Q m e x) := by
      unfold vec
      dsimp only
      rw [eo_L]
      split_ifs
      · rfl
      · rw [map_neg]
    rw [h4, eo_apply, map_neg, ← grp_mul]
    congr 3
    group
  · obtain rfl : m = 1 := by omega
    obtain ⟨h1, Ξ, hΞ⟩ := Hl_face Q 1 hm 2 d g hg
    have hfr : fr d 2 = d := by simp [fr]
    rw [hfr] at h1 hΞ
    refine ⟨g.image (Hl Q 1 2 d), z * Ξ⁻¹, h1, ?_⟩
    rw [Finset.image_image]
    refine Finset.image_congr fun x hx => ?_
    simp only [Function.comp_apply]
    rw [RR_one Q (hg.1 x hx), hit_eq, hΞ x hx]
    refine Prod.ext rfl ?_
    dsimp only
    rw [map_smul, ← grp_mul, inv_mul_cancel_right]

variable {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) (hm : 1 ≤ m)

include hχ hm in
/-- **The rotation keeps the faces of `CPF^(m)(W)`.** -/
theorem R_face {t : Finset (FUSS.FussVtx Q.B)} (ht : t ∈ P1OF.cpfL Q.cs χ m) : t.image (R3EVEN.fuR χ m) ∈ P1OF.cpfL Q.cs χ m := by
  obtain ⟨g, z, hg, rfl⟩ := (mem_cpfL_d Q m (rl Q hχ) hm t).1 ht
  obtain ⟨g', z', hg', h⟩ := RR_placed Q hm hg z
  refine (mem_cpfL_d Q m (rl Q hχ) hm _).2 ⟨g', z', hg', ?_⟩
  have h2 := congrArg (Finset.image (cv Q m)) h
  rw [Finset.image_image, Finset.image_image] at h2
  rw [Finset.image_image]
  refine (Finset.image_congr fun y hy => ?_).trans h2
  simp only [Function.comp_apply]
  exact fuR_cv (rl Q hχ) hm (v := (y, _)) (hg.1 y hy)

include hχ hm in
/-- The group keeps the faces. -/
theorem W_face (w : Q.G) {t : Finset (FUSS.FussVtx Q.B)} (ht : t ∈ P1OF.cpfL Q.cs χ m) : t.image (R3EVEN.fuAct Q.cs w) ∈ P1OF.cpfL Q.cs χ m := by
  obtain ⟨g, z, hg, rfl⟩ := (mem_cpfL_d Q m (rl Q hχ) hm t).1 ht
  refine (mem_cpfL_d Q m (rl Q hχ) hm _).2 ⟨g, w * z, hg, ?_⟩
  rw [Finset.image_image]
  refine Finset.image_congr fun y _ => ?_
  simp only [Function.comp_apply]
  unfold R3EVEN.fuAct cv
  dsimp only
  rw [grp_mul]
  rfl

end RFace

end FCHSIXW

namespace FCHSIXW

open F1 F16 F18 FUSS P1OF FUSSRAY

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section Vanish

open Classical P1MK HXR3EVENAux

variable (Q : CoxFactor) {m : ℕ} {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) (hm : 1 ≤ m)

include hχ hm in
theorem shell : SHL.Shellable (cpfL Q.cs χ m) ∧ (Fintype.card Q.B : ℤ) = dim (cpfL Q.cs χ m) + 1 := by
  have hkey : KeySys Q (gammaM Q.chi m) fun a => -HXRF.lam Q a.1 := by
    have h := whole_key Q m hm
    unfold KeySys at h ⊢
    simpa only [bf_neg, neg_eq_zero] using h
  obtain ⟨h1, h2⟩ := sheets Q _ _ hkey (cpfL Q.cs χ m) (fun s => by
    letI : Fintype Q.G := Fintype.ofFinite Q.G
    have hf (f : Finset ((Q.B →₀ ℝ) × ℕ)) (z : Q.G) : sheetFace Q (fun a => -HXRF.lam Q a.1) z f = pf χ f z := by
      rw [← Finset.coe_inj, sheet_coe]
      unfold pf
      rw [Finset.coe_image]
      refine Set.image_congr fun a _ => congrArg (FussVtx.mk a.1 a.2) ?_
      have h := L_lam Q hχ a.1 hm
      have h3 : L Q true a.1 = -HXRF.lam Q a.1 := by unfold L sg; simp
      rw [h3] at h
      rw [h]
      rfl
    unfold cpfL
    rw [Finset.mem_image, gammaP_eq Q hχ]
    constructor
    · rintro ⟨⟨f, z⟩, hp, rfl⟩
      exact ⟨f, (Finset.mem_product.1 hp).1, z, (hf f z).symm⟩
    · rintro ⟨f, hf1, z, rfl⟩
      exact ⟨(f, z), Finset.mem_product.2 ⟨hf1, Finset.mem_univ _⟩, (hf f z).symm⟩)
  exact HXSHCMAux.interval_shellable _ _ _ h1 h2

end Vanish

end FCHSIXW

namespace FCHSIXW

open F1 F16 F18 FUSS P1OF FUSSRAY

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section Core

open Classical

variable (Q : CoxFactor) {m : ℕ} {χ : Bicolouring Q.cs}

theorem mem_vts {v : FussVtx Q.B} : v ∈ vts Q χ m ↔ ∃ t ∈ cpfL Q.cs χ m, v ∈ t := by unfold vts; simp

variable (hχ : Q.chi = P1MKB.swapC χ) (hm : 1 ≤ m)

include hχ hm in
/-- `R^j w` keeps the faces. -/
theorem rot_face (p : ℕ × Q.G) {t : Finset (FussVtx Q.B)} (ht : t ∈ cpfL Q.cs χ m) : t.image (rotT χ m p) ∈ cpfL Q.cs χ m := by
  obtain ⟨j, w⟩ := p
  have h : ∀ j : ℕ, t.image (rotT χ m (j, w)) ∈ cpfL Q.cs χ m := by
    intro j
    induction j with
    | zero => exact W_face Q hχ hm w ht
    | succ j ih =>
      have h2 := R_face Q hχ hm ih
      rw [Finset.image_image] at h2
      have h3 : R3EVEN.fuR χ m ∘ rotT χ m (j, w) = rotT χ m (j + 1, w) := by
        funext v
        unfold rotT
        exact (Function.iterate_succ_apply' _ _ _).symm
      rw [h3] at h2
      exact h2
  exact h j

include hχ hm in
theorem rot_inj (j : ℕ) (w : Q.G) {v v' : FussVtx Q.B} (hv : v ∈ vts Q χ m) (hv' : v' ∈ vts Q χ m) (h : rotT χ m (j, w) v = rotT χ m (j, w) v') : v = v' := by
  have conv : ∀ {v}, v ∈ vts Q χ m → v ∈ verts (cpfL Q.cs χ m) := fun hv => by
    obtain ⟨t, ht, h⟩ := (mem_vts Q).1 hv
    exact face_vert Q hχ hm ht h
  have h1 := ray_row Q hχ hm (j, w) (conv hv)
  have h2 := ray_row Q hχ hm (j, w) (conv hv')
  rw [h, h2] at h1
  have h3 : ray χ m false v' = ray χ m false v := by
    unfold wL at h1
    simp only [LinearMap.prodMap_apply] at h1
    exact Prod.ext (F16.Glue.geometricRepresentation_apply_injective Q.cs w (congrArg Prod.fst h1))
      (F16.Glue.geometricRepresentation_apply_injective Q.cs w (congrArg Prod.snd h1))
  exact (ray_inj Q hχ hm (conv hv) (conv hv') one_pos (by rw [one_smul]; exact h3.symm)).2

end Core

end FCHSIXW
