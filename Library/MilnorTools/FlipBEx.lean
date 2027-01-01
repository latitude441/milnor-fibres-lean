/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ConeClosed
public import Library.MilnorTools.CopiesBridge

@[expose] public section

/-!
# The matrices of a linked pair of facets, the flips, and the fan

HAND PROOF. For a linked pair `(A, A')` let `G` write the vectors of `A'` in those of `A`, and `H`
the vectors of `A` in those of `A'`.

(1) `GH_one`: `G H = 1` and `H G = 1`; the two matrices are those of the lifts of the places in one
window, and there they are inverse. (2) `hV_row`: each row of `H` has one sign, by the sign law for
the lifts (`K_row`). (3) `rot12`: `G^(RA',A)_(Rb,a) = -H^(A',A)_ba` and the companion formula; the
rotation moves the window by one period and changes the sign, and the entries for the places outside
the common window are `0`. (4) `lk_RF`: `(A, A')` is linked if and only if `(R A', A)` is; so (2)
and (3) give one sign to each row of `G` (`gV_row`).

(5) `flipB_ex`: let the row `b` of `H` be `≥ 0` (or `≤ 0`). If `b` is replaced in `A'` by its next
(or previous) complement `q`, the new facet is again linked with `A`, its column is `-G_ab + ∑_e c_e
G_ae`, and it is the only other facet linked with `A` that contains `A'` without `b`. This is the
flip theorem for the lifts (`FIVEFLIPS.flip2`), written for classes. `flip_rot` and `flipA` give the
flips of the first facet by the rotation (3), (4).

(6) `mono_eq`: if `G ≥ 0` and `H ≥ 0`, then `A = A'`. As `G H = 1` with entries `≥ 0`, each `a` has
a `b` such that `G_ab > 0` is the only entry of its column. So the root of `b` is a positive
multiple of the root of `a`; both have the same length, so they are equal, and the limits on the
times make the places equal. (7) `fan_Psi`: the complex with the facets `A ⊔ A'`, `(A, A')` linked,
with its rays, is a complete simplicial fan. The bridge between classes and coloured roots relabels
it to the complex of the linked pairs, which is a complete fan (`FUSSLEVONE.fan_all`); the
relabelling is injective on the vertices and keeps the faces and the rays.

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`. `W` is any finite irreducible Coxeter group with a two-colouring, and `m ≥ 1`.
-/

set_option linter.ambiguousOpen false

namespace K1

namespace FLATCHARTS

open _root_.FLATCHARTS hiding GH_one LK_card MP crd_all fac_Psi fan_Psi flipA flipA_ex flipB flipB_ex flip_rot gV_row hV_row lk_RF mem_Psi mono_eq rot12

open F1 F16 FUSSPL

open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h

open K1.VIII11M

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

section Mat

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) (hm2 : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C D : Set (ℤ × B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {G K : ℤ × B → ℤ × B → ℝ}

include hM hst hm2 in
/-- `G H = 1`, `H G = 1` -/
theorem GH_one {A A' : Finset Cl} (h : LK χ st m A A') :
    (∀ a ∈ A, ∀ a' ∈ A, ∑ b ∈ A', gV χ st m A a b * hV χ st m A' b a' = if a = a' then 1 else 0) ∧
    ∀ b ∈ A', ∀ b' ∈ A', ∑ a ∈ A, hV χ st m A' b a * gV χ st m A a b' = if b = b' then 1 else 0 := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst h.1
  obtain ⟨D, y', f', hA'⟩ := fcs_ex hM χ hm hst h.2.1
  have hml := lk_ml1 hM χ hm hst hA hA' h.2.2
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hA.clu D
  obtain ⟨K, hK⟩ := K_ex hM χ hm hst hA'.clu C
  obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hA.clu
  obtain ⟨z, hz⟩ := enu_ex hM χ hm hst hA'.clu
  have e1 := GK_one χ hM hst hm2 hA hA' h.2.2 hG hK hx hz
  have e2 : Km χ st m K x z * Gm χ st m G x z = 1 := mul_eq_one_comm.1 e1
  have g1 : ∀ i j, gV χ st m A (cl χ st m (x i) (y (x i))) (cl χ st m (z j) (y' (z j))) = Gm χ st m G x z i j := fun i j => gV_lif hM χ hm hst hA hG hA'.clu.1.pl (hx.1 i) (hz.1 j) _
  have g2 : ∀ i j, hV χ st m A' (cl χ st m (z j) (y' (z j))) (cl χ st m (x i) (y (x i))) = Km χ st m K x z j i := fun i j => hV_lif hM χ hm hst hA' hK hA.clu.1.pl (hx.1 i) (hz.1 j) _
  constructor
  · intro a ha a' ha'
    obtain ⟨i, rfl⟩ := enu_vtx hM χ hst hA hx (Finset.mem_coe.2 ha)
    obtain ⟨i', rfl⟩ := enu_vtx hM χ hst hA hx (Finset.mem_coe.2 ha')
    rw [sum_A hM χ hst hA' hz]
    simp only [g1, g2]
    have := congrFun (congrFun e1 i) i'
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [this]
    exact if_congr ⟨fun h => by rw [h], fun h => vert_inj hM χ hst hA hx h⟩ rfl rfl
  · intro a ha a' ha'
    obtain ⟨i, rfl⟩ := enu_vtx hM χ hst hA' hz (Finset.mem_coe.2 ha)
    obtain ⟨i', rfl⟩ := enu_vtx hM χ hst hA' hz (Finset.mem_coe.2 ha')
    rw [sum_A hM χ hst hA hx]
    simp only [g1, g2]
    have := congrFun (congrFun e2 i) i'
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [this]
    exact if_congr ⟨fun h => by rw [h], fun h => vert_inj hM χ hst hA' hz h⟩ rfl rfl

include hM hst hm2 in
/-- each row of `H` has one sign -/
theorem hV_row {A A' : Finset Cl} (h : LK χ st m A A') : ∀ b ∈ A', (∀ a ∈ A, 0 ≤ hV χ st m A' b a) ∨ ∀ a ∈ A, hV χ st m A' b a ≤ 0 := by
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst h.1
  obtain ⟨D, y', f', hA'⟩ := fcs_ex hM χ hm hst h.2.1
  obtain ⟨K, hK⟩ := K_ex hM χ hm hst hA'.clu C
  intro b hb
  obtain ⟨b0, hb0, rfl⟩ := (hA'.vec b).1 hb
  have key : ∀ a ∈ A, ∃ a0 ∈ Wn χ m C (b0.1 - LL + 1), hV χ st m A' (cl χ st m b0 (y' b0)) a = K b0 a0 := fun a ha => by
    obtain ⟨a0, ha0, rfl⟩ := vlift hM χ hst hA (b0.1 - LL + 1) ha
    obtain ⟨p1, p2, p3⟩ := (mem_Wn χ).1 ha0
    exact ⟨a0, ha0, hV_eq hM χ hm hst hA' hK hA.clu.1.pl p1 ((mem_Wn χ).2 ⟨hb0, by omega, by omega⟩) _⟩
  rcases K_row χ hM hm2 hst hA hA' h.2.2 hK hb0 with h1 | h1
  · exact Or.inl fun a ha => by obtain ⟨a0, h2, e⟩ := key a ha; rw [e]; exact h1 a0 h2
  · exact Or.inr fun a ha => by obtain ⟨a0, h2, e⟩ := key a ha; rw [e]; exact h1 a0 h2

include hM hst hm2 in
/-- **(1.2)** -/
theorem rot12 {A A' : Finset Cl} (h : LK χ st m A A') {a b : Cl} (ha : a ∈ A) (hb : b ∈ A') :
    gV χ st m (Rm χ st '' (A' : Set Cl)) (Rm χ st b) a = -hV χ st m A' b a ∧ hV χ st m A a (Rm χ st b) = -gV χ st m A a b := by
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst h.1
  obtain ⟨D, y', f', hA'⟩ := fcs_ex hM χ hm hst h.2.1
  have hml := lk_ml1 hM χ hm hst hA hA' h.2.2
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hA.clu D
  obtain ⟨K, hK⟩ := K_ex hM χ hm hst hA'.clu C
  have h2 := two_h hM χ hm2
  have h3 := ord_pos hM χ
  constructor
  · obtain ⟨a0, ha0, rfl⟩ := (hA.vec a).1 ha
    unfold gV hV
    rw [cf_rot hM χ hm hst hA' (hA.clu.1.pl a0 ha0) hb _ (y a0)]
    congr 1
    refine cf_win hM χ hm hst hA' (hA.clu.1.pl a0 ha0) (c := fun e => K e a0) (by rw [add_zero]; exact hK a0 ha0) (fun e he hn => ?_) hb _ _
    have := K_rng hM χ hA'.clu.1 hml hK ha0 (by rwa [add_zero] at he) hn
    omega
  · obtain ⟨b0, hb0, rfl⟩ := (hA'.vec b).1 hb
    unfold gV hV
    rw [Rm_cl hM χ hst, cf_neg hM χ hm hst hA (hA'.clu.1.pl b0 hb0) ha _ (y' b0)]
    congr 1
    have hw : b0.1 + (1 - LL) = b0.1 - LL + 1 := by ring
    refine cf_win hM χ hm hst hA (hA'.clu.1.pl b0 hb0) (c := fun e => G e b0) (by rw [hw]; exact hG b0 hb0) (fun e he hn => ?_) ha _ _
    have := G_rng hM χ hA.clu.1 hml hA'.clu.1.pl hG hb0 (by rwa [hw] at he) hn
    omega

end Mat

end FLATCHARTS

namespace FLATCHARTS

open _root_.FLATCHARTS hiding GH_one LK_card MP crd_all fac_Psi fan_Psi flipA flipA_ex flipB flipB_ex flip_rot gV_row hV_row lk_RF mem_Psi mono_eq rot12

open F1 F16 FUSSPL

open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h

open K1.VIII11M

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

section Flips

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

include hM hst hm2 in
/-- the change of the second member of a linked pair, with the next complement if the row `b` of `H` is `≥ 0` and the previous one if it is `≤ 0` -/
theorem flipB_ex {A' : Finset Cl} {D : Set (ℤ × B)} {y' : ℤ × B → V} {f' : ℤ → W} (hB : Fct χ st m D y' f' (A' : Set Cl)) {b0 : ℤ × B} (hb0 : b0 ∈ D) (s : Bool) {q0 : ℤ × B} {c0 : ℝ} {g : (ℤ × B) →₀ ℝ}
    (hq : if s then FIVEFLIPS.IsNext χ st m (FIVEFLIPS.Rem χ st m D b0) b0 q0 c0 g else FIVEFLIPS.IsNext χ st m (FIVEFLIPS.Rem χ st m D b0) q0 b0 c0 g) :
    ∀ A, LK χ st m A A' → (∀ a ∈ A, 0 ≤ bsg s * hV χ st m (A' : Set Cl) (cl χ st m b0 (y' b0)) a) →
    nwv χ st m y' b0 q0 g ∉ A' ∧ LK χ st m A (insert (nwv χ st m y' b0 q0 g) (A'.erase (cl χ st m b0 (y' b0)))) ∧
      (∀ a ∈ A, gV χ st m (A : Set Cl) a (nwv χ st m y' b0 q0 g) = -gV χ st m (A : Set Cl) a (cl χ st m b0 (y' b0)) + ∑ e ∈ A'.erase (cl χ st m b0 (y' b0)), cfe χ st m y' g e * gV χ st m (A : Set Cl) a e) ∧
      ∀ A'', LK χ st m A A'' → A'' ≠ A' → A'.erase (cl χ st m b0 (y' b0)) ⊆ A'' → A'' = insert (nwv χ st m y' b0 q0 g) (A'.erase (cl χ st m b0 (y' b0))) := by
  classical
  have hm : 1 ≤ m := by omega
  have hsup : ∀ e ∈ g.support, e ∈ FIVEFLIPS.Rem χ st m D b0 := by
    cases s
    · rw [if_neg (by simp)] at hq; exact fun e he => (hq.sup e he).1
    · rw [if_pos rfl] at hq; exact fun e he => (hq.sup e he).1
  set b : Cl := cl χ st m b0 (y' b0) with hbdef
  let φ : ℤ × B → Cl := fun e => cl χ st m e (y' e)
  have hφ : ∀ e ∈ FIVEFLIPS.Rem χ st m D b0, φ e ∈ A'.erase b := fun e he => by
    refine Finset.mem_erase.2 ⟨fun h => he.2 ?_, Finset.mem_coe.1 ((hB.vec _).2 ⟨e, he.1, rfl⟩)⟩
    obtain ⟨k, h1, -⟩ := (cl_iff hM χ hst).1 h
    exact SL_symm hM χ hst ⟨k, h1⟩
  set q : Cl := nwv χ st m y' b0 q0 g with hqdef
  intro A h hs
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst h.1
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hA.clu D
  obtain ⟨K, hK⟩ := K_ex hM χ hm hst hB.clu C
  obtain ⟨⟨E, ⟨hE1, hE2, hE3, hE4⟩, hEu⟩, -, -, hfl⟩ := (FIVEFLIPS.flip2 χ hM hm2 hst C y f _ D y' f' _ G K hA hB h.2.2 hG hK).2 b0 hb0
  obtain ⟨D₁, y₁, f₁, hE⟩ := fcs_ex hM χ hm hst hE1
  obtain ⟨G₁, hG₁⟩ := G_ex hM χ hm hst hA.clu D₁
  have hKs : ∀ a0 ∈ C, 0 ≤ b0.1 - a0.1 → b0.1 - a0.1 ≤ LL - 1 → 0 ≤ bsg s * K b0 a0 := fun a0 ha0 h0 h1 => by
    rw [← hV_eq hM χ hm hst hB hK hA.clu.1.pl ha0 ((mem_Wn χ).2 ⟨hb0, by omega, by omega⟩) (y a0)]
    exact hs _ (Finset.mem_coe.1 ((hA.vec _).2 ⟨a0, ha0, rfl⟩))
  have hF : FIVEFLIPS.Flip χ st m C D D₁ y' y₁ G G₁ b0 q0 g := by
    have h1 := hfl D₁ y₁ f₁ E G₁ hE hE2 hE3 hE4 hG₁
    cases s
    · rw [if_neg (by simp)] at hq
      exact h1.2 (fun a0 ha0 h0 h1 => by have := hKs a0 ha0 h0 h1; simp only [bsg] at this; norm_num at this; exact this) q0 c0 g hq
    · rw [if_pos rfl] at hq
      exact h1.1 (fun a0 ha0 h0 h1 => by have := hKs a0 ha0 h0 h1; simp only [bsg] at this; norm_num at this; exact this) q0 c0 g hq
  have hq0 : q0 ∈ D₁ := by rw [hF.clu]; exact FIVEFLIPS.mem_add χ q0
  have eq : q = cl χ st m q0 (y₁ q0) := by rw [hF.new, hqdef]; rfl
  have eE : E = ((insert q (A'.erase b) : Finset Cl) : Set Cl) := by
    ext v
    rw [Finset.mem_coe, Finset.mem_insert]
    constructor
    · intro hv
      obtain ⟨x, hx, rfl⟩ := (hE.vec v).1 hv
      have hx' := hx
      rw [hF.clu] at hx'
      rcases hx' with hx' | ⟨k, rfl⟩
      · right; rw [hF.old x hx']; exact hφ x hx'
      · left; rw [FIVEFLIPS.vtx_lift hM χ hst hE hq0 k, eq]
    · rintro (rfl | hv)
      · rw [eq]; exact (hE.vec _).2 ⟨q0, hq0, rfl⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hv
        exact hE4 ⟨h2, h1⟩
  have hn : q ∉ A' := fun h1 => by
    have h2 : insert q (A'.erase b) ⊆ A' := Finset.insert_subset h1 (Finset.erase_subset _ _)
    have h3 := Finset.eq_of_subset_of_card_le h2 (by rw [A_card hM χ hm hst hB, A_card hM χ hm hst (eE ▸ hE)])
    exact hE3 (by rw [eE, h3])
  refine ⟨hn, ⟨h.1, eE ▸ hE1, eE ▸ hE2⟩, fun a ha => ?_, fun A'' h1 h2 h3 => ?_⟩
  · obtain ⟨a0, ha0, rfl⟩ := (hA.vec a).1 ha
    have e1 : gV χ st m (A : Set Cl) (cl χ st m a0 (y a0)) q = G₁ (lif χ st m (q0.1 - LL + 1) a0) q0 := gV_lif hM χ hm hst hA hG₁ hE.clu.1.pl ha0 hq0 _
    have e2 : gV χ st m (A : Set Cl) (cl χ st m a0 (y a0)) b = G (lif χ st m (b0.1 - LL + 1) a0) b0 := gV_lif hM χ hm hst hA hG hB.clu.1.pl ha0 hb0 _
    rw [e1, hF.col a0 ha0, e2]
    congr 1
    have e3 : ∀ v ∈ A'.erase b, cfe χ st m y' g v * gV χ st m (A : Set Cl) (cl χ st m a0 (y a0)) v =
        ∑ e ∈ g.support, if φ e = v then g e * gV χ st m (A : Set Cl) (cl χ st m a0 (y a0)) (φ e) else 0 := fun v _ => by
      unfold cfe
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : φ e = v
      · rw [if_pos h, if_pos h, h]
      · rw [if_neg h, if_neg h, zero_mul]
    rw [Finset.sum_congr rfl e3, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_ite_eq, if_pos (hφ e (hsup e he)), gV_lif hM χ hm hst hA hG hB.clu.1.pl ha0 (hsup e he).1]
  · have := hEu (A'' : Set Cl) ⟨h1.2.1, h1.2.2, fun e => h2 (Finset.coe_injective e), fun v ⟨hv, hv'⟩ => Finset.mem_coe.2 (h3 (Finset.mem_erase.2 ⟨hv', hv⟩))⟩
    exact Finset.coe_injective (this.trans eE)

include hM hst hm2 in
/-- the change of the second member of a linked pair -/
theorem flipB {A' : Finset Cl} (hA'F : (A' : Set Cl) ∈ Fcs χ st m) {b : Cl} (hb : b ∈ A') (s : Bool) : ∃ (q : Cl) (c : Cl → ℝ), ∀ A, LK χ st m A A' → (∀ a ∈ A, 0 ≤ bsg s * hV χ st m (A' : Set Cl) b a) →
    q ∉ A' ∧ LK χ st m A (insert q (A'.erase b)) ∧ (∀ a ∈ A, gV χ st m (A : Set Cl) a q = -gV χ st m (A : Set Cl) a b + ∑ e ∈ A'.erase b, c e * gV χ st m (A : Set Cl) a e) ∧
      ∀ A'', LK χ st m A A'' → A'' ≠ A' → A'.erase b ⊆ A'' → A'' = insert q (A'.erase b) := by
  have hm : 1 ≤ m := by omega
  obtain ⟨D, y', f', hB⟩ := fcs_ex hM χ hm hst hA'F
  obtain ⟨b0, hb0, rfl⟩ := (hB.vec b).1 hb
  obtain ⟨⟨b₁, c₁, g₁, hn⟩, ⟨b₂, c₂, g₂, hp⟩, -⟩ := FIVEFLIPS.flip1 χ hM hm2 hst D hB.clu b0 hb0
  cases s
  · exact ⟨_, _, flipB_ex hM χ hm2 hst hB hb0 false (q0 := b₂) (c0 := c₂) (g := g₂) (by rw [if_neg (by simp)]; exact hp)⟩
  · exact ⟨_, _, flipB_ex hM χ hm2 hst hB hb0 true (q0 := b₁) (c0 := c₁) (g := g₁) (by rw [if_pos rfl]; exact hn)⟩

include hM hst hm2 in
/-- a linked pair with `G ≥ 0` and `H ≥ 0` is `(A, A)` -/
theorem mono_eq {A A' : Finset Cl} (h : LK χ st m A A') (h1 : ∀ a ∈ A, ∀ b ∈ A', 0 ≤ gV χ st m (A : Set Cl) a b) (h2 : ∀ b ∈ A', ∀ a ∈ A, 0 ≤ hV χ st m (A' : Set Cl) b a) : A = A' := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst h.1
  obtain ⟨D, y', f', hB⟩ := fcs_ex hM χ hm hst h.2.1
  have hml := lk_ml1 hM χ hm hst hA hB h.2.2
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hA.clu D
  refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) (by rw [A_card hM χ hm hst hA, A_card hM χ hm hst hB])
  have gh := (GH_one hM χ hm2 hst h).1
  obtain ⟨b, hb, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [gh a ha a ha, if_pos rfl]; exact one_ne_zero)
  have hg : 0 < gV χ st m (A : Set Cl) a b := lt_of_le_of_ne (h1 a ha b hb) fun e => hne (by rw [← e, zero_mul])
  have hh : hV χ st m (A' : Set Cl) b a ≠ 0 := fun e => hne (by rw [e, mul_zero])
  have h0 : ∀ a' ∈ A, a' ≠ a → gV χ st m (A : Set Cl) a' b = 0 := fun a' ha' hn => by
    have h3 := gh a' ha' a ha
    rw [if_neg hn] at h3
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun b' hb' => mul_nonneg (h1 a' ha' b' hb') (h2 b' hb' a ha)).1 h3 b hb
    exact (mul_eq_zero.1 h4).resolve_right hh
  obtain ⟨b0, hb0, rfl⟩ := (hB.vec b).1 hb
  obtain ⟨a0, ha0, rfl⟩ := vlift hM χ hst hA (b0.1 - LL + 1) ha
  obtain ⟨p1, p2, p3⟩ := (mem_Wn χ).1 ha0
  have hz := hG b0 hb0
  rw [Finset.sum_eq_single a0 (fun e he hn => by
    rw [← gV_eq hM χ hm hst hA hG hB.clu.1.pl hb0 he (y' b0), h0 _ (Finset.mem_coe.1 ((hA.vec _).2 ⟨e, ((mem_Wn χ).1 he).1, rfl⟩)) fun e1 => hn (cl_win hM χ hst he ha0 e1), zero_smul]) fun hn => absurd ha0 hn] at hz
  have hr : 0 < G a0 b0 := by rw [← gV_eq hM χ hm hst hA hG hB.clu.1.pl hb0 ha0 (y' b0)]; exact hg
  have pa := hA.clu.1.pl a0 p1
  have pb := hB.clu.1.pl b0 hb0
  have hl : lv χ b0 = G a0 b0 • lv χ a0 := gam_inj hM χ hm hst (by
    rw [← dl hM χ pb, hz, dl hM χ pa, map_smul, smul_sub])
  have hb1 : ∀ x : ℤ × B, bk χ x x = 1 := fun x => by rw [e1 hM χ rfl, if_pos rfl]
  have hr1 : G a0 b0 = 1 := by
    have h3 := hb1 b0
    have h4 := hb1 a0
    unfold bk at h3 h4
    rw [hz, hl, map_smul, map_smul, LinearMap.smul_apply, h4, smul_eq_mul, smul_eq_mul, mul_one] at h3
    nlinarith
  rw [hr1, one_smul] at hl
  have hb2 : bk χ a0 b0 = 1 := by unfold bk; rw [hl]; exact hb1 a0
  have hrg := G_rng hM χ hA.clu.1 hml hB.clu.1.pl hG hb0 ha0 hr.ne'
  have ht : a0.1 = b0.1 := by
    by_contra hn
    have := FIVEFLIPS.bk_np hM χ pa pb (by omega) (by omega)
    linarith
  have hab : a0 = b0 := by
    rw [e1 hM χ ht.symm] at hb2
    by_contra hn
    rw [if_neg hn] at hb2; exact zero_ne_one hb2
  obtain ⟨u, hu1, hu2, -⟩ := lk_pair hM χ hm hst hA hB h.2.2 p1 hb0 (by omega) (by omega)
  have : cl χ st m a0 (y a0) = cl χ st m b0 (y' b0) := by rw [hu1, hu2, hab]
  rw [this]; exact hb

include hM hst hm2 in
theorem lk_RF {A A' : Finset Cl} (hA : (A : Set Cl) ∈ Fcs χ st m) (hA' : (A' : Set Cl) ∈ Fcs χ st m) : LK χ st m (RF χ st A') A ↔ LK χ st m A A' := by
  have hm : 1 ≤ m := by omega
  constructor
  · rintro ⟨-, -, h⟩
    refine ⟨hA, hA', fun v hv v' hv' => ?_⟩
    have Vv := fcs_vtx χ hA hv
    have Vv' := fcs_vtx χ hA' hv'
    have h1 : LkV χ st m (Rm χ st v') v := h _ (by rw [coe_RF]; exact ⟨v', hv', rfl⟩) v hv
    have VR := vR hM χ hst Vv'
    have h2 := lk_S hM χ hm hst h1
    rw [S2_eq] at h2
    have h3 := lk_R hM χ hm hst h2
    rw [R_Ri hM χ hst (vS1 hM χ Vv)] at h3
    have h4 := lk_S hM χ hm hst h3
    rwa [S2_eq, S1_S1 χ Vv, S1_S1 χ VR, Ri_R hM χ hst Vv'] at h4
  · rintro ⟨-, -, h⟩
    refine ⟨by rw [coe_RF]; exact fcs_R hM χ hm hst hA', hA, fun v hv v' hv' => ?_⟩
    rw [coe_RF] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact lk_R hM χ hm hst (h v' hv' u hu)

include hM hst hm2 in
/-- each row of `G` has one sign -/
theorem gV_row {A A' : Finset Cl} (h : LK χ st m A A') : ∀ a ∈ A, (∀ b ∈ A', 0 ≤ gV χ st m (A : Set Cl) a b) ∨ ∀ b ∈ A', gV χ st m (A : Set Cl) a b ≤ 0 := by
  intro a ha
  have h' := (lk_RF hM χ hm2 hst h.1 h.2.1).2 h
  have key : ∀ b ∈ A', hV χ st m (A : Set Cl) a (Rm χ st b) = -gV χ st m (A : Set Cl) a b := fun b hb => (rot12 hM χ hm2 hst h ha hb).2
  rcases hV_row hM χ hm2 hst h' a ha with h1 | h1
  · exact Or.inr fun b hb => by have := h1 _ (Finset.mem_image_of_mem _ hb); rw [key b hb] at this; linarith
  · exact Or.inl fun b hb => by have := h1 _ (Finset.mem_image_of_mem _ hb); rw [key b hb] at this; linarith

include hM hst hm2 in
/-- a flip of the second member gives one of the first member, by the rotation -/
theorem flip_rot {A : Finset Cl} {a : Cl} (ha : a ∈ A) (s : Bool) {q : Cl} {c : Cl → ℝ} (hq : ∀ A₀, LK χ st m A₀ A → (∀ a₀ ∈ A₀, 0 ≤ bsg (!s) * hV χ st m (A : Set Cl) a a₀) →
    q ∉ A ∧ LK χ st m A₀ (insert q (A.erase a)) ∧ (∀ a₀ ∈ A₀, gV χ st m (A₀ : Set Cl) a₀ q = -gV χ st m (A₀ : Set Cl) a₀ a + ∑ e ∈ A.erase a, c e * gV χ st m (A₀ : Set Cl) a₀ e) ∧
      ∀ A'', LK χ st m A₀ A'' → A'' ≠ A → A.erase a ⊆ A'' → A'' = insert q (A.erase a)) :
    ∀ A', LK χ st m A A' → (∀ b ∈ A', 0 ≤ bsg s * gV χ st m (A : Set Cl) a b) →
    q ∉ A ∧ LK χ st m (insert q (A.erase a)) A' ∧ (∀ b ∈ A', hV χ st m (A' : Set Cl) b q = -hV χ st m (A' : Set Cl) b a + ∑ e ∈ A.erase a, c e * hV χ st m (A' : Set Cl) b e) ∧
      ∀ A'', LK χ st m A'' A' → A'' ≠ A → A.erase a ⊆ A'' → A'' = insert q (A.erase a) := by
  intro A' h hs
  have h' := (lk_RF hM χ hm2 hst h.1 h.2.1).2 h
  obtain ⟨h1, h2, h3, h4⟩ := hq (RF χ st A') h' fun x hx => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
    rw [(rot12 hM χ hm2 hst h ha hb).2, sg_not, neg_mul_neg]; exact hs b hb
  have h5 := (lk_RF hM χ hm2 hst h2.2.1 h.2.1).1 h2
  refine ⟨h1, h5, fun b hb => ?_, fun A'' g1 g2 g3 => h4 A'' ((lk_RF hM χ hm2 hst g1.1 h.2.1).2 g1) g2 g3⟩
  have e := h3 _ (Finset.mem_image_of_mem _ hb)
  rw [coe_RF, (rot12 hM χ hm2 hst h5 (Finset.mem_insert_self _ _) hb).1, (rot12 hM χ hm2 hst h ha hb).1,
    Finset.sum_congr rfl fun x hx => by rw [(rot12 hM χ hm2 hst h (Finset.mem_of_mem_erase hx) hb).1]] at e
  simp only [mul_neg, Finset.sum_neg_distrib] at e
  linarith

include hM hst hm2 in
/-- the change of the first member of a linked pair -/
theorem flipA {A : Finset Cl} (hAF : (A : Set Cl) ∈ Fcs χ st m) {a : Cl} (ha : a ∈ A) (s : Bool) : ∃ (q : Cl) (c : Cl → ℝ), ∀ A', LK χ st m A A' → (∀ b ∈ A', 0 ≤ bsg s * gV χ st m (A : Set Cl) a b) →
    q ∉ A ∧ LK χ st m (insert q (A.erase a)) A' ∧ (∀ b ∈ A', hV χ st m (A' : Set Cl) b q = -hV χ st m (A' : Set Cl) b a + ∑ e ∈ A.erase a, c e * hV χ st m (A' : Set Cl) b e) ∧
      ∀ A'', LK χ st m A'' A' → A'' ≠ A → A.erase a ⊆ A'' → A'' = insert q (A.erase a) := by
  obtain ⟨q, c, hq⟩ := flipB hM χ hm2 hst hAF ha (!s)
  exact ⟨q, c, flip_rot hM χ hm2 hst ha s hq⟩

include hM hst hm2 in
/-- the change of the first member, with the previous complement if the row `a` of `G` is `≥ 0` and the next one if it is `≤ 0` (1.2) -/
theorem flipA_ex {A : Finset Cl} {C : Set (ℤ × B)} {y : ℤ × B → V} {f : ℤ → W} (hA : Fct χ st m C y f (A : Set Cl)) {a0 : ℤ × B} (ha0 : a0 ∈ C) (s : Bool) {q0 : ℤ × B} {c0 : ℝ} {g : (ℤ × B) →₀ ℝ}
    (hq : if s then FIVEFLIPS.IsNext χ st m (FIVEFLIPS.Rem χ st m C a0) q0 a0 c0 g else FIVEFLIPS.IsNext χ st m (FIVEFLIPS.Rem χ st m C a0) a0 q0 c0 g) :
    ∀ A', LK χ st m A A' → (∀ b ∈ A', 0 ≤ bsg s * gV χ st m (A : Set Cl) (cl χ st m a0 (y a0)) b) →
    nwv χ st m y a0 q0 g ∉ A ∧ LK χ st m (insert (nwv χ st m y a0 q0 g) (A.erase (cl χ st m a0 (y a0)))) A' ∧
      (∀ b ∈ A', hV χ st m (A' : Set Cl) b (nwv χ st m y a0 q0 g) = -hV χ st m (A' : Set Cl) b (cl χ st m a0 (y a0)) + ∑ e ∈ A.erase (cl χ st m a0 (y a0)), cfe χ st m y g e * hV χ st m (A' : Set Cl) b e) ∧
      ∀ A'', LK χ st m A'' A' → A'' ≠ A → A.erase (cl χ st m a0 (y a0)) ⊆ A'' → A'' = insert (nwv χ st m y a0 q0 g) (A.erase (cl χ st m a0 (y a0))) :=
  flip_rot hM χ hm2 hst (A := A) (a := cl χ st m a0 (y a0)) (Finset.mem_coe.1 ((hA.vec _).2 ⟨a0, ha0, rfl⟩)) s (flipB_ex hM χ hm2 hst hA ha0 (!s) (q0 := q0) (c0 := c0) (g := g) (by cases s <;> simpa using hq))

end Flips

end FLATCHARTS

namespace FLATCHARTS

open _root_.FLATCHARTS hiding GH_one LK_card MP crd_all fac_Psi fan_Psi flipA flipA_ex flipB flipB_ex flip_rot gV_row hV_row lk_RF mem_Psi mono_eq rot12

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
theorem mem_Psi {c : Finset (FUSSRED.Cop Bool Cl)} : c ∈ Psi χ st m ↔ ∃ A A', LK χ st m A A' ∧ c ⊆ pr A A' := by
  have hm : 1 ≤ m := by omega
  unfold Psi
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Prod.exists]
  exact ⟨fun ⟨A, A', h, h1⟩ => ⟨A, A', h.2, h1⟩, fun ⟨A, A', h, h1⟩ => ⟨A, A', ⟨⟨(mem_Fs hM χ hm hst).2 h.1, (mem_Fs hM χ hm hst).2 h.2.1⟩, h⟩, h1⟩⟩

include hM hst hm2 in
theorem LK_card {A A' : Finset Cl} (h : LK χ st m A A') : A.card = Fintype.card B ∧ A'.card = Fintype.card B := by
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst h.1
  obtain ⟨D, y', f', hB⟩ := fcs_ex hM χ hm hst h.2.1
  exact ⟨A_card hM χ hm hst hA, A_card hM χ hm hst hB⟩

include hM hst hm2 in
theorem fac_Psi {c : Finset (FUSSRED.Cop Bool Cl)} : c ∈ facets (Psi χ st m) ↔ ∃ A A', LK χ st m A A' ∧ c = pr A A' := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
    obtain ⟨A, A', h3, h4⟩ := (mem_Psi hM χ hm2 hst).1 h1
    exact ⟨A, A', h3, h2 _ ((mem_Psi hM χ hm2 hst).2 ⟨A, A', h3, subset_rfl⟩) h4⟩
  · rintro ⟨A, A', h, rfl⟩
    refine Finset.mem_filter.2 ⟨(mem_Psi hM χ hm2 hst).2 ⟨A, A', h, subset_rfl⟩, fun t ht hs => ?_⟩
    obtain ⟨E, E', h3, h4⟩ := (mem_Psi hM χ hm2 hst).1 ht
    have c1 := LK_card hM χ hm2 hst h
    have c2 := LK_card hM χ hm2 hst h3
    have := Finset.eq_of_subset_of_card_le (hs.trans h4) (by rw [card_pr, card_pr, c1.1, c1.2, c2.1, c2.2])
    exact Finset.Subset.antisymm hs (this ▸ h4)

include hM hst hm2 in
theorem fan_Psi : F75.IsCompleteFan (⊤ : Submodule ℝ (V × V)) (rj (rv χ m false) (rv χ m true)) (Psi χ st m) := by
  classical
  have hm : 1 ≤ m := by omega
  have hω := VIII11J.om_fw (cs := cs)
  have hst' : ∀ i, ρ cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i) := by rw [VIII11J.lon_Fw hM χ]; exact hst
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (m := m) hm
  have hF := FUSSLEVONE.fan_all hM χ hm hV
  let θ : FUSSRED.Cop Bool Cl → FUSSRED.Cop Bool (FUSS.FussVtx B) := fun j => ⟨j.cp, VIII11C.Ps cs χ vt j.vx⟩
  have co : ∀ A A', LK χ st m A A' → ∃ A0 A0', FUSSFAN.Pr cs χ m vt A0 A0' ∧ VIII11C.Co cs χ (VIII11J.om M) st m vt (A : Set Cl) A0 ∧ VIII11C.Co cs χ (VIII11J.om M) st m vt (A' : Set Cl) A0' := fun A A' h => by
    obtain ⟨C, D, h1⟩ := (VIII11J.lkp_iff hM χ hst hm (A : Set Cl) (A' : Set Cl)).2 h
    exact FUSSLEVONE.lkp_pr cs χ hM hω hst' hm hV h1
  have isV : ∀ c ∈ Psi χ st m, ∀ j ∈ c, VIII11C.IsV cs χ (VIII11J.om M) st m j.vx := fun c hc j hj => by
    obtain ⟨A, A', h, h1⟩ := (mem_Psi hM χ hm2 hst).1 hc
    obtain ⟨A0, A0', -, k1, k2⟩ := co A A' h
    rcases mem_pr.1 (h1 hj) with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact k1.1 _ h2
    · exact k2.1 _ h2
  refine relabel hF θ ?_ (fun c hc c' hs => ?_) (fun c hc => ?_) (fun d hd => ?_) (fun c hc c' hc' a ha a' ha' e => ?_) (fun c hc a ha => ?_)
  · obtain ⟨d, hd, -⟩ := hF.2.2.2.2 0 trivial
    obtain ⟨A0, A0', hP, -⟩ := (FUSSFAN.mem_Xi cs χ).1 hd
    obtain ⟨C, D, A, A', h1, -, -⟩ := FUSSLEVONE.pr_lkp cs χ hM hω hst' hm hV hP
    have h2 := (VIII11J.lkp_iff hM χ hst hm A A').1 ⟨C, D, h1⟩
    obtain ⟨C1, y1, f1, g1⟩ := fcs_ex hM χ hm hst h2.1
    obtain ⟨C2, y2, f2, g2⟩ := fcs_ex hM χ hm hst h2.2.1
    have n1 := A_fin hM χ hst g1
    have n2 := A_fin hM χ hst g2
    exact (mem_Psi hM χ hm2 hst).2 ⟨n1.toFinset, n2.toFinset, by unfold LK; rw [n1.coe_toFinset, n2.coe_toFinset]; exact h2, Finset.empty_subset _⟩
  · obtain ⟨A, A', h, h1⟩ := (mem_Psi hM χ hm2 hst).1 hc
    exact (mem_Psi hM χ hm2 hst).2 ⟨A, A', h, hs.trans h1⟩
  · obtain ⟨A, A', h, h1⟩ := (mem_Psi hM χ hm2 hst).1 hc
    obtain ⟨A0, A0', hP, k1, k2⟩ := co A A' h
    refine (FUSSFAN.mem_Xi cs χ).2 ⟨A0, A0', hP, fun i hi => ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    rw [FUSSFAN.mem_cc]
    rcases mem_pr.1 (h1 hj) with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact Or.inl ⟨h2, (k1.2 _).2 ⟨_, h3, rfl⟩⟩
    · exact Or.inr ⟨h2, (k2.2 _).2 ⟨_, h3, rfl⟩⟩
  · obtain ⟨A0, A0', hP, hs⟩ := (FUSSFAN.mem_Xi cs χ).1 hd
    obtain ⟨C, D, A, A', h1, k1, k2⟩ := FUSSLEVONE.pr_lkp cs χ hM hω hst' hm hV hP
    have h2 := (VIII11J.lkp_iff hM χ hst hm A A').1 ⟨C, D, h1⟩
    obtain ⟨C1, y1, f1, g1⟩ := fcs_ex hM χ hm hst h2.1
    obtain ⟨C2, y2, f2, g2⟩ := fcs_ex hM χ hm hst h2.2.1
    have n1 := A_fin hM χ hst g1
    have n2 := A_fin hM χ hst g2
    refine ⟨(pr n1.toFinset n2.toFinset).filter fun j => θ j ∈ d, (mem_Psi hM χ hm2 hst).2 ⟨n1.toFinset, n2.toFinset, by unfold LK; rw [n1.coe_toFinset, n2.coe_toFinset]; exact h2, Finset.filter_subset _ _⟩, ?_⟩
    ext i
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact (Finset.mem_filter.1 hj).2
    · intro hi
      obtain ⟨b, w⟩ := i
      rcases (FUSSFAN.mem_cc).1 (hs hi) with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · obtain ⟨v, hv, rfl⟩ := (k1.2 _).1 h4
        exact ⟨⟨b, v⟩, Finset.mem_filter.2 ⟨mem_pr.2 (Or.inl ⟨h3, n1.mem_toFinset.2 hv⟩), hi⟩, rfl⟩
      · obtain ⟨v, hv, rfl⟩ := (k2.2 _).1 h4
        exact ⟨⟨b, v⟩, Finset.mem_filter.2 ⟨mem_pr.2 (Or.inr ⟨h3, n2.mem_toFinset.2 hv⟩), hi⟩, rfl⟩
  · obtain ⟨b, v⟩ := a
    obtain ⟨b', v'⟩ := a'
    have e1 : b = b' := congrArg FUSSRED.Cop.cp e
    have e2 : VIII11C.Ps cs χ vt v = VIII11C.Ps cs χ vt v' := congrArg FUSSRED.Cop.vx e
    have e3 : v = v' := VIII11C.Ps_inj cs χ hM hω hst' hV (isV c hc _ ha) (isV c' hc' _ ha') e2
    rw [e1, e3]
  · obtain ⟨b, v⟩ := a
    have h1 := VIII11C.rv_Ps cs χ hM hω hst' hV (isV c hc _ ha) b
    rw [VIII11J.rv_rv χ b v] at h1
    show (if b then rv χ m true v else rv χ m false v) = _
    cases b
    · exact h1
    · exact h1

include hM hst hm2 in
/-- the coordinates of the points of the fan: they exist, are unique and are continuous, and two pairs at `z` are joined at `z` -/
theorem crd_all : (∀ i, Continuous fun z => psiV χ st m z i) ∧ (∀ i, Continuous fun z => phiV χ st m z i) ∧
      (∀ z, ∃ A B, LK χ st m A B ∧ (∀ i, 0 ≤ psiV χ st m z i) ∧ (∀ i, 0 ≤ phiV χ st m z i) ∧ (∀ i, i ∉ A → psiV χ st m z i = 0) ∧ (∀ i, i ∉ B → phiV χ st m z i = 0) ∧
        z = ∑ a ∈ A, psiV χ st m z a • rv χ m false a + ∑ b ∈ B, phiV χ st m z b • rv χ m true b) ∧
      (∀ {A B}, LK χ st m A B → ∀ (p q : Cl → ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) → (∀ i, i ∉ A → p i = 0) → (∀ i, i ∉ B → q i = 0) →
        ∀ z, z = ∑ a ∈ A, p a • rv χ m false a + ∑ b ∈ B, q b • rv χ m true b → psiV χ st m z = p ∧ phiV χ st m z = q) ∧
      ∀ z, ∀ {A B A' B'}, LK χ st m A B → (∀ i, i ∉ A → psiV χ st m z i = 0) → (∀ i, i ∉ B → phiV χ st m z i = 0) → LK χ st m A' B' → (∀ i, i ∉ A' → psiV χ st m z i = 0) → (∀ i, i ∉ B' → phiV χ st m z i = 0) →
        Relation.ReflTransGen (fun P Q : Finset Cl × Finset Cl => (LK χ st m P.1 P.2 ∧ (∀ i, i ∉ P.1 → psiV χ st m z i = 0) ∧ ∀ i, i ∉ P.2 → phiV χ st m z i = 0) ∧
          (LK χ st m Q.1 Q.2 ∧ (∀ i, i ∉ Q.1 → psiV χ st m z i = 0) ∧ ∀ i, i ∉ Q.2 → phiV χ st m z i = 0) ∧
          ((P.1 = Q.1 ∧ (P.2 ∩ Q.2).card + 1 = P.2.card) ∨ (P.2 = Q.2 ∧ (P.1 ∩ Q.1).card + 1 = P.1.card))) (A, B) (A', B') := by
  obtain ⟨psi, phi, h1, h2, h3, h4, h5⟩ := glob (E := V × V) (lk := LK χ st m) (n := Fintype.card B) (fun h => LK_card hM χ hm2 hst h) (fun c => fac_Psi hM χ hm2 hst) (fan_Psi hM χ hm2 hst)
  have e : ∀ z, psiV χ st m z = psi z ∧ phiV χ st m z = phi z := fun z => by
    have hex : ∃ p : (Cl → ℝ) × (Cl → ℝ), IsCrd χ st m z p.1 p.2 := by
      obtain ⟨A, B', h, g1, g2, g3, g4, g5⟩ := h3 z
      exact ⟨(psi z, phi z), A, B', h, g1, g2, g3, g4, g5⟩
    obtain ⟨A, B', h, g1, g2, g3, g4, g5⟩ := hex.choose_spec
    have := h4 h _ _ g1 g2 g3 g4 z g5
    unfold psiV phiV
    rw [dif_pos hex, dif_pos hex]
    exact ⟨this.1.symm, this.2.symm⟩
  have e1 : psiV χ st m = psi := funext fun z => (e z).1
  have e2 : phiV χ st m = phi := funext fun z => (e z).2
  rw [e1, e2]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- the model of the linked pairs of the facets of `CPF^(m)(W)` -/
noncomputable def MP : PM Cl (V × V) where
  F := Fs χ st m
  n := Fintype.card B
  lk := LK χ st m
  r1 := rv χ m false
  r2 := rv χ m true
  g A := gV χ st m (A : Set Cl)
  h A := hV χ st m (A : Set Cl)
  psi := psiV χ st m
  phi := phiV χ st m
  lkF h := ⟨(mem_Fs hM χ (by omega) hst).2 h.1, (mem_Fs hM χ (by omega) hst).2 h.2.1⟩
  cd h := by obtain ⟨C, y, f, hA⟩ := fct_of hM χ (by omega) hst h; exact A_card hM χ (by omega) hst hA
  self h := by
    have h' := (mem_Fs hM χ (by omega) hst).1 h
    obtain ⟨C, y, f, hA⟩ := fct_of hM χ (by omega) hst h
    exact ⟨h', h', lk_self hM χ (by omega) hst hA⟩
  gs h a ha b hb := cf_self hM χ (by omega) hst ((mem_Fs hM χ (by omega) hst).1 h) (by have := L_pos hM χ (m := m); omega) (by omega) a ha b hb
  hs h a ha b hb := cf_self hM χ (by omega) hst ((mem_Fs hM χ (by omega) hst).1 h) le_rfl (by have := L_pos hM χ (m := m); omega) a ha b hb
  GH h := (GH_one hM χ hm2 hst h).1
  HG h := (GH_one hM χ hm2 hst h).2
  rg h := gV_row hM χ hm2 hst h
  rh h := hV_row hM χ hm2 hst h
  mono h := mono_eq hM χ hm2 hst h
  flA h a ha s := flipA hM χ hm2 hst ((mem_Fs hM χ (by omega) hst).1 h) ha s
  flB h b hb s := flipB hM χ hm2 hst ((mem_Fs hM χ (by omega) hst).1 h) hb s
  cov := (crd_all hM χ hm2 hst).2.2.1
  uni := (crd_all hM χ hm2 hst).2.2.2.1
  gal := (crd_all hM χ hm2 hst).2.2.2.2

end Glob

end FLATCHARTS

end K1
