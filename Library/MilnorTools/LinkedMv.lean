/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LiftTrueReal
public import Library.MilnorTools.SinSmall
public import Library.MilnorTools.GoalOddPair

@[expose] public section

/-!
# The shift of the places by an even time, and the charts at every place

HAND PROOF. `mv q` moves each place by `2q` times, and `gq` is the element `(c_false c_true)^q` of `W`.
(1) The vector of the moved place is `gq` applied to the vector of the place, and the relation "compatible" depends only on the differences of the times. So windows, clusters, facets, linked pairs of facets, their matrices, the joints and the labels all move with `mv q` (`Fw_mv`, `Cl_mv`, `Fct_mv`, `Linked_mv`, `IsG_mv`, `Joint_mv`, `Lab_mv`).
(2) Let `L = mh + 2`. The ray of a vertex turns by the angle `2πmq/L`. Hence the point `u e^(2πimq/L) z` has at the moved facet the same coordinates as `z` at the facet (`flat_mv`).
(3) A tube that is turned by an integer multiple of `π` is again a tube, up to signs of the coordinates (`rot_pt`). So a vertex chart that is conjugated by the map of (2) is a vertex chart at the moved vertex (`chart_mv`).
(4) `unitProof_TIMES`: if the belts move with the time, then charts at the places of the times 0 and 1 give charts at every place. Each place is `mv q` of a place of the time 0 or 1, with `q` the integer half of its time; the belt relation for one step gives it for each integer `q`, by induction in the two directions (`bs_one`, `bs_neg`), and (3) carries the chart.
(5) `unitProof_STDSHIFT`: in rank at least two the belts that are constructed from the tubes move with the time. The belt map of the time `s + 2` is the belt map of the time `s` followed by the flow by `mπ`, and the flow is the multiplication by a phase on the complex space.

FIDELITY. This is a support file. It states no printed result of the paper. The statement (4) is conditional: the charts at the two first times and the shift of the belts are hypotheses.
-/

namespace HOLM
end HOLM

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.style.longLine false

open Topology Filter

namespace TIMES

open F1 F16 FUSSPL VIII11M CLCHART CLHALF CLFOLDOPP

open HOLM (FlatCo)

open PERC (Joint jp)

open TUBE (Lab)

section Sh

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

variable (χ : Bicolouring cs) {m : ℕ} {st : B → B}

/-- the place `2q` times later -/
def mv (q : ℤ) (a : ℤ × B) : ℤ × B := (a.1 + 2 * q, a.2)

theorem mv_mv (q r : ℤ) (a : ℤ × B) : mv q (mv r a) = mv (q + r) a := by unfold mv; ext <;> simp; ring

theorem mv_z (a : ℤ × B) : mv 0 a = a := by unfold mv; simp

theorem mv_n (q : ℤ) (a : ℤ × B) : mv (-q) (mv q a) = a := by rw [mv_mv, neg_add_cancel, mv_z]

theorem mv_p (q : ℤ) (a : ℤ × B) : mv q (mv (-q) a) = a := by rw [mv_mv, add_neg_cancel, mv_z]

theorem mv_inj (q : ℤ) : Function.Injective (mv q : ℤ × B → ℤ × B) := fun a b h => by rw [← mv_n q a, h, mv_n]

/-- the set `C` moved by `2q` times -/
def mvS (q : ℤ) (C : Set (ℤ × B)) : Set (ℤ × B) := {a | mv (-q) a ∈ C}

theorem mvS_mem {q : ℤ} {C : Set (ℤ × B)} {a : ℤ × B} : mv q a ∈ mvS q C ↔ a ∈ C := by show mv (-q) (mv q a) ∈ C ↔ _; rw [mv_n]

theorem mvS_z (C : Set (ℤ × B)) : mvS 0 C = C := by ext a; show mv (-0) a ∈ C ↔ _; rw [neg_zero, mv_z]

/-- the group element of the move -/
noncomputable def gq (χ : Bicolouring cs) (q : ℤ) : W := (χ.prod false * χ.prod true) ^ q

theorem Fw_mv (q t : ℤ) : Fw χ (t + 2 * q) = gq χ q * Fw χ t := by
  unfold Fw gq
  rw [show (t + 2 * q) / 2 = q + t / 2 by omega, show (t + 2 * q) % 2 = t % 2 by omega, zpow_add, mul_assoc]

theorem lv_mv (q : ℤ) (a : ℤ × B) : lv χ (mv q a) = ρ cs (gq χ q) (lv χ a) := by
  unfold lv mv; dsimp only; rw [Fw_mv, map_mul]; rfl

theorem dv_mv (q : ℤ) (a : ℤ × B) : dv χ (mv q a) = ρ cs (gq χ q) (dv χ a) := by
  unfold dv mv; dsimp only; rw [Fw_mv, map_mul]; rfl

theorem pl_mv (q : ℤ) (a : ℤ × B) : IsPl χ (mv q a) ↔ IsPl χ a := by
  unfold IsPl mv; dsimp only; rw [show (a.1 + 2 * q) % 2 = a.1 % 2 by omega]

theorem shk_mv (q k : ℤ) (a : ℤ × B) : shk χ st m k (mv q a) = mv q (shk χ st m k a) := by
  unfold shk mv; dsimp only; ext <;> simp; ring

theorem SL_mv (q : ℤ) (a b : ℤ × B) : SL χ st m (mv q a) (mv q b) ↔ SL χ st m a b := by
  constructor
  · rintro ⟨k, h⟩; rw [shk_mv] at h; exact ⟨k, mv_inj q h⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, (shk_mv χ q k a).symm⟩

theorem bk_mv (q : ℤ) (a b : ℤ × B) : bk χ (mv q a) (mv q b) = bk χ a b := by
  unfold bk; rw [dv_mv, lv_mv, VIII11M.ip_rho]

theorem lif_mv (q s : ℤ) (a : ℤ × B) : lif χ st m (s + 2 * q) (mv q a) = mv q (lif χ st m s a) := by
  unfold lif; rw [shk_mv]; congr 3; unfold mv; dsimp only; congr 1; ring_nf

theorem PC_mv {C : Set (ℤ × B)} (h : IsPC χ st m C) (q : ℤ) : IsPC χ st m (mvS q C) := by
  refine ⟨fun x hx => (pl_mv χ (-q) x).1 (h.pl _ hx), fun x hx k => ?_, fun x hx y hy hn x' y' h1 h2 h3 h4 => ?_⟩
  · show mv (-q) (shk χ st m k x) ∈ C
    rw [← shk_mv]; exact h.sh _ hx k
  · rw [← bk_mv χ (-q)]
    refine h.cp _ hx _ hy (fun h => hn ((SL_mv χ (-q) x y).1 h)) _ _ ((SL_mv χ (-q) _ _).2 h1) ((SL_mv χ (-q) _ _).2 h2) ?_ ?_ <;> unfold mv <;> dsimp only <;> linarith

theorem Cl_mv {C : Set (ℤ × B)} (h : IsCl χ st m C) (q : ℤ) : IsCl χ st m (mvS q C) := by
  refine ⟨PC_mv χ h.1 q, fun D hD hs a ha => ?_⟩
  have h1 : C ⊆ mvS (-q) D := fun b hb => by
    show mv (- -q) b ∈ D
    rw [neg_neg]; exact hs (mvS_mem.2 hb)
  have h2 := h.2 (PC_mv χ hD (-q)) h1
  show mv (-q) a ∈ C
  exact h2 (mvS_mem.2 ha)

theorem Wn_mv (q s : ℤ) (C : Set (ℤ × B)) (a : ℤ × B) : a ∈ Wn χ m (mvS q C) s ↔ mv (-q) a ∈ Wn χ m C (s - 2 * q) := by
  rw [mem_Wn, mem_Wn]
  refine and_congr Iff.rfl ?_
  unfold mv; dsimp only; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- the vectors of the facet moved by `2q` times and by the group element `u` -/
noncomputable def mvY (cs : CoxeterSystem M W) (u : W) (q : ℤ) (y : ℤ × B → V) (a : ℤ × B) : V := ρ cs u (y (mv (-q) a))

/-- the moved facet -/
def mvA (χ : Bicolouring cs) (st : B → B) (m : ℕ) (u : W) (q : ℤ) (C : Set (ℤ × B)) (y : ℤ × B → V) : Set (Set ((ℤ × B) × V)) := {v | ∃ a ∈ mvS q C, v = cl χ st m a (mvY cs u q y a)}

theorem sgv_rho (n : ℤ) (u : W) (y : V) : ρ cs u (sgv n y) = sgv n (ρ cs u y) := by unfold sgv; split_ifs <;> simp

theorem rho_inv (u : W) (y : V) : ρ cs u⁻¹ (ρ cs u y) = y := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl

theorem Fct_mv {C : Set (ℤ × B)} {y : ℤ × B → V} {f : ℤ → W} {A : Set (Set ((ℤ × B) × V))} (h : Fct χ st m C y f A) (u : W) (q : ℤ) :
    Fct χ st m (mvS q C) (mvY cs u q y) (fun s => u * f (s - 2 * q) * (gq χ q)⁻¹) (mvA χ st m u q C y) := by
  refine ⟨Cl_mv χ h.clu q, fun v => Iff.rfl, fun a ha => ?_, fun s a ha => ?_⟩
  · unfold mvY; rw [← shk_mv, ← sgv_rho]; exact congrArg _ (h.tw _ ha)
  · have h1 := h.el _ _ ((Wn_mv χ q s C a).1 ha)
    have h2 : lv χ a = ρ cs (gq χ q) (lv χ (mv (-q) a)) := by rw [← lv_mv, mv_p]
    unfold mvY; rw [h1, h2, map_mul, map_mul]
    show _ = ρ cs u (ρ cs (f (s - 2 * q)) (ρ cs (gq χ q)⁻¹ (ρ cs (gq χ q) _)))
    rw [rho_inv]

theorem Enu_mv {C : Set (ℤ × B)} {x : B → ℤ × B} (h : Enu χ st m C x) (q : ℤ) : Enu χ st m (mvS q C) fun i => mv q (x i) := by
  refine ⟨fun i => mvS_mem.2 (h.1 i), fun a ha => ?_⟩
  obtain ⟨i, h1, h2⟩ := h.2 _ ha
  have key : ∀ j, SL χ st m (mv q (x j)) a ↔ SL χ st m (x j) (mv (-q) a) := fun j => by rw [← SL_mv χ q (x j), mv_p]
  exact ⟨i, (key i).2 h1, fun j hj => h2 j ((key j).1 hj)⟩

theorem Linked_mv {C D : Set (ℤ × B)} {y y' : ℤ × B → V} {f f' : ℤ → W} {A A' : Set (Set ((ℤ × B) × V))} (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') (u : W) (q : ℤ)
    (hcl : ∀ {x x' : ℤ × B} {u u' : V}, cl χ st m x u = cl χ st m x' u' ↔ ∃ k : ℤ, x' = shk χ st m k x ∧ u' = sgv ((m : ℤ) * k) u) :
    Linked χ st m (mvA χ st m u q C y) (mvA χ st m u q D y') := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  obtain ⟨x, x', g, h1, h2, h3, h4, h5, h6, h7⟩ := h _ ((hA.vec _).2 ⟨_, ha, rfl⟩) _ ((hA'.vec _).2 ⟨_, hb, rfl⟩)
  have key : ∀ (c z : ℤ × B) (e : V), cl χ st m (mv (-q) c) e = cl χ st m z (ρ cs g (lv χ z)) → cl χ st m c (ρ cs u e) = cl χ st m (mv q z) (ρ cs (u * g * (gq χ q)⁻¹) (lv χ (mv q z))) := fun c z e h => by
    obtain ⟨k, e1, e2⟩ := hcl.1 h
    refine hcl.2 ⟨k, ?_, ?_⟩
    · rw [e1, ← shk_mv, mv_p]
    · rw [← sgv_rho, ← e2, lv_mv, map_mul, map_mul]
      show ρ cs u (ρ cs g (ρ cs (gq χ q)⁻¹ (ρ cs (gq χ q) (lv χ z)))) = _
      rw [rho_inv]
  exact ⟨mv q x, mv q x', u * g * (gq χ q)⁻¹, (pl_mv χ q x).2 h1, (pl_mv χ q x').2 h2, by unfold mv; dsimp only; linarith, by unfold mv; dsimp only; linarith, key _ _ _ h5, key _ _ _ h6, h7.imp (fun h => by unfold mv; dsimp only; linarith) fun h => by rw [bk_mv]; exact h⟩

theorem IsG_mv {C D : Set (ℤ × B)} {G : ℤ × B → ℤ × B → ℝ} (h : IsG χ m C D G) (q : ℤ) : IsG χ m (mvS q C) (mvS q D) fun a b => G (mv (-q) a) (mv (-q) b) := fun b hb => by
  have h1 := h _ hb
  have h2 := congrArg (ρ cs (gq χ q)) h1
  rw [← dv_mv, mv_p, map_sum] at h2
  rw [h2]
  refine (Finset.sum_bij' (fun a _ => mv (-q) a) (fun a _ => mv q a) (fun a ha => ?_) (fun a ha => ?_) (fun a _ => mv_p q a) (fun a _ => mv_n q a) fun a _ => ?_).symm
  · have := (Wn_mv χ q _ C a).1 ha
    rwa [show b.1 - Lp χ m + 1 - 2 * q = (mv (-q) b).1 - Lp χ m + 1 by unfold mv; dsimp only; ring] at this
  · refine (Wn_mv χ q _ C _).2 ?_
    rw [mv_n, show b.1 - Lp χ m + 1 - 2 * q = (mv (-q) b).1 - Lp χ m + 1 by unfold mv; dsimp only; ring]; exact ha
  · rw [map_smul, ← dv_mv, mv_p]

/-- the angle `2πmq/L` -/
noncomputable def ang (χ : Bicolouring cs) (m : ℕ) (q : ℤ) : ℝ := 2 * m * q * Real.pi / ((m : ℝ) * χ.order + 2)

theorem act_rr (u : W) (θ : ℝ) (e : V) : CLSTAB.act cs u (ROTCM.rotL B θ (e, 0)) = ROTCM.rotL B θ (ρ cs u e, 0) := by
  rw [act_rot]; congr 1; unfold CLSTAB.act; rw [LinearMap.prodMap_apply]; simp

theorem rv_mv (b : Bool) (u : W) (q : ℤ) (a : ℤ × B) (e : V) : rv χ m b (cl χ st m (mv q a) (ρ cs u e)) = CLSTAB.act cs u (ROTCM.rotL B (ang χ m q) (rv χ m b (cl χ st m a e))) := by
  rw [rv_cl, rv_cl]; unfold rr; rw [← ROTCM.rotL_add, act_rr]; congr 2; unfold ang mv; push_cast; ring

/-- **THE FLAT COORDINATES DO NOT SEE THE MOVE**: `u ζ^(2mq) z` has at the facet moved by `2q` times and by `u` the coordinates of `z`. -/
theorem flat_mv (hM : F16.IsIrreducible M) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {C : Set (ℤ × B)} {y : ℤ × B → V} {f : ℤ → W} {A : Set (Set ((ℤ × B) × V))} {x : B → ℤ × B} (hA : Fct χ st m C y f A) (u : W) (q : ℤ) {z : VC cs} {w : B → ℂ}
    (h : FlatCo cs χ st m C y A x z w) : FlatCo cs χ st m (mvS q C) (mvY cs u q y) (mvA χ st m u q C y) (fun i => mv q (x i)) (u • zc cs (ang χ m q) z) w := by
  obtain ⟨D, y', f', A', x', G, lam, mu, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨mvS q D, mvY cs u q y', _, mvA χ st m u q D y', fun i => mv q (x' i), _, lam, mu, Fct_mv χ h1 u q, Linked_mv χ hA h1 h2 u q (cl_iff hM χ hst), Enu_mv χ h3 q, IsG_mv χ h4 q, h5, h6, ?_, ?_⟩
  · unfold zc; rw [smul_toVC, LinearEquiv.symm_apply_apply, h7, map_add, map_add, map_sum, map_sum, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul]; show _ = lam i • rv χ m false (cl χ st m (mv q (x i)) (ρ cs u (y (mv (-q) (mv q (x i))))))
      rw [mv_n, rv_mv]; rfl
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul]; show _ = mu i • rv χ m true (cl χ st m (mv q (x' i)) (ρ cs u (y' (mv (-q) (mv q (x' i))))))
      rw [mv_n, rv_mv]; rfl
  · rw [h8]; congr 2
    ext i j
    show G _ _ = G (mv (-q) (lif χ st m ((mv q (x' j)).1 - Lp χ m + 1) (mv q (x i)))) (mv (-q) (mv q (x' j)))
    rw [mv_n, show (mv q (x' j)).1 - Lp χ m + 1 = (x' j).1 - Lp χ m + 1 + 2 * q by unfold mv; dsimp only; ring, lif_mv, mv_n]

/-- the belt clusters move -/
theorem Joint_mv (q s : ℤ) : mvS q (Joint χ st m s ∅) = Joint χ st m (s + 2 * q) ∅ := by
  ext a; constructor
  · rintro ⟨b, h1, h2, h3⟩
    refine ⟨mv q b, (pl_mv χ q b).2 h1, ?_, by rw [← SL_mv χ (-q), mv_n]; exact h3⟩
    unfold mv; dsimp only
    rcases h2 with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · left; linarith
    · right; left; exact ⟨by linarith, h'⟩
    · exact absurd h' (Set.notMem_empty _)
  · rintro ⟨b, h1, h2, h3⟩
    refine ⟨mv (-q) b, (pl_mv χ (-q) b).2 h1, ?_, (SL_mv χ (-q) b a).2 h3⟩
    unfold mv; dsimp only
    rcases h2 with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · left; linarith
    · right; left; exact ⟨by linarith, h'⟩
    · exact absurd h' (Set.notMem_empty _)

theorem Lab_mv {C : Set (ℤ × B)} {p : ℤ × B → ℂ} (h : Lab χ st m C p) (q : ℤ) : Lab χ st m (mvS q C) fun a => p (mv (-q) a) := fun a ha => by
  show p (mv (-q) (shk χ st m 1 a)) = _; rw [← shk_mv]; exact h _ ha

theorem jp_mv (q s : ℤ) (i : B) : jp χ (s + 2 * q) ∅ i = mv q (jp χ s ∅ i) := by
  unfold PERC.jp mv
  rw [show (s + 2 * q + 1) % 2 = (s + 1) % 2 by omega]
  split_ifs <;> simp <;> ring

theorem vray_mv (q : ℤ) (v : ℤ × B) : ODDPLAN.vray cs χ st m (mv q v) = gq χ q • zc cs (ang χ m q) (ODDPLAN.vray cs χ st m v) := by
  unfold ODDPLAN.vray
  rw [lv_mv, rv_mv]; unfold zc; rw [smul_toVC, LinearEquiv.symm_apply_apply]

end Sh

end TIMES

namespace TIMES

open F1 F16 FUSSPL VIII11M CLCHART CLHALF CLFOLDOPP

open HOLM (FlatCo)

open HREALM (IsRealFormm)

open PERC (Joint jp)

open TUBE (Lab)

open RAYM (Flm)

open RAY (ActSys)

open ODDEND (RP LinSys roA)

open ODDPLAN (IsBelts VChart vray)

open ORTHM (IsFramem)

/-- a tube turned by an integer multiple of `π`, at one point (the proof of `BELTM.rot_int`) -/
theorem rot_pt {B : Type} [Fintype B] [DecidableEq B] {X : Type*} {Fl : ((B → ℂ) → X) → (B → ℂ) → Prop} {Q : ℝ → X → X} (hL : LinSys Fl) (hQ : ActSys Fl roA Q) {f : (B → ℂ) → X} {w : B → ℂ} (hf : Fl f w) (n : ℤ) : Fl (fun w => Q (n * Real.pi) (f w)) w := by
  obtain ⟨e, h1, h2, h3⟩ := BELTM.exp_npi (-n)
  have hA : ∀ v : B → ℂ, roA (-(n * Real.pi)) v = fun j => (e : ℂ) * v j := fun v => by
    unfold roA
    have h4 : ((-(n * Real.pi) : ℝ) : ℂ) = ((((-n : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [h4, h3]; rfl
  have hee : ∀ v : B → ℂ, (fun j => (e : ℂ) * ((e : ℂ) * v j)) = v := fun v => by
    funext j; rw [← mul_assoc, ← Complex.ofReal_mul, h1, Complex.ofReal_one, one_mul]
  have h5 := hQ.move f (fun j => (e : ℂ) * w j) (n * Real.pi) (by rw [hA, hee]; exact hf)
  have h6 := BELTM.lin_diag hL (fun _ => e) (fun _ => h1) h5
  simpa only [hA, hee] using h6

section Ch

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

variable (χ : Bicolouring cs) {m : ℕ} {st : B → B}

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {v : ℤ × B} {Θ : OpenPartialHomeomorph (VC cs) (VC cs)}

/-- the conjugation `e ↦ u ζ^(2mq) e` -/
noncomputable def tw (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (u : W) (q : ℤ) : VC cs ≃ₜ VC cs where
  toFun e := u • zc cs (ang χ m q) e
  invFun e := u⁻¹ • zc cs (ang χ m (-q)) e
  left_inv e := by
    show u⁻¹ • zc cs (ang χ m (-q)) (u • zc cs (ang χ m q) e) = e
    rw [← smul_zc, inv_smul_smul, ← zc_add, show ang χ m (-q) + ang χ m q = 0 by unfold ang; push_cast; ring, zc_zero]
  right_inv e := by
    show u • zc cs (ang χ m q) (u⁻¹ • zc cs (ang χ m (-q)) e) = e
    rw [← smul_zc, smul_inv_smul, ← zc_add, show ang χ m q + ang χ m (-q) = 0 by unfold ang; push_cast; ring, zc_zero]
  continuous_toFun := (cont_smul cs u).comp ((LinearMap.continuous_of_finiteDimensional (zcL cs _) : Continuous (zc cs _)))
  continuous_invFun := (cont_smul cs u⁻¹).comp ((LinearMap.continuous_of_finiteDimensional (zcL cs _) : Continuous (zc cs _)))

theorem tw_ap (u : W) (q : ℤ) (e : VC cs) : tw cs χ m u q e = u • zc cs (ang χ m q) e := rfl

theorem tw_sy (u : W) (q : ℤ) (e : VC cs) : (tw cs χ m u q).symm e = u⁻¹ • zc cs (ang χ m (-q)) e := rfl

theorem tw_reg (u : W) (q : ℤ) (e : VC cs) : tw cs χ m u q e ∈ Reg cs ↔ e ∈ Reg cs := by
  rw [tw_ap]; constructor
  · intro h; have := reg_smul cs u⁻¹ h; rw [inv_smul_smul] at this; exact (reg_zc cs _ e).1 this
  · intro h; exact reg_smul cs u ((reg_zc cs _ e).2 h)

theorem tw_sreg (u : W) (q : ℤ) (e : VC cs) : (tw cs χ m u q).symm e ∈ Reg cs ↔ e ∈ Reg cs := by
  rw [← tw_reg χ (m := m) u q, Homeomorph.apply_symm_apply]

/-- the chart carried to the place `2q` times later -/
noncomputable def cj (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Θ : OpenPartialHomeomorph (VC cs) (VC cs)) (u : W) (q : ℤ) : OpenPartialHomeomorph (VC cs) (VC cs) :=
  ((tw cs χ m u q).symm.transOpenPartialHomeomorph Θ).transHomeomorph (tw cs χ m u q)

theorem cj_src (u : W) (q : ℤ) (e : VC cs) : e ∈ (cj cs χ m Θ u q).source ↔ (tw cs χ m u q).symm e ∈ Θ.source := Iff.rfl

/-- the belts move by `2q` times -/
def BSq (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs) (q : ℤ) : Prop :=
  ∀ s p p', Lab χ st m (Joint χ st m s ∅) p → Lab χ st m (Joint χ st m (s + 2 * q) ∅) p' → (∀ a ∈ Joint χ st m s ∅, p' (mv q a) = p a) → (∀ a ∈ Joint χ st m s ∅, 0 < (p a).re) →
    ∀ e e' : Reg cs, Hb (Joint χ st m s ∅) p = oc cs e → e'.1 = zc cs (ang χ m q) e.1 → Hb (Joint χ st m (s + 2 * q) ∅) p' = oc cs e'

/-- the class of the image under the conjugation -/
theorem oc_tw (u : W) (q : ℤ) (e e' : Reg cs) (h : e'.1 = zc cs (ang χ m q) e.1) (h2 : tw cs χ m u q e.1 ∈ Reg cs) : oc cs ⟨_, h2⟩ = oc cs e' := (oc_eq cs).2 ⟨u, by show u • e'.1 = _; rw [h]; rfl⟩

/-- **THE CONJUGATED CHART.** -/
theorem chart_mv (hM : F16.IsIrreducible M) (hm : 1 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (H : IsBelts cs χ st m R Hb) {q : ℤ} (hS : BSq cs χ st m Hb q) (hV : VChart cs χ st m R Hb v Θ) :
    VChart cs χ st m R Hb (mv q v) (cj cs χ m Θ (gq χ q) q) := by
  have hR := H.real
  obtain ⟨ω, p, c, x, hω, hp, -, hSp, -⟩ := H.anch
  have hu : ∀ j, ODDPLAN.uS χ m j ≠ 0 := fun j => by unfold ODDPLAN.uS; split_ifs; exacts [pow_ne_zero _ Complex.I_ne_zero, one_ne_zero]
  obtain ⟨X, Φ, -, -, hΦ, hmv⟩ := FLOWM.unitProof_FLOWM B W M cs hM χ m hm ω hω p hp _ hu R hR hSp
  obtain ⟨Q, hQe, hQ⟩ := BELTM.rot_act hR hΦ hmv
  set u : W := gq χ q with hu0
  set T := tw cs χ m u q with hT
  have hray : T.symm (vray cs χ st m (mv q v)) = vray cs χ st m v := by rw [vray_mv]; exact T.symm_apply_apply _
  have hrot : ∀ e e' : Reg cs, e'.1 = zc cs (ang χ m q) e.1 → Q (((m * q : ℤ) : ℝ) * Real.pi) (oc cs e) = oc cs e' := fun e e' h => by
    rw [hQe]; congr 1; refine Subtype.ext (ODDEND.vc_inj ?_)
    rw [BELTM.rt_vc hΦ, h, ODDEND.vc_zc]; congr 4; unfold ang; push_cast; ring
  refine ⟨?_, fun g hg e he0 => ?_, fun e he0 => ?_, fun e he0 h C y f A x hA hx hw => ?_, fun s hs y f A x hA hx hy e he0 h w hw hw0 p hp hpw => ?_⟩
  · rw [cj_src, hray]; exact hV.src
  ·
    have he : T.symm e ∈ Θ.source := he0
    have e1 : ∀ e : VC cs, T.symm (g • e) = (u⁻¹ * g * u) • T.symm e := fun e => by
      rw [hT, tw_sy, tw_sy, ← smul_zc, ← mul_smul, ← mul_smul]; congr 1; group
    have e2 : ∀ e : VC cs, T ((u⁻¹ * g * u) • e) = g • T e := fun e => by
      rw [hT, tw_ap, tw_ap, ← smul_zc, ← mul_smul, ← mul_smul]; congr 1; group
    have h1 : (u⁻¹ * g * u) • vray cs χ st m v = vray cs χ st m v := by rw [← hray, ← e1, hg]
    obtain ⟨h2, h3⟩ := hV.inv _ h1 _ he
    exact ⟨by rw [cj_src]; show T.symm (g • e) ∈ _; rw [e1]; exact h2, by show T (Θ (T.symm (g • e))) = g • T (Θ (T.symm e)); rw [e1, h3, e2]⟩
  · have he : T.symm e ∈ Θ.source := he0
    exact (tw_reg χ (m := m) u q _).trans ((hV.reg _ he).trans (tw_sreg χ (m := m) u q e))
  · have he : T.symm e ∈ Θ.source := he0
    obtain ⟨w₀, hw⟩ := hw
    have h' : Θ (T.symm e) ∈ Reg cs := (tw_reg χ (m := m) u q _).1 h
    have fl : ∀ {e' : VC cs} {w : B → ℂ}, FlatCo cs χ st m C y A x e' w → FlatCo cs χ st m (mvS (-q) C) (mvY cs u⁻¹ (-q) y) (mvA χ st m u⁻¹ (-q) C y) (fun i => mv (-q) (x i)) (T.symm e') w := fun hw => flat_mv χ hM hst hA u⁻¹ (-q) hw
    obtain ⟨g, g1, g2, g3⟩ := hV.flat _ he h' _ _ _ _ _ (Fct_mv χ hA u⁻¹ (-q)) (Enu_mv χ hx (-q)) ⟨w₀, fl hw⟩
    have g4 : w₀ = g (vc cs (Θ (T.symm e))) := g3.self_of_nhds _ (fl hw)
    obtain ⟨Γ, b1, b2⟩ := RAYM.germ_ex hM hR g1 g2
    obtain ⟨-, b3⟩ := ORTHM.near_right b2 b1.cont
    have b4 := rot_pt (ODDEND.lin_sys hR) hQ b1 (m * q)
    set e₁ : Reg cs := ⟨Θ (T.symm e), h'⟩ with he₁
    have key : ∀ (a : Reg cs) (ha : T a.1 ∈ Reg cs), Q (((m * q : ℤ) : ℝ) * Real.pi) (oc cs a) = oc cs ⟨T a.1, ha⟩ := fun a ha =>
      (hrot a ⟨_, (reg_zc cs _ _).2 a.2⟩ rfl).trans (oc_tw χ u q a _ rfl ha).symm
    have hT1 : T e₁.1 ∈ Reg cs := h
    obtain ⟨g', c1, c2⟩ := RAYM.Flm.fr b4 (e := ⟨T e₁.1, hT1⟩) (by rw [b2.1]; exact key e₁ hT1)
    refine ⟨g', c1.2.1, c2, ?_⟩
    have cz : ContinuousAt (fun e' => Θ (T.symm e')) e := ContinuousAt.comp (g := Θ) (f := T.symm) (Θ.continuousAt he) T.symm.continuous.continuousAt
    have hreg : ∀ᶠ e' in 𝓝 e, Θ (T.symm e') ∈ Reg cs := cz.eventually ((isOpen_reg cs).mem_nhds h')
    have cg : ContinuousAt (fun e' => g (vc cs (Θ (T.symm e')))) e := ContinuousAt.comp (g := g) (f := fun e' => vc cs (Θ (T.symm e'))) (ORTHM.frame_an g1).continuousAt (ContinuousAt.comp (g := vc cs) (f := fun e' => Θ (T.symm e')) STARM.vcC.continuousAt cz)
    have cT : ContinuousAt (fun e' => T (Θ (T.symm e'))) e := ContinuousAt.comp (g := T) (f := fun e' => Θ (T.symm e')) T.continuous.continuousAt cz
    have d1 := c1.2.2
    rw [nhds_prod_eq, nhds_subtype_eq_comap] at d1
    obtain ⟨P1, hP1, P2, hP2, hP⟩ := Filter.eventually_prod_iff.1 d1
    obtain ⟨U2, hU2, hU2s⟩ := Filter.mem_comap.1 hP2
    rw [nhds_subtype_eq_comap] at b3
    obtain ⟨U3, hU3, hU3s⟩ := Filter.mem_comap.1 b3
    filter_upwards [hreg, T.symm.continuous.continuousAt.eventually g3, cg.eventually hP1, cT.eventually hU2, cz.eventually hU3] with e' a1 a2 a3 a4 a5 w hw
    have a6 := a2 _ (fl hw)
    have a7 : T (Θ (T.symm e')) ∈ Reg cs := (tw_reg χ (m := m) u q _).2 a1
    have a8 : Γ w = oc cs ⟨_, a1⟩ := by rw [a6]; exact hU3s (show (⟨_, a1⟩ : Reg cs).1 ∈ U3 from a5)
    exact (hP (x := w) (by rw [a6]; exact a3) (y := ⟨_, a7⟩) (hU2s (show (⟨_, a7⟩ : Reg cs).1 ∈ U2 from a4)) (by show Q _ (Γ w) = _; rw [a8]; exact key ⟨_, a1⟩ a7)).symm
  · have he : T.symm e ∈ Θ.source := he0
    have h' : Θ (T.symm e) ∈ Reg cs := (tw_reg χ (m := m) u q _).1 h
    have eJ : mvS (-q) (Joint χ st m s ∅) = Joint χ st m (s + 2 * -q) ∅ := Joint_mv χ (-q) s
    have f1 := Fct_mv χ hA u⁻¹ (-q)
    have f2 := Enu_mv χ hx (-q)
    have f3 := flat_mv χ hM hst hA u⁻¹ (-q) hw
    have f4 := Lab_mv χ hp (-q)
    rw [eJ] at f1 f2 f3 f4
    have hy' : mvY cs u⁻¹ (-q) y v = lv χ v := by
      unfold mvY; rw [neg_neg, hy, lv_mv, rho_inv]
    have k1 := hV.belt (s + 2 * -q) (hs.imp (fun h => by rw [h]; unfold mv; dsimp only; ring) fun h => by rw [h]; unfold mv; dsimp only; ring) _ _ _ _ f1 f2 hy' _ he h' w f3 hw0 _ f4 fun i => by
      show p (mv (- -q) (mv (-q) (x i))) = w i
      rw [neg_neg, mv_p]; exact hpw i
    have hpos : ∀ a ∈ Joint χ st m (s + 2 * -q) ∅, 0 < (p (mv (- -q) a)).re := (ODDEND.re_all hM χ hst (PERC.joint_cl hM χ hm hst (m := m) (s + 2 * -q) ∅).1 f2 f4).2 fun i => by
      show 0 < (p (mv (- -q) (mv (-q) (x i)))).re
      rw [neg_neg, mv_p, hpw i]; exact hw0 i
    have es : s + 2 * -q + 2 * q = s := by ring
    have k2 := hS (s + 2 * -q) (fun a => p (mv (- -q) a)) p f4 (by rw [es]; exact hp) (fun a _ => by rw [neg_neg]) hpos _ ⟨_, (reg_zc cs _ _).2 h'⟩ k1 rfl
    rw [es] at k2
    rw [k2]; exact (oc_tw χ u q ⟨_, h'⟩ _ rfl h).symm

end Ch

end TIMES

namespace TIMES

open Topology Filter Set

open F1 F16 CLCHART CLHALF CLFOLDOPP

open FUSSPL (IsPl)

open PERC (Joint)

open TUBE (Lab)

open ODDPLAN

/-- `y = ζ^(2m) x` in `V_ℂ^reg / W`, `ζ = e^(πi/(mh+2))` -/
def Rot2 {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (x y : Orb cs) : Prop :=
  ∃ e e' : Reg cs, x = oc cs e ∧ y = oc cs e' ∧ e'.1 = zc cs (2 * m * Real.pi / ((m : ℝ) * χ.order + 2)) e.1

/-- **THE BELTS MOVE WITH THE TIME**: `Hb (J_(s+2)) (p moved by two times) = ζ^(2m) Hb (J_s) (p)` for `Re p > 0`. -/
def BShift {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs) : Prop :=
  ∀ s p p', Lab χ st m (Joint χ st m s ∅) p → Lab χ st m (Joint χ st m (s + 2) ∅) p' → (∀ a ∈ Joint χ st m s ∅, p' (a.1 + 2, a.2) = p a) → (∀ a ∈ Joint χ st m s ∅, 0 < (p a).re) →
    Rot2 cs χ m (Hb (Joint χ st m s ∅) p) (Hb (Joint χ st m (s + 2) ∅) p')

/-- **ALL PLACES.** Charts at the places of the times 0 and 1 (the labels of the belt `J_0`, both colours) give a chart at every place, for belts that move with the time. Every level `m ≥ 1`, every rank. -/
def UNIT_TIMES : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ st : B → B, IsSt cs χ st →
    ∀ R Hb, IsBelts cs χ st m R Hb → BShift cs χ st m Hb → (∀ v, IsPl χ v → v.1 = 0 ∨ v.1 = 1 → ∃ Θ, VChart cs χ st m R Hb v Θ) → ∀ v, IsPl χ v → ∃ Θ, VChart cs χ st m R Hb v Θ

/-- the constructed belts move with the time -/
def UNIT_STDSHIFT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ st : B → B, IsSt cs χ st →
    ∀ R Hb, IsStd B W M cs χ st m R Hb → BShift cs χ st m Hb

section Pf

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable {χ : Bicolouring cs} {m : ℕ} {st : B → B} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs}

theorem ang_one : ang χ m 1 = 2 * m * Real.pi / ((m : ℝ) * χ.order + 2) := by unfold ang; push_cast; ring

theorem ang_neg (q : ℤ) : ang χ m (-q) = -ang χ m q := by unfold ang; push_cast; ring

theorem bs_one (h : BShift cs χ st m Hb) : BSq cs χ st m Hb 1 := fun s p p' h1 h2 h3 h4 e e' h5 h6 => by
  rw [show s + 2 * 1 = s + 2 by ring] at h2 ⊢
  obtain ⟨a, a', k1, k2, k3⟩ := h s p p' h1 h2 (fun a ha => by have := h3 a ha; unfold mv at this; rw [mul_one] at this; exact this) h4
  obtain ⟨g, hg⟩ := (oc_eq cs).1 (h5.symm.trans k1)
  rw [k2]
  refine ((oc_eq cs).2 ⟨g, ?_⟩).symm
  rw [k3, h6, ang_one, smul_zc, hg]

theorem bs_neg (h : BShift cs χ st m Hb) : BSq cs χ st m Hb (-1) := fun s p p' h1 h2 h3 h4 e e' h5 h6 => by
  have hs : s + 2 * -1 + 2 = s := by ring
  have hJ : ∀ a ∈ Joint χ st m (s + 2 * -1) ∅, mv 1 a ∈ Joint χ st m s ∅ := fun a ha => by
    have := (Joint_mv χ (st := st) (m := m) (-1) s).symm ▸ ha
    have h7 : mv (- -1) a ∈ Joint χ st m s ∅ := this
    rwa [neg_neg] at h7
  have hp : ∀ a ∈ Joint χ st m (s + 2 * -1) ∅, p' a = p (mv 1 a) := fun a ha => by
    rw [← h3 _ (hJ a ha), mv_n]
  obtain ⟨a, a', k1, k2, k3⟩ := h (s + 2 * -1) p' p h2 (by rw [hs]; exact h1) (fun a ha => by rw [hp a ha]; unfold mv; rw [mul_one]) fun a ha => by rw [hp a ha]; exact h4 _ (hJ a ha)
  rw [hs] at k2
  obtain ⟨g, hg⟩ := (oc_eq cs).1 (h5.symm.trans k2)
  rw [k1]
  refine ((oc_eq cs).2 ⟨g, ?_⟩).symm
  rw [h6, ← hg, k3, ← ang_one, ← smul_zc, ← zc_add, ang_neg, neg_add_cancel, zc_zero]

end Pf

theorem unitProof_TIMES : UNIT_TIMES := fun B W _ _ M _ _ cs hM χ m hm st hst R Hb H hS h0 v hv => by
  have key : ∀ (q : ℤ) (v₀ : ℤ × B), (∃ Θ, VChart cs χ st m R Hb v₀ Θ) → ∃ Θ, VChart cs χ st m R Hb (mv q v₀) Θ := fun q v₀ h => by
    induction q using Int.induction_on with
    | zero => rw [mv_z]; exact h
    | succ n ih =>
      obtain ⟨Θ, hΘ⟩ := ih
      have := chart_mv χ hM hm hst H (bs_one hS) hΘ
      rw [mv_mv, add_comm] at this
      exact ⟨_, this⟩
    | pred n ih =>
      obtain ⟨Θ, hΘ⟩ := ih
      have := chart_mv χ hM hm hst H (bs_neg hS) hΘ
      rw [mv_mv, show (-1 : ℤ) + -(n : ℤ) = -(n : ℤ) - 1 by ring] at this
      exact ⟨_, this⟩
  have e : v = mv (v.1 / 2) (v.1 % 2, v.2) := by unfold mv; ext <;> simp; omega
  rw [e]
  refine key _ _ (h0 _ ((pl_mv χ (v.1 / 2) _).1 (by rw [← e]; exact hv)) ?_)
  dsimp only; omega

theorem unitProof_STDSHIFT : UNIT_STDSHIFT := fun B W _ _ M _ _ cs hM h2 χ m hm st hst R Hb hX s p p' h1 h3 h4 h5 => by
  obtain ⟨ω, q, R₀, ψ, X₀, Φ, x, F, ρ, Q, d, D⟩ := hX h2
  have hJ : ∀ a, a ∈ Joint χ st m (s + 2) ∅ → mv (-1) a ∈ Joint χ st m s ∅ := fun a ha => by
    have := Joint_mv χ (st := st) (m := m) 1 s
    rw [show s + 2 * 1 = s + 2 by ring] at this
    rw [← this] at ha; exact ha
  have hp : ∀ a, mv 1 a = (a.1 + 2, a.2) := fun a : ℤ × B => by unfold mv; rw [mul_one]
  have h6 : ∀ a ∈ Joint χ st m (s + 2) ∅, 0 < (p' a).re := fun a ha => by
    have := h4 _ (hJ a ha)
    rw [← hp, mv_p] at this
    rw [this]; exact h5 _ (hJ a ha)
  obtain ⟨e, he⟩ := oc_surj cs (Hb (Joint χ st m s ∅) p)
  refine ⟨e, ⟨_, (reg_zc cs _ _).2 e.2⟩, he.symm, ?_, rfl⟩
  have hl : (fun i => p' (PERC.jp χ (s + 2) ∅ i)) = fun i => p (PERC.jp χ s ∅ i) := funext fun i => by
    have := jp_mv χ 1 s i
    rw [show s + 2 * 1 = s + 2 by ring] at this
    rw [this, hp]; exact h4 _ ((ODDEND.jp_enu hM χ hm hst (m := m) s ∅).1 i)
  have hfs : ∀ w, BELTM.fs cs χ m F ρ Q (s + 2) w = Q (m * Real.pi) (BELTM.fs cs χ m F ρ Q s w) := fun w => by
    unfold BELTM.fs
    rw [show (s + 2) % 2 = s % 2 by omega, show (s + 2) / 2 = s / 2 + 1 by omega, ← D.sys.Cadd]
    congr 1; push_cast; ring
  rw [D.belt (s + 2) p' h3 h6, hl, hfs, ← D.sys.Cadd, add_comm, D.sys.Cadd, ← D.belt s p h1 h5, ← he, D.act]
  congr 1; refine Subtype.ext (ODDEND.vc_inj ?_)
  rw [BELTM.rt_vc D.flow, ODDEND.vc_zc]; congr 4; ring

end TIMES
