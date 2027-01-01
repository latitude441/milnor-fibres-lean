/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RegkOf
public import Library.MilnorTools.BeltFull
public import Library.MilnorTools.GoalOddPair
public import Library.MilnorTools.WallNear
public import Library.MilnorTools.TendsIff
public import Library.MilnorTools.SecOConvex

@[expose] public section

/-!
# The start value at a vertex: data, facet and values

HAND PROOF. Let `v_i` be a vertex of the complex, at the point `λ ω_i`, and let the components be those of the diagram without `i`. (1) `bd_ex`: the data for a boundary value exist: for rank at least 2 from the pair that the library constructs, for rank one from the anchor. (2) `mir_z`: the point `λ ω_i` lies exactly on the mirrors of the roots with `i`-th coordinate 0.
`val_z`: the value of the `i`-th coordinate there is `e^C`, because it is homogeneous along the arc. (3) `unitProof_DATA`: apply the induction hypothesis to each component, and use the local forms at `ω_i` and their rotation.
(4) `unitProof_HUB`: `comp_flat` gives a facet for each component. Two continuous families that have the same orbits on a connected set differ by one element of `W` (`one_g`). So the facets of the components together give one facet of `W` at `v_i`: the star of `v_i` is the join of the components, and the labels are compared one by one.
(5) `unitProof_XI`: let `u` be near 0 with all coordinates in narrow sectors. By the local forms, each coordinate of `ξ(u)` differs from a positive multiple of a turned coordinate of `u` by a small part of itself (`pert`). The angles of the turns are less than `π/2`, as `κ ≥ m + 1` (`kap_ge`, `ang_le`). So `ξ(u)` lies in the tube, and there the equations between the functions `q_l` and `q'_l` hold.
(6) `lift_scale`: a shift of the parameter `v` by `t` multiplies the lift by `e^(t/κ)`, so the statements near `v_i` go along this line. (7) `start_of` joins the four parts (facet, section, walls, start value). Three of them are hypotheses of this theorem.
The comparison of labels in (4) and the estimates of angles in (5) are long and are by cases.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HOLM
end HOLM


set_option maxHeartbeats 1000000

section

open Topology Filter Set

namespace RSTART

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw)

open VIII11M (Enu)

open PERC (Joint jp)

open TUBE (Lab)

open ORTHM (IsEdgeBasism)

open HREALM (IsRealFormm)

open ODDPLAN (IsBelts IsStd StdData IsLiftOn FamS uS Orth Strip centre IsSt)

open NUMM (ep)

/-- **THE BELT DATA NEAR THE CHAMBER**, at the colour `b` of the vertex. `q` the edge basis, `c_j > 0`, `R` on the tube the real span of `uS_j q_j`; `d` the numbers of the half turns of `q`, with `c_l ε d_il = 2 cos(π/M_il) c_i`; `x` the lift of the family `FamS`, `c_j q_j(x(v,s)) = FamS(v,s)_j` for real `s`;
the belt tube of `J_0` (`b = false`), of `J_(-1)` (`b = true`), at the real point `v` is the orbit of `x(v, σ)`, `σ = iπm/2` (`b = false`), `σ = -iπm/2` (`b = true`). -/
structure BD {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs) (b : Bool)
    (ω : B → B →₀ ℝ) (q : B → (B → ℂ) → ℂ) (c : B → ℝ) (d : B → B → ℝ) (x : (B → ℝ) × ℂ → Reg cs) : Prop where
  wt : F8.IsFundamentalWeights M ω
  edge : IsEdgeBasism cs χ m ω q
  pos : ∀ j, 0 < c j
  span : FLOWM.SpanOn cs (uS χ m) q R
  turn : ENDSM.TDo cs χ m q d
  num : ∀ i l, i ≠ l → c l * (ep m * d i l) = 2 * Real.cos (Real.pi / M i l) * c i
  lift : IsLiftOn cs χ m (FamS χ) (Orth B ×ˢ Strip m) x
  real : ∀ v ∈ Orth B, ∀ s : ℝ, ∃ y ∈ OBEDGE.oCh M, vc cs (x (v, (s : ℂ))).1 = OBEDGE.re2c y ∧ ∀ j, (c j : ℂ) * q j (OBEDGE.re2c y) = FamS χ (v, (s : ℂ)) j
  anc : ∀ v ∈ Orth B, ∀ w, Lab χ st m (Joint χ st m (if b then -1 else 0) ∅) w → (∀ j, χ.colour j = false → w (0, j) = v j) → (∀ j, χ.colour j = true → w (if b then -1 else 1, j) = v j) →
    Hb (Joint χ st m (if b then -1 else 0) ∅) w = oc cs (x (v, centre m (if b then 0 else m)))

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {st : B → B} {m : ℕ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs}

open BELTM BASEM in
/-- the centre of the facet number `m`: `Q(-mπ/2)(ff m v)` is the base lift at the centre number 0 -/
theorem ff_centre0 {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R₀ : Reg cs → Set ((B → ℂ) → ℂ)} {ψ Φ} {x : (B → ℝ) × ℂ → Reg cs} {F : ℕ → (B → ℂ) → Reg cs} {ρ : B → ℝ} {Q : ℝ → Orb cs → Orb cs} (C : BASEM.Cm cs χ m ω p R₀ ψ Φ) (H : BELTM.Bs cs χ m p x F) (hρ : ∀ j, 0 < ρ j) (hQe : ∀ t e, Q t (oc cs e) = oc cs (BELTM.rt Φ t e)) {v : B → ℝ} (hv : v ∈ ODDPLAN.Orth B) :
    Q (-(m * Real.pi / 2)) (BELTM.ff cs χ m F ρ m fun j => (v j : ℂ)) = oc cs (BELTM.rt Φ (ODDPLAN.centre m 0).im (x (BELTM.Vs χ ρ (v, ODDPLAN.centre m 0)))) := by
  have c1 : (ODDPLAN.centre m 0).im = -(m * Real.pi / 2) := by unfold ODDPLAN.centre; rw [Complex.im_ofReal_mul, Complex.I_im]; push_cast; ring
  have c2 : (ODDPLAN.centre m 0).re = 0 := by unfold ODDPLAN.centre; rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero]
  have hv1 : (fun j => ρ j * v j) ∈ CLBASE.Po B := fun j => mul_pos (hρ j) (hv j)
  have e1 : (fun j => (dk χ m m j)⁻¹ * ((ρ j : ℂ) * (v j : ℂ))) = ENDSM.Pm χ (fun j => ρ j * v j, sg m m) := by
    funext j; rw [← dk_pm]; push_cast; rfl
  have e2 : BELTM.Vs χ ρ (v, ODDPLAN.centre m 0) = (fun j => ρ j * v j, sg m m) := by
    refine Prod.ext ?_ ?_
    · funext j; show ρ j * _ = _; rw [c2, Real.exp_zero, one_mul, ite_self]
    · show ((-(ODDPLAN.centre m 0).im : ℝ) : ℂ) * Complex.I = sg m m
      rw [c1, sg_of m, sg_imm, neg_neg]
  unfold BELTM.ff
  rw [hQe, e1, H.Fx m le_rfl _ hv1 _ (by rw [sub_self, Complex.zero_im, abs_zero]; positivity), e2, c1]

theorem jp_list {v : B → ℝ} {w : ℤ × B → ℂ} (b : Bool) (q0 : ∀ j, χ.colour j = false → w (0, j) = v j) (q1 : ∀ j, χ.colour j = true → w (if b then -1 else 1, j) = v j) (i : B) : w (jp χ (if b then -1 else 0) ∅ i) = v i := by
  unfold PERC.jp
  cases b
  · by_cases hi : χ.colour i = true
    · rw [ite_eq_left (by rw [hi]; rfl)]; exact q1 i hi
    · have hi' : χ.colour i = false := by simpa using hi
      rw [ite_eq_right (by rw [hi']; decide), ite_eq_right (show i ∉ (∅ : Set B) from fun h => h)]; exact q0 i hi'
  · by_cases hi : χ.colour i = true
    · rw [ite_eq_right (by rw [hi]; decide), ite_eq_right (show i ∉ (∅ : Set B) from fun h => h)]; exact q1 i hi
    · have hi' : χ.colour i = false := by simpa using hi
      rw [ite_eq_left (by rw [hi']; rfl)]; exact q0 i hi'

/-- the belt data from the constructed pair, rank at least 2 -/
theorem bd_std (hM : IsIrreducible M) (hst : IsSt cs χ st) (b : Bool) {ω p R₀ ψ X₀ Φ x F ρ Q d} (S : StdData cs χ st m R Hb ω p R₀ ψ X₀ Φ x F ρ Q d) :
    BD cs χ st m R Hb b ω p (fun j => (ρ j)⁻¹) d fun a => BELTM.rt Φ a.2.im (x (BELTM.Vs χ ρ a)) := by
  refine ⟨S.wt, S.edge, fun j => inv_pos.2 (S.pos j), S.turnR ▸ BELTM.span_tw S.cm.ho S.span, S.turn, fun i l h => S.num i l h, BELTM.lift_true S.cm S.flow S.bs S.pos, fun v hv s => BELTM.lift_true_real S.cm S.flow S.bs S.pos hv s, fun v hv w hl q0 q1 => ?_⟩
  cases b
  · exact BELTM.std_anch hM hst S hv hl q0 q1
  · have hm : 1 ≤ m := S.cm.ho.pos
    have hjq := jp_list (χ := χ) true q0 q1
    have hpos : ∀ a ∈ Joint χ st m (-1) ∅, 0 < (w a).re := fun a ha => by
      obtain ⟨i, hi, -⟩ := (ODDEND.jp_enu hM χ hm hst (-1) ∅).2 a ha
      rw [TUBE.lab_SL hM χ hst (PERC.joint_cl hM χ hm hst (-1) ∅).1 hl ((ODDEND.jp_enu hM χ hm hst (-1) ∅).1 i) hi]
      have := hjq i; simp only [ite_true] at this
      rw [this, Complex.ofReal_re]; exact hv i
    show Hb (Joint χ st m (-1) ∅) w = _
    rw [S.belt (-1) w hl hpos]
    have e : (fun i => w (jp χ (-1) ∅ i)) = fun i => (v i : ℂ) := funext fun i => by have := hjq i; simpa using this
    rw [e]
    have h0 : BELTM.fs cs χ m F ρ Q (-1) (fun j => (v j : ℂ)) = Q (-(m * Real.pi)) (BELTM.ff cs χ m F ρ m fun j => (v j : ℂ)) := by
      unfold BELTM.fs
      rw [show ((-1 : ℤ) % 2) = 1 from rfl, show ((-1 : ℤ) / 2) = -1 from rfl, ite_eq_right (by decide)]
      congr 1; push_cast; ring
    rw [h0, ← S.sys.Cadd, show (m * Real.pi / 2 + -(m * Real.pi) : ℝ) = -(m * Real.pi / 2) by ring]
    exact ff_centre0 S.cm S.bs S.pos S.act hv

/-- if all nodes have the colour `false` the clusters `J_(-1)` and `J_0` are the same -/
theorem joint_eq (h : ∀ j, χ.colour j = false) : Joint χ st m (-1) ∅ = Joint χ st m 0 ∅ := by
  ext a; constructor
  · rintro ⟨y, h1, h2, h3⟩
    rcases h2 with h2 | ⟨h2, -⟩ | ⟨-, h2⟩
    · exact ⟨y, h1, Or.inr (Or.inl ⟨by simpa using h2, fun h => h⟩), h3⟩
    · exfalso; unfold FUSSPL.IsPl at h1; rw [h2, h] at h1; revert h1; decide
    · exact h2.elim
  · rintro ⟨y, h1, h2, h3⟩
    rcases h2 with h2 | ⟨h2, -⟩ | ⟨-, h2⟩
    · exfalso; unfold FUSSPL.IsPl at h1; rw [h2, h] at h1; revert h1; decide
    · exact ⟨y, h1, Or.inl (by simpa using h2), h3⟩
    · exact h2.elim

theorem famS_false (h : ∀ j, χ.colour j = false) (a : (B → ℝ) × ℂ) : FamS χ a = fun j => (a.1 j : ℂ) := by
  funext j; unfold ODDPLAN.FamS; rw [h j]; simp

open JOINM in
/-- if all nodes have the colour `false` the lift does not depend on `σ` -/
theorem lift_const (hM : IsIrreducible M) (h : ∀ j, χ.colour j = false) {x : (B → ℝ) × ℂ → Reg cs} (hx : IsLiftOn cs χ m (FamS χ) (Orth B ×ˢ Strip m) x) {v : B → ℝ} (hv : v ∈ Orth B) {σ : ℂ} (hσ : σ ∈ Strip m) : x (v, σ) = x (v, 0) := by
  have hq : FamS χ = fun (a : (B → ℝ) × ℂ) j => (a.1 j : ℂ) := funext fun a => famS_false h a
  have oO : IsOpen (Orth B) := by
    have : Orth B = ⋂ j, {v : B → ℝ | 0 < v j} := by ext v; simp [ODDPLAN.Orth]
    rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
  have oS : IsOpen (Strip m) := isOpen_lt (by fun_prop) continuous_const
  have cO : Convex ℝ (Orth B) := fun a ha b hb s t hs ht hst j => by
    show 0 < s * a j + t * b j
    rcases hs.eq_or_lt with h0 | h0
    · have : t = 1 := by linarith
      rw [← h0, this]; have := hb j; simpa using this
    · exact add_pos_of_pos_of_nonneg (mul_pos h0 (ha j)) (mul_nonneg ht (hb j).le)
  have cS : Convex ℝ (Strip m) := by
    have : Strip m = Complex.imCLM ⁻¹' Metric.ball 0 ((m + 1) * Real.pi / 2) := by
      ext s; simp [ODDPLAN.Strip]
    rw [this]; exact (convex_ball _ _).linear_preimage Complex.imLm
  have o : IsOpen (Orth B ×ˢ Strip m) := oO.prod oS
  have h0 : (0 : ℂ) ∈ Strip m := by show |(0 : ℂ).im| < _; simp; positivity
  have hx' : LO cs χ m (FamS χ) (Orth B ×ˢ Strip m) x := hx
  let f : (B → ℝ) × ℂ → (B → ℝ) × ℂ := fun a => (a.1, 0)
  have hf : Continuous f := by fun_prop
  have hc : FamS χ ∘ f = FamS χ := by rw [hq]; rfl
  have h' : LO cs χ m (FamS χ) (Orth B ×ˢ Strip m) (x ∘ f) := by
    have := hx'.comp o o hf.continuousOn (fun a ha => ⟨ha.1, h0⟩)
    rwa [hc] at this
  have hp : ((v, 0) : (B → ℝ) × ℂ) ∈ Orth B ×ˢ Strip m := ⟨hv, h0⟩
  refine LO.uniq hM o ((cO.prod cS).isPreconnected) (fun p _ => ?_) hx' h' hp ⟨rfl, ?_⟩ (v, σ) ⟨hv, hσ⟩
  · refine BASEM.sp_comp (q := FamS χ) (f := fun v : B → ℝ => (v, p.2)) (z := p.1) (by fun_prop) ?_
    intro T hT
    refine CLBASE.sp_v (χ := χ) (one_ne_zero (α := ℂ)) p.1 T ?_
    filter_upwards [hT] with v hv
    have e : CLJOIN.Qb χ (v, (1 : ℂ)) = fun j => (v j : ℂ) := by funext j; unfold CLJOIN.Qb; simp
    have e' : FamS χ (v, p.2) = fun j => (v j : ℂ) := famS_false h _
    rw [e, ← e']; exact hv
  · obtain ⟨g, g1, g2⟩ := hx'.2 _ hp
    refine ⟨g, ⟨g1, g2⟩, ?_⟩
    have := (hf.tendsto (v, 0)).eventually g2
    filter_upwards [this] with p' hp'
    rw [show FamS χ p' = FamS χ (f p') from (congrFun hc p').symm]; exact hp'

/-- the belt data from the anchor, rank one -/
theorem bd_one (hM : IsIrreducible M) (ho : Odd m) (h1 : Fintype.card B = 1) (H : IsBelts cs χ st m R Hb) (b : Bool) (hb : b = true → ∀ j, χ.colour j = false) :
    ∃ ω q c d x, BD cs χ st m R Hb b ω q c d x := by
  obtain ⟨ω, q, c, x, a1, a2, a3, a4, a5, a6, a7⟩ := H.anch
  obtain ⟨-, d, -, D⟩ := ENDSM.half_o cs χ ho.pos ho hM a1 a2
  haveI := Fintype.card_le_one_iff_subsingleton.1 h1.le
  refine ⟨ω, q, c, d, x, a1, a2, a3, a4, D, fun i l h => absurd (Subsingleton.elim i l) h, a5, a6, fun v hv w hl q0 q1 => ?_⟩
  cases b
  · exact a7 v hv w hl q0 q1
  · have hf := hb rfl
    have hs : ∀ k ≤ m, centre m k ∈ Strip m := fun k hk => by
      show |(centre m k).im| < _
      have h2 : (centre m k).im = ((k : ℝ) - (m : ℝ) / 2) * Real.pi := by unfold ODDPLAN.centre; rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
      have h3 : (k : ℝ) ≤ m := by exact_mod_cast hk
      have h4 : (0 : ℝ) ≤ k := k.cast_nonneg
      have p0 := Real.pi_pos
      rw [h2, abs_lt]; constructor <;> nlinarith
    show Hb (Joint χ st m (-1) ∅) w = oc cs (x (v, centre m 0))
    rw [joint_eq hf, lift_const hM hf a5 hv (hs 0 (Nat.zero_le m)), ← lift_const hM hf a5 hv (hs m le_rfl)]
    exact a7 v hv w (by rw [← joint_eq hf]; exact hl) q0 fun j hj => absurd hj (by rw [hf]; decide)

theorem bd_ex (hM : IsIrreducible M) (hst : IsSt cs χ st) (ho : Odd m) (H : IsBelts cs χ st m R Hb) (hX : IsStd B W M cs χ st m R Hb) (b : Bool) (hb : b = true → Fintype.card B = 1 → ∀ j, χ.colour j = false) :
    ∃ ω q c d x, BD cs χ st m R Hb b ω q c d x := by
  by_cases h : 2 ≤ Fintype.card B
  · obtain ⟨ω, p, R₀, ψ, X₀, Φ, x, F, ρ, Q, d, S⟩ := hX h
    exact ⟨_, _, _, _, _, bd_std hM hst b S⟩
  · haveI := hM.1
    have h1 : Fintype.card B = 1 := by have := Fintype.card_pos (α := B); omega
    exact bd_one hM ho h1 H b fun hb' => hb hb' h1

end RSTART

end

section

open Topology Filter

namespace RSTART

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open HREALM (IsRealFormm)

open CLSOL (RR)

open PERC (Joint)

open TUBE (Lab)

open HOLM (FlatCo)

open OBEDGE (tube)

open VEDGE (Dat Sec)

open VROT (lam turn S4At IsLocC)

open ODDPLAN VTX

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- the time of the belt that is used at the vertex `v_i`: `0` for the colour `false`, `-1` for the colour `true` -/
def bs (b : Bool) : ℤ := if b then -1 else 0

/-- the centre of its facet in the strip of the base lift: `iπm/2`, `-iπm/2` -/
noncomputable def sgc (m : ℕ) (b : Bool) : ℂ := centre m (if b then 0 else m)

/-- the logarithm of the value `FamS(1, sgc)_i` at the vertex: `0` for the colour `false`, `-iπm/2` for the colour `true` -/
noncomputable def ctr (m : ℕ) (b : Bool) : ℂ := if b then centre m 0 else 0

/-- **THE DATA AT THE VERTEX.** `z = λ ω_i`, `λ = e^(C/κ)`, `C = -log c_i + ctr`; `p_a` the turned local forms; on both sides belt data at the same colour `b = χ.colour i`; `c_l q_l = c'_l (q'_l ∘ p_a)` on a turned sector at `z`; `c_i q_i` tends to `e^ctr` at `z` in the tube;
`Φ_a⁻¹` is the belt tube `Hb'_a (J_s)` over the open star of each facet over `J_s`, `s = bs b`. -/
structure DV {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs)
    (i : B) {r : ℕ} (P : Fin r → Set B) (s' : ∀ a, P a → P a) (R' : ∀ a, Reg (pcs cs (P a)) → Set ((P a → ℂ) → ℂ)) (Φ : ∀ a, VC (pcs cs (P a)) ≃ₜ VC (pcs cs (P a))) (z : B → ℂ) (p : ∀ a, (B → ℂ) → P a → ℂ)
    (ω : B → B →₀ ℝ) (q : B → (B → ℂ) → ℂ) (c : B → ℝ) (d : B → B → ℝ) (x : (B → ℝ) × ℂ → Reg cs) (Hb' : ∀ a, Set (ℤ × P a) → (ℤ × P a → ℂ) → Orb (pcs cs (P a))) (ω' : ∀ a, P a → P a →₀ ℝ) (q' : ∀ a, P a → (P a → ℂ) → ℂ) (c' : ∀ a, P a → ℝ) (d' : ∀ a, P a → P a → ℝ)
    (x' : ∀ a, (P a → ℝ) × ℂ → Reg (pcs cs (P a))) (C : ℂ) (t₀ : Fin r → ℝ) (p₀ : ∀ a, (B → ℂ) → P a → ℂ) : Prop where
  bd : BD cs χ st m R Hb (χ.colour i) ω q c d x
  bd' : ∀ a, BD (pcs cs (P a)) (pchi χ (P a)) (s' a) m (R' a) (Hb' a) (χ.colour i) (ω' a) (q' a) (c' a) (d' a) (x' a)
  belts' : ∀ a, IsBelts (pcs cs (P a)) (pchi χ (P a)) (s' a) m (R' a) (Hb' a)
  sees : ∀ a s y f A xl, Fct (pchi χ (P a)) (s' a) m (Joint (pchi χ (P a)) (s' a) m s ∅) y f A → Enu (pchi χ (P a)) (s' a) m (Joint (pchi χ (P a)) (s' a) m s ∅) xl → ∀ (e : Reg (pcs cs (P a))) w, FlatCo (pcs cs (P a)) (pchi χ (P a)) (s' a) m (Joint (pchi χ (P a)) (s' a) m s ∅) y A xl (Φ a e.1) w →
    (∀ l, 0 < (w l).re) → ∀ v, Lab (pchi χ (P a)) (s' a) m (Joint (pchi χ (P a)) (s' a) m s ∅) v → (∀ l, v (xl l) = w l) → Hb' a (Joint (pchi χ (P a)) (s' a) m s ∅) v = oc (pcs cs (P a)) e
  dat : Dat cs χ m i P ω q ω' q' t₀ p₀
  hp : p = fun a => turn cs χ m C (P a) (p₀ a)
  hC : C = ((-Real.log (c i) : ℝ) : ℂ) + ctr m (χ.colour i)
  hz : z = lam χ m C • cv (ω i)
  frame : ∃ k : ℝ, 0 < k ∧ ∀ᶠ y in 𝓝 z, lam χ m (-C) • y ∈ Sec M i k → y ∈ tube M ∧ ∀ a, p a y ∈ tube (F13.restrictMatrix M (P a)) ∧ ∀ l : P a, (c l.1 : ℂ) * q l.1 y = (c' a l : ℂ) * q' a l (p a y)
  val : Tendsto (fun y => (c i : ℂ) * q i y) (𝓝[tube M] z) (𝓝 (Complex.exp (ctr m (χ.colour i))))

/-- **(START 1) THE DATA EXIST** -/
def UNIT_DATA : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M), 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (m : ℕ) (hm : Odd m) (st : B → B) (hst : IsSt cs χ st),
    PTP IsStd m (Fintype.card B) → ∀ R Hb, IsBelts cs χ st m R Hb → IsStd B W M cs χ st m R Hb →
    ∀ (i : B) (r : ℕ) (P : Fin r → Set B) (hP : Comps M {i} P) (s' : ∀ a, P a → P a) (hs : ∀ a, IsSt (pcs cs (P a)) (pchi χ (P a)) (s' a)),
      ∃ R' Φ z t p, Small cs χ m st s' R' Φ ∧ Loc cs χ m R R' i z t p ∧ ∃ ω q c d x Hb' ω' q' c' d' x' C t₀ p₀, DV cs χ st m R Hb i P s' R' Φ z p ω q c d x Hb' ω' q' c' d' x' C t₀ p₀

section PfD

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B}

theorem two_of_cos {n : ℕ} (h : Real.cos (Real.pi / n) = 0) : n = 2 := by
  have p0 := Real.pi_pos
  rcases n with _ | _ | _ | n
  · simp at h
  · simp at h
  · rfl
  · exfalso
    refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' h
    · have : 0 < Real.pi / ((n + 1 + 1 + 1 : ℕ) : ℝ) := by positivity
      linarith
    · have : (2 : ℝ) < ((n + 1 + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      exact div_lt_div_of_pos_left p0 (by norm_num) this

/-- a component with one node `l`: `l` is joined to `i`, so the two colours are different -/
theorem one_col (hcol : ∀ i l : B, i ≠ l → χ.colour i = χ.colour l → Real.cos (Real.pi / M i l) = 0) (hM : IsIrreducible M) (hP : Comps M {i} P) (a : Fin r) (h1 : Fintype.card (P a) = 1) (l : P a) : χ.colour l.1 ≠ χ.colour i := by
  haveI := Fintype.card_le_one_iff_subsingleton.1 h1.le
  have hli : l.1 ≠ i := fun h => ((hP.cover i).2 ⟨a, h ▸ l.2⟩) (Finset.mem_singleton_self i)
  have hbond : M l.1 i ≠ 2 := fun h2 => by
    have hc := VEDGE.con_const hM (fun x => x = l.1) (fun x y hxy hb => by
      have key : ∀ y, y ≠ l.1 → M l.1 y = 2 := fun y hy => by
        by_cases hyi : y = i
        · rw [hyi]; exact h2
        · obtain ⟨b, hb⟩ := (hP.cover y).1 (by simpa using hyi)
          by_cases hab : a = b
          · subst hab; exact absurd (congrArg Subtype.val (Subsingleton.elim (⟨y, hb⟩ : P a) l)) hy
          · exact hP.comm a b hab _ l.2 _ hb
      by_cases hx : x = l.1
      · exact absurd (by rw [hx]; exact key y fun h => hxy (by rw [hx, h])) hb
      · by_cases hy : y = l.1
        · exact absurd (by rw [hy, M.symmetric]; exact key x hx) hb
        · simp [hx, hy]) i l.1
    exact hli (hc.mpr rfl).symm
  exact fun h => hbond (two_of_cos (hcol _ _ hli h))

/-- the point `λ ω_i` is on exactly the mirrors of the roots with the coordinate 0 at `i` -/
theorem mir_z {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {l : ℂ} (hl : l ≠ 0) (b : B →₀ ℝ) : pr M b (l • cv (ω i)) = 0 ↔ b i = 0 := by
  have h1 : F16.CoxeterMatrix.geometricForm M b (ω i) = b i := by
    rw [CLHREAL.gf_sum, Finset.sum_eq_single i (fun k _ hk => ?_) fun h => absurd (Finset.mem_univ i) h]
    · have : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (ω i) = if i = i then 1 else 0 := hω i i
      rw [this, ite_eq_left rfl, mul_one]
    · have : F16.CoxeterMatrix.geometricForm M (simpleRoot k) (ω i) = if k = i then 1 else 0 := hω i k
      rw [this, ite_eq_right hk, mul_zero]
  rw [map_smul, smul_eq_mul, mul_eq_zero, or_iff_right hl, CLHREAL.pr_cv, h1, Complex.ofReal_eq_zero]

theorem ctr_im (b : Bool) : |(ctr m b).im| = Real.pi * m / 2 ∨ (ctr m b).im = 0 := by
  cases b
  · right; simp [ctr]
  · left
    have h : (centre m 0).im = (((0 : ℕ) : ℝ) - (m : ℝ) / 2) * Real.pi := by unfold ODDPLAN.centre; rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
    have p0 := Real.pi_pos
    unfold ctr; simp only [ite_true]; rw [h, show (((0 : ℕ) : ℝ) - (m : ℝ) / 2) * Real.pi = -(Real.pi * m / 2) by push_cast; ring, abs_neg]; exact abs_of_nonneg (by positivity)

/-- the value of the edge function `q_i` at `λ ω_i` is `e^C`, as a limit in the tube -/
theorem val_z (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {q : B → (B → ℂ) → ℂ} (hq : ORTHM.IsEdgeBasism cs χ m ω q) {C : ℂ} (hC : |C.im| < Real.pi / 2 * (((m : ℝ) * χ.order + 2) / 2)) :
    Tendsto (q i) (𝓝[tube M] (lam χ m C • cv (ω i))) (𝓝 (Complex.exp C)) := by
  set κ : ℝ := ((m : ℝ) * χ.order + 2) / 2 with hκ
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  let y : ℝ → B → ℂ := fun s => VEDGE.xx ω (ω i : B → ℝ) s
  have yv : ∀ s l, pr M (simpleRoot l) (y s) = (((if l = i then 1 else 0) + s : ℝ) : ℂ) := fun s l => by
    rw [VEDGE.xx_val hω]; congr 2
    have := VEDGE.om_val (j := i) hω l
    rw [show (cv (ω i) : B → ℂ) = OBEDGE.re2c (ω i : B → ℝ) from rfl, ← VEDGE.xx_zero (ω := ω), VEDGE.xx_val hω, add_zero] at this
    split_ifs at this ⊢ <;> exact_mod_cast this
  have yt : ∀ s : ℝ, 0 < s → ∀ w : ℂ, |w.im| < Real.pi / 2 → Complex.exp w • y s ∈ tube M := fun s hs w hw l => by
    rw [map_smul, smul_eq_mul, yv, Complex.re_mul_ofReal, Complex.exp_re]
    refine mul_pos (mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨(abs_lt.1 hw).1, (abs_lt.1 hw).2⟩)) ?_
    split_ifs <;> linarith
  have e1 : ∀ s : ℝ, 0 < s → q i (lam χ m C • y s) = Complex.exp C * q i (y s) := fun s hs => by
    refine VROT.hom_arc (cs := cs) (χ := χ) (m := m) (fun z hz => (hq.1 i).1 z hz) fun t ht => yt s hs _ ?_
    have e : (((m : ℂ) * (χ.order : ℂ) + 2) / 2) = ((κ : ℝ) : ℂ) := by rw [hκ]; push_cast; ring
    refine (VROT.ang e hκ0 ht).trans_lt ?_
    rw [div_lt_iff₀ hκ0]; exact hC
  have y0 : Tendsto y (𝓝[>] 0) (𝓝 (cv (ω i))) := by
    have := (VEDGE.xx_cont (ω := ω) (ω i : B → ℝ)).tendsto 0
    rw [VEDGE.xx_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have ycl : cv (ω i) ∈ closure (tube M) := mem_closure_of_tendsto y0 (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have := yt s hs 0 (by simp; positivity)
    simpa using this)
  have y1 : Tendsto (fun s => lam χ m C • y s) (𝓝[>] 0) (𝓝 (lam χ m C • cv (ω i))) := y0.const_smul _
  have ylt : ∀ s : ℝ, 0 < s → lam χ m C • y s ∈ tube M := fun s hs => by
    have e : (((m : ℂ) * (χ.order : ℂ) + 2) / 2) = ((κ : ℝ) : ℂ) := by rw [hκ]; push_cast; ring
    refine yt s hs (C / _) ?_
    rw [e, Complex.div_ofReal_im, abs_div, abs_of_pos hκ0, div_lt_iff₀ hκ0]; exact hC
  have zcl : lam χ m C • cv (ω i) ∈ closure (tube M) := mem_closure_of_tendsto y1 (by filter_upwards [self_mem_nhdsWithin] with s hs using ylt s hs)
  have c1 : Tendsto (q i) (𝓝[tube M] (lam χ m C • cv (ω i))) (𝓝 (q i (lam χ m C • cv (ω i)))) := ((hq.1 i).2 _ zcl).mono_left (nhdsWithin_mono _ subset_closure)
  have c2 : Tendsto (q i) (𝓝[tube M] (cv (ω i))) (𝓝 1) := by
    have := ((hq.1 i).2 _ ycl).mono_left (nhdsWithin_mono _ subset_closure)
    rwa [hq.2 i i, ite_eq_left rfl] at this
  have c3 : Tendsto (fun s => q i (lam χ m C • y s)) (𝓝[>] 0) (𝓝 (Complex.exp C * 1)) := by
    refine Tendsto.congr' ?_ ((c2.comp (tendsto_nhdsWithin_iff.2 ⟨y0, ?_⟩)).const_mul _)
    · filter_upwards [self_mem_nhdsWithin] with s hs using (e1 s hs).symm
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have := yt s hs 0 (by simp; positivity)
      simpa using this
  have c4 := c1.comp (tendsto_nhdsWithin_iff.2 ⟨y1, by filter_upwards [self_mem_nhdsWithin] with s hs using ylt s hs⟩)
  have := tendsto_nhds_unique c4 c3
  rw [mul_one] at this; rwa [this] at c1

theorem unitProof_DATA : UNIT_DATA := by
  intro B W _ _ M _ _ cs hM hB χ m hm st hst IH R Hb H hX i r P hP s' hs
  have hm1 : 1 ≤ m := hm.pos
  have hcard : ∀ a, Fintype.card (P a) < Fintype.card B := fun a => by
    have hi : i ∉ P a := fun h => ((hP.cover i).2 ⟨a, h⟩) (Finset.mem_singleton_self i)
    exact Fintype.card_subtype_lt (p := fun x => x ∈ P a) hi
  choose R' Hb' Φ₀ pk using fun a => IH _ _ _ (pcs cs (P a)) (hP.irr a) (hcard a) (pchi χ (P a)) (s' a) (hs a)
  choose Φ hΦ hhol using fun a => (pk a).ext
  have hS : Small cs χ m st s' R' Φ := ⟨fun a => (pk a).belts.real, hhol, fun a e C y f A x h1 h2 h3 => by
    simp only [hΦ a] at h3
    obtain ⟨g, g1, g2, g3⟩ := (pk a).perR e C y f A x h1 h2 h3
    refine ⟨g, g1, g2, ?_⟩
    filter_upwards [g3] with e' h w hw
    rw [hΦ a] at hw; exact h w hw⟩
  obtain ⟨ω, q, c, d, x, D⟩ := bd_ex hM hst hm H hX (χ.colour i) fun h1 h2 => by omega
  have hcol : ∀ k l : B, k ≠ l → χ.colour k = χ.colour l → Real.cos (Real.pi / M k l) = 0 := fun k l hkl hc' => by
    have h1 := D.num k l hkl
    rw [D.turn.col k l hc', mul_zero, mul_zero] at h1
    have h2 := (mul_eq_zero.1 h1.symm).resolve_right (D.pos k).ne'
    linarith
  choose ω' q' c' d' x' D' using fun a => bd_ex (hP.irr a) (hs a) hm (pk a).belts (pk a).extra (χ.colour i) fun h1 h2 l => by
    have h3 : χ.colour l.1 ≠ χ.colour i := one_col hcol hM hP a h2 l
    rw [h1] at h3
    show χ.colour l.1 = false
    simpa using h3
  have hz : ∀ b ∈ RR cs, pr M b (cv (ω i)) = 0 ↔ ∀ j ∈ ({i} : Finset B), b j = 0 := fun b _ => by
    have := mir_z (i := i) D.wt (one_ne_zero (α := ℂ)) b
    rw [one_smul] at this; rw [this]; simp
  obtain ⟨p₁, hp₁⟩ := CXV.form_ex cs m hM χ hm1 hP hz
  have T : VEDGE.Dat cs χ m i P ω q ω' q' (fun _ => 1) p₁ := ⟨hM, hm1, hP, D.wt, D.edge, fun a => (D' a).wt, fun a => (D' a).edge, fun a => VEDGE.of_form hm1 (hp₁ a)⟩
  have hep : NUMM.ep m ≠ 0 := by unfold NUMM.ep; exact pow_ne_zero _ (by norm_num)
  obtain ⟨θ, t1, T', t3⟩ := VROT.s3one_rot VEDGE.unitProof_S3ONE B W M cs χ m i r P ω q ω' q' _ p₁ T d d' D.turn (fun a => (D' a).turn) c c' (NUMM.ep m) hep D.pos (fun a => (D' a).pos) D.num fun a k l h => (D' a).num k l h
  set C : ℂ := ((-Real.log (c i) : ℝ) : ℂ) + ctr m (χ.colour i) with hC
  have hCi : |C.im| = Real.pi * m / 2 ∨ C.im = 0 := by rw [hC, Complex.add_im, Complex.ofReal_im, zero_add]; exact ctr_im _
  obtain ⟨-, g2, -⟩ := VROT.unitProof_ROT3 B W M cs χ m i r P ω q ω' q' _ _ T'
  have hu : ∀ j, uS χ m j ≠ 0 := fun j => by unfold ODDPLAN.uS; split_ifs; exacts [pow_ne_zero _ Complex.I_ne_zero, one_ne_zero]
  have hS4 := VROT.s4_rot VEDGE.unitProof_S4 B W M cs χ m i r P ω q ω' q' _ _ T' (uS χ m) hu R H.real D.span R' (fun a => (pk a).belts.real) (fun a => (D' a).span) C
  refine ⟨R', Φ, lam χ m C • cv (ω i), _, fun a => turn cs χ m C (P a) fun x => (θ a : ℂ) • p₁ a x, hS, ⟨fun b _ => mir_z D.wt (VROT.lam_ne C) b, fun a => VROT.unitProof_ROTL _ _ M cs χ m (P a) _ _ _ (T'.loc a) C, ?_⟩,
    ω, q, c, d, x, Hb', ω', q', c', d', x', C, _, _, D, D', fun a => (pk a).belts, ?_, T', rfl, rfl, rfl, t3 C hCi, ?_⟩
  · filter_upwards [hS4] with y hy e he a e' he' f hf
    obtain ⟨e₁, k1, -, k3, -⟩ := hy e he
    have : e₁ a = e' := Subtype.ext ((vcH (pcs cs (P a))).injective ((k1 a).trans he'.symm))
    exact k3 a f (this ▸ hf)
  · intro a s y f A xl h1 h2 e w h3
    rw [hΦ a] at h3
    exact (pk a).sees s y f A xl h1 h2 e w h3
  · have h1 := (val_z (i := i) hM D.wt D.edge (C := C) (by rcases hCi with h | h <;> rw [h]; exacts [g2, by rw [abs_zero]; positivity])).const_mul (c i : ℂ)
    convert h1 using 2
    rw [hC, Complex.exp_add, ← mul_assoc, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Real.exp_neg, Real.exp_log (D.pos i), mul_inv_cancel₀ (D.pos i).ne', Complex.ofReal_one, one_mul]

end PfD

end RSTART

end

section

open Topology Filter

namespace RSTART

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open HREALM (IsRealFormm)

open CLSOL (RR)

open PERC (Joint jp)

open TUBE (Lab Vx)

open HOLM (FlatCo)

open OBEDGE (tube)

open VEDGE (Dat Sec)

open VROT (lam turn S4At IsLocC)

open ODDPLAN VTX REGKSEAM

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- the bound of the sectors: `tan` of the angle in the middle of `πm/(2(m+1))` and `π/2` -/
noncomputable def KK (m : ℕ) : ℝ := Real.tan ((2 * (m : ℝ) + 1) * Real.pi / (4 * ((m : ℝ) + 1)))

/-- the closed sector `|Im α_j| ≤ K Re α_j`, `0 < Re α_j`, for ALL simple roots -/
def SecA {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (K : ℝ) : Set (B → ℂ) := {y | ∀ j, 0 < (pr M (simpleRoot j) y).re ∧ |(pr M (simpleRoot j) y).im| ≤ K * (pr M (simpleRoot j) y).re}

section Good

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- `κ = (m h + 2)/2` -/
noncomputable def kap {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) : ℝ := ((m : ℝ) * χ.order + 2) / 2

/-- `v` is GOOD for the angle `φ`: `v > 0`, and the vertical segment `x(v, s σ)`, `0 ≤ s ≤ 1`, `σ = sgc m b`, of the base lift stays in the sector `SecA (KK m)` of the chamber tube, also after the turn by `e^(iφ)`, with the values `c_j q_j = FamS(v, s σ)_j` -/
def Good (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (b : Bool) (φ : ℝ) (q : B → (B → ℂ) → ℂ) (c : B → ℝ) (x : (B → ℝ) × ℂ → Reg cs) (v : B → ℝ) : Prop :=
  v ∈ Orth B ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, vc cs (x (v, (s : ℂ) * sgc m b)).1 ∈ SecA M (KK m) ∧ Complex.exp ((φ : ℂ) * Complex.I) • vc cs (x (v, (s : ℂ) * sgc m b)).1 ∈ SecA M (KK m) ∧
    ∀ j, (c j : ℂ) * q j (vc cs (x (v, (s : ℂ) * sgc m b)).1) = FamS χ (v, (s : ℂ) * sgc m b) j

end Good

/-- **(END) THE BASE LIFT NEAR AN END LIES IN THE SECTOR.** One irreducible group, rank one permitted, `m` odd. For each colour `col` and given values `v₁ > 0` at the nodes of the other colour there is `r > 0`: at each `v₀` with these values and `0 ≤ v₀ j < r` at the nodes of the colour `col`, the points `v > 0` near `v₀` are good for each angle `φ` with
`0 ≤ φ ≤ πm/(2κ)` (`b = true`), for `φ = 0` (`b = false`), and `x(v, σ)` tends to a point `y₀` for `v → v₀`; `y₀` is on the mirror of the simple root `j` if `v₀ j = 0`, and `Re (α_j, y₀) > 0` if `v₀ j > 0`. -/
def UNIT_END : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), Odd m → ∀ (st : B → B), IsSt cs χ st → ∀ R Hb (b : Bool) ω q c d x, IsRealFormm cs χ m R → BD cs χ st m R Hb b ω q c d x →
    ∀ (col : Bool), ∀ v₁ ∈ Orth B, ∃ r : ℝ, 0 < r ∧ ∀ v₀ : B → ℝ, (∀ j, χ.colour j ≠ col → v₀ j = v₁ j) → (∀ j, χ.colour j = col → 0 ≤ v₀ j ∧ v₀ j < r) →
      (∀ᶠ v in 𝓝[Orth B] v₀, ∀ φ : ℝ, 0 ≤ φ → φ ≤ (if b then Real.pi * m / 2 / kap χ m else 0) → Good cs χ m b φ q c x v) ∧
        ∃ y₀ : B → ℂ, Tendsto (fun v => vc cs (x (v, sgc m b)).1) (𝓝[Orth B] v₀) (𝓝 y₀) ∧ ∀ j, (v₀ j = 0 → pr M (simpleRoot j) y₀ = 0) ∧ (0 < v₀ j → 0 < (pr M (simpleRoot j) y₀).re)

section Hub

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- **THE HUB**: facets `A' a` over the belt cluster `J_s` of `W_a`, `s = bs b`, such that for ALL `v > 0` the point `Φ_a(x'_a(v, σ))` has the flat coordinates `v` at `A' a`; and the facet `A` of `W` at `v_i` that belongs to them. It is over `J_s` of `W`, `ω_i` is its vector at `va χ i` -/
structure HUB (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (i : B) {r : ℕ} (P : Fin r → Set B) (s' : ∀ a, P a → P a) (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ) (Φ : ∀ a, VC (pcs cs (P a)) ≃ₜ VC (pcs cs (P a)))
    (x' : ∀ a, (P a → ℝ) × ℂ → Reg (pcs cs (P a))) (y' : ∀ a, ℤ × P a → P a →₀ ℝ) (f' : ∀ a, ℤ → F13.parabolic cs (P a)) (A' : ∀ a, Set (Set ((ℤ × P a) × (P a →₀ ℝ)))) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (xl : B → ℤ × B) (j : B) : Prop where
  fct' : ∀ a, Fct (pchi χ (P a)) (s' a) m (Joint (pchi χ (P a)) (s' a) m (bs (χ.colour i)) ∅) (y' a) (f' a) (A' a)
  flat : ∀ a, ∀ v ∈ Orth (P a), FlatCo (pcs cs (P a)) (pchi χ (P a)) (s' a) m (Joint (pchi χ (P a)) (s' a) m (bs (χ.colour i)) ∅) (y' a) (A' a) (jp (pchi χ (P a)) (bs (χ.colour i)) ∅) (Φ a (x' a (v, sgc m (χ.colour i))).1) fun l => (v l : ℂ)
  star : (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) = Star χ st m i κ τ 1 A'
  fct : Fct χ st m (Joint χ st m (bs (χ.colour i)) ∅) y f A
  enu : Enu χ st m (Joint χ st m (bs (χ.colour i)) ∅) xl
  vec : y (va χ i) = TWM.fundW M i
  plc : xl j = va χ i

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c}

variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

variable (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ)

/-- the flat coordinate of `v_i` on the tube of `W`: `g₀ = c_i q_i / FamS(1, σ)_i`; it is in `R` and it tends to `1` at `z` -/
noncomputable def g0 (m : ℕ) (b : Bool) (ci : ℝ) (qi : (B → ℂ) → ℂ) (y : B → ℂ) : ℂ := Complex.exp (-ctr m b) * ((ci : ℂ) * qi y)

/-- the angle between the root forms of `W_a` at `u_a` and of `W` at `ξ(u)`: `πm/2 (1/κ_a - 1/κ)` at the colour `true`, `0` at the colour `false` -/
noncomputable def ang (χ : Bicolouring cs) (m : ℕ) (i : B) (K : Set B) : ℝ := if χ.colour i then Real.pi * m / 2 * (1 / kap (pchi χ K) m - 1 / kap χ m) else 0

/-- the point `(x'_a(v_a, s σ))_a` of `U` -/
noncomputable def UU (m : ℕ) (b : Bool) (x' : ∀ a, (P a → ℝ) × ℂ → Reg (pcs cs (P a))) (v : ∀ a, P a → ℝ) (s : ℝ) : US P := fun a => vc (pcs cs (P a)) (x' a (v a, (s : ℂ) * sgc m b)).1

/-- **THE FORMULA OF THE START VALUE.** There is one neighbourhood `O` of `0`: for each family `v` of good points with the whole vertical segment in `O`, at its end `u = (x'_a(v_a, σ))`: `h₀ + i t_A(Φ) = g₀ ∘ ξ` near `u`, with ONE facet `A` and one function `g₀` -/
def IsG0 (Φ : ∀ a, VC (pcs cs (P a)) ≃ₜ VC (pcs cs (P a))) (ξ : US P → B → ℂ) (q : B → (B → ℂ) → ℂ) (c : B → ℝ) (q' : ∀ a, P a → (P a → ℂ) → ℂ) (c' : ∀ a, P a → ℝ) (x' : ∀ a, (P a → ℝ) × ℂ → Reg (pcs cs (P a))) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (h₀ : US P → ℂ) : Prop :=
  ∃ O ∈ 𝓝 (0 : US P), ∀ v : ∀ a, P a → ℝ, (∀ a, Good (pcs cs (P a)) (pchi χ (P a)) m (χ.colour i) (ang χ m i (P a)) (q' a) (c' a) (x' a) (v a)) → (∀ s ∈ Set.Icc (0 : ℝ) 1, UU m (χ.colour i) x' v s ∈ O) →
    ∀ᶠ u' in 𝓝 (UU m (χ.colour i) x' v 1), h₀ u' + Complex.I * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u') = g0 m (χ.colour i) (c i) (q i) (ξ u')

end Hub

/-- the hypotheses of the parts below: `VTX.UNIT_REGK` and the data -/
def Under (X : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B) (hst : IsSt cs χ st) (R : Reg cs → Set ((B → ℂ) → ℂ)) (Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs)
    (i : B) (r : ℕ) (P : Fin r → Set B) (hP : Comps M {i} P) (s' : ∀ a, P a → P a) (hs : ∀ a, IsSt (pcs cs (P a)) (pchi χ (P a)) (s' a)) (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ) (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)
    (R' : ∀ a, Reg (pcs cs (P a)) → Set ((P a → ℂ) → ℂ)) (Φ : ∀ a, VC (pcs cs (P a)) ≃ₜ VC (pcs cs (P a))) (z : B → ℂ) (p : ∀ a, (B → ℂ) → P a → ℂ) (q : B → (B → ℂ) → ℂ) (c : B → ℝ) (q' : ∀ a, P a → (P a → ℂ) → ℂ) (c' : ∀ a, P a → ℝ) (x' : ∀ a, (P a → ℝ) × ℂ → Reg (pcs cs (P a))), Prop) : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M), 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (m : ℕ) (hm : Odd m) (hm2 : 2 ≤ m) (st : B → B) (hst : IsSt cs χ st) R Hb, IsBelts cs χ st m R Hb →
    ∀ (i : B) (r : ℕ) (P : Fin r → Set B) (hP : Comps M {i} P) (s' : ∀ a, P a → P a) (hs : ∀ a, IsSt (pcs cs (P a)) (pchi χ (P a)) (s' a)) κ τ, LINKM.LABELS cs χ st m i P s' κ τ → LINKM.CLUSTERS cs χ st m i P s' κ → ∀ (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ),
    ∀ R' Φ z t p, Small cs χ m st s' R' Φ → Loc cs χ m R R' i z t p → ∀ ω q c d x Hb' ω' q' c' d' x' C t₀ p₀, DV cs χ st m R Hb i P s' R' Φ z p ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ →
      X B W M cs hM χ m hm2 st hst R Hb i r P hP s' hs κ τ hF hW R' Φ z p q c q' c' x'

/-- **(HUB) THE FACET** -/
def UNIT_HUB : Prop := Under fun B W _ _ M _ _ cs hM χ m hm2 st hst R Hb i r P hP s' hs κ τ hF hW R' Φ z p q c q' c' x' => ∃ y' f' A' y f A xl j, HUB cs χ st m i P s' κ τ Φ x' y' f' A' y f A xl j

/-- **(SECT) THE START SECTION** on the tube near `0`, with its formula -/
def UNIT_SECT : Prop := Under fun B W _ _ M _ _ cs hM χ m hm2 st hst R Hb i r P hP s' hs κ τ hF hW R' Φ z p q c q' c' x' => ∀ y' f' A' y f A xl j, HUB cs χ st m i P s' κ τ Φ x' y' f' A' y f A xl j → ∀ ξ, IsSec cs z p ξ →
  ∃ h₀ : US P → ℂ, (∀ᶠ u in 𝓝 (0 : US P), u ∈ TU M P → Sc hM χ hm2 hst hP hs κ τ R Φ ξ u h₀) ∧ IsG0 hM χ hm2 hst hP hs κ τ Φ ξ q c q' c' x' A h₀

/-- **(WALL) THE WALLS OF THE START SECTION** -/
def UNIT_WALL : Prop := Under fun B W _ _ M _ _ cs hM χ m hm2 st hst R Hb i r P hP s' hs κ τ hF hW R' Φ z p q c q' c' x' => ∀ y' f' A' y f A xl j, HUB cs χ st m i P s' κ τ Φ x' y' f' A' y f A xl j → ∀ ξ, IsSec cs z p ξ →
  ∀ h₀ : US P → ℂ, (∀ᶠ u in 𝓝 (0 : US P), u ∈ TU M P → Sc hM χ hm2 hst hP hs κ τ R Φ ξ u h₀) → IsG0 hM χ hm2 hst hP hs κ τ Φ ξ q c q' c' x' A h₀ → ∀ a l, WallU hM χ hm2 hst hP hs κ τ R Φ ξ h₀ a l

/-- **(SEED) THE VALUE AT THE VERTEX AND THE SEED** -/
def UNIT_SEED : Prop := Under fun B W _ _ M _ _ cs hM χ m hm2 st hst R Hb i r P hP s' hs κ τ hF hW R' Φ z p q c q' c' x' => ∀ y' f' A' y f A xl j, HUB cs χ st m i P s' κ τ Φ x' y' f' A' y f A xl j → ∀ ξ, IsSec cs z p ξ →
  ∀ k : US P → ℂ, IsG0 hM χ hm2 hst hP hs κ τ Φ ξ q c q' c' x' A k → NormK (cs := cs) k ∧ SeedK hM χ hm2 hst hP hs κ τ hF hW R Hb p Φ ξ k (bs (χ.colour i))

/-- **THE JOIN**: `START` from the parts -/
theorem start_of (h1 : UNIT_HUB) (h2 : UNIT_SECT) (h3 : UNIT_WALL) (h4 : UNIT_SEED) : UNIT_START := by
  intro B W _ _ M _ _ cs hM hB χ m hm hm2 st hst IH R Hb H hX i r P hP s' hs κ τ hL hC hF hW
  obtain ⟨R', Φ, z, t, p, hS, hLo, ω, q, c, d, x, Hb', ω', q', c', d', x', C, t₀, p₀, D⟩ := unitProof_DATA B W M cs hM hB χ m hm st hst IH R Hb H hX i r P hP s' hs
  refine ⟨R', Φ, z, t, p, hS, hLo, fun ξ hξ => ?_⟩
  obtain ⟨y', f', A', y, f, A, xl, j, U⟩ := h1 B W M cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D
  obtain ⟨h₀, a1, a2⟩ := h2 B W M cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D y' f' A' y f A xl j U ξ hξ
  refine ⟨h₀, a1, h3 B W M cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D y' f' A' y f A xl j U ξ hξ h₀ a1 a2, fun k hk => ?_⟩
  have hk0 : IsG0 hM χ hm2 hst hP hs κ τ Φ ξ q c q' c' x' A k := by
    obtain ⟨O, hO, h⟩ := a2
    have oT : IsOpen (TU M P) := by
      have : TU M P = ⋂ a, ⋂ b : P a, {u : US P | 0 < (CLFOLDOPP.pr (F13.restrictMatrix M (P a)) (simpleRoot b) (u a)).re} := by ext u; simp [TU]
      rw [this]
      exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => isOpen_lt continuous_const (Complex.continuous_re.comp ((CLFOLDOPP.pr (F13.restrictMatrix M (P a)) (simpleRoot b)).continuous.comp (continuous_apply a)))
    obtain ⟨O', hO', o', z'⟩ := mem_nhds_iff.1 hk
    refine ⟨O ∩ O', inter_mem hO (o'.mem_nhds z'), fun v hv he => ?_⟩
    have h1 := he 1 ⟨zero_le_one, le_rfl⟩
    have huT : UU m (χ.colour i) x' v 1 ∈ TU M P := fun a l => (((hv a).2 1 ⟨zero_le_one, le_rfl⟩).1 l).1
    filter_upwards [h v hv fun s hs => (he s hs).1, o'.mem_nhds h1.2, oT.mem_nhds huT] with u' b1 b2 b3
    rw [hO' b2 b3]; exact b1
  obtain ⟨n1, n2⟩ := h4 B W M cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D y' f' A' y f A xl j U ξ hξ k hk0
  refine ⟨n1, bs (χ.colour i), Or.inl ?_, n2⟩
  unfold bs LINKM.va; split_ifs <;> rfl

end RSTART

end

section

open Topology Filter

namespace RSTART

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk sgv)

open VIII11M FLATCHARTS

open LINKM (Star ph pm FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open PERC (Joint jp)

open TUBE (Lab Vx)

open HOLM (FlatCo)

open ODDPLAN VTX REGKSEAM

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

section One

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}

theorem orth_open : IsOpen (Orth B) := by
  have : Orth B = ⋂ j, {v : B → ℝ | 0 < v j} := by ext v; simp [ODDPLAN.Orth]
  rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)

theorem orth_conv : Convex ℝ (Orth B) := fun a ha b hb s t hs ht hst j => by
  show 0 < s * a j + t * b j
  rcases hs.eq_or_lt with h0 | h0
  · have : t = 1 := by linarith
    rw [← h0, this]; have := hb j; simpa using this
  · exact add_pos_of_pos_of_nonneg (mul_pos h0 (ha j)) (mul_nonneg ht (hb j).le)

/-- two continuous families in the regular part with the same orbits differ by ONE group element -/
theorem one_g (hM : IsIrreducible M) (χ : Bicolouring cs) {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) (hne : S.Nonempty) {a b : X → Reg cs} (ha : ContinuousOn a S) (hb : ContinuousOn b S) (h : ∀ v ∈ S, oc cs (a v) = oc cs (b v)) :
    ∃ g : W, ∀ v ∈ S, b v = g • a v := by
  haveI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  have h1 : ∀ v : S, ∃ g : W, b v = g • a v := fun v => by
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact (h v v.2).symm)
    exact ⟨g, hg.symm⟩
  choose g hg using h1
  have a' : Continuous fun v : S => a v := continuousOn_iff_continuous_restrict.1 ha
  have b' : Continuous fun v : S => b v := continuousOn_iff_continuous_restrict.1 hb
  have hcl : ∀ w : W, IsClosed {v : S | g v = w} := fun w => by
    have : {v : S | g v = w} = {v : S | b v = w • a v} := by
      ext v; constructor
      · intro h; rw [← (show g v = w from h)]; exact hg v
      · intro h
        have h2 : (w⁻¹ * g v) • a v = a v := by rw [mul_smul, ← hg v, show b v = w • a v from h, inv_smul_smul]
        have := LIFTM.reg_free hM χ h2
        exact (inv_mul_eq_one.1 this).symm
    rw [this]; exact isClosed_eq b' (a'.const_smul w)
  have hop : ∀ w : W, IsOpen {v : S | g v = w} := fun w => by
    have : {v : S | g v = w} = (⋃ w' ∈ {w' : W | w' ≠ w}, {v : S | g v = w'})ᶜ := by ext v; simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]; exact ⟨fun h w' hw' e => hw' (e.symm.trans h), fun h => by_contra fun e => h _ e rfl⟩
    rw [this]; exact (Set.Finite.isClosed_biUnion (Set.toFinite _) fun w' _ => hcl w').isOpen_compl
  obtain ⟨v₀, hv₀⟩ := hne
  have : {v : S | g v = g ⟨v₀, hv₀⟩} = Set.univ := IsClopen.eq_univ ⟨hcl _, hop _⟩ ⟨⟨v₀, hv₀⟩, rfl⟩
  exact ⟨g ⟨v₀, hv₀⟩, fun v hv => by have h2 : g ⟨v, hv⟩ = g ⟨v₀, hv₀⟩ := by { have : (⟨v, hv⟩ : S) ∈ {v : S | g v = g ⟨v₀, hv₀⟩} := by { rw [this]; trivial }; exact this }
                                     rw [← h2]; exact hg ⟨v, hv⟩⟩

/-- **THE FACET OF ONE COMPONENT** -/
theorem comp_flat (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : IsSt cs χ st) (s : ℤ) {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {Φ : VC cs ≃ₜ VC cs} (inv : ∀ (g : W) e, Φ (g • e) = g • Φ e) {x : (B → ℝ) → Reg cs} (hc : ContinuousOn x (Orth B))
    (anc : ∀ v ∈ Orth B, ∀ w, Lab χ st m (Joint χ st m s ∅) w → (∀ j, w (jp χ s ∅ j) = v j) → Hb (Joint χ st m s ∅) w = oc cs (x v))
    (sees : ∀ y f A xl, Fct χ st m (Joint χ st m s ∅) y f A → Enu χ st m (Joint χ st m s ∅) xl → ∀ (e : Reg cs) w, FlatCo cs χ st m (Joint χ st m s ∅) y A xl (Φ e.1) w → (∀ l, 0 < (w l).re) → ∀ v, Lab χ st m (Joint χ st m s ∅) v → (∀ l, v (xl l) = w l) → Hb (Joint χ st m s ∅) v = oc cs e) :
    ∃ y f A, Fct χ st m (Joint χ st m s ∅) y f A ∧ ∀ v ∈ Orth B, FlatCo cs χ st m (Joint χ st m s ∅) y A (jp χ s ∅) (Φ (x v).1) fun l => (v l : ℂ) := by
  classical
  have hm : 1 ≤ m := by omega
  have hC := PERC.joint_cl hM χ hm hst s ∅
  have hE := ODDEND.jp_enu hM χ hm hst s ∅
  obtain ⟨y, f, hA0, -⟩ := fct_ex hM χ hm hst hC 1 0
  obtain ⟨A, hAe⟩ : ∃ A : Finset (Set ((ℤ × B) × (B →₀ ℝ))), (A : Set _) = fac χ st m (Joint χ st m s ∅) 1 0 := ⟨(A_fin hM χ hst hA0).toFinset, by simp⟩
  rw [← hAe] at hA0
  have hF : A ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ hm hst).2 (fct_mem χ hM hm hst hA0)
  let pt : (B → ℝ) → VC cs := fun v => toVC cs (VBELT.pA hM χ hm2 hst hF y (jp χ s ∅) fun l => (v l : ℂ))
  have pc : Continuous pt := (VBELT.tpA_cont hM χ hm2 hst hF y (jp χ s ∅)).comp (by fun_prop : Continuous fun v : B → ℝ => fun l => (v l : ℂ))
  have pf : ∀ v ∈ Orth B, FlatCo cs χ st m (Joint χ st m s ∅) y (A : Set _) (jp χ s ∅) (pt v) fun l => (v l : ℂ) := fun v hv => VBELT.pA_flat hM χ hm2 hst hF hA0 hE fun l => by simpa using (hv l).le
  have pr : ∀ v ∈ Orth B, pt v ∈ Reg cs := fun v hv => by
    obtain ⟨D, h1, h2, h3⟩ := VBELT.pA_at hM χ hm2 hst hF hA0 hE (w := fun l => (v l : ℂ)) fun l => by simpa using (hv l).le
    rw [GLUEM.reg_iff, LinearEquiv.symm_apply_apply]
    refine off_int hM χ hm2 hst ((mem_Fs hM χ hm hst).1 hF) fun a ha => ?_
    obtain ⟨l, rfl⟩ := VBELT.vt_sur hM χ hst hA0 hE ha
    refine lt_of_lt_of_eq ?_ (h2 l).symm
    simpa using hv l
  have ir : ∀ e, e ∈ Reg cs → Φ.symm e ∈ Reg cs := fun e he t ht h => he t ht (by
    have := congrArg Φ h; rwa [inv, Φ.apply_symm_apply] at this)
  let e₁ : (B → ℝ) → Reg cs := fun v => if h : pt v ∈ Reg cs then ⟨Φ.symm (pt v), ir _ h⟩ else x v
  have e1 : ∀ v ∈ Orth B, (e₁ v).1 = Φ.symm (pt v) := fun v hv => by simp only [e₁, dif_pos (pr v hv)]
  have ec : ContinuousOn e₁ (Orth B) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact (Φ.symm.continuous.comp pc).continuousOn.congr fun v hv => e1 v hv
  obtain ⟨g, hg⟩ := one_g hM χ (S := Orth B) orth_conv.isPreconnected ⟨fun _ => 1, fun _ => one_pos⟩ ec hc fun v hv => by
    obtain ⟨w, w1, w2, -⟩ := LIFTM.lab_of hM χ hst hC hE fun l => (v l : ℂ)
    rw [← anc v hv w w1 w2]
    refine (sees y f A (jp χ s ∅) hA0 hE (e₁ v) (fun l => (v l : ℂ)) ?_ (fun l => by simpa using hv l) w w1 w2).symm
    rw [e1 v hv, Φ.apply_symm_apply]; exact pf v hv
  have key : ∀ v ∈ Orth B, Φ (x v).1 = g • pt v := fun v hv => by
    rw [hg v hv, show (g • e₁ v).1 = g • (e₁ v).1 from rfl, inv, e1 v hv, Φ.apply_symm_apply]
  have hA1 := FLATCHARTS.fct_W χ g hA0
  refine ⟨_, _, _, hA1, fun v hv => ?_⟩
  have h1 := (flat5 hM χ hm2 hst).1 g
  obtain ⟨D, a1, a2, a3⟩ := VBELT.pA_at hM χ hm2 hst hF hA0 hE (w := fun l => (v l : ℂ)) fun l => by simpa using (hv l).le
  have hz : VBELT.pA hM χ hm2 hst hF y (jp χ s ∅) (fun l => (v l : ℂ)) ∈ Stc χ st m A := by rw [Stc_eq hM χ hm2 hst]; exact ⟨D, a1⟩
  obtain ⟨b1, b2⟩ := h1 _ A hz
  have hi : ((img (Wa cs g) A : Finset _) : Set (Set ((ℤ × B) × (B →₀ ℝ)))) = Wa cs g '' (A : Set _) := by rw [img_eq, Finset.coe_image]
  rw [← hi] at hA1 ⊢
  have h2 := VBELT.flatCo hM χ hm2 hst hA1 hE b1
  have h3 : toVC cs (FUSSRAY.wL cs g (VBELT.pA hM χ hm2 hst hF y (jp χ s ∅) fun l => (v l : ℂ))) = Φ (x v).1 := by
    rw [key v hv]
    apply (toVC cs).symm.injective
    rw [GLUEM.symm_smul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  rw [h3] at h2
  convert h2 using 1
  funext l
  have h4 := b2 _ (VBELT.vt_mem χ hA0 hE l)
  have h5 : cl χ st m (jp χ s ∅ l) (F16.CoxeterSystem.geometricRepresentation cs g (y (jp χ s ∅ l))) = Wa cs g (VBELT.vt χ st m y (jp χ s ∅) l) := (Wa_cl χ g _ _).symm
  rw [h5, h4, VBELT.QU_at hM χ hm2 hst, a2 l, a3 l]; simp

end One

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}

theorem joint_pg (s : ℤ) : Joint χ st m s ∅ = LINKM.Pg χ st m s 0 := by
  ext a; constructor
  · rintro ⟨y, h1, h2, h3⟩
    refine ⟨y, h1, ?_, h3⟩
    rcases h2 with h2 | ⟨h2, -⟩ | ⟨-, h2⟩
    · exact Or.inr (by simpa using h2)
    · exact Or.inl h2
    · exact h2.elim
  · rintro ⟨y, h1, h2, h3⟩
    refine ⟨y, h1, ?_, h3⟩
    rcases h2 with h2 | h2
    · exact Or.inr (Or.inl ⟨h2, fun h => h⟩)
    · exact Or.inl (by simpa using h2)

/-- the class of a place and a vector contains them -/
theorem cl_self (hM : IsIrreducible M) (χ : Bicolouring cs) (hst : IsSt cs χ st) (a : ℤ × B) (v : B →₀ ℝ) : (a, v) ∈ cl χ st m a v := by
  have h := (cl_iff hM χ hst (m := m) (x := a) (x' := a) (y := v) (y' := v)).1 rfl
  obtain ⟨k, h1, h2⟩ := h
  exact ⟨k, Prod.ext h1 h2⟩

theorem cl_sl {a a' : ℤ × B} {v v' : B →₀ ℝ} (h : (a', v') ∈ cl χ st m a v) : ∃ k : ℤ, a' = shk χ st m k a ∧ v' = sgv ((m : ℤ) * k) v := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, congrArg Prod.fst hk, congrArg Prod.snd hk⟩

theorem jp_f (b : Bool) {j : B} (hj : χ.colour j = false) : jp χ (bs b) ∅ j = (0, j) := by
  unfold PERC.jp bs; rw [hj]; cases b <;> simp

theorem jp_t (b : Bool) {j : B} (hj : χ.colour j = true) : jp χ (bs b) ∅ j = (if b then -1 else 1, j) := by
  unfold PERC.jp bs; rw [hj]; cases b <;> simp

theorem unitProof_HUB : UNIT_HUB := by
  intro B W _ _ M _ _ cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D
  have hm1 : 1 ≤ m := hm.pos
  have hs1 : (if χ.colour i then (-1 : ℤ) else 0) = bs (χ.colour i) := rfl
  have hva : va χ i = (bs (χ.colour i), i) := by unfold LINKM.va bs; split_ifs <;> rfl
  have hstrip : sgc m (χ.colour i) ∈ Strip m := by
    have hh : ∀ k ≤ m, centre m k ∈ Strip m := fun k hk => by
      show |(centre m k).im| < _
      have h2 : (centre m k).im = ((k : ℝ) - (m : ℝ) / 2) * Real.pi := by unfold ODDPLAN.centre; rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
      have h3 : (k : ℝ) ≤ m := by exact_mod_cast hk
      have h4 : (0 : ℝ) ≤ k := k.cast_nonneg
      have p0 := Real.pi_pos
      rw [h2, abs_lt]; constructor <;> nlinarith
    exact hh _ (by split_ifs <;> omega)
  choose y' f' A' h1 h2 using fun a => comp_flat (hP.irr a) hm2 (hs a) (bs (χ.colour i)) (Hb := Hb' a) (Φ := Φ a) (hS.hol a).2.1 (x := fun v => x' a (v, sgc m (χ.colour i)))
    ((D.bd' a).lift.1.comp (by fun_prop) fun v hv => ⟨hv, hstrip⟩) (fun v hv w w1 w2 => (D.bd' a).anc v hv w w1 (fun j hj => by
      have := w2 j; rwa [jp_f _ hj] at this) fun j hj => by
      have := w2 j; rwa [jp_t _ hj] at this) (fun y f A xl a1 a2 e w a3 a4 v a5 a6 => D.sees a _ y f A xl a1 a2 e w a3 a4 v a5 a6)
  have hFc : ∀ a, A' a ∈ Fcs (pchi χ (P a)) (s' a) m := fun a => fct_mem _ (hP.irr a) hm1 (hs a) (h1 a)
  obtain ⟨k1, k2, k3⟩ := hF 1
  obtain ⟨b1, b2⟩ := k1.mapsTo hFc
  obtain ⟨C₀, y, f, hA⟩ := fcs_ex hM χ hm1 hst b1
  have hJ' : ∀ a, IsCl (pchi χ (P a)) (s' a) m (Joint (pchi χ (P a)) (s' a) m (bs (χ.colour i)) ∅) := fun a => (h1 a).clu
  have hCs : LINKM.CStar χ st m i κ (fun a => Joint (pchi χ (P a)) (s' a) m (bs (χ.colour i)) ∅) = Joint χ st m (bs (χ.colour i)) ∅ := by
    have := hC.2 0 (Nat.zero_le _)
    rw [hva] at this
    simp only [joint_pg]
    exact this
  have hC0 : C₀ = Joint χ st m (bs (χ.colour i)) ∅ := by
    rw [← hCs]
    ext a; constructor
    · intro ha
      have h3 := (hA.vec _).2 ⟨a, ha, rfl⟩
      rcases h3 with h3 | ⟨e, w, he, h3⟩
      · left
        have h4 := cl_self hM χ hst (m := m) a (y a)
        rw [h3] at h4
        obtain ⟨k, h5, -⟩ := cl_sl h4
        exact ⟨k, h5⟩
      · right
        have h4 := cl_self hM χ hst (m := m) a (y a)
        rw [h3] at h4
        obtain ⟨⟨u, v⟩, h5, h6⟩ := h4
        obtain ⟨a₁, h7, rfl⟩ := ((h1 e).vec _).1 he
        obtain ⟨k, h8, -⟩ := cl_sl h5
        refine ⟨e, u, ?_, (congrArg Prod.fst h6).symm⟩
        rw [h8]; exact (h1 e).clu.1.sh _ h7 k
    · rintro (h3 | ⟨e, u, hu, rfl⟩)
      · obtain ⟨b, hb, h4⟩ := (hA.vec _).1 b2
        have h5 := cl_self hM χ hst (m := m) (va χ i) (F16.CoxeterSystem.geometricRepresentation cs 1 (TWM.fundW M i))
        rw [show cl χ st m (va χ i) (F16.CoxeterSystem.geometricRepresentation cs 1 (TWM.fundW M i)) = _ from h4] at h5
        obtain ⟨k, h6, -⟩ := cl_sl h5
        obtain ⟨k', rfl⟩ := h3
        rw [h6]; exact hA.clu.1.sh _ (hA.clu.1.sh _ hb k) k'
      · have h4 : ph cs i κ τ 1 e (cl (pchi χ (P e)) (s' e) m u (y' e u)) ∈ Star χ st m i κ τ 1 A' := Or.inr ⟨e, _, ((h1 e).vec _).2 ⟨u, hu, rfl⟩, rfl⟩
        obtain ⟨b, hb, h5⟩ := (hA.vec _).1 h4
        have h6 : pm cs i κ τ 1 e (u, y' e u) ∈ cl χ st m b (y b) := by rw [← h5]; exact ⟨_, cl_self (hP.irr e) _ (hs e) _ _, rfl⟩
        obtain ⟨k, h7, -⟩ := cl_sl h6
        show κ e u ∈ C₀
        rw [h7]; exact hA.clu.1.sh _ hb k
  subst hC0
  obtain ⟨A, hAe⟩ : ∃ A : Finset (Set ((ℤ × B) × (B →₀ ℝ))), (A : Set _) = Star χ st m i κ τ 1 A' := ⟨(A_fin hM χ hst hA).toFinset, by simp⟩
  have hji : jp χ (bs (χ.colour i)) ∅ i = va χ i := by
    rw [hva]; unfold PERC.jp bs; cases h : χ.colour i <;> simp
  refine ⟨y', f', A', y, f, A, jp χ (bs (χ.colour i)) ∅, i, h1, h2, hAe, by rw [hAe]; exact hA, ODDEND.jp_enu hM χ hm1 hst _ _, ?_, hji⟩
  obtain ⟨b, hb, h4⟩ := (hA.vec _).1 b2
  have h5 := cl_self hM χ hst (m := m) (va χ i) (F16.CoxeterSystem.geometricRepresentation cs 1 (TWM.fundW M i))
  rw [show cl χ st m (va χ i) (F16.CoxeterSystem.geometricRepresentation cs 1 (TWM.fundW M i)) = _ from h4] at h5
  obtain ⟨k, h6, h7⟩ := cl_sl h5
  rw [map_one] at h7
  have h8 := tw_all hM χ hst hA.clu.1 hA.tw hb (k := k)
  rw [h6, h8, ← h7]; rfl

end Two

end RSTART

end

section

open Topology Filter

namespace RSTART

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open VROT (lam)

open ODDPLAN VTX REGKSEAM FLATCHARTS

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

section S

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}

theorem strip_open (m : ℕ) : IsOpen (Strip m) := isOpen_lt (by fun_prop) continuous_const

theorem strip_conv (m : ℕ) : Convex ℝ (Strip m) := by
  have : Strip m = Complex.imCLM ⁻¹' Metric.ball 0 ((m + 1) * Real.pi / 2) := by ext s; simp [ODDPLAN.Strip]
  rw [this]; exact (convex_ball _ _).linear_preimage Complex.imLm

theorem strip_zero (m : ℕ) : (0 : ℂ) ∈ Strip m := by show |(0 : ℂ).im| < _; simp; positivity

theorem lam_real (t : ℝ) : lam χ m (t : ℂ) = ((Real.exp (t / kap χ m) : ℝ) : ℂ) := by
  unfold VROT.lam kap; push_cast; rfl

/-- the family `FamS` spans in the direction `v` -/
theorem famS_sp (v : B → ℝ) (σ : ℂ) : CLBASE.Sp (fun v : B → ℝ => FamS χ (v, σ)) v := by
  intro T hT w
  have hlin : ∀ u : B → ℝ, ∀ t : ℝ, FamS χ (v + t • u, σ) = FamS χ (v, σ) + (t : ℂ) • FamS χ (u, σ) := fun u t => by
    funext j; unfold ODDPLAN.FamS; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> push_cast <;> ring
  have h1 : ∀ u : B → ℝ, T (FamS χ (u, σ)) = FamS χ (u, σ) := fun u => by
    have h2 : Tendsto (fun t : ℝ => v + t • u) (𝓝[≠] 0) (𝓝 v) := by
      have : Tendsto (fun t : ℝ => v + t • u) (𝓝 0) (𝓝 (v + (0 : ℝ) • u)) := (by fun_prop : Continuous fun t : ℝ => v + t • u).tendsto 0
      rw [zero_smul, add_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨t, h3, h4⟩ := ((h2.eventually hT).and self_mem_nhdsWithin).exists
    have h5 := hT.self_of_nhds
    simp only [hlin, map_add, map_smul] at h3 h5
    rw [h5] at h3
    exact smul_right_injective _ (Complex.ofReal_ne_zero.2 h4) (add_left_cancel h3)
  have h6 : w = ∑ j, (w j * (if χ.colour j = true then Complex.exp (-σ) else 1)) • FamS χ (Pi.single j 1, σ) := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · unfold ODDPLAN.FamS; simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
      split_ifs
      · rw [Complex.ofReal_one, mul_one, mul_assoc, ← Complex.exp_add]; simp
      · simp
    · intro j _ hj; unfold ODDPLAN.FamS; simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne' hj]; simp
    · intro h; exact absurd (Finset.mem_univ k) h
  conv_lhs => rw [h6]
  conv_rhs => rw [h6]
  rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, h1]

theorem famS_sp' (p : (B → ℝ) × ℂ) : CLBASE.Sp (FamS χ) p := BASEM.sp_comp (q := FamS χ) (f := fun v : B → ℝ => (v, p.2)) (z := p.1) (by fun_prop) (famS_sp p.1 p.2)

/-- **THE SCALING OF THE BASE LIFT**: `x(e^t v, σ) = e^(t/κ) x(v, σ)` -/
theorem lift_scale (hM : IsIrreducible M) (hm : 1 ≤ m) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {q : B → (B → ℂ) → ℂ} (hq : ORTHM.IsEdgeBasism cs χ m ω q) {c : B → ℝ} (hc : ∀ j, 0 < c j) {x : (B → ℝ) × ℂ → Reg cs} (hx : IsLiftOn cs χ m (FamS χ) (Orth B ×ˢ Strip m) x)
    (hr : ∀ v ∈ Orth B, ∀ s : ℝ, ∃ y ∈ OBEDGE.oCh M, vc cs (x (v, (s : ℂ))).1 = OBEDGE.re2c y ∧ ∀ j, (c j : ℂ) * q j (OBEDGE.re2c y) = FamS χ (v, (s : ℂ)) j) (t : ℝ) {v : B → ℝ} (hv : v ∈ Orth B) {σ : ℂ} (hσ : σ ∈ Strip m) :
    vc cs (x (Real.exp t • v, σ)).1 = lam χ m t • vc cs (x (v, σ)).1 := by
  have hx' : JOINM.LO cs χ m (FamS χ) (Orth B ×ˢ Strip m) x := hx
  have o : IsOpen (Orth B ×ˢ Strip m) := orth_open.prod (strip_open m)
  have hl0 : lam χ m (t : ℂ) ≠ 0 := VROT.lam_ne _
  have hreg : ∀ e : Reg cs, (vcH cs).symm ((lam χ m (t : ℂ))⁻¹ • vc cs e.1) ∈ Reg cs := fun e => by
    rw [← LINEZ.regC_iff cs, show vc cs ((vcH cs).symm ((lam χ m (t : ℂ))⁻¹ • vc cs e.1)) = _ from (vcH cs).apply_symm_apply _]
    intro u hu
    rw [map_smul]; exact smul_ne_zero (inv_ne_zero hl0) ((LINEZ.regC_iff cs e.1).2 e.2 u hu)
  let S : Reg cs → Reg cs := fun e => ⟨_, hreg e⟩
  have hSv : ∀ e, vc cs (S e).1 = (lam χ m (t : ℂ))⁻¹ • vc cs e.1 := fun e => (vcH cs).apply_symm_apply _
  have hSc : Continuous S := Topology.IsInducing.subtypeVal.continuous_iff.2 ((vcH cs).symm.continuous.comp (Continuous.const_smul (g := fun e : Reg cs => vcH cs e.1) ((vcH cs).continuous.comp continuous_subtype_val) (lam χ m (t : ℂ))⁻¹))
  let f : (B → ℝ) × ℂ → (B → ℝ) × ℂ := fun p => (Real.exp t • p.1, p.2)
  have hf : Continuous f := by fun_prop
  have hfm : ∀ p ∈ Orth B ×ˢ Strip m, f p ∈ Orth B ×ˢ Strip m := fun p hp => ⟨fun j => mul_pos (Real.exp_pos t) (hp.1 j), hp.2⟩
  have hF : ∀ p, FamS χ (f p) = Complex.exp t • FamS χ p := fun p => by
    funext j; unfold ODDPLAN.FamS; simp only [f, Pi.smul_apply, smul_eq_mul]; split_ifs <;> push_cast <;> ring
  have h2 : JOINM.LO cs χ m (FamS χ) (Orth B ×ˢ Strip m) (S ∘ x ∘ f) := by
    refine ⟨hSc.comp_continuousOn (hx'.1.comp hf.continuousOn hfm), fun p hp => ?_⟩
    obtain ⟨g, g1, g2⟩ := hx'.2 _ (hfm p hp)
    refine ⟨fun z => (LinearEquiv.smulOfNeZero ℂ (B → ℂ) (Complex.exp (-t)) (Complex.exp_ne_zero _)) (g (lam χ m t • z)), ENDSM.frame_scale (e₁ := x (f p)) (s := t / (((m : ℂ) * (χ.order : ℂ) + 2) / 2)) ?_ g1 _, ?_⟩
    · show _ = lam χ m t • vc cs (S (x (f p))).1
      rw [hSv, smul_inv_smul₀ hl0]
    · filter_upwards [(hf.tendsto p).eventually g2] with p' hp'
      show Complex.exp (-t) • g (lam χ m t • vc cs (S (x (f p'))).1) = _
      rw [hSv, smul_inv_smul₀ hl0, hp', hF, smul_smul, ← Complex.exp_add]; simp
  have h3 : ∀ v ∈ Orth B, x (v, 0) = S (x (f (v, 0))) := fun v hv => by
    obtain ⟨y, y1, y2, y3⟩ := hr v hv 0
    obtain ⟨y', z1, z2, z3⟩ := hr _ (hfm (v, 0) ⟨hv, strip_zero m⟩).1 0
    have y4 : (Real.exp (t / kap χ m)) • y ∈ OBEDGE.oCh M := fun j => by
      show 0 < OBEDGE.prR M (simpleRoot j) _
      rw [map_smul]; exact mul_pos (Real.exp_pos _) (y1 j)
    have hcl : ∀ {u}, u ∈ OBEDGE.oCh M → u ∈ OBEDGE.cCh M := fun hu j => (hu j).le
    have hsm : OBEDGE.re2c ((Real.exp (t / kap χ m)) • y) = lam χ m t • OBEDGE.re2c y := by
      funext j; rw [lam_real]; simp [OBEDGE.re2c]
    have hyt : ∀ {u}, u ∈ OBEDGE.oCh M → OBEDGE.re2c u ∈ OBEDGE.tube M := fun {u} hu j => by
      rw [OBEDGE.pr_re2c, Complex.ofReal_re]; exact hu j
    have key : y' = (Real.exp (t / kap χ m)) • y := by
      refine ORTHM.PP_inj cs hm hM hω hq (hcl z1) (hcl y4) (funext fun j => ?_)
      apply Complex.ofReal_injective
      rw [← ORTHM.edge_real cs hm hM hω hq (hcl z1), ← ORTHM.edge_real cs hm hM hω hq (hcl y4), hsm]
      have h5 : q j (lam χ m t • OBEDGE.re2c y) = Complex.exp t * q j (OBEDGE.re2c y) := by
        refine VROT.hom_arc (cs := cs) (χ := χ) (m := m) (fun z hz => (hq.1 j).1 z hz) fun s hs => ?_
        have e : Complex.exp ((s : ℂ) * ((t : ℂ) / (((m : ℂ) * (χ.order : ℂ) + 2) / 2))) = ((Real.exp (s * (t / kap χ m)) : ℝ) : ℂ) := by unfold kap; push_cast; rfl
        intro l
        rw [e, map_smul, smul_eq_mul, Complex.re_ofReal_mul]; exact mul_pos (Real.exp_pos _) (hyt y1 l)
      rw [h5]
      have h6 := z3 j
      rw [show FamS χ (Real.exp t • v, ((0 : ℝ) : ℂ)) j = (Complex.exp t • FamS χ (v, ((0 : ℝ) : ℂ))) j from congrFun (hF (v, ((0 : ℝ) : ℂ))) j, Pi.smul_apply, smul_eq_mul, ← y3 j] at h6
      have h7 : (c j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hc j).ne'
      apply mul_left_cancel₀ h7; rw [h6]; ring
    refine Subtype.ext ((vcH cs).injective ?_)
    show vc cs (x (v, 0)).1 = vc cs (S (x (Real.exp t • v, 0))).1
    rw [Complex.ofReal_zero] at y2 z2
    rw [hSv, show (x (Real.exp t • v, 0)) = x ((f (v, 0)).1, 0) from rfl, z2, key, hsm, inv_smul_smul₀ hl0, y2]
  have hv0 : ((v, 0) : (B → ℝ) × ℂ) ∈ Orth B ×ˢ Strip m := ⟨hv, strip_zero m⟩
  have h4 : JOINM.Sh cs χ m (FamS χ) x (S ∘ x ∘ f) (v, 0) := by
    refine JOINM.LO.sub hM o o hx' h2 (f := fun v : B → ℝ => ((v, 0) : (B → ℝ) × ℂ)) (z := v) (by fun_prop) hv0 hv0 (famS_sp v 0) ?_
    filter_upwards [orth_open.mem_nhds hv] with v' hv'; exact h3 v' hv'
  have h5 := JOINM.LO.uniq hM o ((orth_conv.prod (strip_conv m)).isPreconnected) (fun p _ => famS_sp' p) hx' h2 hv0 h4 (v, σ) ⟨hv, hσ⟩
  have h6 := congrArg (fun e : Reg cs => vc cs e.1) h5
  have h7 : vc cs (x (v, σ)).1 = (lam χ m (t : ℂ))⁻¹ • vc cs (x (Real.exp t • v, σ)).1 := h6.trans (hSv _)
  rw [h7, smul_inv_smul₀ hl0]

theorem secA_smul {K r : ℝ} (hr : 0 < r) {y : B → ℂ} (hy : y ∈ SecA M K) : ((r : ℝ) : ℂ) • y ∈ SecA M K := fun j => by
  obtain ⟨h1, h2⟩ := hy j
  rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_pos hr]
  exact ⟨mul_pos hr h1, by nlinarith⟩

/-- **A GOOD POINT STAYS GOOD UNDER SCALING** -/
theorem good_scale (hM : IsIrreducible M) (hm : 1 ≤ m) {R Hb b ω q c d x} (D : BD cs χ st m R Hb b ω q c d x) {φ : ℝ} {v : B → ℝ} (h : Good cs χ m b φ q c x v) (t : ℝ) : Good cs χ m b φ q c x (Real.exp t • v) := by
  refine ⟨fun j => mul_pos (Real.exp_pos t) (h.1 j), fun s hs => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.2 s hs
  have hσ : (s : ℂ) * sgc m b ∈ Strip m := by
    have hh : ∀ k ≤ m, |(centre m k).im| < ((m : ℝ) + 1) * Real.pi / 2 := fun k hk => by
      have h2 : (centre m k).im = ((k : ℝ) - (m : ℝ) / 2) * Real.pi := by unfold ODDPLAN.centre; rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
      have h3 : (k : ℝ) ≤ m := by exact_mod_cast hk
      have h4 : (0 : ℝ) ≤ k := k.cast_nonneg
      have p0 := Real.pi_pos
      rw [h2, abs_lt]; constructor <;> nlinarith
    show |((s : ℂ) * sgc m b).im| < _
    rw [Complex.im_ofReal_mul, abs_mul, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hs.2) (hh _ (by split_ifs <;> omega))
  have e := lift_scale hM hm D.wt D.edge D.pos D.lift D.real t h.1 hσ
  have hr := Real.exp_pos (t / kap χ m)
  refine ⟨?_, ?_, fun j => ?_⟩
  · rw [e, lam_real]; exact secA_smul hr h1
  · rw [e, lam_real, smul_comm]; exact secA_smul hr h2
  · have h5 : q j (lam χ m t • vc cs (x (v, (s : ℂ) * sgc m b)).1) = Complex.exp t * q j (vc cs (x (v, (s : ℂ) * sgc m b)).1) := by
      refine VROT.hom_arc (cs := cs) (χ := χ) (m := m) (fun z hz => (D.edge.1 j).1 z hz) fun s' hs' l => ?_
      have e' : Complex.exp ((s' : ℂ) * ((t : ℂ) / (((m : ℂ) * (χ.order : ℂ) + 2) / 2))) = ((Real.exp (s' * (t / kap χ m)) : ℝ) : ℂ) := by unfold kap; push_cast; rfl
      rw [e', map_smul, smul_eq_mul, Complex.re_ofReal_mul]; exact mul_pos (Real.exp_pos _) (h1 l).1
    rw [e, h5, mul_left_comm, h3 j]
    unfold ODDPLAN.FamS; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> push_cast <;> ring

end S

end RSTART

end

section

open Topology Filter

namespace RSTART

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open OBEDGE (tube)

open VEDGE (Dat Sec)

open VROT (lam turn)

open ODDPLAN VTX REGKSEAM

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- **(XI) `ξ` OF A GOOD POINT IS IN THE TUBE, WITH THE VALUES.** For all `u` near `0` such that, for each component, `u_a` and `e^(iφ_a) u_a` are in the sector `SecA (KK m)`: `ξ(u)` is in the chamber tube of `W`, and `c_l q_l(ξ u) = c'_l q'_l(u_a)` for each node `l` of `P_a` -/
def UNIT_XI : Prop := Under fun B W _ _ M _ _ cs hM χ m hm2 st hst R Hb i r P hP s' hs κ τ hF hW R' Φ z p q c q' c' x' => ∀ ξ, IsSec cs z p ξ →
  ∀ᶠ u in 𝓝 (0 : US P), (∀ a, u a ∈ SecA (F13.restrictMatrix M (P a)) (KK m) ∧ Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) • u a ∈ SecA (F13.restrictMatrix M (P a)) (KK m)) →
    ξ u ∈ tube M ∧ ∀ a, ∀ l : P a, (c l.1 : ℂ) * q l.1 (ξ u) = (c' a l : ℂ) * q' a l (u a)

theorem pert {A B : ℂ} {t μ : ℝ} (ht : 0 < t) (h0 : 0 < μ) (h1 : μ < 1) (h : ‖B - t * A‖ ≤ t * μ / 2 * ‖A‖) : ‖t * A - B‖ ≤ μ * ‖B‖ := by
  have h2 : t * ‖A‖ ≤ ‖B‖ + t * μ / 2 * ‖A‖ := by
    have h3 : ‖(t : ℂ) * A‖ = t * ‖A‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have h4 : ‖(t : ℂ) * A‖ ≤ ‖B‖ + ‖B - t * A‖ := by
      have := norm_sub_le B (B - t * A); rwa [sub_sub_cancel] at this
    linarith
  have h6 : t * μ ≤ t := by nlinarith
  have h5 : t * μ / 2 * ‖A‖ ≤ t / 2 * ‖A‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg A)
  rw [norm_sub_rev]
  refine h.trans ?_
  nlinarith

/-- a number in the open sector `K` keeps a positive real part after an error `μ` -/
theorem pert_re {A B v : ℂ} {t μ K : ℝ} (ht : 0 < t) (hK : 0 < K) (hv : ‖v‖ = 1) (hμ : μ * (1 + K) < 1) (h0 : 0 < μ) (h : ‖t * A - B‖ ≤ μ * ‖B‖) (h1 : 0 < (v * B).re) (h2 : |(v * B).im| < K * (v * B).re) : 0 < (v * A).re := by
  have h3 : ‖B‖ ≤ (1 + K) * (v * B).re := by
    have : ‖B‖ = ‖v * B‖ := by rw [norm_mul, hv, one_mul]
    rw [this]; refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_pos h1]; linarith
  have h4 : |(v * (t * A - B)).re| ≤ μ * ‖B‖ := (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hv, one_mul]; exact h)
  have h5 : (v * (t * A - B)).re = t * (v * A).re - (v * B).re := by
    rw [mul_sub, Complex.sub_re, mul_left_comm, Complex.re_ofReal_mul]
  rw [h5] at h4
  have h6 := (abs_le.1 h4).1
  have h7 : μ * ‖B‖ ≤ μ * (1 + K) * (v * B).re := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 h0.le
  have h8 : 0 < t * (v * A).re := by nlinarith
  exact (mul_pos_iff_of_pos_left ht).1 h8

/-- a positive number goes to a small sector -/
theorem pert_sec {A : ℂ} {t μ k δ : ℝ} (ht : 0 < t) (hk : 0 < k) (hδ : 0 < δ) (hμ : μ * (1 + k) < k) (h1 : μ < 1) (h0 : 0 < μ) (h : ‖t * A - (δ : ℂ)‖ ≤ μ * ‖(δ : ℂ)‖) : 0 < A.re ∧ |A.im| < k * A.re := by
  rw [Complex.norm_real, Real.norm_of_nonneg hδ.le] at h
  have a1 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h)).1
  have a2 := (Complex.abs_im_le_norm _).trans h
  rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re] at a1
  rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.ofReal_im, sub_zero, abs_mul, abs_of_pos ht] at a2
  have b1 : 0 < t * A.re := by nlinarith
  refine ⟨(mul_pos_iff_of_pos_left ht).1 b1, ?_⟩
  have b2 : t * |A.im| < t * (k * A.re) := by nlinarith [mul_pos hδ (sub_pos.2 hμ), mul_pos hk hδ]
  exact lt_of_mul_lt_mul_left b2 ht.le

section N

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

theorem KK_pos (m : ℕ) : 0 < KK m := by
  have p0 := Real.pi_pos
  refine Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) ?_
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith

/-- an angle at most `πm/(2(m+1))` is in the sector `KK m` -/
theorem KK_ang {m : ℕ} {θ : ℝ} (h : |θ| ≤ Real.pi * m / (2 * ((m : ℝ) + 1))) : 0 < Real.cos θ ∧ |Real.sin θ| ≤ KK m * Real.cos θ := by
  have p0 := Real.pi_pos
  have h1 : Real.pi * m / (2 * ((m : ℝ) + 1)) < (2 * (m : ℝ) + 1) * Real.pi / (4 * ((m : ℝ) + 1)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_pos p0 (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
  have h2 : (2 * (m : ℝ) + 1) * Real.pi / (4 * ((m : ℝ) + 1)) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h3 : 0 < Real.cos |θ| := Real.cos_pos_of_mem_Ioo ⟨by have := abs_nonneg θ; linarith, by linarith⟩
  have h4 : Real.tan |θ| ≤ KK m := (Real.strictMonoOn_tan.monotoneOn ⟨by have := abs_nonneg θ; linarith, by linarith⟩ ⟨by have : 0 < (2 * (m : ℝ) + 1) * Real.pi / (4 * ((m : ℝ) + 1)) := by { positivity }; linarith, h2⟩ (by linarith))
  rw [Real.cos_abs] at h3
  refine ⟨h3, ?_⟩
  have h5 : |Real.sin θ| = Real.sin |θ| := by
    have h6 : |θ| < Real.pi := by linarith
    obtain ⟨h7, h8⟩ := abs_lt.1 h6
    rcases abs_cases θ with ⟨e, h'⟩ | ⟨e, h'⟩
    · rw [e]; exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h' h8.le)
    · rw [e, Real.sin_neg]; exact abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h'.le h7.le)
  rw [h5, ← Real.tan_mul_cos (by rw [Real.cos_abs]; exact h3.ne'), Real.cos_abs]
  exact mul_le_mul_of_nonneg_right h4 h3.le

theorem kap_ge (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) : (m : ℝ) + 1 ≤ kap χ m := by
  have h1 : (2 : ℝ) ≤ χ.order := by exact_mod_cast SGINST.two_le_order cs χ hM
  have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  unfold kap; nlinarith

/-- `λ(C) = e^(Re C/κ) e^(i Im C/κ)` -/
theorem lam_polar (C : ℂ) : lam χ m C = ((Real.exp (C.re / kap χ m) : ℝ) : ℂ) * Complex.exp (((C.im / kap χ m : ℝ) : ℂ) * Complex.I) := by
  have e : (((m : ℂ) * (χ.order : ℂ) + 2) / 2) = ((kap χ m : ℝ) : ℂ) := by unfold kap; push_cast; rfl
  unfold VROT.lam
  rw [e, Complex.ofReal_exp, ← Complex.exp_add]; congr 1
  conv_lhs => rw [← Complex.re_add_im C]
  push_cast; ring

theorem ctr_im' (b : Bool) : (ctr m b).im = if b then -(Real.pi * m / 2) else 0 := by
  cases b
  · simp [ctr]
  · have h : (centre m 0).im = (((0 : ℕ) : ℝ) - (m : ℝ) / 2) * Real.pi := by unfold ODDPLAN.centre; rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
    unfold ctr; simp only [ite_true]; rw [h]; push_cast; ring

/-- `Im C/κ` is in the sector -/
theorem ang_le (hM : IsIrreducible M) (χ : Bicolouring cs) {x : ℝ} (hx : |x| ≤ Real.pi * m / 2) : |x / kap χ m| ≤ Real.pi * m / (2 * ((m : ℝ) + 1)) := by
  have h1 := kap_ge hM χ m
  have h2 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [abs_div, abs_of_pos (h2.trans_le h1), div_le_iff₀ (h2.trans_le h1)]
  refine hx.trans ?_
  have p0 := Real.pi_pos
  have h3 : Real.pi * m / (2 * ((m : ℝ) + 1)) * ((m : ℝ) + 1) = Real.pi * m / 2 := by field_simp
  rw [← h3]; exact mul_le_mul_of_nonneg_left h1 (by positivity)

end N

theorem unitProof_XI : UNIT_XI := by
  intro B W _ _ M _ _ cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D ξ hξ
  have hm1 : 1 ≤ m := hm.pos
  set K : ℝ := KK m + 1 with hKd
  have hK : 0 < K := by have := KK_pos m; linarith
  obtain ⟨k, k0, hfr⟩ := D.frame
  have hCi : C.im = if χ.colour i then -(Real.pi * m / 2) else 0 := by
    rw [D.hC, Complex.add_im, Complex.ofReal_im, zero_add]; exact ctr_im' _
  have p0 := Real.pi_pos
  have hCa : |C.im| ≤ Real.pi * m / 2 := by
    rw [hCi]; split_ifs
    · rw [abs_neg, abs_of_nonneg (by positivity)]
    · rw [abs_zero]; positivity
  have hang : ∀ a, ang χ m i (P a) = C.im / kap χ m - C.im / kap (pchi χ (P a)) m := fun a => by
    unfold ang; rw [hCi]; split_ifs <;> ring
  obtain ⟨μ, m0, m1, m2, m3⟩ : ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ μ * (1 + K) < 1 ∧ μ * (1 + k) < k := by
    refine ⟨min (1 / (2 * (1 + K))) (k / (2 * (1 + k))), lt_min (by positivity) (by positivity), ?_, ?_, ?_⟩
    · refine (min_le_left _ _).trans_lt ?_
      rw [div_lt_one (by positivity)]; linarith
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  have ht : ∀ a, 0 < t₀ a := fun a => (D.dat.loc a).pos
  have hl0 : lam χ m C ≠ 0 := VROT.lam_ne _
  have hli : lam χ m (-C) * lam χ m C = 1 := by unfold VROT.lam; rw [← Complex.exp_add]; ring_nf; simp
  have c0 : Tendsto ξ (𝓝 0) (𝓝 z) := by have := hξ.an.continuousAt.tendsto; rwa [hξ.zero] at this
  have w0 : Tendsto (fun u => lam χ m (-C) • ξ u) (𝓝 0) (𝓝 (cv (ω i))) := by
    have := c0.const_smul (lam χ m (-C))
    rwa [D.hz, smul_smul, hli, one_smul] at this
  have e1 := w0.eventually (eventually_all.2 fun a => (D.dat.loc a).ratio' (ε := t₀ a * μ / 2) (by have := ht a; positivity))
  have e2 := c0.eventually hfr
  have e3 := hξ.an.eventually_analyticAt
  have e4 : ∀ᶠ u in 𝓝 (0 : US P), 0 < (pr M (simpleRoot i) (ξ u)).re := by
    have h1 : 0 < (pr M (simpleRoot i) z).re := by
      rw [D.hz, map_smul, VEDGE.om_val D.bd.wt i, ite_eq_left rfl, smul_eq_mul, mul_one, lam_polar, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      exact mul_pos (Real.exp_pos _) (KK_ang (ang_le hM χ hCa)).1
    exact ((Complex.continuous_re.comp (pr M (simpleRoot i)).continuous).continuousAt.tendsto.comp c0).eventually (lt_mem_nhds h1)
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and (e3.and (e4.and hξ.sec))))
  have hA : ∀ u ∈ Metric.ball (0 : US P) δ, ∀ a (l : P a), ‖(t₀ a : ℂ) * pr M (simpleRoot l.1) (lam χ m (-C) • ξ u) - (lam (pchi χ (P a)) m C)⁻¹ * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a)‖ ≤ μ * ‖(lam (pchi χ (P a)) m C)⁻¹ * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a)‖ := fun u hu a l => by
    obtain ⟨h1, -, -, -, h5⟩ := hδ u hu
    have h6 := h5 a
    rw [D.hp] at h6
    have h7 : pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a) = lam (pchi χ (P a)) m C * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (p₀ a (lam χ m (-C) • ξ u)) := by
      rw [← h6]; unfold VROT.turn; rw [map_smul, smul_eq_mul]
    rw [h7, inv_mul_cancel_left₀ (VROT.lam_ne _)]
    exact pert (ht a) m0 m1 (h1 a l)
  let F : (Σ a, P a) × Bool × Bool → US P → ℝ := fun n u =>
    K * ((if n.2.1 then Complex.exp ((ang χ m i (P n.1.1) : ℂ) * Complex.I) else 1) * pr (F13.restrictMatrix M (P n.1.1)) (simpleRoot n.1.2) (u n.1.1)).re + (if n.2.2 then 1 else -1) * ((if n.2.1 then Complex.exp ((ang χ m i (P n.1.1) : ℂ) * Complex.I) else 1) * pr (F13.restrictMatrix M (P n.1.1)) (simpleRoot n.1.2) (u n.1.1)).im
  have Fc : ∀ n, Continuous (F n) := fun n => by
    have h1 : Continuous fun u : US P => (if n.2.1 then Complex.exp ((ang χ m i (P n.1.1) : ℂ) * Complex.I) else 1) * pr (F13.restrictMatrix M (P n.1.1)) (simpleRoot n.1.2) (u n.1.1) := continuous_const.mul ((pr (F13.restrictMatrix M (P n.1.1)) (simpleRoot n.1.2)).continuous.comp (continuous_apply _))
    exact (continuous_const.mul (Complex.continuous_re.comp h1)).add (continuous_const.mul (Complex.continuous_im.comp h1))
  have Fl : ∀ n (s s' : ℝ) (u u' : US P), F n (s • u + s' • u') = s * F n u + s' * F n u' := fun n s s' u u' => by
    have h1 : pr (F13.restrictMatrix M (P n.1.1)) (simpleRoot n.1.2) ((s • u + s' • u') n.1.1) = (s : ℂ) * pr (F13.restrictMatrix M (P n.1.1)) (simpleRoot n.1.2) (u n.1.1) + (s' : ℂ) * pr (F13.restrictMatrix M (P n.1.1)) (simpleRoot n.1.2) (u' n.1.1) := by
      have h2 : (s • u + s' • u') n.1.1 = (s : ℂ) • u n.1.1 + (s' : ℂ) • u' n.1.1 := by funext j; simp
      rw [h2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [F]; rw [h1, mul_add, mul_left_comm, mul_left_comm _ (s' : ℂ), Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.im_ofReal_mul]; ring
  let G : Set (US P) := {u | ∀ n, 0 < F n u}
  have Go : IsOpen G := by
    have : G = ⋂ n, {u | 0 < F n u} := by ext u; simp [G]
    rw [this]; exact isOpen_iInter_of_finite fun n => isOpen_lt continuous_const (Fc n)
  have Gc : Convex ℝ G := fun u hu u' hu' s s' h0 h0' h1 n => by
    rw [Fl]
    rcases h0.eq_or_lt with h2 | h2
    · have : s' = 1 := by linarith
      rw [← h2, this, zero_mul, zero_add, one_mul]; exact hu' n
    · exact add_pos_of_pos_of_nonneg (mul_pos h2 (hu n)) (mul_nonneg h0' (hu' n).le)
  have Gi : ∀ u, u ∈ G ↔ ∀ a (l : P a) (b : Bool), 0 < ((if b then Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) else 1) * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a)).re ∧
      |((if b then Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) else 1) * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a)).im| < K * ((if b then Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) else 1) * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a)).re := fun u => by
    constructor
    · intro h a l b
      have h1 := h ⟨⟨a, l⟩, b, true⟩
      have h2 := h ⟨⟨a, l⟩, b, false⟩
      simp only [F, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul] at h1 h2
      refine ⟨(mul_pos_iff_of_pos_left hK).1 (by linarith), abs_lt.2 ⟨by linarith, by linarith⟩⟩
    · rintro h ⟨⟨a, l⟩, b, s⟩
      obtain ⟨h1, h2⟩ := h a l b
      obtain ⟨h3, h4⟩ := abs_lt.1 h2
      cases s
      · simp only [F, Bool.false_eq_true, ite_false, neg_one_mul]; linarith
      · simp only [F, ite_true, one_mul]; linarith
  have hT : ∀ u ∈ G ∩ Metric.ball 0 δ, ξ u ∈ tube M := fun u hu j => by
    by_cases hj : j = i
    · subst hj; exact (hδ u hu.2).2.2.2.1
    · obtain ⟨a, ha⟩ := (hP.cover j).1 (by simpa using hj)
      have h1 := hA u hu.2 a ⟨j, ha⟩
      obtain ⟨h2, h3⟩ := (Gi u).1 hu.1 a ⟨j, ha⟩ true
      simp only [ite_true] at h2 h3
      set β := pr (F13.restrictMatrix M (P a)) (simpleRoot (⟨j, ha⟩ : P a)) (u a)
      set r₁ := Real.exp (C.re / kap (pchi χ (P a)) m) with hr₁
      set r₂ := Real.exp (C.re / kap χ m) with hr₂
      have r1 : 0 < r₁ := Real.exp_pos _
      have r2 : 0 < r₂ := Real.exp_pos _
      have h4 : Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) * β = (r₁ : ℂ) * (Complex.exp (((C.im / kap χ m : ℝ) : ℂ) * Complex.I) * ((lam (pchi χ (P a)) m C)⁻¹ * β)) := by
        rw [lam_polar, hang, Complex.ofReal_sub, sub_mul, Complex.exp_sub, mul_inv]
        have : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 r1.ne'
        rw [← hr₁]; field_simp
      rw [h4, Complex.re_ofReal_mul] at h2 h3
      rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos r1] at h3
      have h5 := pert_re (v := Complex.exp (((C.im / kap χ m : ℝ) : ℂ) * Complex.I)) (ht a) hK (Complex.norm_exp_ofReal_mul_I _) m2 m0 h1 ((mul_pos_iff_of_pos_left r1).1 h2) (lt_of_mul_lt_mul_left (by linarith) r1.le)
      have h6 : pr M (simpleRoot j) (ξ u) = (r₂ : ℂ) * (Complex.exp (((C.im / kap χ m : ℝ) : ℂ) * Complex.I) * pr M (simpleRoot j) (lam χ m (-C) • ξ u)) := by
        rw [map_smul, smul_eq_mul, ← mul_assoc, ← lam_polar, ← mul_assoc, mul_comm (lam χ m C), hli, one_mul]
      show 0 < (pr M (simpleRoot j) (ξ u)).re
      rw [h6, Complex.re_ofReal_mul]; exact mul_pos r2 h5
  have hT' : ∀ u ∈ G, ∀ a, u a ∈ tube (F13.restrictMatrix M (P a)) := fun u hu a l => by
    have := ((Gi u).1 hu a l false).1
    simpa using this
  let y : US P := fun a => lam (pchi χ (P a)) m C • cv (VEDGE.rh (ω' a))
  have yv : ∀ a (l : P a) (s : ℝ), pr (F13.restrictMatrix M (P a)) (simpleRoot l) (((s : ℂ) • y) a) = (s : ℂ) * lam (pchi χ (P a)) m C := fun a l s => by
    show pr _ _ ((s : ℂ) • lam (pchi χ (P a)) m C • cv (VEDGE.rh (ω' a))) = _
    have h1 : pr (F13.restrictMatrix M (P a)) (simpleRoot l) (cv (VEDGE.rh (ω' a))) = 1 := by
      rw [CLHREAL.pr_cv, VEDGE.rh_val (D.bd' a).wt l, Complex.ofReal_one]
    rw [map_smul, map_smul, h1]; simp
  have yG : ∀ s : ℝ, 0 < s → (s : ℂ) • y ∈ G := fun s hs => (Gi _).2 fun a l b => by
    rw [yv, lam_polar]
    set r₁ := Real.exp (C.re / kap (pchi χ (P a)) m)
    have r1 : 0 < r₁ := Real.exp_pos _
    obtain ⟨θ, h1, h2⟩ : ∃ θ : ℝ, |θ| ≤ Real.pi * m / (2 * ((m : ℝ) + 1)) ∧ (if b then Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) else 1) * ((s : ℂ) * ((r₁ : ℂ) * Complex.exp (((C.im / kap (pchi χ (P a)) m : ℝ) : ℂ) * Complex.I))) = ((s * r₁ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      cases b
      · exact ⟨_, ang_le (hP.irr a) (pchi χ (P a)) hCa, by simp only [Bool.false_eq_true, ite_false, one_mul]; push_cast; ring⟩
      · refine ⟨_, ang_le hM χ hCa, ?_⟩
        simp only [ite_true]
        rw [hang, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
        have := Complex.exp_ne_zero (((C.im / kap (pchi χ (P a)) m : ℝ) : ℂ) * Complex.I)
        rw [Complex.ofReal_mul]; field_simp
    obtain ⟨h3, h4⟩ := KK_ang h1
    rw [h2, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, abs_mul, abs_of_pos (mul_pos hs r1)]
    refine ⟨mul_pos (mul_pos hs r1) h3, ?_⟩
    rw [mul_left_comm]; exact mul_lt_mul_of_pos_left (by rw [hKd]; linarith) (mul_pos hs r1)
  obtain ⟨s, s0, hs⟩ : ∃ s : ℝ, 0 < s ∧ (s : ℂ) • y ∈ Metric.ball (0 : US P) δ := by
    have h1 : Tendsto (fun s : ℝ => (s : ℂ) • y) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun s : ℝ => (s : ℂ) • y) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) • y)) := (by fun_prop : Continuous fun s : ℝ => (s : ℂ) • y).tendsto 0
      rw [Complex.ofReal_zero, zero_smul] at this; exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨s, h2, h3⟩ := ((h1.eventually (Metric.ball_mem_nhds _ δ0)).and self_mem_nhdsWithin).exists
    exact ⟨s, h3, h2⟩
  have hN : IsOpen (G ∩ Metric.ball 0 δ) := Go.inter Metric.isOpen_ball
  have hy : (s : ℂ) • y ∈ G ∩ Metric.ball 0 δ := ⟨yG s s0, hs⟩
  have hnear : ∀ᶠ u in 𝓝 ((s : ℂ) • y), ∀ a (l : P a), (c l.1 : ℂ) * q l.1 (ξ u) = (c' a l : ℂ) * q' a l (u a) := by
    have h1 : ContinuousAt ξ ((s : ℂ) • y) := (hδ _ hs).2.2.1.continuousAt
    have h2 : ∀ j, j ≠ i → 0 < (pr M (simpleRoot j) (lam χ m (-C) • ξ ((s : ℂ) • y))).re ∧ |(pr M (simpleRoot j) (lam χ m (-C) • ξ ((s : ℂ) • y))).im| < k * (pr M (simpleRoot j) (lam χ m (-C) • ξ ((s : ℂ) • y))).re := fun j hj => by
      obtain ⟨a, ha⟩ := (hP.cover j).1 (by simpa using hj)
      have h3 := hA _ hs a ⟨j, ha⟩
      rw [yv, mul_comm (s : ℂ), inv_mul_cancel_left₀ (VROT.lam_ne _)] at h3
      exact pert_sec (ht a) k0 s0 m3 m1 m0 h3
    have h4 : ∀ᶠ u in 𝓝 ((s : ℂ) • y), ∀ j, j ≠ i → 0 < (pr M (simpleRoot j) (lam χ m (-C) • ξ u)).re ∧ |(pr M (simpleRoot j) (lam χ m (-C) • ξ u)).im| < k * (pr M (simpleRoot j) (lam χ m (-C) • ξ u)).re := by
      refine eventually_all.2 fun j => ?_
      by_cases hj : j = i
      · exact Eventually.of_forall fun u h => absurd hj h
      · have h5 : ContinuousAt (fun u => pr M (simpleRoot j) (lam χ m (-C) • ξ u)) ((s : ℂ) • y) := ((pr M (simpleRoot j)).continuous.comp (continuous_const_smul (lam χ m (-C)))).continuousAt.comp h1
        have h6 := (Complex.continuous_re.continuousAt.comp h5)
        have h7 := (Complex.continuous_im.continuousAt.comp h5).abs
        filter_upwards [h6.eventually (lt_mem_nhds (h2 j hj).1), h7.eventually_lt (h6.const_mul k) (h2 j hj).2] with u a1 a2 _
        exact ⟨a1, a2⟩
    filter_upwards [h4, Metric.isOpen_ball.mem_nhds hs] with u h5 h6 a l
    obtain ⟨-, h7, -, -, h8⟩ := hδ u h6
    have h9 := ((h7 fun j hj => ⟨(h5 j hj).1, (h5 j hj).2.le⟩).2 a).2 l
    rwa [h8 a] at h9
  have key : ∀ u ∈ G ∩ Metric.ball 0 δ, ∀ a (l : P a), (c l.1 : ℂ) * q l.1 (ξ u) = (c' a l : ℂ) * q' a l (u a) := fun u hu a l => by
    have a1 : AnalyticOnNhd ℂ (fun u : US P => (c l.1 : ℂ) * q l.1 (ξ u)) (G ∩ Metric.ball 0 δ) := fun u hu =>
      analyticAt_const.mul ((((D.bd.edge.1 l.1).1 _ (hT u hu)).1).comp (hδ u hu.2).2.2.1)
    have a2 : AnalyticOnNhd ℂ (fun u : US P => (c' a l : ℂ) * q' a l (u a)) (G ∩ Metric.ball 0 δ) := fun u hu =>
      analyticAt_const.mul (AnalyticAt.comp (g := q' a l) (f := fun u : US P => u a) ((((D.bd' a).edge.1 l).1 _ (hT' u hu.1 a)).1) ((ContinuousLinearMap.proj (R := ℂ) (φ := fun a : Fin r => P a → ℂ) a).analyticAt u))
    exact a1.eqOn_of_preconnected_of_eventuallyEq a2 (Gc.inter (convex_ball _ _)).isPreconnected hy (hnear.mono fun u h => h a l) hu
  filter_upwards [Metric.ball_mem_nhds (0 : US P) δ0] with u hu h
  have hG : u ∈ G := (Gi u).2 fun a l b => by
    have hst : ∀ {w : ℂ}, 0 < w.re ∧ |w.im| ≤ KK m * w.re → 0 < w.re ∧ |w.im| < K * w.re := fun h => ⟨h.1, by rw [hKd]; nlinarith [h.1, h.2]⟩
    cases b
    · simp only [Bool.false_eq_true, ite_false, one_mul]; exact hst ((h a).1 l)
    · have := (h a).2 l
      rw [map_smul, smul_eq_mul] at this
      simp only [ite_true]; exact hst this
  exact ⟨hT u ⟨hG, hu⟩, key u ⟨hG, hu⟩⟩

end RSTART

end
