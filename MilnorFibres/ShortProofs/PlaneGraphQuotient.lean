/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.PlaneGraph
public import MilnorFibres.ShortProofs.DiscForms

@[expose] public section

/-!
# Section 7.2: `𝒳` is the quotient of the finite graph `X_E` by the free action of `μ_D`

PRINTED TEXT (Section 7.2): "Let $\mathcal X\subset\PP(E)$ be the set of the lines that meet $\Kper$, and let $\overline\Gamma$ be the image of $\Gamma$ in $\mathrm{PGL}(E)$. The scalars in $\Gamma$ are the elements of $\mu_D$, and by (4.2) $\mathcal X$ is the quotient of the finite graph $X_E$ by the free action of $\mu_D$."

HAND PROOF. `X_E = |Δ|^H` is a finite complex of dimension at most `1`, so a finite graph, and it is homotopy equivalent to a wedge of `(D - 1)²` circles, so `v - e = 1 - (D - 1)²`. The equivariant map `F` from `|Δ|` into the period cone meets each ray of the cone exactly once (`cpf_ray`, module PlaneGraph). A point `z` of the cone in `E` is `r F(x)` with `r > 0`, and `x` is fixed by `H` because `x` is the only point on its ray. So `F` maps `X_E` to `K ∩ E` and meets each ray there once. Let `p(x)` be the line of `F(x)`. It is continuous and surjective onto `𝒳`. The space `X_E` is compact and `𝒳` is Hausdorff, so `p` is a closed map and a quotient map. If `p(x) = p(y)`, then `F(y) = c F(x)` with `c ≠ 0`; by the property (circle) of the cone `(c/|c|)^D = 1`, so `F(y)` and `F(k x)` are on one ray for some `k ∈ μ_D`, and `y = k x`. The converse is clear, as `μ_D` acts by scalars. If `k x = x`, then `k F(x) = F(x)` with `F(x) ≠ 0`, so `k = 1`.

NO CITED THEOREM.

FIDELITY. `H` is a subgroup of `G = W × μ_D` with a fixed space of dimension `s = 2` (`hd`), and `m ≥ 2`, as in the section. `L` identifies `V_ℂ` with a unitary space `E`; `hst`, `hH` are the data of the period map (they exist: `MilnorFibres.PeriodExistence.onezero_exists` uses the same data), `A` is the action on the vertices. `Xc A` is `|Δ|`, `Fx H (Xc A)` is `X_E`, `EH E H` the fixed space (`E` in the text), `Kp … H` is `Kper ∩ E`, and `Lines` is `𝒳`. `D = mh + 2` is `dg χ m`, and `qh H k` is the action of `k ∈ μ_D` on `X_E`. `lines_quotient`: `X_E` is a finite graph with `v + (D - 1)² = e + 1`; `μ_D` acts freely on it; there is an equivariant continuous map `F` that meets each ray of `Kper ∩ E` once; the map `p : X_E → 𝒳`, `x ↦` the line of `F(x)`, is a quotient map of topological spaces, and its fibres are exactly the orbits of `μ_D`. The clause that the scalars in `Γ` are the elements of `μ_D` is in the module FixedLine (`scalars`).

AI reader verdicts:
- `MilnorFibres.PlaneGraphQuotient.lines_quotient`: WEAKER than the text of Section 7.2 before Lemma 7.3. Missing: that the graph is connected; that the set of the lines is a finite graph with the Euler number 2 - D; that the scalars of Gamma are the elements of mu_D; the D faces, which are open discs with closed walks as boundaries. The theorem assumes the homeomorphism of the period theorem. The missing parts are in `MilnorFibres.PlaneGraph.plane_graph`, `MilnorFibres.FixedLine.scalars`, `MilnorFibres.PlaneGraph.face_card`, `MilnorFibres.PlaneGraph.face_disc` (with a cited hypothesis) and `MilnorFibres.EvenDiscFaces.face_disc_even`.
The reader is a separate AI reader. It read the Lean statement and its definitions without the printed text and without the proof, and its reading was then compared with the printed text.
-/
set_option autoImplicit false
noncomputable section

namespace MilnorFibres.PlaneGraphQuotient
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN
open N3REC HXP3T95HT N3RATL MILROT Fr1G3 Topology Set Filter Fr1M Fr1Pl Fr1Pr Z3Planes
open MilnorFibres.PlaneGraph
open Topology.RelCWComplex
open scoped LinearAlgebra.Projectivization
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]
  {L : ROTHOM.VC B ≃ₗ[ℂ] E}

set_option maxHeartbeats 1600000 in
/-- **Section 7.2: `𝒳` is the quotient of the finite graph `X_E = |Δ|^H` by the free action of `μ_D`** -/
theorem lines_quotient (hI : F16.IsIrreducible M) (hm : 2 ≤ m) (hL : IsVC (χ := χ) (m := m) L) (H : Subgroup (GD χ m)) (hd : ds H = 2) {st : B → B} {Φ' : VC cs ≃ₜ VC cs}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hH : EXTENDM.IsHolForm cs χ st m Φ')
    (A : GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) (hA : IsFull A) [GInv (GD χ m) (KA A)] :
    -- `X_E` is a finite graph, with `v - e = 1 - (D - 1)²`
    (∃ v e : ℕ, v + (m * χ.order + 1) ^ 2 = e + 1 ∧ FinGraph (univ : Set (Fx H (Xc A))) v e) ∧
    -- `μ_D` acts freely on `X_E`
    (∀ (k : Multiplicative (ZMod (dg χ m))) (x : Fx H (Xc A)), qh H k • x = x → k = 1) ∧
    -- the map `F` of `|Δ|` into the period cone meets each ray once, and `p(x)` is the line of `F(x)`
    ∃ F : Xc A → E, Continuous F ∧ (∀ (g : GD χ m) x, F (g • x) = g • F x) ∧
      (∀ x : Fx H (Xc A), ∃ y ∈ Kp cs χ st m Φ' L H, y.1 = F x.1) ∧
      (∀ y ∈ Kp cs χ st m Φ' L H, ∃! x : Fx H (Xc A), ∃ r : ℝ, 0 < r ∧ y.1 = r • F x.1) ∧
      ∃ p : Fx H (Xc A) → Lines (Kp cs χ st m Φ' L H), IsQuotientMap p ∧ (∀ x, ∃ (y : EH E H) (h : y ≠ 0), y.1 = F x.1 ∧ (p x).1 = Projectivization.mk ℂ y h) ∧
        ∀ x y, p x = p y ↔ ∃ k : Multiplicative (ZMod (dg χ m)), y = qh H k • x := by
  classical
  have hdm : dm E H = 2 := (dm_eq hL H).trans hd
  obtain ⟨-, -, -, ρ, hP⟩ := pc_inst hI hm hst hH hL H A hA hdm.ge
  have R := cpf_recD hL A hA hI hm
  obtain ⟨w⟩ := R.wed H (by omega)
  rw [hdm] at w
  have dX : ∀ n ≥ 2, IsEmpty (@cell (Fx H (Xc A)) _ (univ : Set (Fx H (Xc A))) ∅ (@CWComplex.instRelCWComplex _ _ _ (cwF (rlN (GD χ m) (KA A)) H)) n) := fun n hn => ⟨fun e => by have := R.dim H n (upc _ H e).1 (upc _ H e).2; omega⟩
  let _ : CWComplex (univ : Set (Fx H (Xc A))) := cwF (rlN (GD χ m) (KA A)) H
  have fA : RelCWComplex.Finite (univ : Set (Fx H (Xc A))) := finF (rlN (GD χ m) (KA A)) H
  have chi := chi_w dX w
  haveI cX0 : CompactSpace (Xc A) := by
    haveI : CompactSpace (HXP3T95HT.R (chK (KA A))) := co_compact
    exact (toR (KA A)).symm.compactSpace
  haveI cX : CompactSpace (Fx H (Xc A)) := by
    refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
    have : (Fx H (Xc A) : Set (Xc A)) = ⋂ g ∈ H, {x | g • x = x} := by ext x; simp only [mem_iInter]; rfl
    rw [this]
    exact isClosed_biInter fun g _ => isClosed_eq (continuous_const_smul g) continuous_id
  haveI : T2Space (ℙ ℂ (EH E H)) := DISCTOP.sphere_t2
  have pr := Complex.isPrimitiveRoot_exp (m * χ.order + 2) (by omega)
  obtain ⟨F, Fc, FK, Fg, Fs, Fi⟩ := cpf_ray hL hI hm hst hH A hA
  let F' : Fx H (Xc A) → EH E H := fun x => ⟨F x.1, fun g hg => by rw [← Fg, x.2 g hg]⟩
  have F'K : ∀ x, F' x ∈ Kp cs χ st m Φ' L H := fun x => FK x.1
  have F'0 : ∀ x, F' x ≠ 0 := fun x => hP.K0 _ (F'K x)
  have F'c : Continuous F' := (Fc.comp continuous_subtype_val).subtype_mk _
  have F'g : ∀ k (x : Fx H (Xc A)), F' (qh H k • x) = (Fr1G3.sc χ m (Multiplicative.toAdd k).val)⁻¹ • F' x := fun k x => by
    rw [← qh_smul hL]; exact Subtype.ext (Fg ((1, k) : GD χ m) x.1)
  have rc : ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (r : ℝ) (x : V), r • x = (r : ℂ) • x := fun r x => (algebraMap_smul ℂ r x).symm
  have FF : ∀ z ∈ Kp cs χ st m Φ' L H, ∃ x : Fx H (Xc A), ∃ r : ℝ, 0 < r ∧ z.1 = r • F x.1 := fun z hz => by
    obtain ⟨x, r, hr, h⟩ := Fs z.1 hz
    have hx : x ∈ Fx H (Xc A) := fun g hg => Fi _ _ 1 one_pos (by
      have h3 : g • z.1 = z.1 := z.2 g hg
      rw [h, rc, UA.comm, ← rc] at h3
      rw [Fg, one_smul]
      exact smul_right_injective E hr.ne' h3)
    exact ⟨⟨x, hx⟩, r, hr, h⟩
  let p : Fx H (Xc A) → ℙ ℂ (EH E H) := fun x => Projectivization.mk ℂ (F' x) (F'0 x)
  have pct : Continuous p := Projectivization.continuous_mk F'c F'0
  have hp : ∀ x y, p x = p y ↔ ∃ k, y = qh H k • x := fun x y => by
    constructor
    · intro h
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 h.symm
      have c0 : c ≠ 0 := fun h => F'0 y (by rw [← hc, h, zero_smul])
      have n0 : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 c0)
      let u : ℂ := (‖c‖ : ℂ)⁻¹ * c
      have hu : ‖u‖ = 1 := by
        rw [norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 c0)]
      have h3 : F' y = (‖c‖ : ℂ) • u • F' x := by rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ n0, one_mul, hc]
      have h4 : u • F' x ∈ Kp cs χ st m Φ' L H := by
        have := hP.Kr (‖c‖⁻¹) (inv_pos.2 (norm_pos_iff.2 c0)) _ (F'K y)
        rwa [h3, smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ n0, one_smul] at this
      have h5 := hP.circ _ (F'K x) u hu h4
      obtain ⟨i, hi, h6⟩ := pr.eq_pow_of_pow_eq_one (ξ := u⁻¹) (by rw [inv_pow, h5, inv_one])
      have hv : (Multiplicative.toAdd (Multiplicative.ofAdd (i : ZMod (dg χ m)))).val = i := ZMod.val_natCast_of_lt hi
      refine ⟨Multiplicative.ofAdd (i : ZMod (dg χ m)), Subtype.ext (Fi _ _ ‖c‖ (norm_pos_iff.2 c0) ?_)⟩
      have h7 : F' (qh H (Multiplicative.ofAdd (i : ZMod (dg χ m))) • x) = u • F' x := by rw [F'g, hv, sc_eq, h6, inv_inv]
      have h8 : F' y = (‖c‖ : ℂ) • F' (qh H (Multiplicative.ofAdd (i : ZMod (dg χ m))) • x) := by rw [h7, h3]
      exact (congrArg Subtype.val h8).trans (rc _ _).symm
    · rintro ⟨k, rfl⟩
      exact ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨_, (F'g k x).symm⟩).symm
  let P : Fx H (Xc A) → Lines (Kp cs χ st m Φ' L H) := fun x => ⟨p x, _, F'K x, F'0 x, rfl⟩
  have Pc : Continuous P := pct.subtype_mk _
  have Ps : Function.Surjective P := by
    rintro ⟨_, z, hz, hz0, rfl⟩
    obtain ⟨x, r, hr, h⟩ := FF z hz
    refine ⟨x, Subtype.ext ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨(r : ℂ)⁻¹, ?_⟩)⟩
    have h4 : z = (r : ℂ) • F' x := Subtype.ext (h.trans (rc r _))
    have h5 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    rw [h4, smul_smul, inv_mul_cancel₀ h5, one_smul]
  refine ⟨?_, fun k x h => ?_, F, Fc, Fg, fun x => ⟨F' x, F'K x, rfl⟩, fun y hy => ?_, P, Pc.isClosedMap.isQuotientMap Pc Ps, fun x => ⟨F' x, F'0 x, rfl, rfl⟩, fun x y => ?_⟩
  · obtain ⟨v, e, h1, h2⟩ := graph_quot (C := Unit) (D := (m * χ.order + 1) ^ 2 + 1) dX (fun _ z => z) (fun n _ c => c) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ _ => rfl) (by rw [show Nat.card Unit = 1 from Nat.card_unique]; linarith [chi]) (id : Fx H (Xc A) → Fx H (Xc A)) continuous_id (fun x y => ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩)
    rw [range_id] at h2
    exact ⟨v, e, by omega, h2⟩
  · have h4 := F'g k x
    rw [h] at h4
    have h6 : (Fr1G3.sc χ m (Multiplicative.toAdd k).val)⁻¹ = 1 := by
      by_contra h7
      have h8 : ((Fr1G3.sc χ m (Multiplicative.toAdd k).val)⁻¹ - 1) • F' x = 0 := by rw [sub_smul, one_smul, ← h4, sub_self]
      exact (smul_eq_zero.1 h8).elim (fun h => h7 (sub_eq_zero.1 h)) (F'0 x)
    rw [inv_eq_one, sc_eq, pr.pow_eq_one_iff_dvd] at h6
    have h7 : (Multiplicative.toAdd k).val = 0 := Nat.eq_zero_of_dvd_of_lt h6 (ZMod.val_lt _)
    exact Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).1 h7)
  · obtain ⟨x, r, hr, h⟩ := FF y hy
    refine ⟨x, ⟨r, hr, h⟩, ?_⟩
    rintro x' ⟨r', hr', h'⟩
    refine Subtype.ext (Fi _ _ (r'⁻¹ * r) (mul_pos (inv_pos.2 hr') hr) ?_)
    rw [mul_smul, ← h, h', smul_smul, inv_mul_cancel₀ hr'.ne', one_smul]
  · rw [← hp]; exact Subtype.ext_iff
end MilnorFibres.PlaneGraphQuotient
end
