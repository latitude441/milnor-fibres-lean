/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.GraphQuotient
import MilnorFibres.ShortProofs.PeriodCone
import Mathlib.Topology.Algebra.Projectivization

/-!
# Section 7.2: the plane graph of a general plane

PRINTED TEXT (Section 7.2): "Let $s=2$. The results up to Lemma~7.6 hold for all $m\ge2$. Let $\mathcal X\subset\PP(E)$ be the set of the lines that meet $\Kper$, and let $\overline\Gamma$ be the image of $\Gamma$ in $\mathrm{PGL}(E)$. The scalars in $\Gamma$ are the elements of $\mu_D$, and by (4.2) $\mathcal X$ is the quotient of the finite graph $X_E$ by the free action of $\mu_D$. So $\mathcal X$ is a connected finite graph embedded in the sphere $\PP(E)$, with \[\chi(\mathcal X)=\tfrac1D\bigl(1-(D-1)^2\bigr)=2-D .\]"

HAND PROOF. Let `Z` be the barycentric subdivision of `|Δ|^H`: the cells of the subdivision of `|Δ|` that `H` fixes. The linear map of the complex into the cone `C_1`, followed by `Ψ`, gives a continuous `G`-map `F` from `|Δ|` to `K_per` that meets each ray of `K_per` in exactly one point (`cpf_ray`: the linear map of the subdivision is a bijection, the coefficients of a point of `C_1` are unique, and `Ψ` maps rays to rays). If `H` fixes the ray of `F(x)`, it fixes `x`. So `F` maps `Z` to `K_per ∩ E` and meets each ray there once. Let `p(x)` be the complex line of `F(x)`. If `p(x) = p(y)`, then `F(y) = r u F(x)` with `r > 0`, `|u| = 1`, and `u F(x)` is in `K_per`, so `u^D = 1` and `y = u x`. So the fibres of `p` are the orbits of `μ_D`. The group `μ_D` permutes the cells of `Z` freely, `dim Z ≤ 1`, and `Z` is a wedge of `(mh+1)^2` circles, up to homotopy, so `V - E = 1 - (D-1)^2 = D (2 - D)`. By `graph_quot` the image `𝒳` of `p` is a finite graph with `v - e = 2 - D`. `Z` is path connected, so `𝒳` is path connected.

FIDELITY. `E` is a general plane: `EH E H`, the fixed space of any subgroup `H` of `W × μ_D`, with `ds H = 2` its complex dimension; there is no other condition on `H`. `Kp` is `K_per ∩ E`, for each period map (`IsHolForm`), in any unitary model `L` of `V_ℂ` (as in the library theorem on the number of faces, `Z3Planes.lem_onezero`). `Lines` is the set of the points of the complex projective line `ℙ(E)`, with its quotient topology, that are the line of a point of the period cone. `plane_graph` states: `Lines` is path connected, and it is a finite graph (`FinGraph`: vertices, arcs, their incidences and the union, all explicit) with `v + D = e + 2`, which is `v - e = 2 - D`, `D = mh + 2`. The Euler number of a finite graph does not depend on the graph structure; the theorem gives one structure. The faces are in the module PlaneFaces. The scalars of `Γ` are in the module FixedLine (`scalars`).

Reader verdicts:
- `MilnorFibres.PlaneGraph.plane_graph`: SAME, Section 7.2 Planes: "X is a connected finite graph embedded in P(E), chi(X)=2-D": Path connected, an embedded finite graph, v + D = e + 2, for each H with dim E_H = 2 and m >= 2; it holds for every homeomorphism with the listed properties, and `fixed_rays` shows that one exists.
- `MilnorFibres.PlaneGraph.cpf_ray`: WEAKER, Section 7.1 The stages: "We embed |Delta| in K by sum t_v v -> Psi(sum t_v rho_1(v)). It meets each ray of K in one point": Missing: the printed formula of the map (only a continuous G-map that meets each ray once is asserted, on the barycentric subdivision); the vertex action is a hypothesis.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section

namespace MilnorFibres.PlaneGraph
section Ray
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN
open N3REC HXP3T95HT N3RATL MILROT Fr1G3 Topology Set Fr1M Z3Flat Z3Per MilnorFibres.RealLocus MilnorFibres.PeriodCone
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
variable {χ : Bicolouring cs} {m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]
variable {L : ROTHOM.VC B ≃ₗ[ℂ] E} (hL : IsVC (χ := χ) (m := m) L)
variable (hM : F16.IsIrreducible M) (hm2 : 2 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')
variable (A : GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) (hA : IsFull A) [GInv (GD χ m) (KA A)]

include hM hm2 hst hH in
theorem Ps_scale' {r : ℝ} (hr : 0 < r) {z z' : B → ℂ} (h2 : (Ps Φ').symm z' = r • (Ps Φ').symm z) : ∃ s : ℝ, 0 < s ∧ z' = s • z := by
  have hs := Real.rpow_pos_of_pos hr (((m : ℝ) * χ.order + 2) / 2)
  refine ⟨_, hs, (Ps Φ').symm.injective ?_⟩
  rw [h2]
  obtain ⟨y, hy⟩ := (vcH cs).surjective z
  have h3 : ∀ e, (Ps Φ').symm (vc cs e) = vc cs (Φ'.symm e) := fun e => by rw [Homeomorph.symm_apply_eq, Ps_vc, Homeomorph.apply_symm_apply]
  have h4 : ∀ (r : ℝ) (e : VC cs), r • vc cs e = vc cs (r • e) := fun r e => by rw [vc_rsmul]; ext i; simp
  rw [← hy]
  change r • (Ps Φ').symm (vc cs y) = (Ps Φ').symm (_ • vc cs y)
  rw [h4, h3, h3, h4, radial' χ hM hm2 hst hH hr]

set_option maxHeartbeats 1600000 in
include hA in
/-- **the complex meets each ray of the period cone once** -/
theorem cpf_ray : ∃ F : Xc A → E, Continuous F ∧ (∀ x, F x ∈ KE hL hM hm2 hst hH) ∧ (∀ (g : GD χ m) x, F (g • x) = g • F x) ∧
    (∀ z ∈ KE hL hM hm2 hst hH, ∃ x, ∃ r : ℝ, 0 < r ∧ z = r • F x) ∧ ∀ x y (r : ℝ), 0 < r → F y = r • F x → y = x := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hvm : ∀ v : VA A, ia A v ∈ verts (P1OF.cpfL cs χ m) := fun v => v.2
  let ρ : VA A → E := fun v => (co cs L).symm (rc χ (m := m) (ia A v))
  have cρ : ∀ v, co cs L (ρ v) = rc χ (m := m) (ia A v) := fun v => (co cs L).apply_symm_apply _
  have hρ : ∀ (g : GD χ m) v, ρ (g • v) = g • ρ v := fun g v => (co cs L).injective (by
    rw [cρ, co_G hL, cρ, ia_smul A hA]
    exact rc_row hM χ hm2 (pr g).1 (ta g) (ta_inv g) (hvm v))
  let j : VA A ≃ VT χ m := ⟨fun v => ⟨ia A v, hvm v⟩, fun v => (⟨vv v, vv_mem v⟩ : N3Cor.Vx cs χ m), fun _ => rfl, fun _ => rfl⟩
  have jv : ∀ v, vv (j v) = ia A v := fun _ => rfl
  have kk : ∀ s : Finset (VA A), s ∈ KA A ↔ s.map j.toEmbedding ∈ Kx χ m := fun s => by
    rw [mem_KA, mem_Kx, Finset.map_eq_image, Finset.map_eq_image, Finset.image_image]
    exact Iff.of_eq (congrArg (· ∈ P1OF.cpfL cs χ m) (by ext u; simp only [Finset.mem_image]; rfl))
  have cs' : ∀ a : VA A → ℝ, co cs L (∑ v, a v • ρ v) = ∑ v, a (j.symm v) • rc χ (m := m) (vv v) := fun a => by
    rw [map_sum, ← j.sum_comp]; exact Finset.sum_congr rfl fun v _ => by rw [map_smul, cρ, j.symm_apply_apply, jv]
  have cs2 : ∀ (s : Finset (VA A)) (a : VA A → ℝ), co cs L (∑ v ∈ s, a v • ρ v) = ∑ v ∈ s.map j.toEmbedding, a (j.symm v) • rc χ (m := m) (vv v) := fun s a => by
    rw [map_sum, Finset.sum_map]; exact Finset.sum_congr rfl fun v _ => by
      rw [map_smul, cρ]
      change _ = a (j.symm (j v)) • rc χ (m := m) (vv (j v))
      rw [j.symm_apply_apply, jv]
  have h0 : ∅ ∈ KA A := (mem_KA A _).2 (by rw [Finset.map_empty]; exact (cpf_c hM hm1).1)
  have UQ : ∀ s ∈ KA A, ∀ t ∈ KA A, ∀ a b : VA A → ℝ, (∀ v, 0 ≤ a v) → (∀ v, 0 ≤ b v) → (∀ v, v ∉ s → a v = 0) → (∀ v, v ∉ t → b v = 0) → ∑ v, a v • ρ v = ∑ v, b v • ρ v → a = b :=
    (fun s hs t ht a b a0 b0 a1 b1 e => by
      have e' := congrArg (co cs L) e
      rw [cs', cs'] at e'
      have e2 := kx_uq hM χ hm2 ((kk s).1 hs) ((kk t).1 ht) (a := fun v => a (j.symm v)) (b := fun v => b (j.symm v)) (fun _ => a0 _) (fun _ => b0 _)
        (fun v hv => a1 _ fun h => hv (Finset.mem_map.2 ⟨_, h, j.apply_symm_apply v⟩)) (fun v hv => b1 _ fun h => hv (Finset.mem_map.2 ⟨_, h, j.apply_symm_apply v⟩)) e'
      funext v
      have e3 := congrFun e2 (j v)
      simpa only [j.symm_apply_apply] using e3)
  have HC : ∀ z, z ∈ CE hL hM hm2 hst hH ↔ z ≠ 0 ∧ ∃ s ∈ KA A, z ∈ F74.coneOf ρ s := (fun z => by
      refine (CC_iff hM χ hm2 hst hH (co cs L z)).trans (and_congr (not_congr (map_eq_zero_iff _ (co cs L).injective)) ?_)
      constructor
      · rintro ⟨s, hs, l, hl, e⟩
        have h1 : (s.map j.symm.toEmbedding).map j.toEmbedding = s := by
          rw [Finset.map_map]; ext u; simp
        refine ⟨s.map j.symm.toEmbedding, (kk _).2 (by rw [h1]; exact hs), fun v => l (j v), fun v hv => ?_, (co cs L).injective ?_⟩
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv
          change 0 ≤ l (j (j.symm u)); rw [j.apply_symm_apply]; exact hl u hu
        · rw [cs2, h1, e]; exact Finset.sum_congr rfl fun v _ => by rw [j.apply_symm_apply]
      · rintro ⟨s, hs, l, hl, e⟩
        refine ⟨_, (kk s).1 hs, fun v => l (j.symm v), fun v hv => ?_, ?_⟩
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv
          change 0 ≤ l (j.symm (j u)); rw [j.symm_apply_apply]; exact hl u hu
        · exact (congrArg (co cs L) e).trans (cs2 s l))
  let P : E → E := fun x => (co cs L).symm (Ps Φ' (co cs L x))
  let P' : E → E := fun x => (co cs L).symm ((Ps Φ').symm (co cs L x))
  have cP : ∀ x, co cs L (P x) = Ps Φ' (co cs L x) := fun x => (co cs L).apply_symm_apply _
  have cP' : ∀ x, co cs L (P' x) = (Ps Φ').symm (co cs L x) := fun x => (co cs L).apply_symm_apply _
  obtain ⟨F1, hF1, -⟩ := cplx_he (G := GD χ m) (L := KA A) ρ hρ h0 UQ (CE hL hM hm2 hst hH) HC
  obtain ⟨e, he⟩ := cplx_ray (G := GD χ m) (L := KA A) ρ hρ h0 UQ (CE hL hM hm2 hst hH) HC
  have he' : ∀ x, e x = Ray.mk (F1 x) := fun x => by
    have h1 : ∑ v, x.1 v • ρ v ∈ CE hL hM hm2 hst hH := by rw [← hF1]; exact (F1 x).2
    rw [he x h1]; congr 1; exact Subtype.ext (hF1 x).symm
  have hcx := KA_cx A hM hm1
  have F1g : ∀ (g : GD χ m) x, (F1 (g • x)).1 = g • (F1 x).1 := fun g x => by
    rw [hF1, hF1]
    change ∑ v, x.1 (g⁻¹ • v) • ρ v = g • ∑ v, x.1 v • ρ v
    rw [Finset.smul_sum, ← Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm (VA A))]
    refine Finset.sum_congr rfl fun v _ => ?_
    change x.1 (g⁻¹ • g • v) • ρ (g • v) = _
    rw [inv_smul_smul, hρ, ← smul_comm g]
  let q : Xc A → HXP3T95HT.R (KA A) := fun x => sd (KA A) (toR (KA A) x)
  have qc : Continuous q := (sd (KA A)).continuous.comp (toR (KA A)).continuous
  have qi : Function.Injective q := sd_inj.comp (toR (KA A)).injective
  have qs : Function.Surjective q := (sd_surj hcx).comp (toR (KA A)).surjective
  have qg : ∀ (g : GD χ m) x, q (g • x) = g • q x := fun g x => by change sd _ (toR _ _) = _; rw [toR_smul, sd_smul]
  have rs : ∀ (r : ℝ) (x : E), co cs L (r • x) = r • co cs L x := fun r x => map_smul _ _ _
  refine ⟨fun x => P' (F1 (q x)).1, ?_, fun x => ?_, fun g x => ?_, fun z hz => ?_, fun x y r hr h => ?_⟩
  · exact ((co_c' L).comp ((Ps Φ').symm.continuous.comp (co_c L))).comp (continuous_subtype_val.comp (F1.continuous.comp qc))
  · change co cs L (P' _) ∈ KK hM χ hm2 hst hH; rw [cP']; exact (F1 (q x)).2
  · refine (co cs L).injective ?_
    rw [cP', qg, F1g, co_G hL, co_G hL, cP', Psi_G χ hH]
  · have h1 : P z ∈ CE hL hM hm2 hst hH := by
      change (Ps Φ').symm (co cs L (P z)) ∈ KK hM χ hm2 hst hH; rw [cP, Homeomorph.symm_apply_apply]; exact hz
    obtain ⟨y, hy⟩ := e.surjective (Ray.mk ⟨P z, h1⟩)
    obtain ⟨x, rfl⟩ := qs y
    rw [he', Ray.eq] at hy
    obtain ⟨s, hs, h2⟩ := hy
    obtain ⟨r, hr, h3⟩ := Ps_scale χ hM hm2 hst hH hs (co cs L (F1 (q x)).1)
    refine ⟨x, r, hr, (co cs L).injective ?_⟩
    rw [rs, cP', ← h3, ← rs, ← h2]
    change _ = (Ps Φ').symm (co cs L (P z))
    rw [cP, Homeomorph.symm_apply_apply]
  · have h1 := congrArg (co cs L) h
    rw [rs, cP', cP'] at h1
    obtain ⟨s, hs, h2⟩ := Ps_scale' hM hm2 hst hH hr h1
    rw [← rs] at h2
    refine qi (e.injective ?_)
    rw [he', he', eq_comm, Ray.eq]
    exact ⟨s, hs, (co cs L).injective h2⟩
end Ray

section Main
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN
open N3REC HXP3T95HT N3RATL MILROT Fr1G3 Topology Set Filter Fr1M Fr1Pl Fr1Pr Z3Planes
open Topology.RelCWComplex
open scoped LinearAlgebra.Projectivization
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]
  {L : ROTHOM.VC B ≃ₗ[ℂ] E}

/-- the lines of a complex vector space that contain a point of `K` -/
def Lines {V : Type} [AddCommGroup V] [Module ℂ V] (K : Set V) : Set (ℙ ℂ V) := {l | ∃ x ∈ K, ∃ h : x ≠ 0, l = Projectivization.mk ℂ x h}

set_option maxHeartbeats 1600000 in
/-- **the plane graph of a general plane is connected, and its Euler number is `2 - D`** -/
theorem plane_graph (hI : F16.IsIrreducible M) (hm : 2 ≤ m) (hL : IsVC (χ := χ) (m := m) L) (H : Subgroup (GD χ m)) (hd : ds H = 2) {st : B → B} {Φ' : VC cs ≃ₜ VC cs}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hH : EXTENDM.IsHolForm cs χ st m Φ') :
    IsPathConnected (Lines (Kp cs χ st m Φ' L H)) ∧ ∃ v e : ℕ, v + (m * χ.order + 2) = e + 2 ∧ FinGraph (Lines (Kp cs χ st m Φ' L H)) v e := by
  classical
  obtain ⟨A, hA⟩ := exists_act cs χ m hI (show 1 ≤ m by omega)
  haveI : GInv (GD χ m) (KA A) := ginv A hA hI (by omega)
  have hdm : dm E H = 2 := (dm_eq hL H).trans hd
  obtain ⟨-, -, -, ρ, hP⟩ := pc_inst hI hm hst hH hL H A hA hdm.ge
  have R := cpf_recD hL A hA hI hm
  obtain ⟨f, f', ef, -, -, h2⟩ := X_KH hL hI hm hst hH H A hA
  obtain ⟨w⟩ := R.wed H (by omega)
  rw [hdm] at w
  have pc : PathConnectedSpace (Fx H (Xc A)) := preconn_of_wedge le_rfl ⟨w⟩
  have dX : ∀ n ≥ 2, IsEmpty (@cell (Fx H (Xc A)) _ (univ : Set (Fx H (Xc A))) ∅ (@CWComplex.instRelCWComplex _ _ _ (cwF (rlN (GD χ m) (KA A)) H)) n) := fun n hn => ⟨fun e => by have := R.dim H n (upc _ H e).1 (upc _ H e).2; omega⟩
  let _ : CWComplex (univ : Set (Fx H (Xc A))) := cwF (rlN (GD χ m) (KA A)) H
  have fA : RelCWComplex.Finite (univ : Set (Fx H (Xc A))) := finF (rlN (GD χ m) (KA A)) H
  let cA : N3LAT.NCW (Nq H) (Fx H (Xc A)) := ncwF (rlN (GD χ m) (KA A)) H
  have chi := chi_w dX w
  have cC : Nat.card (Multiplicative (ZMod (dg χ m))) = m * χ.order + 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have pr := Complex.isPrimitiveRoot_exp (m * χ.order + 2) (by omega)
  obtain ⟨F, Fc, FK, Fg, Fs, Fi⟩ := cpf_ray hL hI hm hst hH A hA
  let F' : Fx H (Xc A) → EH E H := fun x => ⟨F x.1, fun g hg => by rw [← Fg, x.2 g hg]⟩
  have F'K : ∀ x, F' x ∈ Kp cs χ st m Φ' L H := fun x => FK x.1
  have F'0 : ∀ x, F' x ≠ 0 := fun x => hP.K0 _ (F'K x)
  have F'c : Continuous F' := (Fc.comp continuous_subtype_val).subtype_mk _
  have F'g : ∀ k (x : Fx H (Xc A)), F' (qh H k • x) = (Fr1G3.sc χ m (Multiplicative.toAdd k).val)⁻¹ • F' x := fun k x => by
    rw [← qh_smul hL]; exact Subtype.ext (Fg ((1, k) : GD χ m) x.1)
  have rc : ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (r : ℝ) (x : V), r • x = (r : ℂ) • x := fun r x => (algebraMap_smul ℂ r x).symm
  let p : Fx H (Xc A) → ℙ ℂ (EH E H) := fun x => Projectivization.mk ℂ (F' x) (F'0 x)
  have pct : Continuous p := Projectivization.continuous_mk F'c F'0
  have rp : range p = Lines (Kp cs χ st m Φ' L H) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩; exact ⟨_, F'K x, F'0 x, rfl⟩
    · rintro _ ⟨z, hz, hz0, rfl⟩
      obtain ⟨x, r, hr, h⟩ := Fs z.1 hz
      have hx : x ∈ Fx H (Xc A) := fun g hg => Fi _ _ 1 one_pos (by
        have h3 : g • z.1 = z.1 := z.2 g hg
        rw [h, rc, UA.comm, ← rc] at h3
        rw [Fg, one_smul]
        exact smul_right_injective E hr.ne' h3)
      refine ⟨⟨x, hx⟩, (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨(r : ℂ)⁻¹, ?_⟩⟩
      have h4 : z = (r : ℂ) • F' ⟨x, hx⟩ := Subtype.ext (h.trans (rc r _))
      have h5 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      rw [h4, smul_smul, inv_mul_cancel₀ h5, one_smul]
  have hp : ∀ x y, p x = p y ↔ ∃ k, y = qh H k • x := fun x y => by
    constructor
    · intro h
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 h.symm
      -- `c F'(x) = F'(y)`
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
  refine ⟨by rw [← rp]; exact isPathConnected_range pct, ?_⟩
  rw [← rp]
  refine graph_quot (C := Multiplicative (ZMod (dg χ m))) dX (fun k z => qh H k • z) (fun n k c => (cA.act n).smul (qh H k) c) (fun n c => ?_) (fun n g g' c => ?_) (fun n k c hc => ?_)
    (fun n k e y hy => cA.map_act n (qh H k) e y hy) ?_ p pct hp
  · simp only [map_one]; exact (cA.act n).one_smul c
  · simp only [map_mul]; exact (cA.act n).mul_smul _ _ c
  · have h3 : qh H k • (map n c 0 : Fx H (Xc A)) = map n c 0 := by
      rw [← cA.map_act n (qh H k) c 0 (Metric.mem_closedBall_self zero_le_one)]
      exact congrArg (fun e => map n e (0 : Fin n → ℝ)) hc
    have h4 := F'g k (map n c 0)
    rw [h3] at h4
    have h5 := F'0 (map n c 0)
    have h6 : (Fr1G3.sc χ m (Multiplicative.toAdd k).val)⁻¹ = 1 := by
      by_contra h7
      have h8 : ((Fr1G3.sc χ m (Multiplicative.toAdd k).val)⁻¹ - 1) • F' (map n c 0) = 0 := by rw [sub_smul, one_smul, ← h4, sub_self]
      exact (smul_eq_zero.1 h8).elim (fun h => h7 (sub_eq_zero.1 h)) h5
    rw [inv_eq_one, sc_eq, pr.pow_eq_one_iff_dvd] at h6
    have h7 : (Multiplicative.toAdd k).val = 0 := Nat.eq_zero_of_dvd_of_lt h6 (ZMod.val_lt _)
    exact Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).1 h7)
  · rw [cC]
    nlinarith [chi]
end Main
end MilnorFibres.PlaneGraph
end
#print axioms MilnorFibres.PlaneGraph.cpf_ray
#print axioms MilnorFibres.PlaneGraph.plane_graph
