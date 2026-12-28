/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.FixedSetLine
import MilnorFibres.ShortProofs.PlaneGraph

/-!
# Section 7.1: the embedding of the complex by the printed formula, and a subdivision in which the fixed sets are subcomplexes

PRINTED TEXT (Section 7.1): "We embed $|\Delta|$ in $\Kper$ by $\sum t_vv\mapsto\Psi(\sum t_v\rho_1(v))$. It meets each ray of $\Kper$ in one point. Fix a good form $f$ and let $Y=\{f=1\}$. We subdivide $\Delta$ such that all fixed sets are subcomplexes."

HAND PROOF. (1) The linear map `x = ∑ t_v v ↦ ∑ t_v ρ_1(v)` is continuous, commutes with `G`, and its values are in the cone `C_1` without `0`; a point of this cone has unique coefficients `≥ 0` with support in a face. So it is one-to-one, and it meets each ray of the cone once: divide the coefficients by their sum. `Ψ` is a homeomorphism that commutes with `G` and maps rays to rays (`Ψ(r^κ z) = r Ψ(z)`), and `K_per` is `Ψ(C_1)` without `0`. So the composition has the same properties for `K_per`. `|Δ|` is compact, so the map is a homeomorphism onto a closed set.
(2) Let `Δ'` be the barycentric subdivision: the vertices are the nonempty faces of `Δ`, the faces are the chains. The map `|Δ'| → |Δ|` that sends a face to its barycentre and is linear on each chain is a homeomorphism and commutes with `G`. Let `H` be a subgroup and `Δ'_H` the set of the chains all of whose members are fixed by `H`; it is a subcomplex. Let `y` be a point of `|Δ'|` that `H` fixes, with `y_q ≠ 0`, and `g` in `H`. Then `y_(g⁻¹q) = y_q ≠ 0`, so `q` and `g⁻¹q` are in one chain; they have the same number of vertices, so they are equal. So the support of `y` is in `Δ'_H`. The converse is clear.

FIDELITY. `G = GG cs D = W × μ_D`, `D = mh+2`. `HXP3T95HT.R (Kx χ m)` is `|Δ|`: the functions `x ≥ 0` on the vertices with sum `1` and support in a face (`x_v = t_v`), with the topology of the coordinates; `actD` is the action of `G` (Proposition 3.7). `rc χ (vv v)` is the vector `ρ_1(v)` in the coordinates of `V_ℂ = B → ℂ`. `Φ'` is any period map in the direction `V_ℂ → C`, with `IsHolForm`; `Ps Φ'` is the same map in the coordinates `B → ℂ`, and `(Ps Φ').symm` is the paper's `Ψ`; the map of Theorem 3.5 has this property (`PeriodExistence.period_map`). `SETCMP.KC cs χ st m Φ'` is `K_per` (`PeriodCone.period_cone`, first clause: `Ψ(C_1)` without `0`).
`embedding`: the printed map is a closed embedding (`Topology.IsClosedEmbedding`) of `|Δ|` in `V_ℂ`, its values are in `K_per`, it commutes with `G`, and for each `z` in `K_per` exactly one point of its image is on the ray of `z`.
`fixed_subcomplexes`: `chK (Kx χ m)` is the barycentric subdivision (finite set of the chains of nonempty faces; `Fc` is the type of the nonempty faces), a complex; there is a homeomorphism `s` of its realization to `|Δ|`, given by `(s y)_v = ∑_(q ∋ v) y_q/|q|`, that commutes with `G`, and for each subgroup `H` of `G` the chains of the faces that `H` fixes form a subcomplex, whose realization `s` maps onto the fixed set `|Δ|^H`. One subdivision serves for all `H`. `W` finite irreducible, `m ≥ 2`. No cited theorem.

Reader verdicts:
- `MilnorFibres.StageEmbedding.embedding`: STRONGER, Section 7.1, the embedding formula, one point on each ray of K_per: The printed formula with Psi the inverse of Phi; exactly one image point on each ray; it adds that the embedding is closed and G-equivariant. The period map is a premise; `MilnorFibres.PeriodExistence.period_map` gives its existence.
- `MilnorFibres.StageEmbedding.fixed_subcomplexes`: STRONGER, Section 7.1, a subdivision in which all fixed sets are subcomplexes: One barycentric subdivision serves every subgroup H of G; it adds the explicit map and its G-equivariance; no hypothesis beyond W irreducible, a colouring and m >= 2.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.StageEmbedding
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN
open N3REC HXP3T95HT MILROT Z3Flat Z3Per MilnorFibres.RealLocus MilnorFibres.PeriodCone MilnorFibres.FixedSetLine

section Sub
variable {G V : Type} [Group G] [Fintype V] [DecidableEq V] [MulAction G V] {K : Finset (Finset V)} [GInv G K]

/-- the chains of the faces that `H` fixes -/
def FixC (K : Finset (Finset V)) [GInv G K] (H : Subgroup G) : Finset (Finset (Fc K)) := by
  classical exact (chK K).filter fun c => ∀ q ∈ c, ∀ g ∈ H, g • q = q
theorem mem_FixC {H : Subgroup G} {c : Finset (Fc K)} : c ∈ FixC K H ↔ c ∈ chK K ∧ ∀ q ∈ c, ∀ g ∈ H, g • q = q := by classical simp [FixC]

theorem chK_cx : F1.IsComplex (chK K) :=
  ⟨mem_chK.2 fun a ha => (Finset.notMem_empty a ha).elim, fun s hs t ht => mem_chK.2 ((mem_chK.1 hs).sub ht)⟩
theorem FixC_cx (H : Subgroup G) : F1.IsComplex (FixC K H) :=
  ⟨mem_FixC.2 ⟨chK_cx.1, fun a ha => (Finset.notMem_empty a ha).elim⟩, fun s hs t ht => mem_FixC.2 ⟨chK_cx.2 s (mem_FixC.1 hs).1 t ht, fun q hq => (mem_FixC.1 hs).2 q (ht hq)⟩⟩

/-- the points of the subdivision that `H` fixes -/
theorem fix_iff (H : Subgroup G) (y : R (chK K)) : (∀ g ∈ H, g • y = y) ↔ y.1 ∈ HXP3T95HW.Coord (FixC K H) := by
  classical
  have ap : ∀ (g : G) q, (g • y).1 q = y.1 (g⁻¹ • q) := fun _ _ => rfl
  obtain ⟨y0, y1, c, hc, yc⟩ := mem_co.1 y.2
  constructor
  · intro h
    refine mem_co.2 ⟨y0, y1, c.filter fun q => y.1 q ≠ 0, mem_FixC.2 ⟨chK_cx.2 c hc _ (Finset.filter_subset _ _), fun q hq g hg => ?_⟩, fun q hq => ?_⟩
    · obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hq
      have h1 : y.1 (g • q) = y.1 q := by
        have h2 := congrArg (fun y : R (chK K) => y.1 (g • q)) (h g hg)
        simp only [ap, inv_smul_smul] at h2
        exact h2.symm
      have h3 : g • q ∈ c := by_contra fun h4 => q2 (h1.symm.trans (yc _ h4))
      exact (mem_chK.1 hc).eq h3 q1 (Fc.smul_card g q)
    · by_contra h4
      exact hq (Finset.mem_filter.2 ⟨by_contra fun h5 => h4 (yc q h5), h4⟩)
  · intro h g hg
    obtain ⟨-, -, d, hd, yd⟩ := mem_co.1 h
    refine Subtype.ext (funext fun q => ?_)
    rw [ap]
    by_cases h1 : q ∈ d
    · rw [(mem_FixC.1 hd).2 q h1 _ (H.inv_mem hg)]
    · by_cases h2 : g⁻¹ • q ∈ d
      · have h3 := (mem_FixC.1 hd).2 _ h2 g hg
        rw [smul_inv_smul] at h3
        exact (h1 (by rw [h3]; exact h2)).elim
      · rw [yd _ h1, yd _ h2]

/-- the subdivision, for any complex with a group action -/
theorem subdivide (hK : F1.IsComplex K) : ∃ s : R (chK K) ≃ₜ R K, (∀ y v, (s y).1 v = ∑ q, y.1 q * if v ∈ q.s then ((q.s.card : ℝ))⁻¹ else 0) ∧ (∀ (g : G) y, s (g • y) = g • s y) ∧
    ∀ H : Subgroup G, s '' {y | y.1 ∈ HXP3T95HW.Coord (FixC K H)} = {x | ∀ g ∈ H, g • x = x} := by
  haveI := co_compact (L := chK K)
  let s : R (chK K) ≃ₜ R K := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (sd K) ⟨MilnorFibres.PlaneGraph.sd_inj, MilnorFibres.PlaneGraph.sd_surj hK⟩) (sd K).continuous
  have sg : ∀ (g : G) y, s (g • y) = g • s y := fun g y => sd_smul g y
  refine ⟨s, fun y v => rfl, sg, fun H => Set.ext fun x => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩ g hg
    rw [← sg, (fix_iff H y).2 hy g hg]
  · obtain ⟨y, rfl⟩ := s.surjective x
    exact ⟨y, (fix_iff H y).1 fun g hg => s.injective ((sg g y).trans (h g hg)), rfl⟩
end Sub

section Main
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {m : ℕ}
variable (hM : F16.IsIrreducible M) (hm2 : 2 ≤ m) {st : B → B}

include hM hm2 in
theorem kx_cx : F1.IsComplex (Kx χ m) := ⟨kx_empty hM χ hm2, fun s hs t ht =>
  mem_Kx.2 ((FUSSRAY.cpf_cx (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl (by omega : 1 ≤ m)).2 _ (mem_Kx.1 hs) _ (Finset.image_subset_image ht))⟩

/-- **one subdivision of the complex in which all fixed sets are subcomplexes** -/
theorem fixed_subcomplexes : letI := vtA hM χ hm2; haveI := ginv χ hM hm2; letI := actD χ hM hm2
    F1.IsComplex (chK (Kx χ m)) ∧
    ∃ s : R (chK (Kx χ m)) ≃ₜ R (Kx χ m), (∀ y v, (s y).1 v = ∑ q, y.1 q * if v ∈ q.s then ((q.s.card : ℝ))⁻¹ else 0) ∧
      (∀ (g : GG cs (m * χ.order + 2)) y, s (g • y) = g • s y) ∧
      ∀ H : Subgroup (GG cs (m * χ.order + 2)), F1.IsComplex (FixC (Kx χ m) H) ∧ FixC (Kx χ m) H ⊆ chK (Kx χ m) ∧
        s '' {y | y.1 ∈ HXP3T95HW.Coord (FixC (Kx χ m) H)} = FixD χ hM hm2 H := by
  letI := vtA hM χ hm2
  haveI := ginv χ hM hm2
  obtain ⟨s, h1, h2, h3⟩ := subdivide (G := GG cs (m * χ.order + 2)) (kx_cx χ hM hm2)
  exact ⟨chK_cx, s, h1, h2, fun H => ⟨FixC_cx H, fun c hc => (mem_FixC.1 hc).1, h3 H⟩⟩

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

/-- the printed map `∑ t_v v ↦ Ψ(∑ t_v ρ_1(v))` -/
def emb (Φ' : VC cs ≃ₜ VC cs) (x : R (Kx χ m)) : B → ℂ := (Ps Φ').symm (∑ v, x.1 v • rc χ (m := m) (vv v))

include hM hm2 hst in
/-- **the printed embedding of the complex in the period cone** -/
theorem embedding {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') : letI := actD χ hM hm2
    Topology.IsClosedEmbedding (emb χ (m := m) Φ') ∧ (∀ x, emb χ (m := m) Φ' x ∈ SETCMP.KC cs χ st m Φ') ∧
    (∀ (g : GG cs (m * χ.order + 2)) x, emb χ (m := m) Φ' (g • x) = g • emb χ (m := m) Φ' x) ∧
    ∀ z ∈ SETCMP.KC cs χ st m Φ', ∃! y, y ∈ Set.range (emb χ (m := m) Φ') ∧ ∃ r : ℝ, 0 < r ∧ y = r • z := by
  letI := vtA hM χ hm2
  haveI := ginv χ hM hm2
  haveI : NeZero (m * χ.order + 2) := ⟨by omega⟩
  haveI := co_compact (L := Kx χ m)
  have uq := fun s (hs : s ∈ Kx χ m) t (ht : t ∈ Kx χ m) a b a0 b0 a1 b1 e => kx_uq hM χ hm2 hs ht (a := a) (b := b) a0 b0 a1 b1 e
  obtain ⟨e, he⟩ := cplx_ray (G := GG cs (m * χ.order + 2)) (L := Kx χ m) (fun v => rc χ (m := m) (vv v)) (fun g v => mvx_rc hM χ hm2 g v) (kx_empty hM χ hm2) uq (CC hM χ hm2 hst hH) (CC_iff hM χ hm2 hst hH)
  obtain ⟨F, hF, -⟩ := cplx_he (G := GG cs (m * χ.order + 2)) (L := Kx χ m) (fun v => rc χ (m := m) (vv v)) (fun g v => mvx_rc hM χ hm2 g v) (kx_empty hM χ hm2) uq (CC hM χ hm2 hst hH) (CC_iff hM χ hm2 hst hH)
  have eF : ∀ x, emb χ (m := m) Φ' x = (Ps Φ').symm (F x).1 := fun x => by rw [hF]; rfl
  have he' : ∀ x, e x = Ray.mk (F x) := fun x => by
    have h1 : ∑ v, x.1 v • rc χ (m := m) (vv v) ∈ CC hM χ hm2 hst hH := by rw [← hF]; exact (F x).2
    rw [he x h1]; congr 1; exact Subtype.ext (hF x).symm
  have ec : Continuous (emb χ (m := m) Φ') := ((Ps Φ').symm.continuous.comp (continuous_subtype_val.comp F.continuous)).congr fun x => (eF x).symm
  -- two values on one ray
  have ei : ∀ x y (r : ℝ), 0 < r → emb χ (m := m) Φ' y = r • emb χ (m := m) Φ' x → y = x := fun x y r hr h => by
    rw [eF, eF] at h
    obtain ⟨s, hs, h2⟩ := MilnorFibres.PlaneGraph.Ps_scale' hM hm2 hst hH hr h
    refine e.injective ?_
    rw [he', he', eq_comm, Ray.eq]
    exact ⟨s, hs, h2⟩
  have eK : ∀ x, emb χ (m := m) Φ' x ∈ SETCMP.KC cs χ st m Φ' := fun x => by rw [eF]; exact (F x).2
  refine ⟨ec.isClosedEmbedding fun x y h => ei y x 1 one_pos (by rw [one_smul]; exact h), eK, fun g x => ?_, fun z hz => ?_⟩
  · have h1 : (F (g • x)).1 = g • (F x).1 := by
      rw [hF, hF]
      change ∑ v, x.1 (g⁻¹ • v) • rc χ (m := m) (vv v) = _
      rw [Finset.smul_sum, ← Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm (VT χ m))]
      refine Finset.sum_congr rfl fun v _ => ?_
      change x.1 (g⁻¹ • g • v) • rc χ (m := m) (vv (g • v)) = _
      rw [inv_smul_smul, smul_comm g (x.1 v)]
      exact congrArg (x.1 v • ·) (mvx_rc hM χ hm2 g v)
    rw [eF, eF, h1, Psi_G χ hH]
  · have h1 : Ps Φ' z ∈ CC hM χ hm2 hst hH := by
      change (Ps Φ').symm (Ps Φ' z) ∈ KK hM χ hm2 hst hH; rw [Homeomorph.symm_apply_apply]; exact hz
    obtain ⟨x, hx⟩ := e.surjective (Ray.mk ⟨_, h1⟩)
    rw [he', Ray.eq] at hx
    obtain ⟨s, hs, h2⟩ := hx
    obtain ⟨r, hr, h3⟩ := Ps_scale χ hM hm2 hst hH hs (F x).1
    have h4 : z = r • emb χ (m := m) Φ' x := by
      rw [eF, ← h3]
      have h5 : Ps Φ' z = s • (F x).1 := h2
      rw [← h5, Homeomorph.symm_apply_apply]
    refine ⟨_, ⟨⟨x, rfl⟩, r⁻¹, inv_pos.2 hr, by rw [h4, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩, ?_⟩
    rintro _ ⟨⟨y, rfl⟩, t, ht, h6⟩
    rw [h4, smul_smul] at h6
    rw [ei x y _ (mul_pos ht hr) h6]
end Main
end MilnorFibres.StageEmbedding
end
#print axioms MilnorFibres.StageEmbedding.embedding
#print axioms MilnorFibres.StageEmbedding.fixed_subcomplexes
