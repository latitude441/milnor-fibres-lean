/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevels.FanUniqueness
public import Library.MilnorLevels.FanZeta
public import Library.MilnorLevels.RankOneComplex
public import Library.MilnorTools.FacesOne

@[expose] public section

/-!
# The fan of the m-cluster complex: existence, uniqueness, level one and rank one

HAND PROOF. Let `ζ = exp(πi/(mh+2))`. The file puts together three facts on a complete fan whose rays are the rays `ρ_ν(v)` (`v` a vertex of `CPF^(m)(W)`, `ν` one of two copies) and in which each copy spans the cones of
`CPF^(m)(W)`. (1) Existence (`fan_ex`): for `m = 1` it is the image of the doubled cluster fan, which is complete and has the symmetry `ζ`; for `m ≥ 2` it is the fan of the library for the level `m`. (2) Uniqueness: by `FANUNIQ.ray_fan_eq` two
such fans have the same cones, and by `FANUNIQ.lab_eq` the labels agree. So there is exactly one (`EXACTLYONE`), and for `m = 1` it is the image of the doubled cluster fan (`ATONE`). (3) Rank one (`RANKONE`): `W` acts by `±1`, the vertices
are one orbit of length `m h + 2 = 2m + 2`, and by `FUSSA1.unitProof_FUSSA1` the maximal cones are the `4m + 4` sectors between `ζ^j ω` and `ζ^(j+1) ω`.

FIDELITY. This is a support file; it states no printed result by itself. The remarks of the paper on level one have their own statements in the folder `MilnorFibres/`.
-/

namespace FANONE

open F1 F16 F74 FUSS FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder F16.CPFVtx.linearOrder F74.XiVtx.linearOrder

/-- **(1) EXACTLY ONE FAN, FOR EVERY `m ≥ 1`.** Let `W` be finite and irreducible of any rank, with either colouring, and `m ≥ 1`.
(a) There is exactly one fan `Φ` as in `IsFan`. (b) It is a labelled fan (`FANUNIQ.LabFan`): `W`, multiplication by `ζ = exp(πi/(mh+2))` and complex conjugation keep it, and act on its rays by the
vertex maps `w`, `(1, v) ↦ (2, v) ↦ (1, R^(-1) v)` and `S`. (c) There is exactly one set of cones that is the set of the cones of a labelled fan, with any rays. -/
def EXACTLYONE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    (∃! Φ, IsFan cs χ m Φ) ∧
    (∀ Φ, IsFan cs χ m Φ → FANUNIQ.LabFan cs χ m (fun a => ray χ m a.cp a.vx) Φ) ∧
    ∃! 𝒞 : Set (Set ((B →₀ ℝ) × (B →₀ ℝ))), ∃ r X, FANUNIQ.LabFan cs χ m r X ∧ 𝒞 = {C | ∃ c ∈ X, C = coneOf r c}

/-- **(2) FOR `m = 1` THE FAN IS THE DOUBLED CLUSTER FAN.** Let `W` be finite and irreducible, with either colouring, `ω` the fundamental weights and `k` the decoration (the positions `p` modulo `2(h+2)`).
(a) The faces of `CPF^(1)(W)` are the images of the faces of `CPF(W)`, and the vectors `ρ₁(v)`, `ρ₂(v)` are the same in the two models. (b) The fan of (1) for `m = 1` is the image of the doubled
cluster fan `Xi`. (c) The cones of each labelled fan for `m = 1`, with any rays, are the cones of the doubled cluster fan. (d) In the model of `CPF(W)`: a complete simplicial fan
on the rays `ρ₁(v)`, `ρ₂(v)` for which each copy induces `CPF(W)` is the doubled cluster fan, and the doubled cluster fan is such a fan. -/
def ATONE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ),
    IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      ((∀ (b : Bool) (s : Finset (CPFVtx B)), s ∈ cpf cs χ ↔ (s.image fun v => (one ⟨b, v⟩).vx) ∈ P1OF.cpfL cs χ 1) ∧
        (∀ f ∈ P1OF.cpfL cs χ 1, ∃ s ∈ cpf cs χ, f = s.image fun v => (one ⟨false, v⟩).vx) ∧
        ∀ v : XiVtx B, v.vtx ∈ verts (cpf cs χ) → ray χ 1 (one v).cp (one v).vx = xiRay χ k v) ∧
      (∀ Φ, IsFan cs χ 1 Φ ↔ Φ = (Xi cs χ ω k).image fun c => c.image one) ∧
      (∀ r X, FANUNIQ.LabFan cs χ 1 r X → {C | ∃ c ∈ X, C = coneOf r c} = FANZETA.cones cs χ ω k) ∧
      ∀ Φ : Finset (Finset (XiVtx B)),
        (IsCompleteFan ⊤ (xiRay χ k) Φ ∧ ∀ (b : Bool) (s : Finset (CPFVtx B)), s.image (XiVtx.mk b) ∈ Φ ↔ s ∈ cpf cs χ) ↔ Φ = Xi cs χ ω k

/-- **(3) RANK ONE.** Let `W` be of type `A_1` with the node `i`, `ω` the fundamental weight (`⟨α_i, ω⟩ = 1` for `⟨u, v⟩ = 2 B(u, v)`, so that `α_i` has the square length 2) and `m ≥ 1`. Then `h = 2`,
`L = mh + 2 = 2m + 2`, `ζ = exp(πi/L)`; let `ζ^j ω` be the vector `rotL (πj/L) (ω, 0)`. Let `e = 0` for `i` in `I_0` and `e = m` for `i` in `I_1`.
(o) There are `m + 1` labels `a`, no two of them are compatible (each face has at most one vertex), and each label has the two vertices `(a, ω)` and `(a, -ω)`.
The positions of the labels are `0, 2, …, 2m` for `i` in `I_0` and `1, 3, …, 2m + 1` for `i` in `I_1`.
(a) The vectors `ζ^j ω`, `0 ≤ j < 2L = 4m + 4`, are different, and `ζ^(j+2L) ω = ζ^j ω`. (b) `v ↦ ρ₁(v)` is a bijection from the vertices onto the `ζ^j ω` with `j ≡ e` modulo 2, and `v ↦ ρ₂(v)` is a
bijection onto the `ζ^j ω` with `j ≡ e + 1` modulo 2. (c) The fan of (1) has `4m + 4` maximal cones, and they are the sectors between `ζ^j ω` and `ζ^(j+1) ω`, `0 ≤ j < 4m + 4`. -/
def RANKONE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → Fintype.card B = 1 →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ (i : B) (ω : B →₀ ℝ), 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) ω = 1 →
    ∀ (z : ℤ → (B →₀ ℝ) × (B →₀ ℝ)), (∀ j, z j = ROTCM.rotL B (Real.pi * (j : ℝ) / (2 * (m : ℝ) + 2)) (ω, 0)) → ∀ e : ℤ, e = (if χ.colour i then (m : ℤ) else 0) →
      χ.order = 2 ∧
      (((verts (P1OF.cpfL cs χ m)).image fun v => (v.root, v.colour)).card = m + 1 ∧ (∀ s ∈ P1OF.cpfL cs χ m, s.card ≤ 1) ∧
        ∀ v ∈ verts (P1OF.cpfL cs χ m), ∀ y, (⟨v.root, v.colour, y⟩ : FussVtx B) ∈ verts (P1OF.cpfL cs χ m) ↔ y = ω ∨ y = -ω) ∧
      ((verts (P1OF.cpfL cs χ m)).image fun v => P1OF.pos χ m (v.root, v.colour)) = (Finset.range (2 * m + 2)).filter (fun p => p % 2 = if χ.colour i then 1 else 0) ∧
      (Set.InjOn z {j | 0 ≤ j ∧ j < 4 * m + 4} ∧ ∀ j, z (j + (4 * m + 4)) = z j) ∧
      (∀ b : Bool, Set.BijOn (ray χ m b) (verts (P1OF.cpfL cs χ m)) {y | ∃ j : ℤ, 0 ≤ j ∧ j < 4 * m + 4 ∧ j % 2 = (e + if b then 1 else 0) % 2 ∧ y = z j}) ∧
      ∀ Φ, IsFan cs χ m Φ → (facets Φ).card = 4 * m + 4 ∧
        {K | ∃ c ∈ facets Φ, K = coneOf (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) c} =
          {K | ∃ j : ℤ, 0 ≤ j ∧ j < 4 * m + 4 ∧ K = {y | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ y = s • z j + t • z (j + 1)}}

def UNIT_FANONE : Prop := EXACTLYONE ∧ ATONE ∧ RANKONE

end FANONE

namespace FANONE

open F1 F16 F74 FUSS FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder F16.CPFVtx.linearOrder F74.XiVtx.linearOrder

section One

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "Vx" => FUSS.FussVtx B

local notation "J" => N3Mixed.jv (B := B)

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

omit [Fintype B] [DecidableEq B] in
/-- a vertex map of `Xi` that is a linear map on the rays gives the vertex map of the image -/
theorem ph_map {Φ : Finset (Finset (XiVtx B))} (T : Cop Bool Vx → Cop Bool Vx) (T' : XiVtx B → XiVtx B) (hT : ∀ c ∈ Φ, ∀ v ∈ c, one (T' v) = T (one v))
    (hΦ : ∀ c ∈ Φ, c.image T' ∈ Φ) {c : Finset (Cop Bool Vx)} (hc : c ∈ Φ.image fun c => c.image one) : c.image T ∈ Φ.image fun c => c.image one := by
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
  refine Finset.mem_image.2 ⟨_, hΦ d hd, ?_⟩
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun v hv => hT d hd v hv

include hM in
/-- the vertex maps of a labelled fan act on the rays as the linear maps -/
theorem laws {m : ℕ} (hm : 1 ≤ m) (a : Cop Bool Vx) (ha : a.vx ∈ verts (P1OF.cpfL cs χ m)) :
    (∀ w : W, (lft (fun _ => R3EVEN.fuAct cs w) a).vx ∈ verts (P1OF.cpfL cs χ m) ∧
      ray χ m (lft (fun _ => R3EVEN.fuAct cs w) a).cp (lft (fun _ => R3EVEN.fuAct cs w) a).vx = wL cs w (ray χ m a.cp a.vx)) ∧
    ((FUSSA1.zt χ m a).vx ∈ verts (P1OF.cpfL cs χ m) ∧
      ray χ m (FUSSA1.zt χ m a).cp (FUSSA1.zt χ m a).vx = ROTCM.rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ray χ m a.cp a.vx)) ∧
    (lft (S12 χ m) a).vx ∈ verts (P1OF.cpfL cs χ m) ∧ ray χ m (lft (S12 χ m) a).cp (lft (S12 χ m) a).vx = cj (ray χ m a.cp a.vx) := by
  have hR := (unitProof_FUSSRAY B W M cs hM χ m hm).1
  have hI : ∀ (n : ℕ) (v : Vx), v ∈ verts (P1OF.cpfL cs χ m) → (R3EVEN.fuR χ m)^[n] v ∈ verts (P1OF.cpfL cs χ m) := by
    intro n
    induction n with
    | zero => exact fun v hv => hv
    | succ n ih => intro v hv; rw [Function.iterate_succ_apply']; exact (hR _ (ih v hv)).2.1
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ hm
  refine ⟨fun w => ⟨((hR a.vx ha).1 w).1, ((hR a.vx ha).1 w).2 a.cp⟩, ⟨FANUNIQ.zt_vert cs χ hM hm hV ha, ?_⟩, ?_, ?_⟩
  · obtain ⟨b, v⟩ := a
    cases b
    · exact (hR v ha).2.2.2.1.symm
    · have h4 := FANUNIQ.zt_vert cs χ hM hm hV (a := ⟨true, v⟩) ha
      change (R3EVEN.fuR χ m)^[m * χ.order + 1] v ∈ _ at h4
      have h5 := (hR _ h4).2.2.2.2.1
      rw [← Function.iterate_succ_apply' (R3EVEN.fuR χ m), show (m * χ.order + 1).succ = m * χ.order + 2 from rfl,
        ((unitProof_FUSSRAY B W M cs hM χ m hm).2.2.2.1 v ha).1] at h5
      exact h5.symm
  · obtain ⟨b, v⟩ := a
    cases b
    · exact hI _ _ (hR v ha).2.2.1
    · exact hI _ _ (hR v ha).2.2.1
  · obtain ⟨b, v⟩ := a
    cases b
    · exact (hR v ha).2.2.2.2.2.1.symm
    · exact (hR v ha).2.2.2.2.2.2.symm

include hM in
/-- a fan on the rays `ρ_ν(v)` that `W`, `ζ` and conjugation keep is a labelled fan -/
theorem lab_of {m : ℕ} (hm : 1 ≤ m) {Φ : Finset (Finset (Cop Bool Vx))} (h : IsFan cs χ m Φ) (h1 : ∀ w : W, ∀ c ∈ Φ, c.image (lft fun _ => R3EVEN.fuAct cs w) ∈ Φ)
    (h2 : ∀ c ∈ Φ, c.image (FUSSA1.zt χ m) ∈ Φ) (h3 : ∀ c ∈ Φ, c.image (lft (S12 χ m)) ∈ Φ) : FANUNIQ.LabFan cs χ m (fun a => ray χ m a.cp a.vx) Φ :=
  ⟨h.1, h.2, h1, h2, h3, fun w a ha => ⟨1, one_pos, by rw [one_smul]; exact ((laws cs χ hM hm a ha).1 w).2⟩, fun a ha => ⟨1, one_pos, by rw [one_smul]; exact (laws cs χ hM hm a ha).2.1.2⟩,
    fun a ha => ⟨1, one_pos, by rw [one_smul]; exact (laws cs χ hM hm a ha).2.2.2⟩⟩

include hM hω hk in
/-- **the doubled cluster fan is a labelled fan** -/
theorem ph_lab : FANUNIQ.LabFan cs χ 1 (fun a => ray χ 1 a.cp a.vx) (Ph cs χ ω k) := by
  have hZ := (FANZETA.unitProof_FANZETA B W M cs hM χ ω hω k hk).2
  have h1 : Real.pi / (((1 : ℕ) : ℝ) * (χ.order : ℝ) + 2) = Real.pi / ((χ.order : ℝ) + 2) := by rw [Nat.cast_one, one_mul]
  refine lab_of cs χ hM le_rfl (ph_fan cs χ hM hω hk) (fun w c hc => ph_map _ (ROTCM.liftXi (act cs w)) (fun d hd v hv => ?_) (fun d hd => ROTCM.Xi_act cs χ ω k w hd) hc)
    (fun c hc => ph_map _ (FANZETA.Zv χ) (fun d hd v hv => ?_) (fun d hd => FANZETA.Xi_zeta cs hM χ hω k hk hd) hc)
    (fun c hc => ph_map _ (xiT χ (1 : W)) (fun d hd v hv => ?_) (fun d hd => ?_) hc)
  · have hv' := xi_v cs χ hd hv
    obtain ⟨h2, h3⟩ := (hZ v.vtx hv').1 w
    obtain ⟨h4, h5⟩ := (laws cs χ hM le_rfl (one v) (vert_one cs χ hM hv')).1 w
    refine ray_inj cs χ hM le_rfl (vert_one cs χ hM h2) h4 ?_
    rw [ray_one cs χ hM hk (ROTCM.liftXi (act cs w) v) h2, h5, ray_one cs χ hM hk v hv']
    exact (h3 v.half).symm
  · have hv' := xi_v cs χ hd hv
    obtain ⟨h4, h5⟩ := (laws cs χ hM le_rfl (one v) (vert_one cs χ hM hv')).2.1
    rw [ray_one cs χ hM hk v hv', h1] at h5
    obtain ⟨-, ⟨h2, h3, h6⟩, -⟩ := hZ v.vtx hv'
    obtain ⟨b, v⟩ := v
    cases b
    · refine ray_inj cs χ hM le_rfl (vert_one cs χ hM hv') h4 ?_
      rw [ray_one cs χ hM hk (FANZETA.Zv χ ⟨false, v⟩) hv', h5]; exact h3.symm
    · refine ray_inj cs χ hM le_rfl (vert_one cs χ hM h2) h4 ?_
      rw [ray_one cs χ hM hk (FANZETA.Zv χ ⟨true, v⟩) h2, h5]; exact h6.symm
  · have hv' := xi_v cs χ hd hv
    obtain ⟨h4, h5⟩ := (laws cs χ hM le_rfl (one v) (vert_one cs χ hM hv')).2.2
    rw [ray_one cs χ hM hk v hv'] at h5
    obtain ⟨-, -, h2, h3, h6, h7⟩ := hZ v.vtx hv'
    have hT : xiT χ (1 : W) v = if v.half then ⟨true, SRx χ v.vtx⟩ else ⟨false, Sx χ v.vtx⟩ := by
      obtain ⟨b, v⟩ := v
      have := F74.Def.act_one cs v
      cases b <;> simp only [xiT, Tmap, this] <;> rfl
    rw [hT]
    obtain ⟨b, v⟩ := v
    cases b
    · refine ray_inj cs χ hM le_rfl (vert_one cs χ hM h2) h4 ?_
      rw [h5]; exact (ray_one cs χ hM hk ⟨false, Sx χ v⟩ h2).trans h6.symm
    · refine ray_inj cs χ hM le_rfl (vert_one cs χ hM h3) h4 ?_
      rw [h5]; exact (ray_one cs χ hM hk ⟨true, SRx χ v⟩ h3).trans h7.symm
  · have h := F78.xiSym_glue B W M cs hM χ ω hω k hk 1
    unfold XiSymAt at h
    rw [← h]; exact Finset.mem_image_of_mem _ hd

end One

theorem fan_ex {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) :
    ∃ Φ, FANUNIQ.LabFan cs χ m (fun a => ray χ m a.cp a.vx) Φ := by
  rcases Nat.lt_or_ge m 2 with h | h
  · obtain rfl : m = 1 := by omega
    obtain ⟨⟨ω, k, hω, hk⟩, -⟩ := FANCOUNT.unitProof_FANCOUNT B W M cs hM χ
    exact ⟨_, ph_lab cs χ hM hω hk⟩
  · exact FANUNIQ.lab_ex cs χ hM h

theorem exactlyone : EXACTLYONE := by
  intro B W _ _ M _ _ cs hM χ m hm
  obtain ⟨Φ₀, h0⟩ := fan_ex cs hM χ hm
  have hu : ∀ Φ, IsFan cs χ m Φ → Φ = Φ₀ := fun Φ h => FANUNIQ.ray_fan_eq cs χ hM hm h.1 h0.fan h.2 h0.cop
  refine ⟨⟨Φ₀, ⟨h0.fan, h0.cop⟩, hu⟩, fun Φ h => hu Φ h ▸ h0, ⟨_, ⟨_, Φ₀, h0, rfl⟩, ?_⟩⟩
  rintro _ ⟨r, X, h, rfl⟩
  exact (FANUNIQ.lab_eq cs χ hM hm h h0).2.2

theorem atone : ATONE := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk
  have hP := ph_lab cs χ hM hω hk
  have hX := xi_fan cs χ hM hω hk
  refine ⟨⟨fun _ s => face_one cs χ hM s, fun f hf => (faces_one cs χ hM f).1 hf, ray_one cs χ hM hk⟩, fun Φ => ⟨fun h => ?_, fun h => ?_⟩, fun r X h => ?_, fun Φ => ⟨fun h => ?_, fun h => h ▸ hX⟩⟩
  · exact FANUNIQ.ray_fan_eq cs χ hM le_rfl h.1 hP.fan h.2 hP.cop
  · rw [h]; exact ph_fan cs χ hM hω hk
  · rw [(FANUNIQ.lab_eq cs χ hM le_rfl h hP).2.2]
    ext C
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      exact ⟨d, hd, cone_im one_inj fun a ha => ray_one cs χ hM hk a (xi_v cs χ hd ha)⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨_, Finset.mem_image_of_mem _ hd, (cone_im one_inj fun a ha => ray_one cs χ hM hk a (xi_v cs χ hd ha)).symm⟩
  ·
    have h1 : ∀ (b : Bool) (s : Finset (XiVtx B)), (∀ a ∈ s, a.half = b) → s = (s.image XiVtx.vtx).image (XiVtx.mk b) := by
      intro b s hs
      rw [Finset.image_image]
      ext a
      rw [Finset.mem_image]
      constructor
      · exact fun ha => ⟨a, ha, by rw [Function.comp, ← hs a ha]⟩
      · rintro ⟨a', ha', rfl⟩; rw [Function.comp, ← hs a' ha']; exact ha'
    refine FANUNIQ.fan_eq h.1 hX.1 XiVtx.half (fun _ => Fintype.card B) (by rw [Module.finrank_prod, Module.finrank_finsupp_self]) (fun b s hs => ?_) fun b s hs hb => ?_
    · rw [h1 b s hs, h.2, hX.2]
    · rw [h1 b s hb, h.2, face_one cs χ hM] at hs
      obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (m := 1) le_rfl
      obtain ⟨f, -, h2, h3⟩ := hV.pure _ hs
      rw [h1 b s hb]
      refine Finset.card_image_le.trans ?_
      rw [← Finset.card_image_of_injective _ (N3Mixed.jv_inj (B := B))]
      exact (Finset.card_le_card h2).trans h3.le

/-- the cone on two different rays -/
theorem cone_pair {U ι : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] (r : ι → U) {a b : ι} (h : a ≠ b) :
    coneOf r {a, b} = {y | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ y = s • r a + t • r b} := by
  ext y
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l a, l b, hl a (by simp), hl b (by simp), Finset.sum_pair h⟩
  · rintro ⟨s, t, hs, ht, rfl⟩
    refine ⟨fun x => if x = a then s else t, fun x _ => by dsimp only; split_ifs <;> assumption, ?_⟩
    rw [Finset.sum_pair h]
    dsimp only
    rw [ite_eq_left rfl, ite_eq_right h.symm]

section Rk

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
  (hB : Fintype.card B = 1)

local notation "Vx" => FUSS.FussVtx B

omit [DecidableEq B] in
include hB in
/-- in rank one `α = 2 ω` -/
theorem root_rk {i : B} {ω : B →₀ ℝ} (hω : 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) ω = 1) : (simpleRoot i : B →₀ ℝ) = (2 : ℝ) • ω := by
  have haa : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 := by
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, M.diagonal i]; simp
  have ha0 : (simpleRoot i : B →₀ ℝ) ≠ 0 := fun h => by rw [h] at haa; simp at haa
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (simpleRoot i : B →₀ ℝ) ha0).1 (by rw [Module.finrank_finsupp_self, hB]) ω
  rw [← hc, map_smul, smul_eq_mul, haa] at hω
  rw [← hc, smul_smul, show 2 * c = 1 by linarith, one_smul]

include hM hB in
/-- in rank one the orbit of the weight is `±ω` -/
theorem orb_rk {i : B} {ω : B →₀ ℝ} (hω : 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) ω = 1) {m : ℕ} (hm : 1 ≤ m) (x : ℤ × B) (hx : FUSSPL.IsPl χ x) (g : W) :
    F16.CoxeterSystem.geometricRepresentation cs g (FUSSPL.lv χ x) = ω ∨ F16.CoxeterSystem.geometricRepresentation cs g (FUSSPL.lv χ x) = -ω := by
  have hs : ∀ j : B, j = i := fun j => (Fintype.card_le_one_iff.1 hB.le) j i
  have haa : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 := by
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, M.diagonal i]; simp
  have ha0 : (simpleRoot i : B →₀ ℝ) ≠ 0 := fun h => by rw [h] at haa; simp at haa
  have hw : simpleRoot i = (2 : ℝ) • ω := root_rk hB hω
  have hpm : ∀ (g : W) (y : B →₀ ℝ), y ≠ 0 → F16.CoxeterSystem.geometricRepresentation cs g y = y ∨ F16.CoxeterSystem.geometricRepresentation cs g y = -y := fun g y hy =>
    FUSSA1.pm (F18.CoxFactor.mk B M W cs χ hM) hB g y hy
  obtain ⟨st, V, -, h1, -⟩ := FUSSPL.unitProof_FUSSPL B W M cs hM χ m hm
  have hd := (h1 x hx).2.1.2.2
  have hdne : FUSSPL.dv χ x ≠ 0 := fun h => by
    unfold FUSSPL.dv at h
    rw [hs x.2] at h
    exact ha0 (F16.Glue.geometricRepresentation_apply_injective cs _ (h.trans (map_zero _).symm))
  have hl0 : FUSSPL.lv χ x ≠ 0 := fun h => hdne (by rw [hd, h]; simp)
  have hd2 : FUSSPL.dv χ x = (2 : ℝ) • FUSSPL.lv χ x := by
    rcases hpm (χ.prod false * χ.prod true) _ hl0 with h | h
    · rw [h, sub_self] at hd; exact absurd hd hdne
    · rw [hd, h, two_smul, sub_neg_eq_add]
  have hdw : FUSSPL.dv χ x = (2 : ℝ) • F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ x.1) ω := by
    unfold FUSSPL.dv; rw [hs x.2, hw, map_smul]
  have hl : FUSSPL.lv χ x = F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ x.1) ω := smul_right_injective _ (two_ne_zero (α := ℝ)) (hd2.symm.trans hdw)
  have hw0 : ω ≠ 0 := fun h => ha0 (by rw [hw, h, smul_zero])
  rw [hl, ← F16.Glue.geometricRepresentation_mul_apply]
  exact hpm _ _ hw0

end Rk

theorem rankone : RANKONE := by
  intro B W _ _ M _ _ cs hM hB χ m hm i ω hω z hz e he
  obtain ⟨ho, -, Φ₁, ⟨hf1, hf2, -, -⟩, -, -, hcard, hfac⟩ := FUSSA1.unitProof_FUSSA1 B W M cs hM hB χ m hm
  have hs : ∀ j : B, j = i := fun j => (Fintype.card_le_one_iff.1 hB.le) j i
  have hm0 : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
  have hL : (m : ℝ) * (χ.order : ℝ) + 2 = 2 * (m : ℝ) + 2 := by rw [ho]; push_cast; ring
  have hw0 : ω ≠ 0 := fun h => by rw [h, map_zero, mul_zero] at hω; exact zero_ne_one hω
  have zadd : ∀ a b : ℤ, z (a + b) = ROTCM.rotL B (Real.pi * (b : ℝ) / (2 * (m : ℝ) + 2)) (z a) := by
    intro a b
    rw [hz, hz, ← ROTCM.rotL_add]
    congr 2
    push_cast; ring
  have zone : ∀ a : ℤ, z (a + 1) = ROTCM.rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (z a) := by
    intro a; rw [zadd, hL, Int.cast_one, mul_one]
  have zneg : ∀ a : ℤ, z (a + (2 * m + 2)) = -z a := by
    intro a
    rw [zadd, show Real.pi * (((2 * m + 2 : ℤ)) : ℝ) / (2 * (m : ℝ) + 2) = Real.pi by push_cast; field_simp, FANUNIQ.rot_pi]
  have zper : ∀ a n : ℤ, z (a + (4 * m + 4) * n) = z a := by
    intro a n
    rw [hz, hz, ROTCM.rotL_apply, ROTCM.rotL_apply,
      show Real.pi * ((a + (4 * m + 4) * n : ℤ) : ℝ) / (2 * (m : ℝ) + 2) = Real.pi * (a : ℝ) / (2 * (m : ℝ) + 2) + n * (2 * Real.pi) by push_cast; field_simp; ring,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have zinj : Set.InjOn z {j | 0 ≤ j ∧ j < 4 * m + 4} := by
    rintro a ⟨ha0, ha1⟩ b ⟨hb0, hb1⟩ h
    rw [hz, hz, ROTCM.rotL_apply, ROTCM.rotL_apply] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [smul_zero, sub_zero, add_zero] at h1 h2
    have h3 := smul_left_injective ℝ hw0 h1
    have h4 := smul_left_injective ℝ hw0 h2
    have h5 : Real.cos (Real.pi * (a : ℝ) / (2 * (m : ℝ) + 2) - Real.pi * (b : ℝ) / (2 * (m : ℝ) + 2)) = 1 := by
      rw [Real.cos_sub, h3, h4]; nlinarith [Real.sin_sq_add_cos_sq (Real.pi * (b : ℝ) / (2 * (m : ℝ) + 2))]
    have e1 : Real.pi * (a : ℝ) / (2 * (m : ℝ) + 2) - Real.pi * (b : ℝ) / (2 * (m : ℝ) + 2) = Real.pi / (2 * (m : ℝ) + 2) * ((a : ℝ) - b) := by ring
    have hc : 0 < Real.pi / (2 * (m : ℝ) + 2) := div_pos Real.pi_pos hm0
    have e2 : 2 * Real.pi = Real.pi / (2 * (m : ℝ) + 2) * (4 * m + 4) := by field_simp; ring
    have r1 : ((a : ℝ)) < 4 * m + 4 := by exact_mod_cast ha1
    have r2 : ((b : ℝ)) < 4 * m + 4 := by exact_mod_cast hb1
    have r3 : (0 : ℝ) ≤ a := by exact_mod_cast ha0
    have r4 : (0 : ℝ) ≤ b := by exact_mod_cast hb0
    rw [e1] at h5
    have h6 := (Real.cos_eq_one_iff_of_lt_of_lt (by rw [e2, ← mul_neg]; exact mul_lt_mul_of_pos_left (by linarith) hc)
      (by rw [e2]; exact mul_lt_mul_of_pos_left (by linarith) hc)).1 h5
    have h7 := (mul_eq_zero.1 h6).resolve_left hc.ne'
    have : (a : ℝ) = b := by linarith
    exact_mod_cast this
  obtain ⟨st, V, -, -, -, ⟨h3a, h3b, -⟩, hlb, -⟩ := FUSSPL.unitProof_FUSSPL B W M cs hM χ m hm
  have pl_ray : ∀ (x : ℤ × B), FUSSPL.IsPl χ x → ∀ (g : W) (b : Bool), ∃ K : ℤ, K % 2 = (e + if b then 1 else 0) % 2 ∧
      ray χ m b (V x (F16.CoxeterSystem.geometricRepresentation cs g (FUSSPL.lv χ x))) = z K := by
    intro x hx g b
    have hpar : ((m : ℤ) * x.1) % 2 = e % 2 := by
      unfold FUSSPL.IsPl at hx
      rw [hs x.2] at hx
      rw [he, hx]
      have h1 : (m : ℤ) * x.1 = 2 * ((m : ℤ) * (x.1 / 2)) + (m : ℤ) * (x.1 % 2) := by linear_combination (m : ℤ) * (Int.mul_ediv_add_emod x.1 2).symm
      rw [h1]
      rcases Int.emod_two_eq_zero_or_one x.1 with h | h <;> simp [h]
    have hb : (Real.pi * ((m : ℝ) * (x.1 : ℝ) + if b then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2)) =
        Real.pi * (((m : ℤ) * x.1 + if b then 1 else 0 : ℤ) : ℝ) / (2 * (m : ℝ) + 2) := by
      rw [hL]; congr 2; push_cast; rfl
    rw [(h3a x hx g).2 b, hb]
    rcases orb_rk cs χ hM hB hω hm x hx g with h | h
    · exact ⟨(m : ℤ) * x.1 + if b then 1 else 0, by omega, by rw [h, hz]⟩
    · refine ⟨((m : ℤ) * x.1 + if b then 1 else 0) + (2 * m + 2), by omega, ?_⟩
      rw [h, zneg, hz, ← map_neg]
      congr 1
      ext <;> simp
  have hred : ∀ K : ℤ, ∃ j : ℤ, 0 ≤ j ∧ j < 4 * m + 4 ∧ j % 2 = K % 2 ∧ z K = z j := by
    intro K
    have hp : (0 : ℤ) < 4 * m + 4 := by positivity
    refine ⟨K % (4 * m + 4), Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp, ?_, ?_⟩
    · have h1 := Int.mul_ediv_add_emod K (4 * m + 4)
      have h2 : (4 * (m : ℤ) + 4) * (K / (4 * m + 4)) = 2 * ((2 * m + 2) * (K / (4 * m + 4))) := by ring
      omega
    · conv_lhs => rw [← Int.emod_add_mul_ediv K (4 * m + 4)]
      exact zper _ _
  have hR := (unitProof_FUSSRAY B W M cs hM χ m hm).1
  have hrot : ∀ (b : Bool) (v : FussVtx B), v ∈ verts (P1OF.cpfL cs χ m) → ∀ K, ray χ m b v = z K → ∀ n : ℕ,
      (R3EVEN.fuR χ m)^[n] v ∈ verts (P1OF.cpfL cs χ m) ∧ ray χ m b ((R3EVEN.fuR χ m)^[n] v) = z (K - 2 * n) := by
    intro b v hv K hK n
    induction n with
    | zero => exact ⟨hv, by simpa using hK⟩
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      rw [Function.iterate_succ_apply']
      generalize (R3EVEN.fuR χ m)^[n] v = u at h1 h2
      have h3 := (hR u h1).2.1
      refine ⟨h3, ?_⟩
      have h4 : ROTCM.rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ROTCM.rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ray χ m b (R3EVEN.fuR χ m u))) = ray χ m b u := by
        cases b
        · rw [(hR _ h3).2.2.2.1, (hR u h1).2.2.2.2.1]
        · rw [(hR u h1).2.2.2.2.1, (hR u h1).2.2.2.1]
      have hinj := FANZETA.rotL_inj (B := B) (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2))
      refine hinj (hinj ?_)
      rw [h4, h2, ← zone, ← zone]
      congr 1; push_cast; ring
  have hbij : ∀ b : Bool, Set.BijOn (ray χ m b) (verts (P1OF.cpfL cs χ m)) {y | ∃ j : ℤ, 0 ≤ j ∧ j < 4 * m + 4 ∧ j % 2 = (e + if b then 1 else 0) % 2 ∧ y = z j} := by
    intro b
    refine ⟨fun v hv => ?_, fun v hv v' hv' h => ?_, ?_⟩
    · obtain ⟨x, g, hx, -, -, rfl⟩ := h3b v hv
      obtain ⟨K, h1, h2⟩ := pl_ray x hx g b
      obtain ⟨j, h4, h5, h6, h7⟩ := hred K
      exact ⟨j, h4, h5, h6.trans h1, h2.trans h7⟩
    · exact (Cop.mk.inj (ray_inj cs χ hM hm (a := ⟨b, v⟩) (a' := ⟨b, v'⟩) hv hv' h)).2
    · rintro _ ⟨j, h4, h5, h6, rfl⟩
      obtain ⟨x, hx⟩ : ∃ x : ℤ × B, FUSSPL.IsPl χ x := ⟨(if χ.colour i then 1 else 0, i), by unfold FUSSPL.IsPl; cases h : χ.colour i <;> simp⟩
      obtain ⟨K, h1, h2⟩ := pl_ray x hx 1 b
      have hp : (0 : ℤ) < 2 * m + 2 := by positivity
      obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = ((K - j) / 2) % (2 * m + 2) := ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')⟩
      obtain ⟨h7, h8⟩ := hrot b _ (h3a x hx 1).1 K h2 n
      refine ⟨_, h7, ?_⟩
      rw [h8, ← zper j ((K - j) / 2 / (2 * m + 2))]
      congr 1
      have h9 := Int.mul_ediv_add_emod ((K - j) / 2) (2 * m + 2)
      have h10 : (4 * (m : ℤ) + 4) * ((K - j) / 2 / (2 * m + 2)) = 2 * ((2 * m + 2) * ((K - j) / 2 / (2 * m + 2))) := by ring
      omega
  have hpt : ∀ v ∈ verts (P1OF.cpfL cs χ m), v.pt = ω ∨ v.pt = -ω := by
    intro v hv
    obtain ⟨j, -, -, -, h⟩ := (hbij false).mapsTo hv
    rw [hz] at h
    unfold ray at h
    rw [ROTCM.rotL_apply, ROTCM.rotL_apply] at h
    generalize Real.pi * ((phase χ m v : ℝ) + if false = true then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2) = t at h
    generalize Real.pi * (j : ℝ) / (2 * (m : ℝ) + 2) = u at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [smul_zero, sub_zero, add_zero] at h1 h2
    have h3 : v.pt = (Real.cos t * Real.cos u + Real.sin t * Real.sin u) • ω := by
      rw [add_smul, mul_smul, mul_smul, ← h1, ← h2, smul_smul, smul_smul, ← add_smul, ← sq, ← sq, Real.cos_sq_add_sin_sq, one_smul]
    have h4 : ω = (Real.cos t * Real.cos u + Real.sin t * Real.sin u) • v.pt := by
      rw [show Real.cos t * Real.cos u + Real.sin t * Real.sin u = Real.cos u * Real.cos t + Real.sin u * Real.sin t by ring, add_smul, mul_smul, mul_smul, h1, h2, smul_smul, smul_smul,
        ← add_smul, ← sq, ← sq, Real.cos_sq_add_sin_sq, one_smul]
    generalize Real.cos t * Real.cos u + Real.sin t * Real.sin u = c at h3 h4
    have h5 : (c * c - 1) • ω = 0 := by rw [sub_smul, one_smul, mul_smul, ← h3, ← h4, sub_self]
    have h6 : (c - 1) * (c + 1) = 0 := by have := (smul_eq_zero.1 h5).resolve_right hw0; linarith
    rcases mul_eq_zero.1 h6 with h7 | h7
    · left; rw [h3, show c = 1 by linarith, one_smul]
    · right; rw [h3, show c = -1 by linarith, neg_smul, one_smul]
  have hneg : ∃ w : W, F16.CoxeterSystem.geometricRepresentation cs w ω = -ω := by
    have h := F16.Glue.geometricRepresentation_simple_simpleRoot cs i
    rw [root_rk hB hω, map_smul, ← smul_neg] at h
    exact ⟨cs.simple i, smul_right_injective _ (two_ne_zero (α := ℝ)) h⟩
  have hlab : ∀ v ∈ verts (P1OF.cpfL cs χ m), ∀ y, (⟨v.root, v.colour, y⟩ : FussVtx B) ∈ verts (P1OF.cpfL cs χ m) ↔ y = ω ∨ y = -ω := by
    intro v hv y
    refine ⟨fun h => hpt _ h, fun h => ?_⟩
    obtain ⟨w, hw⟩ := hneg
    have hw' : F16.CoxeterSystem.geometricRepresentation cs w (-ω) = ω := by rw [map_neg, hw, neg_neg]
    have h1 : (⟨v.root, v.colour, F16.CoxeterSystem.geometricRepresentation cs w v.pt⟩ : FussVtx B) ∈ verts (P1OF.cpfL cs χ m) := ((hR v hv).1 w).1
    have h2 : (⟨v.root, v.colour, v.pt⟩ : FussVtx B) ∈ verts (P1OF.cpfL cs χ m) := hv
    rcases hpt v hv with h3 | h3 <;> rcases h with h4 | h4 <;> subst h4 <;> rw [h3] at h1 h2
    · exact h2
    · rwa [hw] at h1
    · rwa [hw'] at h1
    · exact h2
  have hone : ∀ s ∈ P1OF.cpfL cs χ m, s.card ≤ 1 := by
    intro s hs
    obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ hm
    obtain ⟨f, -, h2, h3⟩ := hV.pure s hs
    exact (Finset.card_le_card h2).trans (by rw [h3, hB])
  have hww : ω ≠ -ω := fun h => hw0 (by
    have h1 : (2 : ℝ) • ω = 0 := by rw [two_smul]; nth_rw 1 [h]; exact neg_add_cancel ω
    exact (smul_eq_zero.1 h1).resolve_left two_ne_zero)
  have hcount : ((verts (P1OF.cpfL cs χ m)).image fun v => (v.root, v.colour)).card = m + 1 := by
    have hv0 : ∃ v0, v0 ∈ verts (P1OF.cpfL cs χ m) :=
      ⟨_, (h3a ((if χ.colour i then 1 else 0), i) (by unfold FUSSPL.IsPl; cases h : χ.colour i <;> simp) 1).1⟩
    obtain ⟨v0, hv0⟩ := hv0
    have h1 : (verts (P1OF.cpfL cs χ m)).card = m * χ.order + 2 := by
      have := FUSSA1.verts_card (F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl hm hB (v0 := v0) (by convert hv0)
      rw [FUSSRAY.hh_order (F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl] at this
      convert this
    have h2 : verts (P1OF.cpfL cs χ m) = (((verts (P1OF.cpfL cs χ m)).image fun v => (v.root, v.colour)) ×ˢ ({ω, -ω} : Finset (B →₀ ℝ))).image
        fun q => (⟨q.1.1, q.1.2, q.2⟩ : FussVtx B) := by
      ext v
      rw [Finset.mem_image]
      constructor
      · intro hv
        exact ⟨((v.root, v.colour), v.pt), Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hv, by simpa using hpt v hv⟩, rfl⟩
      · rintro ⟨⟨a, y⟩, h, rfl⟩
        obtain ⟨h3, h4⟩ := Finset.mem_product.1 h
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h3
        exact (hlab v hv y).2 (by simpa using h4)
    have h3 := congrArg Finset.card h2
    rw [Finset.card_image_of_injective, Finset.card_product, Finset.card_pair hww, h1, ho] at h3
    · omega
    · rintro ⟨⟨a, c⟩, y⟩ ⟨⟨a', c'⟩, y'⟩ h
      obtain ⟨e1, e2, e3⟩ := FussVtx.mk.inj h
      dsimp only at e1 e2 e3
      rw [e1, e2, e3]
  have hroot : ∀ v ∈ verts (P1OF.cpfL cs χ m), (v.root = simpleRoot i ∨ v.root = -simpleRoot i) ∧ 1 ≤ v.colour ∧ v.colour ≤ m := by
    have h1 : ∀ w w' : W, F16.CoxeterSystem.geometricRepresentation cs w (F16.CoxeterSystem.geometricRepresentation cs w' (simpleRoot i)) = simpleRoot i ∨
        F16.CoxeterSystem.geometricRepresentation cs w (F16.CoxeterSystem.geometricRepresentation cs w' (simpleRoot i)) = -simpleRoot i := by
      intro w w'
      rw [← F16.Glue.geometricRepresentation_mul_apply]
      exact FUSSA1.pm (F18.CoxFactor.mk B M W cs χ hM) hB (w * w') (simpleRoot i) (by rw [root_rk hB hω]; exact smul_ne_zero two_ne_zero hw0)
    have h2 : ∀ (n : ℤ) (y : B →₀ ℝ), (y = simpleRoot i ∨ y = -simpleRoot i) → (FUSSPL.sgv n y = simpleRoot i ∨ FUSSPL.sgv n y = -simpleRoot i) := by
      intro n y h
      unfold FUSSPL.sgv
      split_ifs
      · exact h
      · rcases h with h | h <;> rw [h]
        · exact Or.inr rfl
        · exact Or.inl (neg_neg _)
    intro v hv
    obtain ⟨x, g, hx, t0, t1, rfl⟩ := h3b v hv
    obtain ⟨l0, l1, l2⟩ := hlb x hx g _ rfl
    have h3 : F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (FUSSPL.dv χ x) = simpleRoot i ∨
        F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (FUSSPL.dv χ x) = -simpleRoot i := by
      unfold FUSSPL.dv; rw [hs x.2]; exact h1 _ _
    rw [ho] at t1 l2
    rcases (show x.1 = 0 ∨ x.1 = (m : ℤ) * ((2 : ℕ) : ℤ) + 1 ∨ (0 < x.1 ∧ x.1 ≤ 2 * m) by push_cast at t1 ⊢; omega) with h | h | ⟨h, h'⟩
    · rw [l0 h]; exact ⟨h3, le_rfl, hm⟩
    · rw [l2 h]; exact ⟨h2 _ _ h3, le_rfl, hm⟩
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = (x.1 + 1) / 2 := ⟨_, Int.toNat_of_nonneg (by omega)⟩
      have k1 : 1 ≤ k := by omega
      have k2 : k ≤ m := by omega
      rw [l1 k k1 k2 (by rw [ho]; push_cast; omega) (by rw [ho]; push_cast; omega)]
      exact ⟨h2 _ _ h3, k1, k2⟩
  have hslice : 1 ≤ P1OF.sliceOf χ (simpleRoot i) ∧ P1OF.sliceOf χ (simpleRoot i) ≤ 2 ∧ P1OF.sliceOf χ (simpleRoot i) % 2 = if χ.colour i then 1 else 0 := by
    have hne : ({s | P1OF.InSlice χ s (simpleRoot i)} : Set ℕ).Nonempty := by
      cases hc : χ.colour i
      · refine ⟨2, by norm_num, by rw [ho], i, by rw [hc]; rfl, ?_⟩
        have h1 : F16.altProd (χ.prod true) (χ.prod false) (2 - 1) = 1 := by
          show χ.prod true * 1 = 1
          rw [mul_one]
          unfold F16.Bicolouring.prod
          have h2 : (Finset.univ.filter fun j => χ.colour j = true) = ∅ := Finset.filter_eq_empty_iff.2 fun j _ => by rw [hs j, hc]; decide
          simp [h2]
        rw [h1, F16.Glue.geometricRepresentation_one_apply]
      · refine ⟨1, le_rfl, by rw [ho]; norm_num, i, by rw [hc]; rfl, ?_⟩
        show F16.CoxeterSystem.geometricRepresentation cs 1 (simpleRoot i) = _
        rw [F16.Glue.geometricRepresentation_one_apply]
    obtain ⟨h1, h2, j, h3, -⟩ := Nat.sInf_mem hne
    change 1 ≤ P1OF.sliceOf χ (simpleRoot i) at h1
    change P1OF.sliceOf χ (simpleRoot i) ≤ _ at h2
    change _ = decide (P1OF.sliceOf χ (simpleRoot i) % 2 = 1) at h3
    rw [ho] at h2
    rw [hs j] at h3
    refine ⟨h1, h2, ?_⟩
    rw [h3]
    by_cases h : P1OF.sliceOf χ (simpleRoot i) % 2 = 1
    · simp [h]
    · simp [h]; omega
  have hposm : ((verts (P1OF.cpfL cs χ m)).image fun v => P1OF.pos χ m (v.root, v.colour)) ⊆ (Finset.range (2 * m + 2)).filter (fun p => p % 2 = if χ.colour i then 1 else 0) := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨h1, h2, h3⟩ := hroot v hv
    have ha0 : (simpleRoot i : B →₀ ℝ) ≠ 0 := by rw [root_rk hB hω]; exact smul_ne_zero two_ne_zero hw0
    have hna : (simpleRoot i : B →₀ ℝ) ≠ -simpleRoot i := fun h => ha0 (by
      have h5 : (2 : ℝ) • (simpleRoot i : B →₀ ℝ) = 0 := by rw [two_smul]; nth_rw 1 [h]; exact neg_add_cancel _
      exact (smul_eq_zero.1 h5).resolve_left two_ne_zero)
    rw [Finset.mem_filter, Finset.mem_range]
    unfold P1OF.pos
    dsimp only
    rcases h1 with h1 | h1 <;> rw [h1]
    · rw [ite_eq_right (fun ⟨j, _, h⟩ => hna (by rw [hs j] at h; exact h)), ite_eq_right (fun ⟨j, _, h⟩ => hna (by rw [hs j] at h; exact h)), ho]
      obtain ⟨h5, h6, h7⟩ := hslice
      exact ⟨by omega, by omega⟩
    · cases hc : χ.colour i
      · rw [ite_eq_left ⟨i, hc, rfl⟩]; simp
      · rw [ite_eq_right (by rintro ⟨j, h, -⟩; rw [hs j, hc] at h; exact absurd h (by decide)), ite_eq_left ⟨i, hc, rfl⟩, ho]
        simp; omega
  have hposi : Set.InjOn (fun a : (B →₀ ℝ) × ℕ => P1OF.pos χ m a) ((verts (P1OF.cpfL cs χ m)).image fun v => (v.root, v.colour) : Finset ((B →₀ ℝ) × ℕ)) := by
    intro a ha a' ha' h
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha')
    dsimp only at h
    have h1 := (hlab v hv ω).2 (Or.inl rfl)
    have key : ∃ y, (y = ω ∨ y = -ω) ∧ ray χ m false ⟨v.root, v.colour, ω⟩ = ray χ m false ⟨v'.root, v'.colour, y⟩ := by
      have r : ∀ (u : FussVtx B) (y : B →₀ ℝ), ray χ m false ⟨u.root, u.colour, y⟩ =
          ROTCM.rotL B (Real.pi * ((m : ℝ) * (P1OF.pos χ m (u.root, u.colour) : ℝ)) / (2 * (m : ℝ) + 2) - (turns χ m ⟨u.root, u.colour, y⟩ : ℕ) * Real.pi) (y, 0) := by
        intro u y
        unfold ray phase
        rw [hL]
        congr 2
        dsimp only
        rw [ho]
        push_cast
        simp only [add_zero]
        field_simp
      have tw : ∀ (t : ℝ) (n : ℕ), ROTCM.rotL B (t - n * Real.pi) (ω, 0) = ROTCM.rotL B t (ω, 0) ∨ ROTCM.rotL B (t - n * Real.pi) (ω, 0) = ROTCM.rotL B t (-ω, 0) := by
        intro t n
        rw [ROTCM.rotL_apply, ROTCM.rotL_apply, ROTCM.rotL_apply, Real.cos_sub_nat_mul_pi, Real.sin_sub_nat_mul_pi]
        rcases neg_one_pow_eq_or ℝ n with e | e <;> rw [e]
        · left; simp
        · right; simp
      have tt : ∀ y y', turns χ m (⟨v'.root, v'.colour, y⟩ : FussVtx B) = turns χ m ⟨v'.root, v'.colour, y'⟩ := fun _ _ => rfl
      have nn : ∀ t : ℝ, ROTCM.rotL B t (-ω, 0) = -ROTCM.rotL B t (ω, 0) := fun t => by
        rw [← map_neg]; congr 1; ext <;> simp
      have r1 := r v ω
      have r2 := r v' ω
      have r3 := r v' (-ω)
      rw [tt (-ω) ω, nn, ← r2] at r3
      rw [h] at r1
      rcases tw (Real.pi * ((m : ℝ) * (P1OF.pos χ m (v'.root, v'.colour) : ℝ)) / (2 * (m : ℝ) + 2)) (turns χ m ⟨v.root, v.colour, ω⟩) with e1 | e1 <;>
      rcases tw (Real.pi * ((m : ℝ) * (P1OF.pos χ m (v'.root, v'.colour) : ℝ)) / (2 * (m : ℝ) + 2)) (turns χ m ⟨v'.root, v'.colour, ω⟩) with e2 | e2 <;>
      rw [e1] at r1 <;> rw [e2] at r2
      · exact ⟨ω, Or.inl rfl, r1.trans r2.symm⟩
      · exact ⟨-ω, Or.inr rfl, by rw [r3, r2, r1, nn, neg_neg]⟩
      · exact ⟨-ω, Or.inr rfl, by rw [r3, r2, r1, nn]⟩
      · exact ⟨ω, Or.inl rfl, r1.trans r2.symm⟩
    obtain ⟨y, hy, e⟩ := key
    have h2 := (hlab v' hv' y).2 hy
    have h3 := (Cop.mk.inj (ray_inj cs χ hM hm (a := ⟨false, ⟨v.root, v.colour, ω⟩⟩) (a' := ⟨false, ⟨v'.root, v'.colour, y⟩⟩) h1 h2 e)).2
    obtain ⟨h4, h5, -⟩ := FussVtx.mk.inj h3
    exact Prod.ext h4 h5
  have hposs : ((verts (P1OF.cpfL cs χ m)).image fun v => P1OF.pos χ m (v.root, v.colour)) = (Finset.range (2 * m + 2)).filter (fun p => p % 2 = if χ.colour i then 1 else 0) := by
    refine Finset.eq_of_subset_of_card_le hposm ?_
    have h1 : ((verts (P1OF.cpfL cs χ m)).image fun v => P1OF.pos χ m (v.root, v.colour)) = ((verts (P1OF.cpfL cs χ m)).image fun v => (v.root, v.colour)).image fun a => P1OF.pos χ m a := by
      rw [Finset.image_image]; rfl
    rw [h1, Finset.card_image_of_injOn hposi, hcount]
    refine (Finset.card_le_card (t := (Finset.range (m + 1)).image fun j => 2 * j + if χ.colour i then 1 else 0) fun p hp => ?_).trans (Finset.card_image_le.trans (Finset.card_range _).le)
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hp
    have h4 := Finset.mem_range.1 h2
    refine Finset.mem_image.2 ⟨p / 2, Finset.mem_range.2 (by omega), ?_⟩
    rw [← h3]; omega
  refine ⟨ho, ⟨hcount, hone, hlab⟩, hposs, ⟨zinj, fun j => by have := zper j 1; rwa [mul_one] at this⟩, hbij, fun Φ hΦ => ?_⟩
  obtain rfl : Φ = Φ₁ := FANUNIQ.ray_fan_eq cs χ hM hm hΦ.1 hf1 hΦ.2 hf2
  refine ⟨hcard, ?_⟩
  have hne : ∀ a : Cop Bool (FussVtx B), a ≠ FUSSA1.zt χ m a := by
    rintro ⟨b, v⟩ h
    cases b
    · exact Bool.false_ne_true (congrArg Cop.cp h)
    · exact Bool.false_ne_true (congrArg Cop.cp h).symm
  have hsec : ∀ a : Cop Bool (FussVtx B), a.vx ∈ verts (P1OF.cpfL cs χ m) → ∀ j, ray χ m a.cp a.vx = z j →
      coneOf (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) {a, FUSSA1.zt χ m a} = {y | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ y = s • z j + t • z (j + 1)} := by
    intro a ha j h
    rw [cone_pair _ (hne a), (laws cs χ hM hm a ha).2.1.2, h, zone]
  ext K
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (hfac c).1 hc
    obtain ⟨j, h4, h5, -, h6⟩ := (hbij a.cp).mapsTo ha
    exact ⟨j, h4, h5, hsec a ha j h6⟩
  · rintro ⟨j, h4, h5, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Bool, j % 2 = (e + if b then 1 else 0) % 2 := by
      rcases Int.emod_two_eq_zero_or_one (j - e) with h | h
      · exact ⟨false, by simp only [Bool.false_eq_true, ite_false]; omega⟩
      · exact ⟨true, by simp only [ite_true]; omega⟩
    obtain ⟨v, hv, h6⟩ := (hbij b).surjOn ⟨j, h4, h5, hb, rfl⟩
    exact ⟨_, (hfac _).2 ⟨⟨b, v⟩, hv, rfl⟩, (hsec ⟨b, v⟩ hv j h6).symm⟩

theorem unitProof_FANONE : UNIT_FANONE := ⟨exactlyone, atone, rankone⟩

end FANONE
