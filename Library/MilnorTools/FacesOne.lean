/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SpanNegIm
public import Library.MilnorTools.ImageCones
public import Library.MilnorTools.LPLenAll
public import Library.MilnorTools.TensorKerNatural
public import Library.MilnorTools.ColOmOther
public import Library.MilnorTools.MemFacFalse

@[expose] public section

/-!
# The doubled cluster fan is the fan at level 1

HAND PROOF. (1) `move`: an injective map on the names of the rays takes a complete simplicial fan to one. The cones, the linear independence, the intersections
and the cover are carried along.

(2) `faces_one`, `face_one`: the faces of the complex at level 1 are the faces of the cluster parking complex, with one colour. `ray_one`: the rays agree; the
ray of the second copy is `ζ` times that of the first. `ray_inj`: the map of the rays is injective.

(3) `xi_fan`: by the theorem of the library, the doubled cluster fan is a complete simplicial fan. `ph_fan`: by (1) and (2) its image is the fan at level 1.

FIDELITY. Support file: it states no printed result of a paper.
-/

namespace FANONE

open F1 F16 F74 FUSS FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder F16.CPFVtx.linearOrder F74.XiVtx.linearOrder

/-- `Φ` is a complete simplicial fan in `V ⊗ ℂ` on the rays `ρ₁(v)` (first copy, `false`) and `ρ₂(v)` (second copy, `true`) of the vertices `v` of `CPF^(m)(W)` (`FUSSRAY.ray`),
and for each copy the rays of a set `s` of vertices span a cone of `Φ` if and only if `s` is a face of `CPF^(m)(W)`. No invariance is asked. -/
def IsFan {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Φ : Finset (Finset (Cop Bool (FussVtx B)))) : Prop :=
  IsCompleteFan ⊤ (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) Φ ∧ ∀ (b : Bool) (s : Finset (FussVtx B)), s.image (Cop.mk b) ∈ Φ ↔ s ∈ P1OF.cpfL cs χ m

/-- The vertex `(a, y)` of the copy `b` of `CPF(W)` as the vertex with the label `a` of colour 1 and the point `y` of the copy `b` of `CPF^(1)(W)`. -/
def one {B : Type} (v : XiVtx B) : Cop Bool (FussVtx B) := ⟨v.half, ⟨v.vtx.root, 1, v.vtx.pt⟩⟩

end FANONE

namespace FANONE

open F1 F16 F74 FUSS FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder F16.CPFVtx.linearOrder F74.XiVtx.linearOrder

section Move

variable {U : Type} [AddCommGroup U] [Module ℝ U] {ι κ : Type} [LinearOrder ι] [LinearOrder κ] {ρ : ι → U} {r : κ → U} {e : ι → κ}

omit [LinearOrder ι] in
theorem cone_im (he : Function.Injective e) {c : Finset ι} (hr : ∀ a ∈ c, r (e a) = ρ a) : coneOf r (c.image e) = coneOf ρ c := by
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨fun a => l (e a), fun a ha => hl _ (Finset.mem_image_of_mem e ha), ?_⟩
    rw [Finset.sum_image fun a _ b _ h => he h]
    exact Finset.sum_congr rfl fun a ha => by rw [hr a ha]
  · rintro ⟨l, hl, rfl⟩
    classical
    refine ⟨fun b => if h : ∃ a, e a = b then l h.choose else 0, fun b hb => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      have h : ∃ a', e a' = e a := ⟨a, rfl⟩
      dsimp only
      rw [dite_eq_left h, he h.choose_spec]; exact hl a ha
    · rw [Finset.sum_image fun a _ b _ h => he h]
      refine Finset.sum_congr rfl fun a ha => ?_
      have h : ∃ a', e a' = e a := ⟨a, rfl⟩
      dsimp only
      rw [dite_eq_left h, he h.choose_spec, hr a ha]

/-- an injective relabelling of a complete simplicial fan is one -/
theorem move (he : Function.Injective e) {Φ : Finset (Finset ι)} (hF : IsCompleteFan ⊤ ρ Φ) (hr : ∀ c ∈ Φ, ∀ a ∈ c, r (e a) = ρ a) :
    IsCompleteFan ⊤ r (Φ.image fun c => c.image e) := by
  obtain ⟨⟨h0, h1⟩, -, h3, h4, h5⟩ := hF
  refine ⟨⟨Finset.mem_image.2 ⟨∅, h0, Finset.image_empty e⟩, ?_⟩, fun _ _ _ _ => trivial, ?_, ?_, ?_⟩
  · intro s hs t hts
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨c', hc', rfl⟩ := Finset.subset_image_iff.1 hts
    exact Finset.mem_image_of_mem _ (h1 c hc c' hc')
  · intro s hs
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hs
    have hb : Function.Bijective (fun a : c => (⟨e a, Finset.mem_image_of_mem e a.2⟩ : c.image e)) := by
      constructor
      · intro a b h; exact Subtype.ext (he (congrArg Subtype.val h))
      · rintro ⟨b, hb⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
        exact ⟨⟨a, ha⟩, rfl⟩
    refine (linearIndependent_equiv (Equiv.ofBijective _ hb)).1 ?_
    convert h3 c hc using 1
    funext a
    exact hr c hc a a.2
  · intro s hs s' hs'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hs'
    rw [← Finset.image_inter _ _ he, cone_im he (hr c hc), cone_im he (hr c' hc'), cone_im he (hr _ (h1 c hc _ Finset.inter_subset_left)), h4 c hc c' hc']
  · intro x _
    obtain ⟨c, hc, hx⟩ := h5 x trivial
    exact ⟨_, Finset.mem_image_of_mem _ hc, by rw [cone_im he (hr c hc)]; exact hx⟩

end Move

section One

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "Vx" => FUSS.FussVtx B

local notation "J" => N3Mixed.jv (B := B)

omit [Fintype B] [DecidableEq B] in
theorem one_inj : Function.Injective (one (B := B)) := by
  rintro ⟨b, v⟩ ⟨b', v'⟩ h
  obtain ⟨h1, h2⟩ := Cop.mk.inj h
  exact congrArg₂ XiVtx.mk h1 (N3Mixed.jv_inj h2)

include hM in
theorem faces_one (f : Finset Vx) : f ∈ P1OF.cpfL cs χ 1 ↔ ∃ s ∈ cpf cs χ, f = s.image J := by
  have h := B7Parking.cpf_lift (F18.CoxFactor.mk B M W cs χ hM)
  have h' : (cpf cs χ).image (Finset.map (B7Parking.addColour B)) = P1OF.cpfL cs χ 1 := by convert h
  rw [← h', Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, Finset.map_eq_image _ _⟩
  · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, Finset.map_eq_image _ _⟩

include hM in
theorem face_one (s : Finset (CPFVtx B)) : s ∈ cpf cs χ ↔ s.image J ∈ P1OF.cpfL cs χ 1 := by
  rw [faces_one cs χ hM]
  constructor
  · exact fun h => ⟨s, h, rfl⟩
  · rintro ⟨s', h, e⟩; rwa [Finset.image_injective N3Mixed.jv_inj e]

include hM in
theorem vert_one {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : J v ∈ verts (P1OF.cpfL cs χ 1) := by
  rw [FANUNIQ.vert_iff, ← Finset.image_singleton, ← face_one cs χ hM]
  exact (FANUNIQ.vert_iff _ v).1 hv

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

include hM hk in
theorem ray_one (v : XiVtx B) (hv : v.vtx ∈ verts (cpf cs χ)) : ray χ 1 (one v).cp (one v).vx = xiRay χ k v := by
  obtain ⟨b, v⟩ := v
  have h0 : ray χ 1 false (J v) = xiRay χ k ⟨false, v⟩ := by
    have hf : ({J v} : Finset Vx) ∈ P1OF.cpfL cs χ 1 := (FANUNIQ.vert_iff _ _).1 (vert_one cs χ hM hv)
    obtain ⟨s, -, h1, h2⟩ := N3Mixed.one_face (F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl (F44.OptApi.levelsL1_at cs hM χ)
      (F59.Orb.order_ge_two (F18.CoxFactor.mk B M W cs χ hM)) hk (by convert hf)
    obtain ⟨v', hv', e⟩ := (h1 (J v)).1 (Finset.mem_singleton_self _)
    rw [N3Mixed.jv_inj e] at hv'
    exact h2 v hv'
  cases b
  · exact h0
  · show ray χ 1 true (J v) = _
    rw [FANZETA.ray_true, FANZETA.zmul_eq, ← h0, ← ((unitProof_FUSSRAY B W M cs hM χ 1 le_rfl).1 _ (vert_one cs χ hM hv)).2.2.2.1]
    rw [Nat.cast_one, one_mul]

include hM in
/-- two vertices of the two copies with the same ray are equal -/
theorem ray_inj {m : ℕ} (hm : 1 ≤ m) {a a' : Cop Bool Vx} (ha : a.vx ∈ verts (P1OF.cpfL cs χ m)) (ha' : a'.vx ∈ verts (P1OF.cpfL cs χ m))
    (h : ray χ m a.cp a.vx = ray χ m a'.cp a'.vx) : a = a' := by
  obtain ⟨b, v⟩ := a
  obtain ⟨b', v'⟩ := a'
  obtain ⟨h1, h2⟩ := (((unitProof_FUSSRAY B W M cs hM χ m hm).2.1 v ha b).2 v' ha' b' 1 one_pos (by rw [one_smul]; exact h))
  rw [h1, h2]

/-- the image of the doubled cluster fan -/
noncomputable def Ph (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Finset (Finset (Cop Bool Vx)) :=
  (Xi cs χ ω k).image fun c => c.image one

include hM hω hk in
theorem xi_fan : IsCompleteFan ⊤ (xiRay χ k) (Xi cs χ ω k) ∧ ∀ (b : Bool) (s : Finset (CPFVtx B)), s.image (XiVtx.mk b) ∈ Xi cs χ ω k ↔ s ∈ cpf cs χ :=
  ⟨((FANCOUNT.unitProof_FANCOUNT B W M cs hM χ).2 ω hω k hk).1, F74.xi_half_faces cs χ ω k (ROTCM.u1e B W M cs hM χ ω hω k hk)⟩

omit [DecidableEq B] in
theorem xi_v {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k) {v : XiVtx B} (hv : v ∈ c) : v.vtx ∈ verts (cpf cs χ) := by
  classical
  exact F74.Def.mem_verts_of_mem_Xi cs χ ω k hc hv

include hM hω hk in
theorem ph_fan : IsFan cs χ 1 (Ph cs χ ω k) := by
  obtain ⟨hF, hH⟩ := xi_fan cs χ hM hω hk
  refine ⟨move one_inj hF fun c hc a ha => ray_one cs χ hM hk a (xi_v cs χ hc ha), fun b s => ?_⟩
  have e : ∀ s : Finset (CPFVtx B), (s.image (XiVtx.mk b)).image one = (s.image J).image (Cop.mk b) := fun s => by
    rw [Finset.image_image, Finset.image_image]; rfl
  rw [faces_one cs χ hM, Ph, Finset.mem_image]
  constructor
  · rintro ⟨d, hd, h⟩
    have hd' : d = (d.image XiVtx.vtx).image (XiVtx.mk b) := by
      rw [Finset.image_image]
      ext v
      rw [Finset.mem_image]
      have key : ∀ v ∈ d, v.half = b := fun v hv => by
        have : one v ∈ s.image (Cop.mk b) := h ▸ Finset.mem_image_of_mem one hv
        obtain ⟨x, -, hx⟩ := Finset.mem_image.1 this
        exact (congrArg Cop.cp hx).symm
      constructor
      · intro hv; exact ⟨v, hv, by rw [Function.comp, ← key v hv]⟩
      · rintro ⟨v', hv', rfl⟩; rw [Function.comp, ← key v' hv']; exact hv'
    refine ⟨d.image XiVtx.vtx, (hH b _).1 (hd' ▸ hd), ?_⟩
    refine Finset.image_injective (FUSSRED.mk_inj b) ?_
    rw [← h, ← e, ← hd']
  · rintro ⟨s', hs', rfl⟩
    exact ⟨_, (hH b s').2 hs', e s'⟩

end One

end FANONE
