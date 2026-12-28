/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorTools.PeriodOdd
import Library.MilnorTools.FermatFibBouquet
import Library.MilnorTools.ConjZp
import Library.MilnorTools.ColOmOther
import Library.MilnorTools.LColFalse

/-!
# Theorems 2.1 and 2.2: the fan of the complex, and the fixed sets of the complex

The two theorems of Section 2 of the paper on parking complexes and Milnor fibres of reflection groups on the complex `Δ = CPF^(m)(W)`. The paper cites them from the paper on the fan; here both are proved, with no cited hypothesis.

## Theorem 2.1 (`fan`)
HAND PROOF. 1. The library gives a complete fan `Φ` on two copies of the vertices, whose faces in each copy are the faces of `Δ`, and which is stable under `W`, the rotation, conjugation and `ζ` (as maps of the index set). `place_model` gives the places:
`V x y = [x; y]`, the identification by the shift, the faces as the sets of a compatible set of places in one window, and `ρ_ν[x; y] = ζ^(m t_x + ν - 1) y`. The library also gives the action of `W`, `ζ` and conjugation on the rays and shows that two different
rays are not positive multiples of one another.
2. For an index map `τ` and a linear map `T` with `T ρ(a) = ρ(τ a)`, `T` maps the cone of `c` onto the cone of `τ(c)` if `τ` is one-to-one on `c` (`cone_im`). Here `T` is one-to-one and the rays are different, so `τ` is one-to-one on `c`. As `τ(c)` is in `Φ`,
the fan is stable under `T`. Use this for `T = w`, `ζ` and conjugation.
3. The library rotation `r` satisfies `ζ ρ_2(r v) = ρ_1(v)` and `r^D = 1` on the vertices. Put `R = r^(D-1)`. Then `ζ ρ_2(v) = ρ_1(R v)`. With the place `x[-1] = (t - h, i*)`, whose shift by one is `x`, the formula for `r` gives `R[x; y] = [x[-1]; -y]`.
4. `S_1` and `S_2` are the library maps for the two copies, and `S_2 = r S_1`, so `R S_2 = S_1`. Conjugation is an involution and the rays are different, so `S_ν S_ν = 1` on the vertices. A map of the vertices that maps faces to faces, with an inverse that does
so too, is an automorphism (`isAut_of`).
FIDELITY. `V_ℂ` is the real vector space `V × V`, `(a, b) = a + i b`; `rotL (ang)` is the multiplication by `ζ = exp(iπ/D)`; `cjL` is the conjugation. `Δ` is `cpfL cs χ m`; the first clauses say that its vertices, their identification and its faces are those of
the paper (`V x y = [x; y]`, places `IsPl`, shift `shk`, vectors `lv`, compatible sets `Cmp` in the window `[s, s + D - 1]`, for every `s`). `Φ` is a set of finite sets of indices `(ν, v)`; `coneOf` is the cone that they span; `IsCompleteFan` says that `Φ` is
closed under subsets, the rays of each cone are independent, cones meet in common faces and cover `V_ℂ`. Difference: roots have length `1` in Lean and length `√2` in the paper, so the `l_x` differ by one common positive factor, which changes no clause. The theorem
says also more: no two of the vectors span the same ray. `m ≥ 2` (the paper has `m ≥ 1`; `LevelOneFan.fan_level` is for `m ≥ 1`) and `W` finite irreducible.

## Theorem 2.2 (`fixcomplex`)
HAND PROOF. 1. Dimension. Let `x` be a fixed point and `t` its support, a face of `Δ`. `H` permutes `t`, and the barycentric coordinates of `x` are constant on the orbits. For an orbit `o` in `t` let `u_o` be the sum of the vectors `ρ_1(v)`, `v` in `o`. `H` fixes
`u_o`, because `ρ_1(g v) = g ρ_1(v)`. The `ρ_1(v)`, `v` in `t`, are independent over `ℂ`, so the `u_o` are independent in `E_H`. So the number of orbits is at most `s` (`orb_le`). The functions on `t` that are constant on the orbits form a space of dimension at
most `s`, and those with sum `1` form an affine subspace of dimension at most `s - 1` (`orb_affine`). So the fixed set is covered by finitely many affine subspaces of dimension at most `s - 1`, one for each face.
2. Type. `|Δ|` is `G`-homotopy equivalent to the period cone, and the fixed sets of the cone are wedges of `(mh+1)^s` spheres of dimension `s - 1`, empty for `s = 0`. `G`-homotopy equivalences restrict to homotopy equivalences of the fixed sets.
FIDELITY. `R (Kx χ m)` is `|Δ|` in barycentric coordinates; `vtA` is the action of `G` on the vertices, `(w, z)` as `R^k w` for `z = exp(2πik/D)`, because `ρ_1(g v) = g ρ_1(v)` and `ζ² ρ_1(v) = ρ_1(R v)`; `Fx H` is the fixed set; `fxS H` is `E_H`; `Wdg N k` is
the wedge of `N` spheres of dimension `k` (for `k = 0` it has `N + 1` points). "Dimension at most `s - 1`" is stated as: the fixed set, a compact polyhedron in the space of barycentric coordinates, is contained in a finite union of affine subspaces `A` with
`dim A + 1 ≤ s`. `m ≥ 2` (the paper has `m ≥ 1`; `LevelOneFan.fixed_level_one` is for `m = 1`), `W` finite irreducible, `H` any subgroup.

READER VERDICTS

* `fan`: SAME as the printed statement 2.1: Complete simplicial fan, different rays, cones of one copy = faces, the three stabilities, the three formulas and S_2 = R^-1 S_1; it also states the printed description of the complex by places. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `fixcomplex`: SAME as the printed statement 2.2: Each subgroup H: finite union of affine pieces of dimension at most s - 1, wedge of (D-1)^s spheres of dimension s - 1, empty for s = 0; e^(2 pi i/D) acts as the printed R. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

NOTE ON THE MAP `S_1`. Section 2.2 of the paper prints `S_1[(t,i);y] = [(-t,i);y]`. The Lean conjugation on the complex is `R^(D-m) S` with the reflection automorphism `S` of the library. `FUSSPL.unitProof_FUSSPL` (`Library/MilnorTools/ColOmOther.lean`) has places `V x y` for the vertices `[x;y]`, with the printed vectors `ρ_1` and `ρ_2`, and one of its clauses is `R^(D-m) S (V (t,i) y) = V (-t,i) y`. This is the printed map.
-/
set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace MilnorFibres.Fan
section Place
open F1 F16 F74 F18 FUSS P1OF R3EVEN HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSPL
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
set_option maxHeartbeats 1000000
/-- the complex by places: `V x y = [x; y]` (Section 2.2 of the paper) -/
theorem place_model :
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∃ (st : B → B) (V : ℤ × B → (B →₀ ℝ) → FussVtx B),
      (∀ i, st (st i) = i ∧ F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧
      (∀ x : ℤ × B, IsPl χ x →
        (IsPl χ (up χ st x) ∧ dv χ (up χ st x) = -dv χ x ∧ lv χ (up χ st x) = -lv χ x) ∧
        (dv χ (x.1 + 2, x.2) = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (dv χ x) ∧
          lv χ (x.1 + 2, x.2) = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (lv χ x) ∧
          dv χ x = lv χ x - F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (lv χ x)) ∧
        (IsPl χ (shk χ st m 1 x) ∧ dv χ (shk χ st m 1 x) = sgv m (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (dv χ x)) ∧
          lv χ (shk χ st m 1 x) = sgv m (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (lv χ x)))) ∧
      (∀ x y : ℤ × B, IsPl χ x → IsPl χ y → F16.CoxeterMatrix.geometricForm M (dv χ y)
          (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (lv χ x)) = -F16.CoxeterMatrix.geometricForm M (dv χ x) (lv χ y)) ∧
      ((∀ x : ℤ × B, IsPl χ x → ∀ g : W, V x (F16.CoxeterSystem.geometricRepresentation cs g (lv χ x)) ∈ verts (cpfL cs χ m) ∧
          ∀ b, ray χ m b (V x (F16.CoxeterSystem.geometricRepresentation cs g (lv χ x))) =
            rotL B (Real.pi * ((m : ℝ) * (x.1 : ℝ) + if b then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2)) (F16.CoxeterSystem.geometricRepresentation cs g (lv χ x), 0)) ∧
        (∀ v ∈ verts (cpfL cs χ m), ∃ (x : ℤ × B) (g : W), IsPl χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ (m : ℤ) * χ.order + 1 ∧ v = V x (F16.CoxeterSystem.geometricRepresentation cs g (lv χ x))) ∧
        ∀ x x' : ℤ × B, IsPl χ x → IsPl χ x' → ∀ g g' : W,
          (V x (F16.CoxeterSystem.geometricRepresentation cs g (lv χ x)) = V x' (F16.CoxeterSystem.geometricRepresentation cs g' (lv χ x')) ↔
            ∃ k : ℤ, x' = shk χ st m k x ∧ F16.CoxeterSystem.geometricRepresentation cs g' (lv χ x') = sgv (m * k) (F16.CoxeterSystem.geometricRepresentation cs g (lv χ x)))) ∧
      (∀ x : ℤ × B, IsPl χ x → ∀ g : W, ∀ y, y = F16.CoxeterSystem.geometricRepresentation cs g (lv χ x) →
        (x.1 = 0 → V x y = ⟨F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (dv χ x), 1, y⟩) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ m → ((k : ℤ) - 1) * χ.order < x.1 → x.1 ≤ (k : ℤ) * χ.order →
          V x y = ⟨sgv ((k : ℤ) - 1) (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (dv χ x)), k, sgv ((k : ℤ) - 1) y⟩) ∧
        (x.1 = (m : ℤ) * χ.order + 1 →
          V x y = ⟨sgv ((m : ℤ) - 1) (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (dv χ x)), 1, sgv ((m : ℤ) - 1) y⟩)) ∧
      (∀ x : ℤ × B, IsPl χ x → ∀ g : W, ∀ y, y = F16.CoxeterSystem.geometricRepresentation cs g (lv χ x) →
        (∀ w : W, fuAct cs w (V x y) = V x (F16.CoxeterSystem.geometricRepresentation cs w y)) ∧ fuR χ m (V x y) = V (up χ st x) (-y) ∧
        (fuR χ m)^[m * χ.order + 2 - m] (fuS χ m (V x y)) = V (-x.1, x.2) y) ∧
      (∀ (s : ℤ) (f : Finset (FussVtx B)), f ∈ cpfL cs χ m ↔
        ∃ (C : Finset (ℤ × B)) (g : W), Cmp χ m s C ∧ f = C.image fun x => V x (F16.CoxeterSystem.geometricRepresentation cs g (lv χ x))) := by
  intro B W _ _ M _ _ cs hirr χ m hm
  let Q : CoxFactor := CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr
  have hχ : Q.chi = P1MKB.swapC χ := rfl
  have hho := hh_order Q (χ := χ) hχ
  have hK : ∀ y : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) y = col Q true y := fun y => by rw [pr_K Q (χ := χ) hχ]; rfl
  have hG : ∀ y : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) y = grp Q (Q.chi.prod true * Q.chi.prod false) y := fun y => by
    rw [pr_K Q (χ := χ) hχ, pr_J Q (χ := χ) hχ]; rfl
  have hl : ∀ x : ℤ × B, lv χ x = lq Q x := lv_eq Q (χ := χ) hχ hm
  have hd : ∀ x : ℤ × B, dv χ x = dq Q x := dv_eq Q (χ := χ) hχ
  have hP : ∀ x : ℤ × B, IsPl χ x ↔ PlQ Q x := Pl_iff Q (χ := χ) hχ
  have hU : ∀ x : ℤ × B, up χ (pe Q) x = (x.1 + hh Q, pe Q x.2) := up_eq Q (χ := χ) hχ
  have hS : ∀ (k : ℤ) (x : ℤ × B), shk χ (pe Q) m k x = shQ Q m k x := shk_eq Q (χ := χ) hχ
  refine ⟨pe Q, VV Q χ m, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    refine ⟨pe_pe Q i, ?_⟩
    rw [Fw_eq Q (χ := χ) hχ, ← hho]
    have h := FZ_h Q 0
    rw [zero_add, show FZ Q 0 = 1 by unfold FZ; simp, one_mul] at h
    rw [h]
    have h2 := pe_spec Q i
    rw [eo_apply] at h2
    exact neg_eq_iff_eq_neg.1 h2
  · intro x hx
    have hx' := (hP x).1 hx
    refine ⟨?_, ?_, ?_⟩
    · rw [hP, hd, hl, hd, hl, hU]
      exact ⟨up_pl Q hx', up_d Q x, up_l Q x⟩
    · rw [hd, hd, hl, hl, hG, hG]
      exact ⟨d_gam Q x, l_gam Q x, by rw [d_l Q hx', l_gam Q x]⟩
    · rw [hP, hd, hl, hd, hl, hG, hG, hS]
      refine ⟨sh_pl Q hx' 1, ?_, ?_⟩
      · rw [sh_d, zpow_one, mul_one]
      · rw [sh_l, zpow_one, mul_one]
  · intro x y hx hy
    rw [hd, hl, hd, hl, hG, ← l_gam Q x]
    exact pairQ Q ((hP x).1 hx) ((hP y).1 hy)
  · intro x hx g
    have h := VV_spec Q (χ := χ) hχ hm ((hP x).1 hx) g
    rw [hl]
    refine ⟨h.1, fun b => ?_⟩
    have h2 : ray χ m b (VV Q χ m x (grp Q g (lq Q x))) = phv (m * hh Q) (m * x.1 + bt b) (grp Q g (lq Q x)) := by
      cases b
      · rw [h.2]; exact phv_same (by simp [bt]) _
      · rw [ray_tt Q (χ := χ) hχ, h.2, rotL_phv]; exact phv_same (by simp [bt]) _
    refine h2.trans ?_
    rw [rotL_apply]
    unfold phv
    dsimp only
    have e : (((m * x.1 + bt b : ℤ)) : ℝ) = (m : ℝ) * (x.1 : ℝ) + if b = true then 1 else 0 := by unfold bt; cases b <;> simp
    rw [e, smul_zero, smul_zero, sub_zero, _root_.add_zero, hho]
    push_cast
    rfl
  · intro v hv
    obtain ⟨⟨c, p⟩, hc, ⟨g, hg⟩, rfl⟩ := (mem_verts Q (χ := χ) hχ hm v).1 hv
    dsimp only at hc hg
    subst hg
    obtain ⟨x, hx⟩ := PC_sur Q (m := m) hc
    have h3 := pos_le Q m hc
    have h4 := hx.2.2.1
    refine ⟨x, g, (hP x).2 hx.2.1, by omega, by rw [← h4, ← hho]; exact_mod_cast h3, ?_⟩
    rw [hl]
    exact (PC_VV Q (χ := χ) hχ hm hx g).symm
  · intro x x' hx hx' g g'
    rw [hl, hl]
    simp only [hS]
    exact VV_fib Q (χ := χ) hχ hm ((hP x).1 hx) ((hP x').1 hx') g g'
  · intro x hx g y hy
    rw [hl] at hy
    subst hy
    rw [hd, hK, ← hho]
    exact labels Q (χ := χ) hχ hm ((hP x).1 hx) g
  · intro x hx g y hy
    rw [hl] at hy
    subst hy
    rw [hU]
    exact VV_grp Q (χ := χ) hχ hm ((hP x).1 hx) g
  · intro s f
    refine (face_all Q (χ := χ) hχ hm s f).trans ?_
    simp only [hl, Cmp_iff Q (χ := χ) hχ hm]
    rfl
end Place
end MilnorFibres.Fan
end

noncomputable section
open F1 F16 F18 F74 F16.Glue FUSS P1OF FUSSPL FUSSRAY FUSSRED R3EVEN ROTCM
open Module Set
open scoped ContinuousMap
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder
namespace MilnorFibres.Fan

/-- `T` is an automorphism of the complex `K` -/
def IsAut {A : Type} [DecidableEq A] (K : Finset (Finset A)) (T : A → A) : Prop :=
  BijOn T {v | {v} ∈ K} {v | {v} ∈ K} ∧ ∀ s : Finset A, (∀ v ∈ s, {v} ∈ K) → (s ∈ K ↔ s.image T ∈ K)

theorem isAut_of {A : Type} [DecidableEq A] {K : Finset (Finset A)} {T T' : A → A} (h1 : ∀ s ∈ K, s.image T ∈ K) (h2 : ∀ s ∈ K, s.image T' ∈ K)
    (h3 : ∀ v, {v} ∈ K → T' (T v) = v) (h4 : ∀ v, {v} ∈ K → T (T' v) = v) : IsAut K T := by
  have a1 : ∀ v, {v} ∈ K → {T v} ∈ K := fun v hv => by simpa using h1 _ hv
  have a2 : ∀ v, {v} ∈ K → {T' v} ∈ K := fun v hv => by simpa using h2 _ hv
  refine ⟨⟨fun v hv => a1 v hv, fun v hv v' hv' e => ?_, fun v hv => ⟨T' v, a2 v hv, h4 v hv⟩⟩, fun s hs => ⟨h1 s, fun h => ?_⟩⟩
  · rw [← h3 v hv, e, h3 v' hv']
  · have h5 := h2 _ h
    rw [Finset.image_image] at h5
    have h6 : s.image (T' ∘ T) = s := by
      conv_rhs => rw [← Finset.image_id (s := s)]
      exact Finset.image_congr fun v hv => h3 v (hs v hv)
    rwa [h6] at h5

/-- a linear map that permutes the rays maps cones to cones -/
theorem cone_im {U ι : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] {ρ : ι → U} {c : Finset ι} (T : U →ₗ[ℝ] U) (τ : ι → ι) (h : ∀ a ∈ c, T (ρ a) = ρ (τ a)) (hi : InjOn τ c) :
    T '' coneOf ρ c = coneOf ρ (c.image τ) := by
  classical
  ext x; constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    refine ⟨fun b => if hb : ∃ a ∈ c, τ a = b then l hb.choose else 0, fun b hb => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      have h1 : ∃ a' ∈ c, τ a' = τ a := ⟨a, ha, rfl⟩
      dsimp only
      rw [dif_pos h1]; exact hl _ h1.choose_spec.1
    · rw [Finset.sum_image hi, map_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have h1 : ∃ a' ∈ c, τ a' = τ a := ⟨a, ha, rfl⟩
      dsimp only
      rw [dif_pos h1, hi h1.choose_spec.1 ha h1.choose_spec.2, map_smul, h a ha]
  · rintro ⟨l, hl, rfl⟩
    refine ⟨∑ a ∈ c, l (τ a) • ρ a, ⟨fun a => l (τ a), fun a ha => hl _ (Finset.mem_image_of_mem τ ha), rfl⟩, ?_⟩
    rw [Finset.sum_image hi, map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, h a ha]

/-- complex conjugation as a linear map -/
def cjL (B : Type) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) := LinearMap.prodMap LinearMap.id (-LinearMap.id)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
local notation "σ" => F16.CoxeterSystem.geometricRepresentation

/-- the vector `ρ₁(v)` (`b = false`) or `ρ₂(v)` (`b = true`) of an element of the two copies -/
def rho {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (a : Cop Bool (FussVtx B)) : (B →₀ ℝ) × (B →₀ ℝ) := ray χ m a.cp a.vx
/-- the angle `π/D`, `ζ = exp(iπ/D)`, `D = mh + 2` -/
def ang {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) : ℝ := Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)

/-- **Theorem 2.1.** Hand proof and fidelity: the head of the file. -/
theorem fan (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) :
    ∃ (st : B → B) (V : ℤ × B → (B →₀ ℝ) → FussVtx B) (R S₁ S₂ : FussVtx B → FussVtx B) (Φ : Finset (Finset (Cop Bool (FussVtx B)))),
      -- the complex `Δ`, by places
      (∀ i, st (st i) = i ∧ σ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧
      (∀ v, {v} ∈ cpfL cs χ m ↔ ∃ (x : ℤ × B) (g : W), IsPl χ x ∧ v = V x (σ cs g (lv χ x))) ∧
      (∀ x x', IsPl χ x → IsPl χ x' → ∀ g g' : W, V x (σ cs g (lv χ x)) = V x' (σ cs g' (lv χ x')) ↔ ∃ k : ℤ, x' = shk χ st m k x ∧ σ cs g' (lv χ x') = sgv (m * k) (σ cs g (lv χ x))) ∧
      (∀ (s : ℤ) (f : Finset (FussVtx B)), f ∈ cpfL cs χ m ↔ ∃ (C : Finset (ℤ × B)) (g : W), Cmp χ m s C ∧ f = C.image fun x => V x (σ cs g (lv χ x))) ∧
      -- the group and the rotation on `Δ`
      (∀ x, IsPl χ x → ∀ g w : W, fuAct cs w (V x (σ cs g (lv χ x))) = V x (σ cs w (σ cs g (lv χ x)))) ∧
      (∀ x, IsPl χ x → ∀ g : W, R (V x (σ cs g (lv χ x))) = V (x.1 - χ.order, st x.2) (-σ cs g (lv χ x))) ∧
      -- the fan and its rays
      IsCompleteFan ⊤ (rho χ m) Φ ∧
      (∀ x, IsPl χ x → ∀ (g : W) (b : Bool), rho χ m ⟨b, V x (σ cs g (lv χ x))⟩ = rotL B (ang χ m * ((m : ℝ) * (x.1 : ℝ) + if b then 1 else 0)) (σ cs g (lv χ x), 0)) ∧
      (∀ a, {a} ∈ Φ ↔ {a.vx} ∈ cpfL cs χ m) ∧
      (∀ a a', {a} ∈ Φ → {a'} ∈ Φ → rho χ m a ≠ 0 ∧ ∀ c : ℝ, 0 < c → rho χ m a = c • rho χ m a' → a = a') ∧
      (∀ (b : Bool) (A : Finset (FussVtx B)), A.image (Cop.mk b) ∈ Φ ↔ A ∈ cpfL cs χ m) ∧
      -- the symmetries of the fan
      (∀ c ∈ Φ, (∀ w : W, ∃ c' ∈ Φ, wL cs w '' coneOf (rho χ m) c = coneOf (rho χ m) c') ∧ (∃ c' ∈ Φ, rotL B (ang χ m) '' coneOf (rho χ m) c = coneOf (rho χ m) c') ∧
        ∃ c' ∈ Φ, cjL B '' coneOf (rho χ m) c = coneOf (rho χ m) c') ∧
      IsAut (cpfL cs χ m) R ∧ IsAut (cpfL cs χ m) S₁ ∧ IsAut (cpfL cs χ m) S₂ ∧
      ∀ v, {v} ∈ cpfL cs χ m → rotL B (ang χ m) (rho χ m ⟨false, v⟩) = rho χ m ⟨true, v⟩ ∧ rotL B (ang χ m) (rho χ m ⟨true, v⟩) = rho χ m ⟨false, R v⟩ ∧
        cjL B (rho χ m ⟨false, v⟩) = rho χ m ⟨false, S₁ v⟩ ∧ cjL B (rho χ m ⟨true, v⟩) = rho χ m ⟨true, S₂ v⟩ ∧ R (S₂ v) = S₁ v := by
  have hm : 1 ≤ m := by omega
  obtain ⟨st, V, h0, h1, -, ⟨h3a, h3b, h3c⟩, -, h5, h6⟩ := place_model B W M cs hM χ m hm
  obtain ⟨r1, r2, -, r4, -⟩ := unitProof_FUSSRAY B W M cs hM χ m hm
  obtain ⟨Φ, ⟨f1, f2, f3, f4⟩, f5, f6, -⟩ := FUSSFAN.unitProof_FUSSFAN.1 B W M cs hM χ m hm2
  have hv : ∀ v, {v} ∈ cpfL cs χ m ↔ v ∈ verts (cpfL cs χ m) := fun v => by
    unfold verts
    rw [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun h => ⟨⟨{v}, h, Finset.mem_singleton_self v⟩, h⟩, fun h => h.2⟩
  have hs : ∀ a : Cop Bool (FussVtx B), {a} ∈ Φ ↔ {a.vx} ∈ cpfL cs χ m := fun a => by
    rw [← f2 a.cp, Finset.image_singleton]
  have hcv : ∀ c ∈ Φ, ∀ a ∈ c, a.vx ∈ verts (cpfL cs χ m) := fun c hc a ha =>
    (hv _).1 ((hs a).1 (f1.1.2 c hc _ (Finset.singleton_subset_iff.2 ha)))
  -- a vertex map that keeps the fan keeps the complex
  have hK : ∀ T : Bool → FussVtx B → FussVtx B, (∀ c ∈ Φ, c.image (lft T) ∈ Φ) → ∀ b, ∀ s ∈ cpfL cs χ m, s.image (T b) ∈ cpfL cs χ m := fun T hT b s hsK => by
    have h := hT _ ((f2 b s).2 hsK)
    rw [Finset.image_image] at h
    rw [← f2 b, Finset.image_image]
    exact h
  have hR1 : ∀ s ∈ cpfL cs χ m, s.image (fuR χ m) ∈ cpfL cs χ m := fun s hsK => hK (fun _ => fuR χ m) f4 false s hsK
  have hRj : ∀ j, ∀ s ∈ cpfL cs χ m, s.image (fuR χ m)^[j] ∈ cpfL cs χ m := fun j => by
    induction j with
    | zero => intro s hsK; simpa using hsK
    | succ j ih =>
      intro s hsK
      rw [Function.iterate_succ', ← Finset.image_image]
      exact hR1 _ (ih s hsK)
  have hS : ∀ b, ∀ s ∈ cpfL cs χ m, s.image (S12 χ m b) ∈ cpfL cs χ m := hK (S12 χ m) f5
  have hvT : ∀ T : FussVtx B → FussVtx B, (∀ s ∈ cpfL cs χ m, s.image T ∈ cpfL cs χ m) → ∀ v, {v} ∈ cpfL cs χ m → {T v} ∈ cpfL cs χ m := fun T hT v h => by
    simpa using hT _ h
  let R : FussVtx B → FussVtx B := (fuR χ m)^[m * χ.order + 1]
  have hRf : ∀ v, {v} ∈ cpfL cs χ m → R (fuR χ m v) = v := fun v h => (r4 v ((hv v).1 h)).1
  have hfR : ∀ v, {v} ∈ cpfL cs χ m → fuR χ m (R v) = v := fun v h => by
    have h' := (r4 v ((hv v).1 h)).1
    rwa [Function.iterate_succ_apply'] at h'
  have hdist : ∀ a a' : Cop Bool (FussVtx B), {a} ∈ Φ → {a'} ∈ Φ → rho χ m a ≠ 0 ∧ ∀ c : ℝ, 0 < c → rho χ m a = c • rho χ m a' → a = a' := fun a a' h h' => by
    obtain ⟨k1, k2⟩ := r2 a.vx ((hv _).1 ((hs a).1 h)) a.cp
    refine ⟨k1, fun c hc e => ?_⟩
    obtain ⟨e1, e2⟩ := k2 a'.vx ((hv _).1 ((hs a').1 h')) a'.cp c hc e
    cases a; cases a'; simp only at e1 e2; rw [e1, e2]
  have hrd : ∀ b v v', {v} ∈ cpfL cs χ m → {v'} ∈ cpfL cs χ m → ray χ m b v = ray χ m b v' → v = v' := fun b v v' h h' e =>
    (r2 v ((hv v).1 h) b).2 v' ((hv v').1 h') b 1 one_pos (by rw [one_smul]; exact e) |>.2
  have hcj : ∀ b v, {v} ∈ cpfL cs χ m → cjL B (ray χ m b v) = ray χ m b (S12 χ m b v) := fun b v h => by
    obtain ⟨-, -, -, -, -, e1, e2⟩ := r1 v ((hv v).1 h)
    cases b
    · exact e1
    · exact e2
  have cj2 : ∀ z, cjL B (cjL B z) = z := fun z => Prod.ext rfl (neg_neg z.2)
  have hSS : ∀ b v, {v} ∈ cpfL cs χ m → S12 χ m b (S12 χ m b v) = v := fun b v h => by
    have h' := hvT _ (hS b) v h
    refine hrd b _ _ (hvT _ (hS b) _ h') h ?_
    rw [← hcj b _ h', ← hcj b v h, cj2]
  have hz1 : ∀ v, {v} ∈ cpfL cs χ m → rotL B (ang χ m) (ray χ m false v) = ray χ m true v := fun v h => (r1 v ((hv v).1 h)).2.2.2.1
  have hz2 : ∀ v, {v} ∈ cpfL cs χ m → rotL B (ang χ m) (ray χ m true v) = ray χ m false (R v) := fun v h => by
    have h' := hvT _ (hRj (m * χ.order + 1)) v h
    have e := (r1 (R v) ((hv _).1 h')).2.2.2.2.1
    rwa [hfR v h] at e
  -- injectivity of the three linear maps
  have i1 : ∀ w : W, Function.Injective (wL cs w) := fun w x y e => by
    refine Prod.ext ?_ ?_
    · have := congrArg (fun z : (B →₀ ℝ) × (B →₀ ℝ) => σ cs w⁻¹ z.1) e
      simpa [wL, geometricRepresentation_inv_apply_apply] using this
    · have := congrArg (fun z : (B →₀ ℝ) × (B →₀ ℝ) => σ cs w⁻¹ z.2) e
      simpa [wL, geometricRepresentation_inv_apply_apply] using this
  have i2 : Function.Injective (rotL B (ang χ m)) := fun x y e => by
    have h := congrArg (MILROT.kap cs) e
    rw [MILROT.kap_rot, MILROT.kap_rot] at h
    exact (MILROT.kap cs).injective (smul_right_injective _ (Complex.exp_ne_zero _) h)
  have i3 : Function.Injective (cjL B) := fun x y e => by rw [← cj2 x, e, cj2]
  have hsym : ∀ c ∈ Φ, ∀ (T : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ))) (τ : Cop Bool (FussVtx B) → Cop Bool (FussVtx B)), Function.Injective T → c.image τ ∈ Φ →
      (∀ a : Cop Bool (FussVtx B), {a.vx} ∈ cpfL cs χ m → T (rho χ m a) = rho χ m (τ a)) → ∃ c' ∈ Φ, T '' coneOf (rho χ m) c = coneOf (rho χ m) c' := fun c hc T τ hT hτ h => by
    have hc1 : ∀ a ∈ c, {a.vx} ∈ cpfL cs χ m := fun a ha => (hv _).2 (hcv c hc a ha)
    refine ⟨_, hτ, cone_im T τ (fun a ha => h a (hc1 a ha)) fun a ha a' ha' e => ?_⟩
    have e1 : rho χ m a = rho χ m a' := hT (by rw [h a (hc1 a ha), h a' (hc1 a' ha'), e])
    exact (hdist a a' ((hs a).2 (hc1 a ha)) ((hs a').2 (hc1 a' ha'))).2 1 one_pos (by rw [one_smul]; exact e1)
  refine ⟨st, V, R, S12 χ m false, S12 χ m true, Φ, h0, fun v => ⟨fun h => ?_, ?_⟩, h3c, h6, fun x hx g w => (h5 x hx g _ rfl).1 w, fun x hx g => ?_, f1, fun x hx g b => ?_, hs, hdist, f2,
    fun c hc => ⟨fun w => hsym c hc _ _ (i1 w) (f3 w c hc) fun a ha => (((r1 a.vx ((hv _).1 ha)).1 w).2 a.cp).symm, hsym c hc _ _ i2 (f6 c hc) fun a ha => ?_, hsym c hc _ _ i3 (f5 c hc) fun a ha => hcj a.cp a.vx ha⟩,
    isAut_of (hRj _) hR1 hfR hRf, isAut_of (hS false) (hS false) (hSS false) (hSS false), isAut_of (hS true) (hS true) (hSS true) (hSS true),
    fun v h => ⟨hz1 v h, hz2 v h, hcj false v h, hcj true v h, ?_⟩⟩
  · obtain ⟨x, g, hx, -, -, e⟩ := h3b v ((hv v).1 h)
    exact ⟨x, g, hx, e⟩
  · rintro ⟨x, g, hx, rfl⟩
    exact (hv _).2 (h3a x hx g).1
  · -- the rotation
    let u : ℤ × B := (x.1 - χ.order, st x.2)
    have hu2 : FUSSPL.up χ st u = x := Prod.ext (by simp [FUSSPL.up, u]) (h0 x.2).1
    have hup := (h1 x hx).1.1
    have hu : IsPl χ u := by
      unfold IsPl at hup ⊢
      change χ.colour (st x.2) = _
      change χ.colour (st x.2) = _ at hup
      rw [hup]
      change decide ((x.1 + (χ.order : ℤ)) % 2 = 1) = decide ((x.1 - (χ.order : ℤ)) % 2 = 1)
      congr 1
      exact propext ⟨fun h => by omega, fun h => by omega⟩
    have hl : lv χ x = -lv χ u := by have := (h1 u hu).1.2.2; rwa [hu2] at this
    have e1 : -σ cs g (lv χ x) = σ cs g (lv χ u) := by rw [hl, map_neg, neg_neg]
    have e2 := (h5 u hu g _ rfl).2.1
    rw [hu2, ← e1, neg_neg] at e2
    rw [← e2]
    refine hRf _ ?_
    rw [e1]; exact (hv _).2 (h3a u hu g).1
  · change ray χ m b _ = _
    rw [(h3a x hx g).2 b]
    congr 2
    unfold ang; ring
  · obtain ⟨b, v⟩ := a
    cases b
    · exact hz1 v ha
    · exact hz2 v ha
  · have h' := hvT _ (hS false) v h
    have e : S12 χ m true v = fuR χ m (S12 χ m false v) := Function.iterate_succ_apply' _ _ _
    rw [e]; exact hRf _ h'

section Orb
/-- the number of the orbits of `H` on a stable set of independent vectors is at most the dimension of the fixed space -/
theorem orb_le {G A Z : Type} [Group G] [Fintype A] [DecidableEq A] [MulAction G A] [AddCommGroup Z] [Module ℂ Z] [DistribMulAction G Z] (H : Subgroup G) (F : Submodule ℂ Z)
    [FiniteDimensional ℂ F] (hF : ∀ z, z ∈ F ↔ ∀ g ∈ H, g • z = z) (f : A → Z) (hf : ∀ (g : G) v, f (g • v) = g • f v) (t : Finset A) (ht : ∀ g ∈ H, ∀ v ∈ t, g • v ∈ t)
    (hli : ∀ c : A → ℂ, ∑ v ∈ t, c v • f v = 0 → ∀ v ∈ t, c v = 0) :
    Nat.card {o : MulAction.orbitRel.Quotient H A // ∃ v ∈ t, Quotient.mk'' v = o} ≤ finrank ℂ F := by
  classical
  let qm : A → MulAction.orbitRel.Quotient H A := fun v => Quotient.mk'' v
  haveI : Finite (MulAction.orbitRel.Quotient H A) := Quotient.finite _
  letI : Fintype {o : MulAction.orbitRel.Quotient H A // ∃ v ∈ t, qm v = o} := Fintype.ofFinite _
  have hq : ∀ (g : G) (_ : g ∈ H) v, qm (g • v) = qm v := fun g hg v => Quotient.sound' ⟨⟨g, hg⟩, rfl⟩
  let U : {o : MulAction.orbitRel.Quotient H A // ∃ v ∈ t, qm v = o} → Z := fun o => ∑ v ∈ t.filter fun v => qm v = o.1, f v
  have hU : ∀ o, U o ∈ F := fun o => (hF _).2 fun g hg => by
    show g • ∑ v ∈ _, f v = _
    rw [Finset.smul_sum]
    refine Finset.sum_nbij' (fun v => g • v) (fun v => g⁻¹ • v) (fun v hv => ?_) (fun v hv => ?_) (fun v _ => inv_smul_smul g v) (fun v _ => smul_inv_smul g v) fun v _ => (hf g v).symm
    · rw [Finset.mem_filter] at hv ⊢; exact ⟨ht g hg v hv.1, (hq g hg v).trans hv.2⟩
    · rw [Finset.mem_filter] at hv ⊢; exact ⟨ht _ (H.inv_mem hg) v hv.1, (hq _ (H.inv_mem hg) v).trans hv.2⟩
  have hI : LinearIndependent ℂ fun o => (⟨U o, hU o⟩ : F) := by
    rw [Fintype.linearIndependent_iff]
    intro d hd
    have hd' : ∑ o, d o • U o = 0 := by
      have := congrArg Subtype.val hd
      simpa using this
    let c : A → ℂ := fun v => if hv : ∃ w ∈ t, qm w = qm v then d ⟨_, hv⟩ else 0
    have hc : ∀ v (hv : v ∈ t) o, qm v = o.1 → c v = d o := fun v hv o h => by
      have h7 : ∃ w ∈ t, qm w = qm v := ⟨v, hv, rfl⟩
      show (if hv : ∃ w ∈ t, qm w = qm v then d ⟨_, hv⟩ else 0) = d o
      rw [dif_pos h7]
      exact congrArg d (Subtype.ext h)
    have h5 : ∑ v ∈ t, c v • f v = 0 := by
      rw [← hd']
      have h6 : ∀ o, d o • U o = ∑ v ∈ t, if qm v = o.1 then c v • f v else 0 := fun o => by
        rw [Finset.smul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v hv => ?_
        split_ifs with h
        · rw [hc v hv o h]
        · rfl
      rw [Finset.sum_congr rfl fun o _ => h6 o, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.sum_eq_single ⟨qm v, v, hv, rfl⟩ (fun o _ ho => if_neg fun h => ho (Subtype.ext h.symm)) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    intro o
    obtain ⟨v, hv, e⟩ := o.2
    rw [← hc v hv o e]; exact hli c h5 v hv
  rw [Nat.card_eq_fintype_card]
  exact hI.fintype_card_le_finrank

/-- the functions on a stable set `t` that are constant on the orbits of `H` and have the sum of `x` lie in an affine subspace whose dimension is less than the number of the orbits -/
theorem orb_affine {G A : Type} [Group G] [Fintype A] [DecidableEq A] [MulAction G A] (H : Subgroup G) (t : Finset A) (x : A → ℝ) (h1 : ∑ v, x v = 1) (hx : ∀ v, v ∉ t → x v = 0) (hx' : ∀ g ∈ H, ∀ v, x (g • v) = x v) :
    ∃ S : AffineSubspace ℝ (A → ℝ), finrank ℝ S.direction + 1 ≤ Nat.card {o : MulAction.orbitRel.Quotient H A // ∃ v ∈ t, Quotient.mk'' v = o} ∧
      ∀ y : A → ℝ, ∑ v, y v = 1 → (∀ v, v ∉ t → y v = 0) → (∀ g ∈ H, ∀ v, y (g • v) = y v) → y ∈ S := by
  classical
  let U : Submodule ℝ (A → ℝ) :=
    { carrier := {f | (∀ v, v ∉ t → f v = 0) ∧ ∀ g ∈ H, ∀ v, f (g • v) = f v}
      zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
      add_mem' := fun {a b} ha hb => ⟨fun v hv => by simp [ha.1 v hv, hb.1 v hv], fun g hg v => by simp [ha.2 g hg v, hb.2 g hg v]⟩
      smul_mem' := fun c a ha => ⟨fun v hv => by simp [ha.1 v hv], fun g hg v => by simp [ha.2 g hg v]⟩ }
  let sm : (A → ℝ) →ₗ[ℝ] ℝ := ∑ v, LinearMap.proj v
  have hsm : ∀ f, sm f = ∑ v, f v := fun f => by simp [sm]
  let K : Submodule ℝ (A → ℝ) := U ⊓ LinearMap.ker sm
  have hxU : x ∈ U := ⟨hx, hx'⟩
  have hlt : K < U := lt_of_le_of_ne inf_le_left fun h => by
    have h2 : x ∈ K := by rw [h]; exact hxU
    have h3 : sm x = 0 := h2.2
    rw [hsm, h1] at h3; exact one_ne_zero h3
  haveI : Finite (MulAction.orbitRel.Quotient H A) := Quotient.finite _
  letI : Fintype {o : MulAction.orbitRel.Quotient H A // ∃ v ∈ t, Quotient.mk'' v = o} := Fintype.ofFinite _
  let L : U →ₗ[ℝ] ({o : MulAction.orbitRel.Quotient H A // ∃ v ∈ t, Quotient.mk'' v = o} → ℝ) :=
    { toFun := fun f o => f.1 o.2.choose
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    refine Subtype.ext (funext fun v => ?_)
    by_cases hv : v ∈ t
    · have h2 : ∃ w ∈ t, (Quotient.mk'' w : MulAction.orbitRel.Quotient H A) = Quotient.mk'' v := ⟨v, hv, rfl⟩
      have h3 : f.1 h2.choose = 0 := congrFun hf ⟨Quotient.mk'' v, h2⟩
      obtain ⟨g, hg⟩ := Quotient.exact' h2.choose_spec.2
      have h4 : (g : G) • v = h2.choose := hg
      rw [← h4, f.2.2 g g.2] at h3
      exact h3
    · exact f.2.1 v hv
  have hc : finrank ℝ U ≤ Nat.card {o : MulAction.orbitRel.Quotient H A // ∃ v ∈ t, Quotient.mk'' v = o} := by
    have h2 := LinearMap.finrank_le_finrank_of_injective hL
    rwa [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h2
  refine ⟨AffineSubspace.mk' x K, ?_, fun y a b c => ?_⟩
  · rw [AffineSubspace.direction_mk']
    exact (Submodule.finrank_lt_finrank_of_lt hlt).trans_le hc
  · rw [AffineSubspace.mem_mk']
    refine ⟨U.sub_mem ⟨b, c⟩ hxU, ?_⟩
    change sm (y - x) = 0
    rw [map_sub, hsm, hsm, a, h1, sub_self]
end Orb

section Fix
open MILROT N3REC HXP3T95HT
variable {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m)

include hM hm2 in
/-- the vectors `ρ₁(v)` of the vertices of one face are linearly independent over `ℂ` -/
theorem rc_li {t : Finset (VT χ m)} (ht : t ∈ Kx χ m) (c : VT χ m → ℂ) (h : ∑ v ∈ t, c v • rc χ (m := m) (vv v) = 0) : ∀ v ∈ t, c v = 0 := by
  have h1 := (unitProof_FUSSRAY B W M cs hM χ m (by omega)).2.2.1 _ (mem_Kx.1 ht) false
  have hI : ∀ z : (B →₀ ℝ) × (B →₀ ℝ), kap cs (rotL B (Real.pi / 2) z) = Complex.I • kap cs z := fun z => by
    rw [kap_rot]; congr 1; push_cast; exact Complex.exp_pi_div_two_mul_I
  have hre : ∀ (r : ℝ) (z : B → ℂ), r • z = (r : ℂ) • z := fun r z => (algebraMap_smul ℂ r z).symm
  rw [Fintype.linearIndependent_iff] at h1
  -- the real coefficients
  let q : FussVtx B → ℂ := fun x => if hx : ∃ v : VT χ m, vv v = x then c hx.choose else 0
  have hq : ∀ v, q (vv v) = c v := fun v => by
    have hx : ∃ v' : VT χ m, vv v' = vv v := ⟨v, rfl⟩
    show (if hx : ∃ v' : VT χ m, vv v' = vv v then c hx.choose else 0) = _
    rw [dif_pos hx, vv_inj hx.choose_spec]
  have h2 := h1 (Sum.elim (fun x => (q x.1).re) fun x => (q x.1).im) ?_
  · intro v hv
    have hv' : vv v ∈ t.image vv := Finset.mem_image_of_mem _ hv
    have a1 := h2 (Sum.inl ⟨_, hv'⟩)
    have a2 := h2 (Sum.inr ⟨_, hv'⟩)
    simp only [Sum.elim_inl, Sum.elim_inr, hq] at a1 a2
    exact Complex.ext a1 a2
  · apply (kap cs).injective
    rw [Fintype.sum_sum_type, map_add, map_sum, map_sum, map_zero, ← Finset.sum_add_distrib, ← h]
    simp only [Sum.elim_inl, Sum.elim_inr, map_smul, hI]
    refine Eq.trans (Finset.sum_coe_sort (t.image vv) fun x => (q x).re • kap cs (ray χ m false x) + (q x).im • Complex.I • kap cs (ray χ m false x)) ?_
    rw [Finset.sum_image vv_inj.injOn]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hq, hre, hre, smul_smul, ← add_smul, Complex.re_add_im]; rfl

/-- **Theorem 2.2.** Hand proof and fidelity: the head of the file. -/
theorem fixcomplex : letI := vtA hM χ hm2; haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨(vtA_rot hM χ hm2).inv⟩
    ∀ H : Subgroup (GG cs (m * χ.order + 2)),
      -- the cells of the fixed set
      (∀ x ∈ Fx H (R (Kx χ m)), ∃ t ∈ Kx χ m, (∀ v, v ∈ t ↔ x.1 v ≠ 0) ∧ (∀ g ∈ H, ∀ v ∈ t, g • v ∈ t ∧ x.1 (g • v) = x.1 v) ∧
        Nat.card {o : MulAction.orbitRel.Quotient H (VT χ m) // ∃ v ∈ t, Quotient.mk'' v = o} ≤ finrank ℂ (fxS (Z := B → ℂ) H)) ∧
      -- the dimension is at most `s - 1`
      (∃ 𝒜 : Set (AffineSubspace ℝ (VT χ m → ℝ)), 𝒜.Finite ∧ (∀ A ∈ 𝒜, finrank ℝ A.direction + 1 ≤ finrank ℂ (fxS (Z := B → ℂ) H)) ∧ ∀ x ∈ Fx H (R (Kx χ m)), ∃ A ∈ 𝒜, x.1 ∈ A) ∧
      -- the homotopy type
      (0 < finrank ℂ (fxS (Z := B → ℂ) H) →
        Nonempty (Fx H (R (Kx χ m)) ≃ₕ Wdg ((m * χ.order + 2 - 1) ^ finrank ℂ (fxS (Z := B → ℂ) H)) (finrank ℂ (fxS (Z := B → ℂ) H) - 1))) ∧
      (finrank ℂ (fxS (Z := B → ℂ) H) = 0 → IsEmpty (Fx H (R (Kx χ m)))) := by
  letI := vtA hM χ hm2
  haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨(vtA_rot hM χ hm2).inv⟩
  intro H
  obtain ⟨st, hst, -⟩ := VIII11M.st_ex hM χ
  obtain ⟨Φ', hH⟩ := MPO.period B W M cs hM χ m hm2 st hst
  obtain ⟨e⟩ := (cpf_cone hM χ hm2 hst hH).fxe H
  obtain ⟨u⟩ := KK_wedge hM χ hm2 hst hH H
  have hcell : ∀ x ∈ Fx H (R (Kx χ m)), ∃ t ∈ Kx χ m, (∀ v, v ∈ t ↔ x.1 v ≠ 0) ∧ (∀ g ∈ H, ∀ v ∈ t, g • v ∈ t ∧ x.1 (g • v) = x.1 v) ∧
        Nat.card {o : MulAction.orbitRel.Quotient H (VT χ m) // ∃ v ∈ t, Quotient.mk'' v = o} ≤ finrank ℂ (fxS (Z := B → ℂ) H) := fun x hx => by
    classical
    obtain ⟨h0, h2, s, hs, h1⟩ := mem_co.1 x.2
    let t : Finset (VT χ m) := Finset.univ.filter fun v => x.1 v ≠ 0
    have hmt : ∀ v, v ∈ t ↔ x.1 v ≠ 0 := fun v => by simp [t]
    have hts : t ⊆ s := fun v hv => by
      by_contra hn; exact (hmt v).1 hv (h1 v hn)
    have ht : t ∈ Kx χ m := by
      obtain ⟨Φ, hF⟩ := kx_fan hM χ hm2
      have hc : IsComplex (cpfL cs χ m) := FUSSRAY.cpf_cx (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl (by omega : 1 ≤ m)
      exact mem_Kx.2 (hc.2 _ (mem_Kx.1 hs) _ (Finset.image_subset_image hts))
    have hinv : ∀ g ∈ H, ∀ v, x.1 (g • v) = x.1 v := fun g hg v => by
      have := smulR_app g x v
      rwa [hx g hg] at this
    have hgt : ∀ g ∈ H, ∀ v ∈ t, g • v ∈ t := fun g hg v hv => (hmt _).2 (by rw [hinv g hg]; exact (hmt v).1 hv)
    refine ⟨t, ht, hmt, fun g hg v hv => ⟨hgt g hg v hv, hinv g hg v⟩, ?_⟩
    exact orb_le H (fxS (Z := B → ℂ) H) (fun z => Iff.rfl) (fun v => rc χ (m := m) (vv v)) (fun g v => mvx_rc hM χ hm2 g v) t hgt (rc_li hM χ hm2 ht)
  refine ⟨hcell, ?_, fun h => ?_, fun h => ⟨fun x => ?_⟩⟩
  · classical
    have hfix : ∀ x ∈ Fx H (R (Kx χ m)), ∀ g ∈ H, ∀ v, x.1 (g • v) = x.1 v := fun x hx g hg v => by
      have := smulR_app g x v
      rwa [hx g hg] at this
    have hA : ∀ x : {x // x ∈ Fx H (R (Kx χ m))}, ∃ A : AffineSubspace ℝ (VT χ m → ℝ), finrank ℝ A.direction + 1 ≤ finrank ℂ (fxS (Z := B → ℂ) H) ∧
        ∀ y ∈ Fx H (R (Kx χ m)), (∀ v, y.1 v ≠ 0 ↔ x.1.1 v ≠ 0) → y.1 ∈ A := fun x => by
      obtain ⟨t, -, ht, -, hn⟩ := hcell x.1 x.2
      have hs : ∀ y : R (Kx χ m), (∀ v, y.1 v ≠ 0 ↔ x.1.1 v ≠ 0) → ∀ v, v ∉ t → y.1 v = 0 := fun y hy v hv => by
        by_contra h; exact hv ((ht v).2 ((hy v).1 h))
      obtain ⟨S, h1, h2⟩ := orb_affine H t x.1.1 (mem_co.1 x.1.2).2.1 (hs x.1 fun v => Iff.rfl) (hfix x.1 x.2)
      exact ⟨S, h1.trans hn, fun y hy hy' => h2 y.1 (mem_co.1 y.2).2.1 (hs y hy') (hfix y hy)⟩
    choose A hA1 hA2 using hA
    -- one subspace for each support
    let sup : {x // x ∈ Fx H (R (Kx χ m))} → Finset (VT χ m) := fun x => Finset.univ.filter fun v => x.1.1 v ≠ 0
    have hfin : (Set.range sup).Finite := Set.toFinite _
    refine ⟨(fun s : Set.range sup => A s.2.choose) '' Set.univ, (@Set.finite_univ _ hfin.to_subtype).image _, ?_, fun x hx => ?_⟩
    · rintro _ ⟨s, -, rfl⟩; exact hA1 _
    · have hs : ∃ y, sup y = sup ⟨x, hx⟩ := ⟨_, rfl⟩
      refine ⟨_, ⟨⟨sup ⟨x, hx⟩, hs⟩, trivial, rfl⟩, hA2 _ x hx fun v => ?_⟩
      have h1 := congrArg (fun s : Finset (VT χ m) => v ∈ s) hs.choose_spec
      simp only [sup, Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at h1
      exact h1.symm
  · have h5 : (finrank ℂ (fxS (Z := B → ℂ) H) : ℤ) - 1 = ((finrank ℂ (fxS (Z := B → ℂ) H) - 1 : ℕ) : ℤ) := by omega
    rw [h5] at u
    obtain ⟨w⟩ := wdg7 ((m * χ.order + 1) ^ finrank ℂ (fxS (Z := B → ℂ) H)) (finrank ℂ (fxS (Z := B → ℂ) H) - 1)
    exact ⟨e.trans (u.trans w)⟩
  · have h5 : IsEmpty (P7C55S.SphereWedge ((finrank ℂ (fxS (Z := B → ℂ) H) : ℤ) - 1) ((m * χ.order + 1) ^ finrank ℂ (fxS (Z := B → ℂ) H))) := by
      rw [h]
      unfold P7C55S.SphereWedge P7C55S.sphereWedgeTop
      rw [ite_eq_left (by norm_num)]
      exact inferInstanceAs (IsEmpty Empty)
    exact h5.false (u.toFun (e.toFun x))
end Fix
end MilnorFibres.Fan
end
#print axioms MilnorFibres.Fan.fan
#print axioms MilnorFibres.Fan.fixcomplex
