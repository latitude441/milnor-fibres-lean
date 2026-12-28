/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorLevels.ComplexMembers
import Library.MilnorSteps.MainLevels

/-!
# Remark 9.1 (the quotient by W): the homotopy equivalence and the complex of the m-clusters

PRINTED TEXT:
\begin{remark}
\emph{The quotient by $W$.} If we divide both sides of Theorem 1.1 by $W$, we get a $\mu_D$-homotopy equivalence between the generalized cluster complex of Fomin and Reading, with its rotation, and a fibre in the space $\VC/W\cong\C^n$. Indeed, two faces of $\Delta$ with the same $m$-labels are $\{[b;ul_b]\}$ and $\{[b;u'l_b]\}$, so $u'u^{-1}$ maps one to the other, and $|\Delta|/W$ is the realization of the complex of the $m$-clusters. If $P=\bar P(p_1,\dots,p_n)$ with basic invariants $p_i$, then $\{P=1\}/W=\{\bar P=1\}\subset\C^n$. By Proposition 9.2 below the number of the spheres is $\prod_i(mh+2-d_i)/d_i=\prod_i((m-1)h+d_i)/d_i$, where $d_i$ are the degrees and the equality holds because $d_i\mapsto h+2-d_i$ permutes them. This is the number of the $(m-1)$-clusters  [Fomin and Reading 2005].
\end{remark}

HAND PROOF.
(1) An equivariant map, and an equivariant homotopy `H` (as `X × [0,1] → X` is a quotient map on the orbits), pass to the quotients by `W × 1`; `1 × μ_D` commutes with `W × 1`, so the maps and the homotopies are
`μ_D`-equivariant. (2) Two faces with the same labels are `{[b;u l_b]}` and `{[b;u' l_b]}`, so `u' u⁻¹` maps one to the other. In one face the labels are distinct. Send a point of `|Δ|` to the sums of its
coordinates over the vertices with one label. This is continuous, constant on the orbits, onto, and two points with one image have supports with the same labels, so a `w` maps one support to the other
and with it the coordinates. So `|Δ|/W → |complex of the m-clusters|` is a continuous bijection of a compact space on a Hausdorff space. (3) The rotation of the vertices acts on the labels by the rotation of the
labels. (4) Apply (1) to Theorem 1.1 and use (2).

FIDELITY STATEMENT
`quotient_equivalence`: `W` irreducible, `m ≥ 2`, `D = m h + 2`: a good form exists, and for each good form `Q` and each sign `b` there is an action of `μ_D` on the realization of the complex `Clus χ m` in which
`exp(2πi/D)` acts by the rotation `rotL` of the labels (`b = true`) or by its inverse (`b = false`), such that this complex is `μ_D`-homotopy equivalent to `{Q = 1}/W`. `Clus χ m` has the `m`-labels
(root, colour) as vertices, and its faces are the sets of pairwise compatible labels (`P1OF.gammaP`, the generalized cluster complex in the library). `complex_mod_W`: `|Δ|/W` is homeomorphic to its
realization by the sums of coordinates, and the rotation goes to the rotation. `face_translate`: faces with the same labels are translates. `X/W` is `QW`, the orbit space of `W × 1` with the quotient topology.

READER VERDICTS

* `face_translate`: SAME as the printed statement 9.1: two faces with the same m-labels differ by an element of W; the action of W x mu_D on the vertices is given data, as in the print. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `complex_mod_W`: SAME as the printed statement 9.1: |Delta|/W is the realization of the complex of the m-clusters, with an explicit homeomorphism that carries the rotation; the action is given data, as in the print. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `quotient_equivalence`: SAME as the printed statement 9.1: m >= 2, irreducible W, each good form, both directions of the rotation; no cited hypothesis; it also says that good forms exist. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.QuotientByW
open F1 F16
open MvPolynomial (eval aeval)
open Topology Filter
open N3REC HXP3T95HT MILROT

/-! ### the realization of a quotient complex -/
section Real
variable {G V A : Type} [Group G] [Fintype V] [DecidableEq V] [MulAction G V] [Fintype A] [DecidableEq A] {K : Finset (Finset V)} [GInv G K]
  (S : Subgroup G) (π : V → A) (Λ : Finset (Finset A))

/-- the sum of the coordinates over the vertices with the name `a` -/
def sm (x : V → ℝ) (a : A) : ℝ := ∑ v with π v = a, x v
variable {S π Λ}
theorem sm_at {s : Finset V} (h2 : Set.InjOn π (s : Set V)) {x : V → ℝ} (hx : ∀ v, v ∉ s → x v = 0) {v : V} (hv : v ∈ s) : sm π x (π v) = x v := by
  refine Finset.sum_eq_single v (fun u hu hne => ?_) (fun h => (h (Finset.mem_filter.2 ⟨Finset.mem_univ v, rfl⟩)).elim)
  by_contra h0
  have hus : u ∈ s := by by_contra h; exact h0 (hx u h)
  exact hne (h2 hus hv (Finset.mem_filter.1 hu).2)

theorem quot_real (hdown : ∀ s ∈ K, ∀ t ⊆ s, t ∈ K) (h1 : ∀ g ∈ S, ∀ v, π (g • v) = π v) (h2 : ∀ s ∈ K, Set.InjOn π (s : Set V))
    (h3 : ∀ s ∈ K, ∀ s' ∈ K, s.image π = s'.image π → ∃ g ∈ S, s.image (g • ·) = s') (h4 : ∀ f, f ∈ Λ ↔ ∃ s ∈ K, s.image π = f) :
    ∃ E : Quot (fun x y : R K => ∃ g ∈ S, g • x = y) ≃ₜ R Λ, ∀ x a, (E (Quot.mk _ x)).1 a = sm π x.1 a := by
  let F : R K → R Λ := fun x => ⟨sm π x.1, by
    obtain ⟨a0, a1, s, hs, a2⟩ := mem_co.1 x.2
    refine mem_co.2 ⟨fun a => Finset.sum_nonneg fun v _ => a0 v, by rw [← a1]; exact Finset.sum_fiberwise _ _ _, s.image π, (h4 _).2 ⟨s, hs, rfl⟩, fun a ha => Finset.sum_eq_zero fun v hv => a2 v fun hvs => ha ?_⟩
    rw [← (Finset.mem_filter.1 hv).2]; exact Finset.mem_image_of_mem _ hvs⟩
  have Fc : Continuous F := by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    exact continuous_finsetSum _ fun v _ => (continuous_apply v).comp continuous_subtype_val
  have Fi : ∀ g ∈ S, ∀ x, F (g • x) = F x := fun g hg x => Subtype.ext (funext fun a => by
    show ∑ v with π v = a, x.1 (g⁻¹ • v) = ∑ v with π v = a, x.1 v
    refine Finset.sum_bij' (fun v _ => g⁻¹ • v) (fun v _ => g • v) (fun v hv => ?_) (fun v hv => ?_) (fun v _ => smul_inv_smul _ _) (fun v _ => inv_smul_smul _ _) (fun v _ => rfl)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [h1 _ (S.inv_mem hg)]; exact (Finset.mem_filter.1 hv).2⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [h1 _ hg]; exact (Finset.mem_filter.1 hv).2⟩)
  have Fs : Function.Surjective F := fun y => by
    obtain ⟨b0, b1, f, hf, b2⟩ := mem_co.1 y.2
    obtain ⟨s, hs, rfl⟩ := (h4 f).1 hf
    let x : V → ℝ := fun v => if v ∈ s then y.1 (π v) else 0
    have hx : ∀ v, v ∉ s → x v = 0 := fun v hv => if_neg hv
    have hxK : x ∈ HXP3T95HW.Coord K := mem_co.2 ⟨fun v => by simp only [x]; split_ifs; exacts [b0 _, le_rfl], by
      rw [← b1]
      simp only [x]
      rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_image (f := y.1) (h2 s hs)]
      exact Finset.sum_subset (Finset.subset_univ _) fun a _ ha => b2 a ha, s, hs, hx⟩
    refine ⟨⟨x, hxK⟩, Subtype.ext (funext fun a => ?_)⟩
    show sm π x a = y.1 a
    by_cases ha : a ∈ s.image π
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
      rw [sm_at (h2 s hs) hx hv]; exact if_pos hv
    · rw [b2 a ha]
      exact Finset.sum_eq_zero fun v hv => hx v fun hvs => ha (by rw [← (Finset.mem_filter.1 hv).2]; exact Finset.mem_image_of_mem _ hvs)
  have sup : ∀ x : R K, ∃ s ∈ K, (∀ v, v ∈ s ↔ x.1 v ≠ 0) ∧ ∀ a, a ∈ s.image π ↔ (F x).1 a ≠ 0 := fun x => by
    obtain ⟨a0, a1, s, hs, a2⟩ := mem_co.1 x.2
    have hm : ∀ v, v ∈ s.filter (fun v => x.1 v ≠ 0) ↔ x.1 v ≠ 0 := fun v => by
      rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨by by_contra h'; exact h (a2 v h'), h⟩⟩
    refine ⟨_, hdown s hs _ (Finset.filter_subset (fun v => x.1 v ≠ 0) s), hm, fun a => ?_⟩
    constructor
    · intro ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
      show sm π x.1 (π v) ≠ 0
      rw [sm_at (h2 s hs) a2 (Finset.filter_subset _ _ hv)]; exact (hm v).1 hv
    · intro ha
      obtain ⟨v, hv, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
      exact Finset.mem_image.2 ⟨v, (hm v).2 h0, (Finset.mem_filter.1 hv).2⟩
  have Ff : ∀ x x', F x = F x' → ∃ g ∈ S, g • x = x' := fun x x' e => by
    obtain ⟨s, hs, m1, m2⟩ := sup x; obtain ⟨s', hs', m1', m2'⟩ := sup x'
    obtain ⟨g, hg, hgs⟩ := h3 s hs s' hs' (Finset.ext fun a => by rw [m2, m2', e])
    refine ⟨g, hg, Subtype.ext (funext fun u => ?_)⟩
    show x.1 (g⁻¹ • u) = x'.1 u
    have z : ∀ v, v ∉ s → x.1 v = 0 := fun v hv => by by_contra h; exact hv ((m1 v).2 h)
    have z' : ∀ v, v ∉ s' → x'.1 v = 0 := fun v hv => by by_contra h; exact hv ((m1' v).2 h)
    by_cases hu : g⁻¹ • u ∈ s
    · have hu' : u ∈ s' := by rw [← hgs]; exact Finset.mem_image.2 ⟨_, hu, smul_inv_smul _ _⟩
      rw [← sm_at (h2 s hs) z hu, ← sm_at (h2 s' hs') z' hu', h1 _ (S.inv_mem hg)]
      exact congrFun (congrArg Subtype.val e) _
    · rw [z _ hu, z' u fun hu' => hu ?_]
      rw [← hgs] at hu'
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu'
      show g⁻¹ • g • v ∈ s
      rwa [inv_smul_smul]
  haveI : CompactSpace (R K) := co_compact
  let f : Quot (fun x y : R K => ∃ g ∈ S, g • x = y) → R Λ := Quot.lift F (by rintro x y ⟨g, hg, rfl⟩; exact (Fi g hg x).symm)
  have fc : Continuous f := continuous_quot_lift _ Fc
  have fb : Function.Bijective f := by
    constructor
    · intro y y' e
      obtain ⟨x, rfl⟩ := Quot.exists_rep y; obtain ⟨x', rfl⟩ := Quot.exists_rep y'
      exact Quot.sound (Ff x x' e)
    · intro y; obtain ⟨x, hx⟩ := Fs y; exact ⟨Quot.mk _ x, hx⟩
  haveI : CompactSpace (Quot (fun x y : R K => ∃ g ∈ S, g • x = y)) := Quot.compactSpace
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f fb) fc, fun x a => rfl⟩
end Real

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {D : ℕ}

/-! ### the quotient of a space by `W` -/
variable (cs D) in
/-- `W × 1` in `W × μ_D` -/
def W1 : Subgroup (GG cs D) where
  carrier := {g | g.2 = 1}
  one_mem' := rfl
  mul_mem' := fun {a b} ha hb => by show a.2 * b.2 = 1; rw [ha, hb, one_mul]
  inv_mem' := fun {a} ha => by show a.2⁻¹ = 1; rw [ha, inv_one]
variable (cs D) in
/-- the space `X/W` with the quotient topology -/
abbrev QW (X : Type) [MulAction (GG cs D) X] : Type := Quot fun x y : X => ∃ g ∈ W1 cs D, g • x = y
/-- the element `(1, ζ)` -/
def mu (cs : CoxeterSystem M W) (ζ : rootsOfUnity D ℂ) : GG cs D := ((1 : W), ζ)
theorem mu_comm (ζ : rootsOfUnity D ℂ) {g : GG cs D} : mu cs ζ * g = g * mu cs ζ := Prod.ext (by show 1 * g.1 = g.1 * 1; rw [one_mul, mul_one]) (mul_comm ζ g.2)
/-- `μ_D` acts on `X/W` by `ζ [x] = [(1, ζ) x]` -/
instance qAct (X : Type) [MulAction (GG cs D) X] : MulAction (rootsOfUnity D ℂ) (QW cs D X) where
  smul ζ := Quot.lift (fun x => Quot.mk _ (mu cs ζ • x)) (by rintro x y ⟨g, hg, rfl⟩; exact Quot.sound ⟨g, hg, by rw [← mul_smul, ← mul_smul, mu_comm]⟩)
  one_smul := by rintro ⟨x⟩; exact congrArg _ (one_smul (GG cs D) x)
  mul_smul ζ ζ' := by
    rintro ⟨x⟩
    refine congrArg (Quot.mk _) ?_
    rw [← mul_smul]; congr 1
    exact Prod.ext (one_mul (1 : W)).symm rfl
theorem mu_smul {X : Type} [MulAction (GG cs D) X] (ζ : rootsOfUnity D ℂ) (x : X) : ζ • (Quot.mk _ x : QW cs D X) = Quot.mk _ (mu cs ζ • x) := rfl

/-- an equivariant map on the quotients -/
def qm {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [MulAction (GG cs D) X] [MulAction (GG cs D) Y] (f : C(X, Y)) (hf : Eqv (GG cs D) f) : C(QW cs D X, QW cs D Y) :=
  ⟨Quot.lift (fun x => Quot.mk _ (f x)) (by rintro x y ⟨g, hg, rfl⟩; exact Quot.sound ⟨g, hg, (hf g x).symm⟩), continuous_quot_lift _ (continuous_quot_mk.comp f.continuous)⟩

theorem qm_ho {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [MulAction (GG cs D) X] [MulAction (GG cs D) Y] {f f' : C(X, Y)} (hf : Eqv (GG cs D) f) (hf' : Eqv (GG cs D) f')
    (h : GHo (GG cs D) f f') : GHo (rootsOfUnity D ℂ) (qm f hf) (qm f' hf') := by
  obtain ⟨H, hH⟩ := h
  let k : QW cs D X × unitInterval → QW cs D Y := fun p => Quot.lift (fun x => Quot.mk _ (H (p.2, x))) (by rintro x y ⟨g, hg, rfl⟩; exact Quot.sound ⟨g, hg, (hH g _ x).symm⟩) p.1
  have kc : Continuous k := isQuotientMap_quot_mk.continuous_lift_prod_left (g := k) (continuous_quot_mk.comp (H.continuous.comp (continuous_snd.prodMk continuous_fst)))
  refine ⟨⟨⟨fun p => k (p.2, p.1), kc.comp (continuous_snd.prodMk continuous_fst)⟩, ?_, ?_⟩, ?_⟩
  · rintro ⟨x⟩; exact congrArg _ (H.apply_zero x)
  · rintro ⟨x⟩; exact congrArg _ (H.apply_one x)
  · rintro ζ t ⟨x⟩; exact congrArg (Quot.mk _) (hH (mu cs ζ) t x)

/-- an equivariant homotopy equivalence for `W × μ_D` gives one for `μ_D` on the quotients by `W` -/
theorem quot_equiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [MulAction (GG cs D) X] [MulAction (GG cs D) Y] (h : GEquiv (GG cs D) X Y) :
    GEquiv (rootsOfUnity D ℂ) (QW cs D X) (QW cs D Y) := by
  obtain ⟨f, f', h1, h2, h3, h4⟩ := h
  have i1 : Eqv (GG cs D) (f'.comp f) := fun g x => by show f' (f (g • x)) = g • f' (f x); rw [h1, h2]
  have i2 : Eqv (GG cs D) (f.comp f') := fun g x => by show f (f' (g • x)) = g • f (f' x); rw [h2, h1]
  refine ⟨qm f h1, qm f' h2, ?_, ?_, ?_, ?_⟩
  · rintro ζ ⟨x⟩; exact congrArg (Quot.mk _) (h1 _ x)
  · rintro ζ ⟨x⟩; exact congrArg (Quot.mk _) (h2 _ x)
  · have := qm_ho i1 (fun g x => rfl) h3
    rwa [show qm (f'.comp f) i1 = (qm f' h2).comp (qm f h1) from ContinuousMap.ext (by rintro ⟨x⟩; rfl),
      show qm (ContinuousMap.id X) (fun g x => rfl) = ContinuousMap.id (QW cs D X) from ContinuousMap.ext (by rintro ⟨x⟩; rfl)] at this
  · have := qm_ho i2 (fun g x => rfl) h4
    rwa [show qm (f.comp f') i2 = (qm f h1).comp (qm f' h2) from ContinuousMap.ext (by rintro ⟨x⟩; rfl),
      show qm (ContinuousMap.id Y) (fun g x => rfl) = ContinuousMap.id (QW cs D Y) from ContinuousMap.ext (by rintro ⟨x⟩; rfl)] at this

/-! ### the complex of the `m`-clusters -/
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder
variable (χ : Bicolouring cs) (m : ℕ)
/-- the `m`-labels: the vertices of the complex of the `m`-clusters -/
def Lab : Type := {a : (B →₀ ℝ) × ℕ // ∃ f ∈ P1OF.gammaP χ m, a ∈ f}
instance : Finite (Lab χ m) := (show ({a | ∃ f ∈ P1OF.gammaP χ m, a ∈ f} : Set ((B →₀ ℝ) × ℕ)).Finite from
  (Set.Finite.biUnion (P1OF.gammaP χ m).finite_toSet fun f _ => f.finite_toSet).subset fun a h => by
    obtain ⟨f, hf, ha⟩ := h; exact Set.mem_biUnion (Finset.mem_coe.2 hf) ha).to_subtype
instance : Fintype (Lab χ m) := Fintype.ofFinite _
instance : DecidableEq (Lab χ m) := Classical.decEq _
/-- a label as a pair (root, colour) -/
def lv (a : Lab χ m) : (B →₀ ℝ) × ℕ := a.1
/-- the generalized cluster complex on the `m`-labels: its facets are the `m`-clusters -/
def Clus : Finset (Finset (Lab χ m)) := by
  classical exact Finset.univ.filter fun s => s.image (lv χ m) ∈ P1OF.gammaP χ m
theorem mem_Clus {s : Finset (Lab χ m)} : s ∈ Clus χ m ↔ (∃ f ∈ P1OF.gammaP χ m, (f : Set _) = lv χ m '' (s : Set (Lab χ m))) := by
  classical
  have h0 : s ∈ Clus χ m ↔ s.image (lv χ m) ∈ P1OF.gammaP χ m := by unfold Clus; simp
  rw [h0]
  constructor
  · intro h; exact ⟨_, h, by ext a; simp⟩
  · rintro ⟨f, hf, e⟩
    convert hf
    ext a
    have := Set.ext_iff.1 e a
    simp only [Finset.mem_coe] at this
    rw [this]; simp

variable {χ m}
theorem mem_filt {α : Type} {p : α → Prop} (inst : DecidablePred p) {s : Finset α} {a : α} : a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := Finset.mem_filter
theorem gammaP_down {f g : Finset ((B →₀ ℝ) × ℕ)} (hf : f ∈ P1OF.gammaP χ m) (h : g ⊆ f) : g ∈ P1OF.gammaP χ m := by
  unfold P1OF.gammaP at hf ⊢
  have h1 := (mem_filt _).1 hf
  exact (mem_filt _).2 ⟨Finset.mem_powerset.2 (h.trans (Finset.mem_powerset.1 h1.1)), fun a ha b hb => h1.2 a (h ha) b (h hb)⟩
theorem mem_pf {f : Finset ((B →₀ ℝ) × ℕ)} {z : W} {v : FUSS.FussVtx B} : v ∈ P1OF.pf χ f z ↔ (v.root, v.colour) ∈ f ∧ v.pt = CoxeterSystem.geometricRepresentation cs z (P1OF.lamL χ (v.root, v.colour)) := by
  unfold P1OF.pf
  refine (@Finset.mem_image _ _ _ _ _ _).trans ?_
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨ha, rfl⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, h1, by cases v; simp only at h2 ⊢; rw [h2]⟩
theorem mem_K {s : Finset (VT χ m)} : s ∈ Kx χ m ↔ ∃ f ∈ P1OF.gammaP χ m, ∃ z : W, ∀ v, v ∈ s.image vv ↔ v ∈ P1OF.pf χ f z := by
  rw [mem_Kx, FUSSFACES.mem_cpfL cs χ]
  exact ⟨fun ⟨f, hf, z, h⟩ => ⟨f, hf, z, fun v => by rw [h]⟩, fun ⟨f, hf, z, h⟩ => ⟨f, hf, z, Finset.ext h⟩⟩
theorem K_mem {s : Finset (VT χ m)} {f : Finset ((B →₀ ℝ) × ℕ)} {z : W} (h : ∀ v, v ∈ s.image vv ↔ v ∈ P1OF.pf χ f z) (v : VT χ m) : v ∈ s ↔ vv v ∈ P1OF.pf χ f z := by
  rw [← h, Finset.mem_image]
  exact ⟨fun hv => ⟨v, hv, rfl⟩, fun ⟨v', hv', e⟩ => vv_inj e ▸ hv'⟩
theorem pf_vert {f : Finset ((B →₀ ℝ) × ℕ)} (hf : f ∈ P1OF.gammaP χ m) {z : W} {v : FUSS.FussVtx B} (hv : v ∈ P1OF.pf χ f z) : v ∈ verts (P1OF.cpfL cs χ m) := by
  have h : P1OF.pf χ f z ∈ P1OF.cpfL cs χ m := (FUSSFACES.mem_cpfL cs χ).2 ⟨f, hf, z, rfl⟩
  unfold F16.verts
  refine (mem_filt _).2 ⟨Finset.mem_biUnion.2 ⟨_, h, hv⟩, (FUSSFACES.mem_cpfL cs χ).2 ⟨{(v.root, v.colour)}, gammaP_down hf (Finset.singleton_subset_iff.2 (mem_pf.1 hv).1), z, Finset.ext fun w => ?_⟩⟩
  rw [mem_pf, Finset.mem_singleton, Finset.mem_singleton]
  constructor
  · rintro rfl; exact ⟨rfl, (mem_pf.1 hv).2⟩
  · rintro ⟨h1, h2⟩
    have e1 : w.root = v.root := congrArg Prod.fst h1
    have e2 : w.colour = v.colour := congrArg Prod.snd h1
    rw [e1, e2, ← (mem_pf.1 hv).2] at h2
    cases v; cases w
    simp only at e1 e2 h2; rw [e1, e2, h2]
theorem vert_pf (v : VT χ m) : ∃ f ∈ P1OF.gammaP χ m, ∃ z : W, vv v ∈ P1OF.pf χ f z := by
  have hv := vv_mem v
  unfold F16.verts at hv
  obtain ⟨t, ht, h⟩ := Finset.mem_biUnion.1 ((mem_filt _).1 hv).1
  obtain ⟨f, hf, z, rfl⟩ := (FUSSFACES.mem_cpfL cs χ).1 ht
  exact ⟨f, hf, z, h⟩
/-- the `m`-label of a vertex -/
def lab (v : VT χ m) : Lab χ m := ⟨((vv v).root, (vv v).colour), by
  obtain ⟨f, hf, z, h⟩ := vert_pf v; exact ⟨f, hf, (mem_pf.1 h).1⟩⟩
theorem lab_ext {v v' : VT χ m} : lab v = lab v' ↔ (vv v).root = (vv v').root ∧ (vv v).colour = (vv v').colour := by
  exact ⟨fun h => Prod.mk.inj (congrArg (lv χ m) h), fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
theorem lab_inj {s : Finset (VT χ m)} (hs : s ∈ Kx χ m) : Set.InjOn lab (s : Set (VT χ m)) := by
  obtain ⟨f, hf, z, h⟩ := mem_K.1 hs
  intro v hv v' hv' e
  have h1 := (mem_pf.1 ((K_mem h v).1 hv)).2; have h2 := (mem_pf.1 ((K_mem h v').1 hv')).2
  obtain ⟨e1, e2⟩ := lab_ext.1 e
  rw [e1, e2, ← h2] at h1
  apply vv_inj
  cases hx : vv v; cases hy : vv v'
  rw [hx, hy] at e1 e2 h1; simp only at e1 e2 h1; rw [e1, e2, h1]
theorem down {s : Finset (VT χ m)} (hs : s ∈ Kx χ m) {t : Finset (VT χ m)} (ht : t ⊆ s) : t ∈ Kx χ m := by
  classical
  obtain ⟨f, hf, z, h⟩ := mem_K.1 hs
  refine mem_K.2 ⟨f.filter fun a => ∃ v ∈ t, (lab v).1 = a, gammaP_down hf (Finset.filter_subset _ _), z, fun v => ?_⟩
  rw [mem_pf, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have := mem_pf.1 ((K_mem h v).1 (ht hv))
    exact ⟨⟨this.1, v, hv, rfl⟩, this.2⟩
  · rintro ⟨⟨h1, w, hw, h2⟩, h3⟩
    refine ⟨w, hw, ?_⟩
    have hw' := (mem_pf.1 ((K_mem h w).1 (ht hw))).2
    have e1 : (vv w).root = v.root := congrArg Prod.fst h2
    have e2 : (vv w).colour = v.colour := congrArg Prod.snd h2
    rw [e1, e2, ← h3] at hw'
    cases hx : vv w; cases v
    rw [hx] at e1 e2 hw'; simp only at e1 e2 hw'; rw [e1, e2, hw']
theorem lab_image {s : Finset (VT χ m)} {f : Finset ((B →₀ ℝ) × ℕ)} (hf : f ∈ P1OF.gammaP χ m) {z : W} (h : ∀ v, v ∈ s.image vv ↔ v ∈ P1OF.pf χ f z) (a : Lab χ m) : a ∈ s.image lab ↔ a.1 ∈ f := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact (mem_pf.1 ((K_mem h v).1 hv)).1
  · intro ha
    have h1 : (⟨a.1.1, a.1.2, CoxeterSystem.geometricRepresentation cs z (P1OF.lamL χ a.1)⟩ : FUSS.FussVtx B) ∈ P1OF.pf χ f z := mem_pf.2 ⟨ha, rfl⟩
    exact ⟨⟨_, pf_vert hf h1⟩, (K_mem h _).2 h1, Subtype.ext rfl⟩
theorem Clus_iff (f : Finset (Lab χ m)) : f ∈ Clus χ m ↔ ∃ s ∈ Kx χ m, s.image lab = f := by
  classical
  rw [mem_Clus]
  constructor
  · rintro ⟨f0, hf0, e⟩
    have h : ∀ v, v ∈ (Finset.univ.filter fun v : VT χ m => vv v ∈ P1OF.pf χ f0 1).image vv ↔ v ∈ P1OF.pf χ f0 1 := fun v => by
      rw [Finset.mem_image]
      exact ⟨fun ⟨v', h1, h2⟩ => h2 ▸ (Finset.mem_filter.1 h1).2, fun hv => ⟨⟨v, pf_vert hf0 hv⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩⟩
    refine ⟨_, mem_K.2 ⟨f0, hf0, 1, h⟩, Finset.ext fun a => ?_⟩
    rw [lab_image hf0 h, ← Finset.mem_coe, e]
    exact ⟨fun ⟨a', h1, h2⟩ => Subtype.ext h2 ▸ h1, fun ha => ⟨a, ha, rfl⟩⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨f0, hf0, z, h⟩ := mem_K.1 hs
    refine ⟨f0, hf0, Set.ext fun a => ⟨fun ha => ⟨⟨a, f0, hf0, ha⟩, (lab_image hf0 h _).2 ha, rfl⟩, ?_⟩⟩
    rintro ⟨a', h1, rfl⟩; exact (lab_image hf0 h a').1 h1

/-- the rotation on the pairs (root, colour), by its formula -/
def rotL (χ : Bicolouring cs) (m : ℕ) (a : (B →₀ ℝ) × ℕ) : (B →₀ ℝ) × ℕ := ((R3EVEN.fuR χ m ⟨a.1, a.2, 0⟩).root, (R3EVEN.fuR χ m ⟨a.1, a.2, 0⟩).colour)
theorem rotL_eq (v : FUSS.FussVtx B) : rotL χ m (v.root, v.colour) = ((R3EVEN.fuR χ m v).root, (R3EVEN.fuR χ m v).colour) := by
  unfold rotL R3EVEN.fuR; split_ifs <;> rfl

theorem face_translate (a : MulAction (GG cs (m * χ.order + 2)) (VT χ m)) {b : Bool} (hr : IsRot χ m b a) {s s' : Finset (VT χ m)} (hs : s ∈ Kx χ m) (hs' : s' ∈ Kx χ m) (e : s.image lab = s'.image lab) :
    ∃ g ∈ W1 cs (m * χ.order + 2), s.image (a.smul g) = s' := by
  obtain ⟨f, hf, u, h⟩ := mem_K.1 hs; obtain ⟨f', hf', u', h'⟩ := mem_K.1 hs'
  have hff : ∀ x : Lab χ m, x.1 ∈ f ↔ x.1 ∈ f' := fun x => by rw [← lab_image hf h, ← lab_image hf' h', e]
  refine ⟨((u' * u⁻¹ : W), 1), rfl, Finset.ext fun v => ?_⟩
  have act : ∀ v : VT χ m, vv (a.smul ((u' * u⁻¹ : W), 1) v) = R3EVEN.fuAct cs (u' * u⁻¹) (vv v) := fun v => hr.W ((u' * u⁻¹ : W), 1) v rfl
  have mv : ∀ v ∈ s, a.smul ((u' * u⁻¹ : W), 1) v ∈ s' := fun v hv => by
    rw [K_mem h', act, mem_pf]
    have h1 := mem_pf.1 ((K_mem h v).1 hv)
    refine ⟨(hff (lab v)).1 h1.1, ?_⟩
    show CoxeterSystem.geometricRepresentation cs (u' * u⁻¹) (vv v).pt = _
    rw [h1.2, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]; rfl
  constructor
  · rintro hv; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv; exact mv w hw
  · intro hv
    have hv' : lab v ∈ s.image lab := e ▸ Finset.mem_image_of_mem _ hv
    obtain ⟨w, hw, e1⟩ := Finset.mem_image.1 hv'
    refine Finset.mem_image.2 ⟨w, hw, lab_inj hs' (mv w hw) hv ?_⟩
    rw [← e1]; exact lab_ext.2 (by rw [act]; exact ⟨rfl, rfl⟩)

theorem vert_translate (a : MulAction (GG cs (m * χ.order + 2)) (VT χ m)) {b : Bool} (hr : IsRot χ m b a) {v v' : VT χ m} (e : lab v = lab v') : ∃ g ∈ W1 cs (m * χ.order + 2), a.smul g v = v' := by
  have sing : ∀ v : VT χ m, ({v} : Finset (VT χ m)) ∈ Kx χ m := fun v => by
    obtain ⟨f, hf, z, h⟩ := vert_pf v
    refine mem_K.2 ⟨{(lab v).1}, gammaP_down hf (Finset.singleton_subset_iff.2 (mem_pf.1 h).1), z, fun w => ?_⟩
    rw [mem_pf, Finset.image_singleton, Finset.mem_singleton, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, (mem_pf.1 h).2⟩
    · rintro ⟨h1, h2⟩
      have e1 : w.root = (vv v).root := congrArg Prod.fst h1
      have e2 : w.colour = (vv v).colour := congrArg Prod.snd h1
      rw [e1, e2, ← (mem_pf.1 h).2] at h2
      cases hx : vv v; cases w
      rw [hx] at e1 e2 h2; simp only at e1 e2 h2; rw [e1, e2, h2]
  obtain ⟨g, hg, h⟩ := face_translate a hr (sing v) (sing v') (by rw [Finset.image_singleton, Finset.image_singleton, e])
  exact ⟨g, hg, by rw [Finset.image_singleton] at h; exact Finset.singleton_injective h⟩

theorem lab_vert (a : Lab χ m) : ∃ v : VT χ m, lab v = a := by
  obtain ⟨f, hf, ha⟩ := a.2
  exact ⟨⟨⟨a.1.1, a.1.2, CoxeterSystem.geometricRepresentation cs 1 (P1OF.lamL χ a.1)⟩, pf_vert hf (z := 1) (mem_pf.2 ⟨ha, rfl⟩)⟩, Subtype.ext rfl⟩

/-- **the quotient of the complex**: `|Δ|/W` is the realization of the complex of the `m`-clusters, and `μ_D` acts by the rotation -/
theorem complex_mod_W (a : MulAction (GG cs (m * χ.order + 2)) (VT χ m)) {b : Bool} (hr : IsRot χ m b a) :
    letI := a; haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨hr.inv⟩
    ∃ E : QW cs (m * χ.order + 2) (R (Kx χ m)) ≃ₜ R (Clus χ m),
      (∀ (x : R (Kx χ m)) (c : Lab χ m), (E (Quot.mk _ x)).1 c = ∑ v with lab v = c, x.1 v) ∧
      ∀ ζ : rootsOfUnity (m * χ.order + 2) ℂ, ((ζ : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / ((m * χ.order + 2 : ℕ) : ℂ)) →
        ∀ (y : QW cs (m * χ.order + 2) (R (Kx χ m))) (c c' : Lab χ m), (if b then c'.1 = rotL χ m c.1 else rotL χ m c'.1 = c.1) → (E (ζ • y)).1 c' = (E y).1 c := by
  letI := a; haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨hr.inv⟩
  have hl : ∀ g ∈ W1 cs (m * χ.order + 2), ∀ v : VT χ m, lab (g • v) = lab v := fun g hg v => lab_ext.2 (by
    have : vv (g • v) = R3EVEN.fuAct cs g.1 (vv v) := hr.W g v hg
    rw [this]; exact ⟨rfl, rfl⟩)
  obtain ⟨E, hE⟩ := quot_real (K := Kx χ m) (S := W1 cs (m * χ.order + 2)) (π := lab) (Λ := Clus χ m) (fun s hs t ht => down hs ht) hl (fun s hs => lab_inj hs)
    (fun s hs s' hs' e => face_translate a hr hs hs' e) Clus_iff
  refine ⟨E, hE, ?_⟩
  rintro ζ hζ ⟨x⟩ c c' hc
  have hcv : ∀ v v' : VT χ m, lab (mu cs ζ • v) = lab (mu cs ζ • v') ↔ lab v = lab v' := fun v v' => by
    constructor
    · intro h
      obtain ⟨g, hg, e⟩ := vert_translate a hr h
      have e' : mu cs ζ • g • v = mu cs ζ • v' := by rw [← mul_smul, mu_comm, mul_smul]; exact e
      rw [← smul_left_cancel _ e', hl g hg]
    · intro h
      obtain ⟨g, hg, e⟩ := vert_translate a hr h
      have e' : g • v = v' := e
      rw [← e', ← mul_smul, mu_comm, mul_smul, hl g hg]
  have hR : ∀ v : VT χ m, if b then (lab (mu cs ζ • v)).1 = rotL χ m (lab v).1 else rotL χ m (lab (mu cs ζ • v)).1 = (lab v).1 := fun v => by
    have h := hr.R (mu cs ζ) v rfl hζ
    cases b
    · simp only [Bool.false_eq_true, if_false] at h ⊢
      show rotL χ m ((vv (mu cs ζ • v)).root, (vv (mu cs ζ • v)).colour) = ((vv v).root, (vv v).colour)
      rw [rotL_eq]; exact congrArg (fun u : FUSS.FussVtx B => (u.root, u.colour)) h
    · simp only [if_true] at h ⊢
      show ((vv (mu cs ζ • v)).root, (vv (mu cs ζ • v)).colour) = rotL χ m ((vv v).root, (vv v).colour)
      rw [rotL_eq]; exact congrArg (fun u : FUSS.FussVtx B => (u.root, u.colour)) h
  obtain ⟨w, hw, hw'⟩ : ∃ w : VT χ m, lab w = c ∧ lab (mu cs ζ • w) = c' := by
    cases b
    · simp only [Bool.false_eq_true, if_false] at hc hR
      obtain ⟨w0, h0⟩ := lab_vert c'
      have h1 := hR ((mu cs ζ)⁻¹ • w0)
      rw [smul_inv_smul, h0, hc] at h1
      exact ⟨_, Subtype.ext h1.symm, by rw [smul_inv_smul, h0]⟩
    · simp only [if_true] at hc hR
      obtain ⟨w0, h0⟩ := lab_vert c
      exact ⟨w0, h0, Subtype.ext (by rw [hR, h0, hc])⟩
  show (E (Quot.mk _ (mu cs ζ • x))).1 c' = (E (Quot.mk _ x)).1 c
  rw [hE, hE]
  show ∑ v with lab v = c', x.1 ((mu cs ζ)⁻¹ • v) = ∑ v with lab v = c, x.1 v
  refine Finset.sum_bij' (fun v _ => (mu cs ζ)⁻¹ • v) (fun v _ => mu cs ζ • v) (fun v hv => ?_) (fun v hv => ?_) (fun v _ => smul_inv_smul _ _) (fun v _ => inv_smul_smul _ _) (fun v _ => rfl)
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [← hw, ← hcv, smul_inv_smul, hw']; exact (Finset.mem_filter.1 hv).2
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [← hw', hcv, hw]; exact (Finset.mem_filter.1 hv).2

/-- **Remark 9.1, the equivalence**: `{Q = 1}/W` is `μ_D`-homotopy equivalent to the complex of the `m`-clusters with its rotation -/
theorem quotient_equivalence (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 2 ≤ m) :
    (∃ Q : MvPolynomial B ℂ, IsGood cs (m * χ.order + 2) Q) ∧
    ∀ (Q : MvPolynomial B ℂ) (hQ : IsGood cs (m * χ.order + 2) Q) (b : Bool), ∃ (A : MulAction (rootsOfUnity (m * χ.order + 2) ℂ) (R (Clus χ m))),
      (∀ ζ : rootsOfUnity (m * χ.order + 2) ℂ, ((ζ : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / ((m * χ.order + 2 : ℕ) : ℂ)) →
        ∀ (y : R (Clus χ m)) (c c' : Lab χ m), (if b then c'.1 = rotL χ m c.1 else rotL χ m c'.1 = c.1) → (A.smul ζ y).1 c' = y.1 c) ∧
      letI := A; GEquiv (rootsOfUnity (m * χ.order + 2) ℂ) (R (Clus χ m)) (QW cs (m * χ.order + 2) hQ.Lev) := by
  obtain ⟨hex, hall⟩ := PLZ1M.main_thm B W M cs hM χ m hm
  refine ⟨hex, fun Q hQ b => ?_⟩
  obtain ⟨a, hr, he⟩ := hall Q hQ b
  letI := a; haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨hr.inv⟩
  obtain ⟨E, h1, h2⟩ := complex_mod_W a hr
  let A : MulAction (rootsOfUnity (m * χ.order + 2) ℂ) (R (Clus χ m)) :=
    { smul := fun ζ y => E (ζ • E.symm y)
      one_smul := fun y => by show E ((1 : rootsOfUnity (m * χ.order + 2) ℂ) • E.symm y) = y; rw [one_smul, E.apply_symm_apply]
      mul_smul := fun ζ ζ' y => by show E ((ζ * ζ') • E.symm y) = E (ζ • E.symm (E (ζ' • E.symm y))); rw [E.symm_apply_apply, mul_smul] }
  refine ⟨A, fun ζ hζ y c c' hc => ?_, ?_⟩
  · show (E (ζ • E.symm y)).1 c' = y.1 c
    rw [h2 ζ hζ _ c c' hc, E.apply_symm_apply]
  · letI := A
    obtain ⟨f, f', k1, k2, k3, k4⟩ := quot_equiv he
    have e1 : ∀ (ζ : rootsOfUnity (m * χ.order + 2) ℂ) y, E.symm (ζ • y) = ζ • E.symm y := fun ζ y => E.symm_apply_apply _
    have e2 : ∀ (ζ : rootsOfUnity (m * χ.order + 2) ℂ) y, E (ζ • y) = ζ • E y := fun ζ y => by
      show _ = E (ζ • E.symm (E y)); rw [E.symm_apply_apply]
    let j : C(R (Clus χ m), QW cs (m * χ.order + 2) (R (Kx χ m))) := ⟨E.symm, E.symm.continuous⟩
    let j' : C(QW cs (m * χ.order + 2) (R (Kx χ m)), R (Clus χ m)) := ⟨E, E.continuous⟩
    obtain ⟨H, hH⟩ := k3
    obtain ⟨H', hH'⟩ := k4
    refine ⟨f.comp j, j'.comp f', fun ζ y => ?_, fun ζ y => ?_, ⟨⟨⟨fun p => E (H (p.1, E.symm p.2)), by fun_prop⟩, fun y => ?_, fun y => ?_⟩, fun ζ t y => ?_⟩, ⟨⟨⟨fun p => H' p, by fun_prop⟩, fun y => ?_, fun y => ?_⟩, fun ζ t y => hH' ζ t y⟩⟩
    · show f (E.symm (ζ • y)) = _; rw [e1, k1]; rfl
    · show E (f' (ζ • y)) = _; rw [k2, e2]; rfl
    · show E (H (0, E.symm y)) = _; rw [H.apply_zero]; rfl
    · show E (H (1, E.symm y)) = _; rw [H.apply_one]; exact E.apply_symm_apply y
    · show E (H (t, E.symm (ζ • y))) = ζ • E (H (t, E.symm y)); rw [e1, hH, e2]
    · show H' (0, y) = _; rw [H'.apply_zero]
      show f (f' y) = f (E.symm (E (f' y))); rw [E.symm_apply_apply]
    · show H' (1, y) = _; rw [H'.apply_one]
end MilnorFibres.QuotientByW
end
#print axioms MilnorFibres.QuotientByW.quot_real
#print axioms MilnorFibres.QuotientByW.quot_equiv
#print axioms MilnorFibres.QuotientByW.complex_mod_W
#print axioms MilnorFibres.QuotientByW.quotient_equivalence
