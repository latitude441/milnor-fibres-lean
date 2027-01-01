/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.MovedDiffeo
public import Library.MilnorTools.LabelExists

@[expose] public section

/-!
# A cluster stability space is the product of the spaces of its components

HAND PROOF. The exchange matrix has no entries between different blocks. The file carries the stability space, its charts and the regular orbit space from the blocks to the product.
(1) A word of mutations of the whole matrix is a word in each block, and words in the blocks combine to a word of the whole matrix (`reach_blk`, `reach_one`, `blk_reach`). So the vertices of the exchange graph are the families of vertices of the blocks, and the tropical cluster space is the product of the spaces of the blocks (`dec_of`).
(2) The cones, their relative interiors, the open stars, the spans, the quotient spaces, the chart domains U(σ,τ) and the stability space S are products (`Sig_Pr`, `rint_Pr`, `star_Pr`, `spn_Pr`, `qt_Pr`, `U_Pr`, `S_Pr`).
(3) The linear map μ of a pair of vertices exists and is unique for the product if this holds for each block (`mu_all`). Its diagonal parts are the maps of the blocks. Its other parts are 0 (`mu_off`): such a part is 0 on all vectors of the cone condition, so its sum with the map of the block is again a map for the block, and uniqueness makes it 0.
(4) So the clauses on the meaning of the charts, and the charts, pass to the product (`meaning_Pr`, `charts_Pr`). Each chart is a product of charts of the blocks, up to a numbering of the coordinates (`chart_dec`), and S is the product complex manifold (`mfd_Pr`, `prod_Pr`, `atlas_ex`).
(5) A finite W is the product of its irreducible components (`psk_ex`). A vector is regular if and only if each of its parts is regular, because regular means that the stabilizer is trivial (`reg_iff`, `reg_Pr`). So the regular orbit space is homeomorphic to the product of the orbit spaces of the components (`La0_homeo`), and it is their product as a complex manifold (`La_prod`).
(6) Biholomorphic maps of the parts give a biholomorphic map of the products (`prod_diffeo`).

FIDELITY. This is a support file. It states no printed result of the paper. The definitions `Meaning` and `Charts` write out the clauses for one tropical atlas, and `IsProdC` says what a product of complex manifolds is.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

open Topology Filter

open scoped Manifold ContDiff

namespace PRODALL

open F1 F16 F18 F74 CLCHART CLHALF CLFOLDOPP BRCHART

open VIII1STEP (Comp InC facC)

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

def Meaning (A : TropAtlas) : Prop :=
  (∀ a s : A.V, ∃! μ, IsMu A (sig A s) a s μ) ∧
  (∀ τ ∈ Sig A, ∀ a : A.V, τ ⊆ sig A a → ∃ h : Quotient (glue A τ) ≃ₜ (A.I a → ℝ) ⧸ spn A a τ, ∀ x, h (qt A τ x) = (spn A a τ).mkQ (x.1 a)) ∧
  ∀ τ ∈ Sig A, ∀ s : A.V, τ ⊆ sig A s → IsOpen (U A (sig A s) τ) ∧ U A (sig A s) τ ⊆ A.S ∧
    (∃ w, IsVarpi A s τ w) ∧ ∀ w w', IsVarpi A s τ w → IsVarpi A s τ w' → Set.EqOn w w' (U A (sig A s) τ)

def Charts (B : Type) (A : TropAtlas) : Prop :=
  (∀ p ∈ A.S, ∃ s, ∃ τ ∈ Sig A, τ ⊆ sig A s ∧ p ∈ U A (sig A s) τ) ∧
  ∀ τ ∈ Sig A, ∀ s : A.V, τ ⊆ sig A s → Nonempty (B ≃ A.I s) ∧ ∀ o : B ≃ A.I s, ∃ (e : OpenPartialHomeomorph A.S (B → ℂ)) (w : A.X × A.X → A.I s → ℂ),
    IsChart A e ∧ IsVarpi A s τ w ∧ e.source = {p | p.1 ∈ U A (sig A s) τ} ∧ ∀ p ∈ e.source, ∀ i, e p i = w p.1 (o i)

/-- `Y` is the product of the complex manifolds `Yk k` by the homeomorphism `Φ`: a map `f` of any space with charts into `Y` is holomorphic at a point if and only if each of its parts is. (With `f = id`: the projections `Y → Yk k` are holomorphic.) -/
def IsProdC {B K : Type} [Fintype B] {Bk : K → Type} [∀ k, Fintype (Bk k)] {Y : Type} [TopologicalSpace Y] [ChartedSpace (B → ℂ) Y] {Yk : K → Type} [∀ k, TopologicalSpace (Yk k)] [∀ k, ChartedSpace (Bk k → ℂ) (Yk k)]
    (Φ : Y ≃ₜ ∀ k, Yk k) : Prop :=
  ∀ (F N : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N] [ChartedSpace F N] (f : N → Y) (x : N),
    ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, B → ℂ) ω f x ↔ ∀ k, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, Bk k → ℂ) ω (fun n => Φ (f n) k) x

section Fac

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- A node of the irreducible factor `W_k` (`VIII1STEP.facC`: the Coxeter system on the nodes of the connected component `k` of the Coxeter graph, with the restricted matrix and the restricted colouring) as a node of `W`. -/
def nd (k : Comp M) (b : (facC cs χ k).B) : B := (show {b // InC M k b} from b).1

/-- The part of a vector of `V_ℂ` in the space of the factor `W_k`: its coordinates at the simple roots of the component `k`. -/
def rsV (k : Comp M) (e : VC cs) : VC (facC cs χ k).cs := (fun b => e.1 (nd cs χ k b), fun b => e.2 (nd cs χ k b))

def PerCoord (A : TropAtlas) (Ψ : Orb cs → A.S) : Prop :=
  ∀ (r : Reg cs) (e : OpenPartialHomeomorph A.S (B → ℂ)), IsChart A e → Ψ (oc cs r) ∈ e.source → ∀ i, ∃ (k : Comp M) (f : ((facC cs χ k).B → ℂ) → ℂ),
    IsSol (facC cs χ k).cs (facC cs χ k).chi f (vc (facC cs χ k).cs (rsV cs χ k r.1)) ∧ ∀ᶠ r' in 𝓝 r, e (Ψ (oc cs r')) i = f (vc (facC cs χ k).cs (rsV cs χ k r'.1))

end Fac

end PRODALL

end

section

open Topology Filter

open scoped Manifold ContDiff

namespace PRODALL

open CLCHART BRCHART

section Words

variable {B K : Type} [DecidableEq B] (κ : B → K)

/-- the nodes of the block `k` -/
abbrev Bl (k : K) : Type := {b : B // κ b = k}

/-- the block `k` of a matrix -/
def blk (v : Matrix B B ℝ) (k : K) : Matrix (Bl κ k) (Bl κ k) ℝ := fun i j => v i.1 j.1

/-- no entries between different blocks -/
def IsBlk (v : Matrix B B ℝ) : Prop := ∀ i j, κ i ≠ κ j → v i j = 0

variable {κ} {v v₀ : Matrix B B ℝ}

theorem mutM_same (k : B) {c : K} (h : κ k = c) : blk κ (mutM v k) c = mutM (blk κ v c) ⟨k, h⟩ := by
  funext i j
  unfold blk mutM
  simp only [Subtype.ext_iff]

theorem mutM_other (hv : IsBlk κ v) (k : B) {c : K} (h : κ k ≠ c) : blk κ (mutM v k) c = blk κ v c := by
  funext i j
  have h1 : i.1 ≠ k := fun e => h (by rw [← e]; exact i.2)
  have h2 : j.1 ≠ k := fun e => h (by rw [← e]; exact j.2)
  have h3 : v i.1 k = 0 := hv _ _ (by rw [i.2]; exact h.symm)
  have h4 : v k j.1 = 0 := hv _ _ (by rw [j.2]; exact h)
  unfold blk mutM
  simp [h1, h2, h3, h4]

theorem mutM_blk (hv : IsBlk κ v) (k : B) : IsBlk κ (mutM v k) := by
  intro i j hij
  have h0 := hv i j hij
  have h1 : v i k * v k j = 0 := by
    by_cases h : κ i = κ k
    · rw [hv k j (h ▸ hij), mul_zero]
    · rw [hv i k h, zero_mul]
  unfold mutM
  simp [h0, h1]

theorem mutT_same (k : B) {c : K} (h : κ k = c) (w : B → ℝ) (j : Bl κ c) : mutT v k w j.1 = mutT (blk κ v c) ⟨k, h⟩ (fun j => w j.1) j := by
  unfold blk mutT
  simp only [Subtype.ext_iff]

theorem mutT_other (hv : IsBlk κ v) (k : B) (w : B → ℝ) {j : B} (h : κ k ≠ κ j) : mutT v k w j = w j := by
  have h1 : j ≠ k := fun e => h (by rw [e])
  unfold mutT
  simp [h1, hv k j h]

/-- a word of mutations of a block matrix is a word in each block -/
theorem reach_blk (h0 : IsBlk κ v₀) {φ : (B → ℝ) → (B → ℝ)} (h : Reach v₀ v φ) :
    IsBlk κ v ∧ ∀ c, ∃ ψ, Reach (blk κ v₀ c) (blk κ v c) ψ ∧ ∀ w (i : Bl κ c), φ w i.1 = ψ (fun j => w j.1) i := by
  induction h with
  | base => exact ⟨h0, fun c => ⟨id, .base, fun w i => rfl⟩⟩
  | @step v φ k _ ih =>
    refine ⟨mutM_blk ih.1 k, fun c => ?_⟩
    obtain ⟨ψ, h1, h2⟩ := ih.2 c
    by_cases h : κ k = c
    · refine ⟨mutT (blk κ v c) ⟨k, h⟩ ∘ ψ, by rw [mutM_same k h]; exact .step _ h1, fun w i => ?_⟩
      show mutT v k (φ w) i.1 = mutT (blk κ v c) ⟨k, h⟩ (ψ _) i
      rw [mutT_same k h, show (fun j : Bl κ c => φ w j.1) = ψ (fun j => w j.1) from funext (h2 w)]
    · refine ⟨ψ, by rw [mutM_other ih.1 k h]; exact h1, fun w i => ?_⟩
      show mutT v k (φ w) i.1 = _
      rw [mutT_other ih.1 k _ (by rw [i.2]; exact h), h2]

/-- a word in one block, applied after a word of the whole matrix -/
theorem reach_one {φ : (B → ℝ) → (B → ℝ)} (hv : IsBlk κ v) (h : Reach v₀ v φ) (c : K) {u : Matrix (Bl κ c) (Bl κ c) ℝ} {ψ : (Bl κ c → ℝ) → (Bl κ c → ℝ)} (hu : Reach (blk κ v c) u ψ) :
    ∃ v' φ', Reach v₀ v' φ' ∧ IsBlk κ v' ∧ blk κ v' c = u ∧ (∀ c', c' ≠ c → blk κ v' c' = blk κ v c') ∧ (∀ w (i : Bl κ c), φ' w i.1 = ψ (fun j => φ w j.1) i) ∧
      ∀ w i, κ i ≠ c → φ' w i = φ w i := by
  induction hu with
  | base => exact ⟨v, φ, h, hv, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | @step u ψ k _ ih =>
    obtain ⟨v', φ', h1, h2, h3, h4, h5, h6⟩ := ih
    refine ⟨mutM v' k.1, mutT v' k.1 ∘ φ', .step _ h1, mutM_blk h2 _, by rw [mutM_same k.1 k.2, h3], fun c' hc' => by rw [mutM_other h2 k.1 (by rw [k.2]; exact hc'.symm), h4 c' hc'], fun w i => ?_, fun w i hi => ?_⟩
    · show mutT v' k.1 (φ' w) i.1 = mutT u k (ψ _) i
      rw [mutT_same k.1 k.2, h3, show (fun j : Bl κ c => φ' w j.1) = ψ (fun j => φ w j.1) from funext (h5 w)]
    · show mutT v' k.1 (φ' w) i = _
      rw [mutT_other h2 k.1 _ (by rw [k.2]; exact fun e => hi e.symm), h6 w i hi]

/-- words in the blocks give a word of the whole matrix -/
theorem blk_reach [Fintype K] [DecidableEq K] (h0 : IsBlk κ v₀) (u : ∀ c, Matrix (Bl κ c) (Bl κ c) ℝ) (ψ : ∀ c, (Bl κ c → ℝ) → (Bl κ c → ℝ)) (hu : ∀ c, Reach (blk κ v₀ c) (u c) (ψ c)) :
    ∃ v φ, Reach v₀ v φ ∧ IsBlk κ v ∧ (∀ c, blk κ v c = u c) ∧ ∀ c w (i : Bl κ c), φ w i.1 = ψ c (fun j => w j.1) i := by
  have key : ∀ S : Finset K, ∃ v φ, Reach v₀ v φ ∧ IsBlk κ v ∧ (∀ c, c ∉ S → blk κ v c = blk κ v₀ c) ∧ (∀ c ∈ S, blk κ v c = u c) ∧ (∀ w i, κ i ∉ S → φ w i = w i) ∧ ∀ c ∈ S, ∀ w (i : Bl κ c), φ w i.1 = ψ c (fun j => w j.1) i := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨v₀, id, .base, h0, fun _ _ => rfl, fun c hc => absurd hc (Finset.notMem_empty c), fun _ _ _ => rfl, fun c hc => absurd hc (Finset.notMem_empty c)⟩
    | @insert c S hc ih =>
      obtain ⟨v, φ, h1, h2, h3, h3', h4, h5⟩ := ih
      obtain ⟨v', φ', g1, g2, g3, g4, g5, g6⟩ := reach_one h2 h1 c (u := u c) (ψ := ψ c) (by rw [h3 c hc]; exact hu c)
      refine ⟨v', φ', g1, g2, fun c' hc' => ?_, fun c' hc' => ?_, fun w i hi => ?_, fun c' hc' w i => ?_⟩
      · rw [Finset.mem_insert, not_or] at hc'
        rw [g4 c' hc'.1, h3 c' hc'.2]
      · by_cases e : c' = c
        · subst e; exact g3
        · rw [g4 c' e, h3' c' ((Finset.mem_insert.1 hc').resolve_left e)]
      · rw [Finset.mem_insert, not_or] at hi
        rw [g6 w i hi.1, h4 w i hi.2]
      · by_cases e : c' = c
        · subst e
          rw [g5, show (fun j : Bl κ c' => φ w j.1) = fun j => w j.1 from funext fun j => h4 w j.1 (by rw [j.2]; exact hc)]
        · rw [g6 w i.1 (by rw [i.2]; exact e), h5 c' ((Finset.mem_insert.1 hc').resolve_left e)]
  obtain ⟨v, φ, h1, h2, -, h3, -, h5⟩ := key Finset.univ
  exact ⟨v, φ, h1, h2, fun c => h3 c (Finset.mem_univ c), fun c => h5 c (Finset.mem_univ c)⟩

end Words

section Link

variable {B K : Type} [DecidableEq B] [Fintype K] [DecidableEq K] {κ : B → K} {A : TropAtlas} {Ak : K → TropAtlas}

/-- The vertex `a` of `A` with the numbering `p` corresponds to the family of the vertices `f k` with the numberings `q k`: the coordinates of a point at `a` are those of its parts at the `f k`. -/
def Lk (P : A.X → ∀ k, (Ak k).X) (a : A.V) (p : B ≃ A.I a) (f : ∀ k, (Ak k).V) (q : ∀ k, Bl κ k ≃ (Ak k).I (f k)) : Prop :=
  ∀ x k (b : Bl κ k), x.1 a (p b.1) = (P x k).1 (f k) (q k b)

variable (κ A Ak) in
/-- The tropical cluster space of `A` is the product of those of the `Ak k`, and the vertices of `A` are the families of the vertices of the `Ak k`. -/
structure Dec where
  P : A.X ≃ₜ ∀ k, (Ak k).X
  l1 : ∀ a : A.V, ∃ (p : B ≃ A.I a) (f : ∀ k, (Ak k).V) (q : ∀ k, Bl κ k ≃ (Ak k).I (f k)), Lk P a p f q
  l2 : ∀ f : ∀ k, (Ak k).V, ∃ (a : A.V) (p : B ≃ A.I a) (q : ∀ k, Bl κ k ≃ (Ak k).I (f k)), Lk P a p f q

/-- the point with the coordinates `w` at the vertex `s` -/
theorem chartH_symm_at (A : TropAtlas) (s : A.V) (w : A.I s → ℝ) : ((chartH A s).symm w).1 s = w := (chartH A s).apply_symm_apply w

/-- **the exchange graph of a block matrix is the product of the exchange graphs of the blocks** -/
theorem dec_of {v₀ : Matrix B B ℝ} (h0 : IsBlk κ v₀) {s₀ : A.V} (p₀ : B ≃ A.I s₀) (he : ∀ i j, A.v s₀ (p₀ i) (p₀ j) = v₀ i j)
    (t : ∀ k, (Ak k).V) (q₀ : ∀ k, Bl κ k ≃ (Ak k).I (t k)) (hk : ∀ k i j, (Ak k).v (t k) (q₀ k i) (q₀ k j) = v₀ i.1 j.1) :
    ∃ D : Dec κ A Ak, Lk D.P s₀ p₀ t q₀ := by
  let P : A.X ≃ₜ ∀ k, (Ak k).X :=
    { toFun := fun x k => (chartH (Ak k) (t k)).symm fun i => x.1 s₀ (p₀ ((q₀ k).symm i).1)
      invFun := fun y => (chartH A s₀).symm fun j => (y (κ (p₀.symm j))).1 (t _) (q₀ _ ⟨p₀.symm j, rfl⟩)
      left_inv := fun x => by
        refine X_ext s₀ ?_
        rw [chartH_symm_at]
        funext j
        rw [chartH_symm_at, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      right_inv := fun y => by
        funext k
        refine X_ext (t k) ?_
        rw [chartH_symm_at]
        funext i
        rw [chartH_symm_at]
        obtain ⟨⟨b, rfl⟩, rfl⟩ := (q₀ k).surjective i
        have : ∀ b', b' = b → (y (κ b')).1 (t _) (q₀ _ ⟨b', rfl⟩) = (y (κ b)).1 (t _) (q₀ _ ⟨b, rfl⟩) := by rintro _ rfl; rfl
        exact this _ (by simp)
      continuous_toFun := continuous_pi fun k => (chartH (Ak k) (t k)).symm.continuous.comp (continuous_pi fun i => (continuous_apply _).comp ((continuous_apply s₀).comp continuous_subtype_val))
      continuous_invFun := (chartH A s₀).symm.continuous.comp (continuous_pi fun j => (continuous_apply _).comp ((continuous_apply (t _)).comp (continuous_subtype_val.comp (continuous_apply _)))) }
  have hP : Lk P s₀ p₀ t q₀ := fun x k b => by
    show _ = ((chartH (Ak k) (t k)).symm _).1 (t k) (q₀ k b)
    rw [chartH_symm_at, Equiv.symm_apply_apply]
  have hP' : ∀ x k, (fun j : Bl κ k => x.1 s₀ (p₀ j.1)) = fun j => (P x k).1 (t k) (q₀ k j) := fun x k => funext (hP x k)
  refine ⟨⟨P, fun a => ?_, fun f => ?_⟩, hP⟩
  · obtain ⟨v, φ, p, h1, -, h3⟩ := vertex_reach A p₀ he a
    choose ψ h4 h5 using (reach_blk h0 h1).2
    choose f q h6 h7 using fun k => reach_vertex (Ak k) (q₀ k) (hk k) (h4 k)
    refine ⟨p, f, q, fun x k b => ?_⟩
    rw [x.2 s₀ a, h3, h5, (P x k).2 (t k) (f k), h7, ← hP']
  · choose u ψ q h1 h2 h3 using fun k => vertex_reach (Ak k) (q₀ k) (hk k) (f k)
    obtain ⟨v, φ, h4, -, -, h5⟩ := blk_reach h0 u ψ h1
    obtain ⟨a, p, -, h7⟩ := reach_vertex A p₀ he h4
    refine ⟨a, p, q, fun x k b => ?_⟩
    rw [x.2 s₀ a, h7, h5, (P x k).2 (t k) (f k), h3, ← hP']

/-- the vertex `a` can be numbered so that the parts have given numberings -/
theorem Lk.ren {P : A.X → ∀ k, (Ak k).X} {a : A.V} {p : B ≃ A.I a} {f : ∀ k, (Ak k).V} {q : ∀ k, Bl κ k ≃ (Ak k).I (f k)} (h : Lk P a p f q) (q' : ∀ k, Bl κ k ≃ (Ak k).I (f k)) :
    ∃ p' : B ≃ A.I a, Lk P a p' f q' := by
  refine ⟨((Equiv.sigmaFiberEquiv κ).symm.trans ((Equiv.sigmaCongrRight fun k => (q' k).trans (q k).symm).trans (Equiv.sigmaFiberEquiv κ))).trans p, fun x k b => ?_⟩
  obtain ⟨b, rfl⟩ := b
  show x.1 a (p ((q (κ b)).symm (q' (κ b) ⟨b, rfl⟩)).1) = _
  rw [h, Equiv.apply_symm_apply]

/-- coordinate changes keep the point 0 -/
theorem φ_zero (A : TropAtlas) (s t : A.V) : A.φ s t 0 = 0 := by
  induction A.conn s t with
  | refl => exact A.φ_self s 0
  | @tail b c _ h ih =>
    obtain ⟨i, rfl⟩ := h
    let _ := A.dec b
    rw [← A.φ_comp s b, ih]
    funext j
    obtain ⟨j, rfl⟩ := (A.ρ b i).surjective j
    rw [A.mut_φ]
    unfold mutT; simp

/-- the point 0 of the tropical cluster space -/
def zX (A : TropAtlas) : A.X := ⟨fun s => 0, fun s t => (φ_zero A s t).symm⟩

end Link

end PRODALL

end

section

open Topology Filter

open scoped Manifold ContDiff

namespace PRODALL

open CLCHART BRCHART

section Lin

variable {B K : Type} [DecidableEq B] [Fintype K] [DecidableEq K] {κ : B → K} {A : TropAtlas} {Ak : K → TropAtlas} {a : A.V} {f : ∀ k, (Ak k).V}

variable (p : B ≃ A.I a) (q : ∀ k, Bl κ k ≃ (Ak k).I (f k))

/-- the part `k` of a coordinate vector at `a` -/
noncomputable def rs (k : K) : (A.I a → ℝ) →ₗ[ℝ] ((Ak k).I (f k) → ℝ) := LinearMap.funLeft ℝ ℝ fun i => p ((q k).symm i).1

/-- the coordinate vector at `a` with the part `k` given and the other parts 0 -/
noncomputable def ex (k : K) : ((Ak k).I (f k) → ℝ) →ₗ[ℝ] (A.I a → ℝ) where
  toFun v j := if h : κ (p.symm j) = k then v (q k ⟨p.symm j, h⟩) else 0
  map_add' v w := by funext j; by_cases h : κ (p.symm j) = k <;> simp [h]
  map_smul' c v := by funext j; by_cases h : κ (p.symm j) = k <;> simp [h]

theorem rs_apply (k : K) (v : A.I a → ℝ) (b : Bl κ k) : rs p q k v (q k b) = v (p b.1) := by
  show v (p ((q k).symm (q k b)).1) = _
  rw [Equiv.symm_apply_apply]

theorem ex_same (k : K) (v : (Ak k).I (f k) → ℝ) (b : Bl κ k) : ex p q k v (p b.1) = v (q k b) := by
  have h : κ (p.symm (p b.1)) = k := by rw [Equiv.symm_apply_apply]; exact b.2
  show (if h : κ (p.symm (p b.1)) = k then v (q k ⟨p.symm (p b.1), h⟩) else 0) = _
  rw [dite_eq_left h]
  congr 2; exact Subtype.ext (p.symm_apply_apply _)

theorem ex_ne (k : K) (v : (Ak k).I (f k) → ℝ) {b : B} (hb : κ b ≠ k) : ex p q k v (p b) = 0 := by
  show (if h : κ (p.symm (p b)) = k then v (q k ⟨p.symm (p b), h⟩) else 0) = _
  rw [dite_eq_right]; rwa [Equiv.symm_apply_apply]

theorem rs_ex (k : K) (v : (Ak k).I (f k) → ℝ) : rs p q k (ex p q k v) = v := by
  funext i; obtain ⟨b, rfl⟩ := (q k).surjective i
  rw [rs_apply, ex_same]

theorem rs_ex_ne {j k : K} (h : j ≠ k) (v : (Ak k).I (f k) → ℝ) : rs p q j (ex p q k v) = 0 := by
  funext i; obtain ⟨b, rfl⟩ := (q j).surjective i
  rw [rs_apply, ex_ne p q k v (by rw [b.2]; exact h)]; rfl

theorem ext_rs {v w : A.I a → ℝ} (h : ∀ k, rs p q k v = rs p q k w) : v = w := by
  funext j; obtain ⟨b, rfl⟩ := p.surjective j
  have := congrFun (h (κ b)) (q _ ⟨b, rfl⟩)
  rwa [rs_apply, rs_apply] at this

theorem sum_ex (v : A.I a → ℝ) : ∑ k, ex p q k (rs p q k v) = v := by
  refine ext_rs p q fun j => ?_
  rw [map_sum, Finset.sum_eq_single j (fun k _ hk => rs_ex_ne p q hk.symm _) fun h => absurd (Finset.mem_univ j) h, rs_ex]

end Lin

section Cones

variable {B K : Type} [DecidableEq B] [Fintype K] [DecidableEq K] {κ : B → K} {A : TropAtlas} {Ak : K → TropAtlas}

theorem Lk.rs {P : A.X → ∀ k, (Ak k).X} {a : A.V} {p : B ≃ A.I a} {f : ∀ k, (Ak k).V} {q : ∀ k, Bl κ k ≃ (Ak k).I (f k)} (h : Lk P a p f q) (x : A.X) (k : K) :
    PRODALL.rs p q k (x.1 a) = (P x k).1 (f k) := by
  funext i; obtain ⟨b, rfl⟩ := (q k).surjective i
  rw [rs_apply, h]

theorem Lk.sum {P : A.X → ∀ k, (Ak k).X} {a : A.V} {p : B ≃ A.I a} {f : ∀ k, (Ak k).V} {q : ∀ k, Bl κ k ≃ (Ak k).I (f k)} (h : Lk P a p f q) (x : A.X) :
    x.1 a = ∑ k, ex p q k ((P x k).1 (f k)) := by
  conv_lhs => rw [← sum_ex p q (x.1 a)]
  exact Finset.sum_congr rfl fun k _ => by rw [h.rs]

/-- a face of a maximal cone, in the points of `X` -/
theorem tface_iff {A : TropAtlas} {a : A.V} {τ : Set A.X} : IsTFace A τ (sig A a) ↔ ∃ (s : A.V) (l : (A.I s → ℝ) →ₗ[ℝ] ℝ), (∀ x ∈ sig A a, 0 ≤ l (x.1 s)) ∧ ∀ x, x ∈ τ ↔ x ∈ sig A a ∧ l (x.1 s) = 0 := by
  constructor
  · rintro ⟨h0, s, l, h1, h2⟩
    refine ⟨s, l, fun x hx => h1 _ ⟨x, hx, rfl⟩, fun x => ⟨fun hx => ⟨h0 hx, ?_⟩, fun hx => ?_⟩⟩
    · have : x.1 s ∈ inCh A s τ := ⟨x, hx, rfl⟩
      rw [h2] at this; exact this.2
    · have : x.1 s ∈ inCh A s τ := by rw [h2]; exact ⟨⟨x, hx.1, rfl⟩, hx.2⟩
      obtain ⟨x', h3, h4⟩ := this
      rwa [← X_ext s h4]
  · rintro ⟨s, l, h1, h2⟩
    refine ⟨fun x hx => ((h2 x).1 hx).1, s, l, ?_, Set.ext fun v => ⟨?_, ?_⟩⟩
    · rintro _ ⟨x, hx, rfl⟩; exact h1 x hx
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, ((h2 x).1 hx).1, rfl⟩, ((h2 x).1 hx).2⟩
    · rintro ⟨⟨x, hx, rfl⟩, h⟩; exact ⟨x, (h2 x).2 ⟨hx, h⟩, rfl⟩

theorem z_sig (A : TropAtlas) (a : A.V) : zX A ∈ sig A a := fun _ => le_rfl

theorem z_Sig {A : TropAtlas} {τ : Set A.X} (h : τ ∈ Sig A) : zX A ∈ τ := by
  obtain ⟨a, h⟩ := h
  obtain ⟨s, l, -, h2⟩ := tface_iff.1 h
  exact (h2 _).2 ⟨z_sig A a, map_zero l⟩

variable (D : Dec κ A Ak)

/-- the point with the part `k` given and the other parts 0 -/
noncomputable def at1 (k : K) (y : (Ak k).X) : A.X := D.P.symm (Function.update (fun j => zX (Ak j)) k y)

theorem at1_same (k : K) (y : (Ak k).X) : D.P (at1 D k y) k = y := by unfold at1; rw [Homeomorph.apply_symm_apply, Function.update_self]

theorem at1_ne {j k : K} (h : j ≠ k) (y : (Ak k).X) : D.P (at1 D k y) j = zX (Ak j) := by unfold at1; rw [Homeomorph.apply_symm_apply, Function.update_of_ne h]

theorem Lk.at1 {a : A.V} {p : B ≃ A.I a} {f : ∀ k, (Ak k).V} {q : ∀ k, Bl κ k ≃ (Ak k).I (f k)} (h : Lk D.P a p f q) (k : K) (y : (Ak k).X) : (PRODALL.at1 D k y).1 a = ex p q k (y.1 (f k)) := by
  rw [h.sum, Finset.sum_eq_single k, at1_same]
  · intro j _ hj; rw [at1_ne D hj]; exact map_zero _
  · intro h; exact absurd (Finset.mem_univ k) h

/-- the product of the sets `t k` -/
def Pr (t : ∀ k, Set (Ak k).X) : Set A.X := {x | ∀ k, D.P x k ∈ t k}

theorem at1_Pr {t : ∀ k, Set (Ak k).X} (h0 : ∀ k, zX (Ak k) ∈ t k) {k : K} {y : (Ak k).X} (hy : y ∈ t k) : at1 D k y ∈ Pr D t := fun j => by
  by_cases h : j = k
  · subst h; rw [at1_same]; exact hy
  · rw [at1_ne D h]; exact h0 j

theorem Pr_sub {t t' : ∀ k, Set (Ak k).X} (h0 : ∀ k, zX (Ak k) ∈ t k) : Pr D t ⊆ Pr D t' ↔ ∀ k, t k ⊆ t' k :=
  ⟨fun h k y hy => by have := h (at1_Pr D h0 hy) k; rwa [at1_same] at this, fun h x hx k => h k (hx k)⟩

theorem sig_Pr {a : A.V} {p : B ≃ A.I a} {f : ∀ k, (Ak k).V} {q : ∀ k, Bl κ k ≃ (Ak k).I (f k)} (h : Lk D.P a p f q) : sig A a = Pr D fun k => sig (Ak k) (f k) := by
  ext x
  constructor
  · intro hx k i; obtain ⟨b, rfl⟩ := (q k).surjective i; rw [← h]; exact hx _
  · intro hx j; obtain ⟨b, rfl⟩ := p.surjective j
    rw [h x (κ b) ⟨b, rfl⟩]; exact hx _ _

/-- **the cones of `A` are the products of the cones of the `Ak k`** -/
theorem Sig_Pr (τ : Set A.X) : τ ∈ Sig A ↔ ∃ t : ∀ k, Set (Ak k).X, (∀ k, t k ∈ Sig (Ak k)) ∧ τ = Pr D t := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨s, l, h1, h2⟩ := tface_iff.1 ha
    obtain ⟨p, f, q, ha⟩ := D.l1 a
    obtain ⟨p', g, q', hs⟩ := D.l1 s
    rw [sig_Pr D ha] at h1 h2
    have h3 : ∀ k, ∀ y ∈ sig (Ak k) (f k), 0 ≤ (l ∘ₗ ex p' q' k) (y.1 (g k)) := fun k y hy => by
      have := h1 _ (at1_Pr D (fun k => z_sig (Ak k) (f k)) hy)
      rwa [hs.at1 D] at this
    have h4 : ∀ x : A.X, l (x.1 s) = ∑ k, (l ∘ₗ ex p' q' k) ((D.P x k).1 (g k)) := fun x => by rw [hs.sum x, map_sum]; rfl
    refine ⟨fun k => {y | y ∈ sig (Ak k) (f k) ∧ (l ∘ₗ ex p' q' k) (y.1 (g k)) = 0}, fun k => ⟨f k, tface_iff.2 ⟨g k, l ∘ₗ ex p' q' k, h3 k, fun y => Iff.rfl⟩⟩, Set.ext fun x => ?_⟩
    rw [h2, h4]
    constructor
    · rintro ⟨h5, h6⟩ k
      exact ⟨h5 k, (Finset.sum_eq_zero_iff_of_nonneg fun k _ => h3 k _ (h5 k)).1 h6 k (Finset.mem_univ k)⟩
    · intro h5; exact ⟨fun k => (h5 k).1, Finset.sum_eq_zero fun k _ => (h5 k).2⟩
  · rintro ⟨t, ht, rfl⟩
    choose f hf using ht
    choose g l h1 h2 using fun k => tface_iff.1 (hf k)
    obtain ⟨a, p, q, ha⟩ := D.l2 f
    obtain ⟨s, p', q', hs⟩ := D.l2 g
    refine ⟨a, tface_iff.2 ⟨s, ∑ k, l k ∘ₗ rs p' q' k, ?_⟩⟩
    have h4 : ∀ x : A.X, (∑ k, l k ∘ₗ rs p' q' k) (x.1 s) = ∑ k, l k ((D.P x k).1 (g k)) := fun x => by
      rw [LinearMap.sum_apply]; exact Finset.sum_congr rfl fun k _ => by rw [LinearMap.comp_apply, hs.rs]
    rw [sig_Pr D ha]
    refine ⟨fun x hx => by rw [h4]; exact Finset.sum_nonneg fun k _ => h1 k _ (hx k), fun x => ?_⟩
    rw [h4]
    constructor
    · intro hx; exact ⟨fun k => ((h2 k _).1 (hx k)).1, Finset.sum_eq_zero fun k _ => ((h2 k _).1 (hx k)).2⟩
    · rintro ⟨h5, h6⟩ k
      exact (h2 k _).2 ⟨h5 k, (Finset.sum_eq_zero_iff_of_nonneg fun k _ => h1 k _ (h5 k)).1 h6 k (Finset.mem_univ k)⟩

theorem rint_Pr {t : ∀ k, Set (Ak k).X} (ht : ∀ k, t k ∈ Sig (Ak k)) (x : A.X) : x ∈ rint A (Pr D t) ↔ ∀ k, D.P x k ∈ rint (Ak k) (t k) := by
  constructor
  · rintro ⟨h1, h2⟩ k
    refine ⟨h1 k, fun τ' h3 h4 h5 => ?_⟩
    have h6 : ∀ j, Function.update t k τ' j ∈ Sig (Ak j) := fun j => by
      by_cases h : j = k
      · subst h; rwa [Function.update_self]
      · rw [Function.update_of_ne h]; exact ht j
    refine h2 (Pr D (Function.update t k τ')) ((Sig_Pr D _).2 ⟨_, h6, rfl⟩) ⟨fun y hy j => ?_, fun h => ?_⟩ fun j => ?_
    · have := hy j
      by_cases h : j = k
      · subst h; rw [Function.update_self] at this; exact h4.1 this
      · rwa [Function.update_of_ne h] at this
    · have := (Pr_sub D fun k => z_Sig (ht k)).1 h k
      rw [Function.update_self] at this; exact h4.2 this
    · by_cases h : j = k
      · subst h; rwa [Function.update_self]
      · rw [Function.update_of_ne h]; exact h1 j
  · intro h
    refine ⟨fun k => (h k).1, fun τ' h1 h2 h3 => ?_⟩
    obtain ⟨t', ht', rfl⟩ := (Sig_Pr D _).1 h1
    have h4 := (Pr_sub D fun k => z_Sig (ht' k)).1 h2.1
    refine h2.2 ((Pr_sub D fun k => z_Sig (ht k)).2 fun k => ?_)
    by_contra h5
    exact (h k).2 (t' k) (ht' k) ⟨h4 k, h5⟩ (h3 k)

theorem star_Pr {t : ∀ k, Set (Ak k).X} (ht : ∀ k, t k ∈ Sig (Ak k)) (x : A.X) : x ∈ star0 A (Pr D t) ↔ ∀ k, D.P x k ∈ star0 (Ak k) (t k) := by
  constructor
  · rintro ⟨τ', h1, h2, h3⟩ k
    obtain ⟨t', ht', rfl⟩ := (Sig_Pr D _).1 h1
    exact ⟨t' k, ht' k, (Pr_sub D fun k => z_Sig (ht k)).1 h2 k, (rint_Pr D ht' x).1 h3 k⟩
  · intro h
    choose t' h1 h2 h3 using h
    exact ⟨Pr D t', (Sig_Pr D _).2 ⟨t', h1, rfl⟩, fun y hy k => h2 k (hy k), (rint_Pr D h1 x).2 h3⟩

theorem spn_Pr {t : ∀ k, Set (Ak k).X} (h0 : ∀ k, zX (Ak k) ∈ t k) {a : A.V} {p : B ≃ A.I a} {f : ∀ k, (Ak k).V} {q : ∀ k, Bl κ k ≃ (Ak k).I (f k)} (h : Lk D.P a p f q) (v : A.I a → ℝ) :
    v ∈ spn A a (Pr D t) ↔ ∀ k, rs p q k v ∈ spn (Ak k) (f k) (t k) := by
  constructor
  · intro hv k
    have : spn A a (Pr D t) ≤ (spn (Ak k) (f k) (t k)).comap (rs p q k) := Submodule.span_le.2 (by
      rintro _ ⟨x, hx, rfl⟩
      show rs p q k (x.1 a) ∈ spn (Ak k) (f k) (t k)
      rw [h.rs]; exact Submodule.subset_span ⟨_, hx k, rfl⟩)
    exact this hv
  · intro hv
    rw [← sum_ex p q v]
    refine Submodule.sum_mem _ fun k _ => ?_
    have : spn (Ak k) (f k) (t k) ≤ (spn A a (Pr D t)).comap (ex p q k) := Submodule.span_le.2 (by
      rintro _ ⟨y, hy, rfl⟩
      show ex p q k (y.1 (f k)) ∈ spn A a (Pr D t)
      rw [← h.at1 D]; exact Submodule.subset_span ⟨_, at1_Pr D h0 hy, rfl⟩)
    exact this (hv k)

theorem qt_iff {A : TropAtlas} {τ : Set A.X} {x x' : A.X} : qt A τ x = qt A τ x' ↔ ∀ s : A.V, τ ⊆ sig A s → x.1 s - x'.1 s ∈ spn A s τ := Quotient.eq (r := glue A τ)

theorem sub_f {t : ∀ k, Set (Ak k).X} (ht : ∀ k, t k ∈ Sig (Ak k)) {a : A.V} {p : B ≃ A.I a} {f : ∀ k, (Ak k).V} {q : ∀ k, Bl κ k ≃ (Ak k).I (f k)} (h : Lk D.P a p f q) :
    Pr D t ⊆ sig A a ↔ ∀ k, t k ⊆ sig (Ak k) (f k) := by
  rw [sig_Pr D h, Pr_sub D fun k => z_Sig (ht k)]

theorem qt_Pr {t : ∀ k, Set (Ak k).X} (ht : ∀ k, t k ∈ Sig (Ak k)) (x x' : A.X) : qt A (Pr D t) x = qt A (Pr D t) x' ↔ ∀ k, qt (Ak k) (t k) (D.P x k) = qt (Ak k) (t k) (D.P x' k) := by
  have h0 := fun k => z_Sig (ht k)
  rw [qt_iff]
  constructor
  · intro h k
    rw [qt_iff]
    intro s hs
    have : ∃ f : ∀ k, (Ak k).V, f k = s ∧ ∀ j, t j ⊆ sig (Ak j) (f j) := by
      choose g hg using ht
      refine ⟨Function.update g k s, Function.update_self _ _ _, fun j => ?_⟩
      by_cases e : j = k
      · subst e; rwa [Function.update_self]
      · rw [Function.update_of_ne e]; exact (hg j).1
    obtain ⟨f, rfl, hf⟩ := this
    obtain ⟨a, p, q, ha⟩ := D.l2 f
    have := (spn_Pr D h0 ha _).1 (h a ((sub_f D ht ha).2 hf)) k
    rwa [map_sub, ha.rs, ha.rs] at this
  · intro h a hs
    obtain ⟨p, f, q, ha⟩ := D.l1 a
    refine (spn_Pr D h0 ha _).2 fun k => ?_
    rw [map_sub, ha.rs, ha.rs]
    exact qt_iff.1 (h k) (f k) ((sub_f D ht ha).1 hs k)

/-- the map `q_τ` is open if diagram (39) is a homeomorphism at one vertex -/
theorem qt_open_of {A : TropAtlas} {τ : Set A.X} {a : A.V} (h : ∃ h : Quotient (glue A τ) ≃ₜ (A.I a → ℝ) ⧸ spn A a τ, ∀ x, h (qt A τ x) = (spn A a τ).mkQ (x.1 a)) : IsOpenMap (qt A τ) := by
  obtain ⟨h, hh⟩ := h
  have : qt A τ = h.symm ∘ fun x : A.X => (spn A a τ).mkQ (x.1 a) := funext fun x =>
    (h.symm_apply_apply _).symm.trans (congrArg h.symm (hh x))
  rw [this]
  exact h.symm.isOpenMap.comp ((Submodule.isOpenMap_mkQ _).comp (unitProof_CLSPACE.2.1 A a).isOpenMap)

theorem qt_cont (A : TropAtlas) (τ : Set A.X) : Continuous (qt A τ) := continuous_quotient_mk'

theorem qt_open {t : ∀ k, Set (Ak k).X} (ht : ∀ k, t k ∈ Sig (Ak k)) (ho : ∀ k, IsOpenMap (qt (Ak k) (t k))) : IsOpenMap (qt A (Pr D t)) := by
  intro O hO
  refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
  let G : A.X → ∀ k, Quotient (glue (Ak k) (t k)) := fun x k => qt (Ak k) (t k) (D.P x k)
  have hG : IsOpenMap G := (IsOpenMap.piMap ho (Eventually.of_forall fun k => Quotient.mk_surjective)).comp D.P.isOpenMap
  have hc : Continuous G := continuous_pi fun k => (qt_cont _ _).comp ((continuous_apply k).comp D.P.continuous)
  have : qt A (Pr D t) ⁻¹' (qt A (Pr D t) '' O) = G ⁻¹' (G '' O) := by
    ext x
    constructor
    · rintro ⟨x', h1, h2⟩; exact ⟨x', h1, funext fun k => (qt_Pr D ht x' x).1 h2 k⟩
    · rintro ⟨x', h1, h2⟩; exact ⟨x', h1, (qt_Pr D ht x' x).2 fun k => congrFun h2 k⟩
  show IsOpen (qt A (Pr D t) ⁻¹' (qt A (Pr D t) '' O))
  rw [this]; exact (hG O hO).preimage hc

theorem int_Pr {t : ∀ k, Set (Ak k).X} (ht : ∀ k, t k ∈ Sig (Ak k)) (ho : ∀ k, IsOpenMap (qt (Ak k) (t k))) {s : A.V} {p : B ≃ A.I s} {f : ∀ k, (Ak k).V} {q : ∀ k, Bl κ k ≃ (Ak k).I (f k)} (h : Lk D.P s p f q) (x : A.X) :
    qt A (Pr D t) x ∈ interior (qt A (Pr D t) '' sig A s) ↔ ∀ k, qt (Ak k) (t k) (D.P x k) ∈ interior (qt (Ak k) (t k) '' sig (Ak k) (f k)) := by
  have h1 : qt A (Pr D t) ⁻¹' (qt A (Pr D t) '' sig A s) = D.P ⁻¹' (Set.univ.pi fun k => qt (Ak k) (t k) ⁻¹' (qt (Ak k) (t k) '' sig (Ak k) (f k))) := by
    ext x
    constructor
    · rintro ⟨x', h1, h2⟩ k -
      rw [sig_Pr D h] at h1
      exact ⟨_, h1 k, (qt_Pr D ht x' x).1 h2 k⟩
    · intro h1
      choose y h2 h3 using fun k => h1 k trivial
      refine ⟨D.P.symm y, ?_, (qt_Pr D ht _ x).2 fun k => ?_⟩
      · rw [sig_Pr D h]; intro k; rw [Homeomorph.apply_symm_apply]; exact h2 k
      · rw [Homeomorph.apply_symm_apply]; exact h3 k
  show x ∈ qt A (Pr D t) ⁻¹' interior _ ↔ _
  rw [(qt_open D ht ho).preimage_interior_eq_interior_preimage (qt_cont _ _), h1, ← Homeomorph.preimage_interior, interior_pi_set Set.finite_univ]
  show (∀ k ∈ Set.univ, D.P x k ∈ interior _) ↔ _
  refine ⟨fun h k => ?_, fun h k _ => ?_⟩
  · have := h k trivial
    rwa [← (ho k).preimage_interior_eq_interior_preimage (qt_cont _ _)] at this
  · rw [← (ho k).preimage_interior_eq_interior_preimage (qt_cont _ _)]; exact h k

/-- **the domains of the charts of `A` are the products of the domains for the `Ak k`** -/
theorem U_Pr {t : ∀ k, Set (Ak k).X} (ht : ∀ k, t k ∈ Sig (Ak k)) (ho : ∀ k, IsOpenMap (qt (Ak k) (t k))) {s : A.V} {p : B ≃ A.I s} {f : ∀ k, (Ak k).V} {q : ∀ k, Bl κ k ≃ (Ak k).I (f k)} (h : Lk D.P s p f q) (z : A.X × A.X) :
    z ∈ U A (sig A s) (Pr D t) ↔ ∀ k, (D.P z.1 k, D.P z.2 k) ∈ U (Ak k) (sig (Ak k) (f k)) (t k) := by
  show (_ ∧ _) ↔ ∀ k, (_ ∧ _)
  rw [int_Pr D ht ho h, star_Pr D ht, forall_and]

/-- **the cluster stability space of `A` is the product of those of the `Ak k`** -/
theorem S_Pr (z : A.X × A.X) : z ∈ A.S ↔ ∀ k, (D.P z.1 k, D.P z.2 k) ∈ (Ak k).S := by
  constructor
  · rintro ⟨a, ha⟩ k
    obtain ⟨p, f, q, h⟩ := D.l1 a
    refine ⟨f k, fun i => ?_⟩
    obtain ⟨b, rfl⟩ := (q k).surjective i
    have := ha (p b.1)
    rwa [h, h] at this
  · intro h
    choose f hf using h
    obtain ⟨a, p, q, h⟩ := D.l2 f
    refine ⟨a, fun j => ?_⟩
    obtain ⟨b, rfl⟩ := p.surjective j
    rw [h z.1 (κ b) ⟨b, rfl⟩, h z.2 (κ b) ⟨b, rfl⟩]
    exact hf _ _

end Cones

end PRODALL

end

section

open Topology Filter

open scoped Manifold ContDiff

namespace PRODALL

open CLCHART BRCHART

section Mu

variable {B K : Type} [DecidableEq B] [Fintype K] [DecidableEq K] {κ : B → K} {A : TropAtlas} {Ak : K → TropAtlas}

variable (D : Dec κ A Ak)

theorem isMu_iff {A : TropAtlas} {σ : Set A.X} {a s : A.V} {μ : (A.I a → ℝ) →ₗ[ℝ] (A.I s → ℝ)} : IsMu A σ a s μ ↔ ∀ x ∈ σ, μ (x.1 a) = x.1 s :=
  ⟨fun h x hx => (h _ ⟨x, hx, rfl⟩).trans (x.2 a s).symm, fun h => by rintro _ ⟨x, hx, rfl⟩; exact (h x hx).trans (x.2 a s)⟩

variable {D} {a s : A.V} {p : B ≃ A.I a} {f : ∀ k, (Ak k).V} {q : ∀ k, Bl κ k ≃ (Ak k).I (f k)} {p' : B ≃ A.I s} {g : ∀ k, (Ak k).V} {r : ∀ k, Bl κ k ≃ (Ak k).I (g k)}

theorem mu_at (ha : Lk D.P a p f q) (hs : Lk D.P s p' g r) {μ : (A.I a → ℝ) →ₗ[ℝ] (A.I s → ℝ)} (hμ : IsMu A (sig A s) a s μ) {k : K} {y : (Ak k).X} (hy : y ∈ sig (Ak k) (g k)) :
    μ (ex p q k (y.1 (f k))) = ex p' r k (y.1 (g k)) := by
  rw [← ha.at1 D, ← hs.at1 D]
  refine isMu_iff.1 hμ _ ?_
  rw [sig_Pr D hs]; exact at1_Pr D (fun k => z_sig (Ak k) (g k)) hy

theorem mu_diag (ha : Lk D.P a p f q) (hs : Lk D.P s p' g r) {μ : (A.I a → ℝ) →ₗ[ℝ] (A.I s → ℝ)} (hμ : IsMu A (sig A s) a s μ) (k : K) :
    IsMu (Ak k) (sig (Ak k) (g k)) (f k) (g k) (rs p' r k ∘ₗ μ ∘ₗ ex p q k) := isMu_iff.2 fun y hy => by
  show rs p' r k (μ (ex p q k (y.1 (f k)))) = _
  rw [mu_at ha hs hμ hy, rs_ex]

theorem mu_off (hu : ∀ k, ∀ a s : (Ak k).V, ∃! μ, IsMu (Ak k) (sig (Ak k) s) a s μ) (hne : ∀ k, Nonempty (Bl κ k)) (ha : Lk D.P a p f q) (hs : Lk D.P s p' g r)
    {μ : (A.I a → ℝ) →ₗ[ℝ] (A.I s → ℝ)} (hμ : IsMu A (sig A s) a s μ) {j k : K} (hjk : j ≠ k) (v : (Ak k).I (f k) → ℝ) : rs p' r j (μ (ex p q k v)) = 0 := by
  classical
  obtain ⟨b⟩ := hne k
  funext i
  let l : ((Ak k).I (f k) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i ∘ₗ rs p' r j ∘ₗ μ ∘ₗ ex p q k
  let N := rs p' r k ∘ₗ μ ∘ₗ ex p q k
  have h1 : IsMu (Ak k) (sig (Ak k) (g k)) (f k) (g k) N := mu_diag ha hs hμ k
  have h2 : IsMu (Ak k) (sig (Ak k) (g k)) (f k) (g k) (N + LinearMap.single ℝ (fun _ => ℝ) (r k b) ∘ₗ l) := isMu_iff.2 fun y hy => by
    have : l (y.1 (f k)) = 0 := by
      show rs p' r j (μ (ex p q k (y.1 (f k)))) i = 0
      rw [mu_at ha hs hμ hy, rs_ex_ne p' r hjk]; rfl
    refine (congrArg (fun c => N (y.1 (f k)) + (LinearMap.single ℝ (fun _ => ℝ) (r k b) c : (Ak k).I (g k) → ℝ)) this).trans ?_
    show N (y.1 (f k)) + (LinearMap.single ℝ (fun _ => ℝ) (r k b) 0 : (Ak k).I (g k) → ℝ) = _
    rw [map_zero, add_zero]
    exact isMu_iff.1 h1 y hy
  have h3 := (hu k (f k) (g k)).unique h2 h1
  have h4 := congrFun (LinearMap.congr_fun h3 v) (r k b)
  rw [LinearMap.add_apply, Pi.add_apply, add_eq_left, LinearMap.comp_apply] at h4
  have h5 : (LinearMap.single ℝ (fun _ => ℝ) (r k b) (l v) : (Ak k).I (g k) → ℝ) (r k b) = l v := Pi.single_eq_same _ _
  exact h5.symm.trans h4

/-- the linear map `μ` of `A` acts on each part by the map `μ` of `Ak k` -/
theorem mu_rs (hu : ∀ k, ∀ a s : (Ak k).V, ∃! μ, IsMu (Ak k) (sig (Ak k) s) a s μ) (hne : ∀ k, Nonempty (Bl κ k)) (ha : Lk D.P a p f q) (hs : Lk D.P s p' g r)
    {μ : (A.I a → ℝ) →ₗ[ℝ] (A.I s → ℝ)} (hμ : IsMu A (sig A s) a s μ) (k : K) (v : A.I a → ℝ) : rs p' r k (μ v) = (rs p' r k ∘ₗ μ ∘ₗ ex p q k) (rs p q k v) := by
  conv_lhs => rw [← sum_ex p q v, map_sum, map_sum]
  rw [Finset.sum_eq_single k (fun j _ hj => mu_off hu hne ha hs hμ hj.symm _) fun h => absurd (Finset.mem_univ k) h]
  rfl

theorem mu_ex (ha : Lk D.P a p f q) (hs : Lk D.P s p' g r) {μ : ∀ k, ((Ak k).I (f k) → ℝ) →ₗ[ℝ] ((Ak k).I (g k) → ℝ)} (hμ : ∀ k, IsMu (Ak k) (sig (Ak k) (g k)) (f k) (g k) (μ k)) :
    IsMu A (sig A s) a s (∑ k, ex p' r k ∘ₗ μ k ∘ₗ rs p q k) := isMu_iff.2 fun x hx => by
  rw [sig_Pr D hs] at hx
  rw [LinearMap.sum_apply, hs.sum x]
  refine Finset.sum_congr rfl fun k _ => ?_
  show ex p' r k (μ k (rs p q k (x.1 a))) = _
  rw [ha.rs, isMu_iff.1 (hμ k) _ (hx k)]

/-- formula (19) for a product -/
theorem mu_all (D : Dec κ A Ak) (hu : ∀ k, ∀ a s : (Ak k).V, ∃! μ, IsMu (Ak k) (sig (Ak k) s) a s μ) (hne : ∀ k, Nonempty (Bl κ k)) (a s : A.V) : ∃! μ, IsMu A (sig A s) a s μ := by
  obtain ⟨p, f, q, ha⟩ := D.l1 a
  obtain ⟨p', g, r, hs⟩ := D.l1 s
  choose μ h1 _ using fun k => hu k (f k) (g k)
  refine ⟨_, mu_ex ha hs h1, fun μ' hμ' => LinearMap.ext fun v => ext_rs p' r fun k => ?_⟩
  rw [mu_rs hu hne ha hs hμ' k v, mu_rs hu hne ha hs (mu_ex ha hs h1) k v, (hu k (f k) (g k)).unique (mu_diag ha hs hμ' k) (mu_diag ha hs (mu_ex ha hs h1) k)]

/-- the parts of `μ(φ_S(a)(x, y))` -/
theorem muC_Pr (hu : ∀ k, ∀ a s : (Ak k).V, ∃! μ, IsMu (Ak k) (sig (Ak k) s) a s μ) (hne : ∀ k, Nonempty (Bl κ k)) (ha : Lk D.P a p f q) (hs : Lk D.P s p' g r)
    {μ : (A.I a → ℝ) →ₗ[ℝ] (A.I s → ℝ)} (hμ : IsMu A (sig A s) a s μ) (z : A.X × A.X) (k : K) (b : Bl κ k) :
    muC μ (phS A a z) (p' b.1) = muC (rs p' r k ∘ₗ μ ∘ₗ ex p q k) (phS (Ak k) (f k) (D.P z.1 k, D.P z.2 k)) (r k b) := by
  have re : ∀ {A : TropAtlas} (a : A.V) (z : A.X × A.X), (fun j => (phS A a z j).re) = z.1.1 a := fun a z => funext fun j => by unfold phS; simp
  have im : ∀ {A : TropAtlas} (a : A.V) (z : A.X × A.X), (fun j => (phS A a z j).im) = z.2.1 a := fun a z => funext fun j => by unfold phS; simp
  have key : ∀ v, μ v (p' b.1) = (rs p' r k ∘ₗ μ ∘ₗ ex p q k) (rs p q k v) (r k b) := fun v => (rs_apply p' r k (μ v) b).symm.trans (congrFun (mu_rs hu hne ha hs hμ k v) _)
  unfold muC
  rw [re, im, re, im, key, key, ha.rs, ha.rs]

variable (D p' r) in
/-- the map `ϖ` of the product from the maps `ϖ` of the `Ak k` -/
noncomputable def Wp (w : ∀ k, (Ak k).X × (Ak k).X → (Ak k).I (g k) → ℂ) : A.X × A.X → A.I s → ℂ := fun z j => w (κ (p'.symm j)) (D.P z.1 _, D.P z.2 _) (r _ ⟨p'.symm j, rfl⟩)

theorem Wp_apply (w : ∀ k, (Ak k).X × (Ak k).X → (Ak k).I (g k) → ℂ) (z : A.X × A.X) (k : K) (b : Bl κ k) : Wp D p' r w z (p' b.1) = w k (D.P z.1 k, D.P z.2 k) (r k b) := by
  obtain ⟨b, rfl⟩ := b
  have : ∀ b', b' = b → w (κ b') (D.P z.1 _, D.P z.2 _) (r _ ⟨b', rfl⟩) = w (κ b) (D.P z.1 _, D.P z.2 _) (r _ ⟨b, rfl⟩) := by rintro _ rfl; rfl
  exact this _ (p'.symm_apply_apply b)

theorem varpi_Pr (hu : ∀ k, ∀ a s : (Ak k).V, ∃! μ, IsMu (Ak k) (sig (Ak k) s) a s μ) (hne : ∀ k, Nonempty (Bl κ k)) (hs : Lk D.P s p' g r)
    {t : ∀ k, Set (Ak k).X} (ht : ∀ k, t k ∈ Sig (Ak k)) (ho : ∀ k, IsOpenMap (qt (Ak k) (t k))) {w : ∀ k, (Ak k).X × (Ak k).X → (Ak k).I (g k) → ℂ} (hw : ∀ k, IsVarpi (Ak k) (g k) (t k) (w k)) :
    IsVarpi A s (Pr D t) (Wp D p' r w) := by
  refine ⟨continuousOn_pi.2 fun j => ?_, fun a hta μ hμ z hz hy => ?_⟩
  · obtain ⟨b, rfl⟩ := p'.surjective j
    have h1 : ContinuousOn (fun z : A.X × A.X => w (κ b) (D.P z.1 (κ b), D.P z.2 (κ b)) (r _ ⟨b, rfl⟩)) (U A (sig A s) (Pr D t)) := by
      refine (continuous_apply _).comp_continuousOn ((hw (κ b)).1.comp ?_ fun z hz => (U_Pr D ht ho hs z).1 hz (κ b))
      exact (((continuous_apply (κ b)).comp (D.P.continuous.comp continuous_fst)).prodMk ((continuous_apply (κ b)).comp (D.P.continuous.comp continuous_snd))).continuousOn
    exact h1.congr fun z _ => Wp_apply w z (κ b) ⟨b, rfl⟩
  · obtain ⟨p, f, q, ha⟩ := D.l1 a
    funext j; obtain ⟨b, rfl⟩ := p'.surjective j
    have h2 := (sub_f D ht ha).1 hta (κ b)
    rw [sig_Pr D ha] at hy
    rw [Wp_apply w z (κ b) ⟨b, rfl⟩, muC_Pr hu hne ha hs hμ z (κ b) ⟨b, rfl⟩, (hw (κ b)).2 (f _) h2 _ (mu_diag ha hs hμ _) _ ((U_Pr D ht ho hs z).1 hz _) (hy _)]

/-- a point of an open star lies in a maximal cone that contains the cone -/
theorem star_sig {A : TropAtlas} {τ : Set A.X} {y : A.X} (h : y ∈ star0 A τ) : ∃ a, τ ⊆ sig A a ∧ y ∈ sig A a := by
  obtain ⟨τ', ⟨a, ha⟩, h2, h3⟩ := h
  exact ⟨a, h2.trans ha.1, ha.1 h3.1⟩

/-- the maps `ϖ` are unique on `U(σ, τ)` -/
theorem varpi_uniq {A : TropAtlas} {s : A.V} {τ : Set A.X} (hu : ∀ a, ∃ μ, IsMu A (sig A s) a s μ) {w w' : A.X × A.X → A.I s → ℂ} (hw : IsVarpi A s τ w) (hw' : IsVarpi A s τ w') : Set.EqOn w w' (U A (sig A s) τ) := fun z hz => by
  obtain ⟨a, h1, h2⟩ := star_sig hz.2
  obtain ⟨μ, hμ⟩ := hu a
  rw [hw.2 a h1 μ hμ z hz h2, hw'.2 a h1 μ hμ z hz h2]

/-- diagram (39) for a product -/
theorem dia_Pr (hk : ∀ k, Meaning (Ak k)) {t : ∀ k, Set (Ak k).X} (ht : ∀ k, t k ∈ Sig (Ak k)) (a : A.V) (hta : Pr D t ⊆ sig A a) :
    ∃ h : Quotient (glue A (Pr D t)) ≃ₜ (A.I a → ℝ) ⧸ spn A a (Pr D t), ∀ x, h (qt A (Pr D t) x) = (spn A a (Pr D t)).mkQ (x.1 a) := by
  obtain ⟨p, f, q, ha⟩ := D.l1 a
  have h2 := (sub_f D ht ha).1 hta
  have hch : IsHomeomorph fun x : A.X => x.1 a := unitProof_CLSPACE.2.1 A a
  let F : A.X → (A.I a → ℝ) ⧸ spn A a (Pr D t) := fun x => (spn A a (Pr D t)).mkQ (x.1 a)
  have hf : Continuous F := continuous_quot_mk.comp hch.continuous
  have hfo : IsOpenMap F := (Submodule.isOpenMap_mkQ _).comp hch.isOpenMap
  have hker : ∀ x x', F x = F x' ↔ qt A (Pr D t) x = qt A (Pr D t) x' := fun x x' => by
    rw [qt_Pr D ht]
    refine (Submodule.Quotient.eq _).trans ((spn_Pr D (fun k => z_Sig (ht k)) ha _).trans (forall_congr' fun k => ?_))
    rw [map_sub, ha.rs, ha.rs]
    obtain ⟨h, hh⟩ := (hk k).2.1 (t k) (ht k) (f k) (h2 k)
    refine (Submodule.Quotient.eq _).symm.trans (Iff.trans ?_ h.injective.eq_iff)
    rw [hh, hh]; rfl
  let G : Quotient (glue A (Pr D t)) → (A.I a → ℝ) ⧸ spn A a (Pr D t) := Quotient.lift F fun x x' h => (hker x x').2 (Quotient.sound h)
  have hg : IsHomeomorph G := by
    refine ⟨hf.quotient_lift _, fun V hV => ?_, ⟨fun u v => ?_, fun y => ?_⟩⟩
    · have : G '' V = F '' (qt A (Pr D t) ⁻¹' V) := by
        ext y; constructor
        · rintro ⟨u, hu, rfl⟩; obtain ⟨x, rfl⟩ := Quotient.exists_rep u; exact ⟨x, hu, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨_, hx, rfl⟩
      rw [this]; exact hfo _ (hV.preimage continuous_quotient_mk')
    · obtain ⟨x, rfl⟩ := Quotient.exists_rep u
      obtain ⟨x', rfl⟩ := Quotient.exists_rep v
      exact fun h => (hker x x').1 h
    · obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ y
      obtain ⟨x, rfl⟩ := hch.surjective v
      exact ⟨qt A _ x, rfl⟩
  exact ⟨hg.homeomorph, fun x => rfl⟩

theorem open_of (hk : ∀ k, Meaning (Ak k)) {t : ∀ k, Set (Ak k).X} (ht : ∀ k, t k ∈ Sig (Ak k)) (k : K) : IsOpenMap (qt (Ak k) (t k)) := by
  obtain ⟨a, ha⟩ := ht k
  exact qt_open_of ((hk k).2.1 (t k) (ht k) a ha.1)

/-- **clause (1) of BRCHART for a product** -/
theorem meaning_Pr (D : Dec κ A Ak) (hne : ∀ k, Nonempty (Bl κ k)) (hk : ∀ k, Meaning (Ak k)) : Meaning A := by
  have hu := fun k => (hk k).1
  refine ⟨mu_all D hu hne, fun τ hτ a ha => ?_, fun τ hτ s hs' => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := (Sig_Pr D τ).1 hτ
    exact dia_Pr hk ht a ha
  · obtain ⟨t, ht, rfl⟩ := (Sig_Pr D τ).1 hτ
    obtain ⟨p', g, r, hs⟩ := D.l1 s
    have h2 := (sub_f D ht hs).1 hs'
    have ho := open_of hk ht
    choose h3 h4 h5 _ using fun k => (hk k).2.2 (t k) (ht k) (g k) (h2 k)
    choose w hw using h5
    refine ⟨?_, fun z hz => (S_Pr D z).2 fun k => h4 k ((U_Pr D ht ho hs z).1 hz k), ⟨_, varpi_Pr hu hne hs ht ho hw⟩, fun w w' h h' => varpi_uniq (fun a => (mu_all D hu hne a s).exists) h h'⟩
    have : U A (sig A s) (Pr D t) = ⋂ k, (fun z : A.X × A.X => (D.P z.1 k, D.P z.2 k)) ⁻¹' U (Ak k) (sig (Ak k) (g k)) (t k) := by
      ext z; rw [U_Pr D ht ho hs, Set.mem_iInter]; rfl
    rw [this]
    exact isOpen_iInter_of_finite fun k => (h3 k).preimage (((continuous_apply k).comp (D.P.continuous.comp continuous_fst)).prodMk ((continuous_apply k).comp (D.P.continuous.comp continuous_snd)))

end Mu

section Chart

variable {B K : Type} [DecidableEq B] [Fintype K] [DecidableEq K] {κ : B → K} {A : TropAtlas} {Ak : K → TropAtlas}

variable (D : Dec κ A Ak)

/-- `𝒮` of `A` is homeomorphic to the product of the `𝒮` of the `Ak k` -/
def PS : A.S ≃ₜ ∀ k, (Ak k).S where
  toFun z k := ⟨(D.P z.1.1 k, D.P z.1.2 k), (S_Pr D z.1).1 z.2 k⟩
  invFun y := ⟨(D.P.symm fun k => (y k).1.1, D.P.symm fun k => (y k).1.2), (S_Pr D _).2 fun k => by rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]; exact (y k).2⟩
  left_inv z := Subtype.ext (Prod.ext (D.P.symm_apply_apply _) (D.P.symm_apply_apply _))
  right_inv y := funext fun k => Subtype.ext (Prod.ext (congrFun (D.P.apply_symm_apply _) k) (congrFun (D.P.apply_symm_apply _) k))
  continuous_toFun := continuous_pi fun k => Continuous.subtype_mk (((continuous_apply k).comp (D.P.continuous.comp (continuous_fst.comp continuous_subtype_val))).prodMk
    ((continuous_apply k).comp (D.P.continuous.comp (continuous_snd.comp continuous_subtype_val)))) _
  continuous_invFun := Continuous.subtype_mk ((D.P.symm.continuous.comp (continuous_pi fun k => continuous_fst.comp (continuous_subtype_val.comp (continuous_apply k)))).prodMk
    (D.P.symm.continuous.comp (continuous_pi fun k => continuous_snd.comp (continuous_subtype_val.comp (continuous_apply k))))) _

variable (κ) in
/-- a family of coordinate vectors on the blocks is one coordinate vector -/
def blH : (∀ k, Bl κ k → ℂ) ≃ₜ (B → ℂ) where
  toFun y b := y (κ b) ⟨b, rfl⟩
  invFun v k b := v b.1
  left_inv y := by funext k ⟨b, hb⟩; subst hb; rfl
  right_inv v := rfl
  continuous_toFun := continuous_pi fun b => (continuous_apply _).comp (continuous_apply _)
  continuous_invFun := continuous_pi fun k => continuous_pi fun b => continuous_apply _

/-- the numbering of the coordinates -/
def pmH (π : B ≃ B) : (B → ℂ) ≃ₜ (B → ℂ) where
  toFun v i := v (π i)
  invFun v i := v (π.symm i)
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp
  continuous_toFun := continuous_pi fun b => continuous_apply _
  continuous_invFun := continuous_pi fun b => continuous_apply _

/-- the product of the charts `ek k`, with the numbering `π` of the coordinates -/
noncomputable def ePr (ek : ∀ k, OpenPartialHomeomorph (Ak k).S (Bl κ k → ℂ)) (π : B ≃ B) : OpenPartialHomeomorph A.S (B → ℂ) :=
  ((PS D).toOpenPartialHomeomorph ≫ₕ OpenPartialHomeomorph.pi ek) ≫ₕ ((blH κ).trans (pmH π)).toOpenPartialHomeomorph

variable (ek : ∀ k, OpenPartialHomeomorph (Ak k).S (Bl κ k → ℂ)) (π : B ≃ B)

theorem ePr_source (z : A.S) : z ∈ (ePr D ek π).source ↔ ∀ k, PS D z k ∈ (ek k).source := by
  unfold ePr
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
  simp [OpenPartialHomeomorph.pi]

theorem ePr_apply (z : A.S) (i : B) : ePr D ek π z i = ek (κ (π i)) (PS D z _) ⟨π i, rfl⟩ := rfl

theorem ePr_at (z : A.S) (k : K) (b : Bl κ k) : ePr D ek π z (π.symm b.1) = ek k (PS D z k) b := by
  obtain ⟨b, rfl⟩ := b
  have : ∀ b', b' = b → ek (κ b') (PS D z _) ⟨b', rfl⟩ = ek (κ b) (PS D z _) ⟨b, rfl⟩ := by rintro _ rfl; rfl
  exact this _ (π.apply_symm_apply b)

variable {D}

/-- **each chart of `A` is a product of charts of the `Ak k`, with a numbering of the coordinates** -/
theorem chart_dec (hne : ∀ k, Nonempty (Bl κ k)) (hk : ∀ k, Meaning (Ak k)) (hc : ∀ k, Charts (Bl κ k) (Ak k)) {e : OpenPartialHomeomorph A.S (B → ℂ)} (he : IsChart A e) :
    ∃ (ek : ∀ k, OpenPartialHomeomorph (Ak k).S (Bl κ k → ℂ)) (π : B ≃ B), (∀ k, IsChart (Ak k) (ek k)) ∧ e.source = (ePr D ek π).source ∧ ∀ z ∈ e.source, e z = ePr D ek π z := by
  obtain ⟨s, τ, o, w, hτ, hs', hw, h1, h2⟩ := he
  obtain ⟨t, ht, rfl⟩ := (Sig_Pr D τ).1 hτ
  obtain ⟨p', g, r, hs⟩ := D.l1 s
  have ho := open_of hk ht
  choose ek wk h3 h4 h5 h6 using fun k => ((hc k).2 (t k) (ht k) (g k) ((sub_f D ht hs).1 hs' k)).2 (r k)
  have hsrc : ∀ z : A.S, z ∈ e.source ↔ ∀ k, PS D z k ∈ (ek k).source := fun z => by
    rw [h1]
    show z.1 ∈ U A (sig A s) (Pr D t) ↔ _
    rw [U_Pr D ht ho hs]
    exact forall_congr' fun k => by rw [h5]; rfl
  refine ⟨ek, o.trans p'.symm, h3, Set.ext fun z => by rw [hsrc, ePr_source], fun z hz => funext fun i => ?_⟩
  have h7 := varpi_uniq (fun a => (mu_all D (fun k => (hk k).1) hne a s).exists) hw (varpi_Pr (fun k => (hk k).1) hne hs ht ho h4) (by rw [h1] at hz; exact hz)
  rw [h2 z hz, h7, ePr_apply, h6 _ _ ((hsrc z).1 hz _)]
  rfl

/-- **clause (2) of BRCHART for a product** -/
theorem charts_Pr (D : Dec κ A Ak) (hne : ∀ k, Nonempty (Bl κ k)) (hk : ∀ k, Meaning (Ak k)) (hc : ∀ k, Charts (Bl κ k) (Ak k)) : Charts B A := by
  refine ⟨fun z hz => ?_, fun τ hτ s hs' => ?_⟩
  · choose g t h1 h2 h3 using fun k => (hc k).1 _ ((S_Pr D z).1 hz k)
    obtain ⟨s, p', r, hs⟩ := D.l2 g
    exact ⟨s, Pr D t, (Sig_Pr D _).2 ⟨t, h1, rfl⟩, (sub_f D h1 hs).2 h2, (U_Pr D h1 (open_of hk h1) hs z).2 h3⟩
  · obtain ⟨t, ht, rfl⟩ := (Sig_Pr D τ).1 hτ
    obtain ⟨p', g, r, hs⟩ := D.l1 s
    have ho := open_of hk ht
    refine ⟨⟨p'⟩, fun o => ?_⟩
    choose ek wk h3 h4 h5 h6 using fun k => ((hc k).2 (t k) (ht k) (g k) ((sub_f D ht hs).1 hs' k)).2 (r k)
    have hv := varpi_Pr (fun k => (hk k).1) hne hs ht ho h4
    have hsrc : (ePr D ek (o.trans p'.symm)).source = {z | z.1 ∈ U A (sig A s) (Pr D t)} := Set.ext fun z => by
      rw [ePr_source]
      show _ ↔ z.1 ∈ U A (sig A s) (Pr D t)
      rw [U_Pr D ht ho hs]
      exact forall_congr' fun k => by rw [h5]; rfl
    have hval : ∀ z ∈ (ePr D ek (o.trans p'.symm)).source, ∀ i, ePr D ek (o.trans p'.symm) z i = Wp D p' r wk z.1 (o i) := fun z hz i => by
      rw [ePr_apply, h6 _ _ ((ePr_source D ek _ z).1 hz _)]; rfl
    exact ⟨ePr D ek (o.trans p'.symm), _, ⟨s, _, o, _, hτ, hs', hv, hsrc, hval⟩, hv, hsrc, hval⟩

end Chart

end PRODALL

end

section

open Topology Filter

open scoped Manifold ContDiff

namespace PRODALL

open CLCHART BRCHART

section Mfd

variable {B K : Type} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K] {κ : B → K} {A : TropAtlas} {Ak : K → TropAtlas}

variable (D : Dec κ A Ak) [iF : ∀ k, Fintype (Bl κ k)]

variable {D}

/-- the inverse of a product chart, in the parts -/
theorem symm_at {ek : ∀ k, OpenPartialHomeomorph (Ak k).S (Bl κ k → ℂ)} {π : B ≃ B} {e : OpenPartialHomeomorph A.S (B → ℂ)} (h1 : e.source = (ePr D ek π).source) (h2 : ∀ z ∈ e.source, e z = ePr D ek π z)
    {z : A.S} (hz : z ∈ e.source) (k : K) : PS D z k ∈ (ek k).source ∧ (fun b : Bl κ k => e z (π.symm b.1)) = ek k (PS D z k) ∧ (fun b : Bl κ k => e z (π.symm b.1)) ∈ (ek k).target ∧ PS D z k = (ek k).symm fun b : Bl κ k => e z (π.symm b.1) := by
  have h3 := (ePr_source D ek π z).1 (h1 ▸ hz) k
  have h4 : (fun b : Bl κ k => e z (π.symm b.1)) = ek k (PS D z k) := funext fun b => by rw [h2 z hz, ePr_at]
  exact ⟨h3, h4, h4 ▸ (ek k).map_source h3, by rw [h4, (ek k).left_inv h3]⟩

/-- the coordinates of the block `k` -/
noncomputable def cL (π : B ≃ B) (k : K) : (B → ℂ) →L[ℂ] (Bl κ k → ℂ) := ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (π.symm b.1)

variable [c : ChartedSpace (B → ℂ) A.S] [ck : ∀ k, ChartedSpace (Bl κ k → ℂ) (Ak k).S]

/-- **the charts of the source make `𝒮` a complex manifold** -/
theorem mfd_Pr (hne : ∀ k, Nonempty (Bl κ k)) (hk : ∀ k, Meaning (Ak k)) (hc : ∀ k, Charts (Bl κ k) (Ak k)) (hA : IsAtlas A c) (hAk : ∀ k, IsAtlas (Ak k) (ck k)) (D : Dec κ A Ak)
    [hm : ∀ k, IsManifold 𝓘(ℂ, Bl κ k → ℂ) ω (Ak k).S] : IsManifold 𝓘(ℂ, B → ℂ) ω A.S := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id, Set.preimage_id, Set.range_id, Set.inter_univ]
  have he : IsChart A e := by have : e ∈ c.atlas := he; rwa [hA] at this
  have he' : IsChart A e' := by have : e' ∈ c.atlas := he'; rwa [hA] at this
  obtain ⟨ek, π, h1, h2, h3⟩ := chart_dec (D := D) hne hk hc he
  obtain ⟨ek', π', h1', h2', h3'⟩ := chart_dec (D := D) hne hk hc he'
  intro x hx
  have hx0 := hx
  rw [OpenPartialHomeomorph.trans_source] at hx
  have hx1 : x ∈ e.target := hx.1
  have hx2 : e.symm x ∈ e'.source := hx.2
  refine ContDiffAt.contDiffWithinAt (contDiffAt_pi.2 fun i => ?_)
  obtain ⟨k, hik⟩ : ∃ k, κ (π' i) = k := ⟨_, rfl⟩
  obtain ⟨g1, g2, g3, g4⟩ := symm_at h2 h3 (e.map_target hx1) k
  obtain ⟨g1', -, -, -⟩ := symm_at h2' h3' hx2 k
  rw [e.right_inv hx1] at g3 g4
  have a1 : ContMDiffAt 𝓘(ℂ, Bl κ k → ℂ) 𝓘(ℂ, Bl κ k → ℂ) ω (ek k).symm (cL (κ := κ) π k x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (show ek k ∈ (ck k).atlas by rw [hAk k]; exact h1 k)) g3
  have a2 : ContMDiffAt 𝓘(ℂ, Bl κ k → ℂ) 𝓘(ℂ, Bl κ k → ℂ) ω (ek' k) ((ek k).symm (cL (κ := κ) π k x)) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (show ek' k ∈ (ck k).atlas by rw [hAk k]; exact h1' k)) (by
      show (ek k).symm (fun b : Bl κ k => x (π.symm b.1)) ∈ _
      rw [← g4]; exact g1')
  have a3 : ContDiffAt ℂ ω (fun y => ek' k ((ek k).symm y)) (cL (κ := κ) π k x) := (ContMDiffAt.comp _ a2 a1).contDiffAt
  have a4 : ContDiffAt ℂ ω (fun x => ek' k ((ek k).symm (cL (κ := κ) π k x)) ⟨π' i, hik⟩) x := contDiffAt_pi.1 (a3.comp x (cL (κ := κ) π k).contDiff.contDiffAt) _
  refine a4.congr_of_eventuallyEq ?_
  filter_upwards [(e.symm ≫ₕ e').open_source.mem_nhds hx0] with y hy
  rw [OpenPartialHomeomorph.trans_source] at hy
  have hy1 : y ∈ e.target := hy.1
  have hy2 : e.symm y ∈ e'.source := hy.2
  have g5 := (symm_at h2 h3 (e.map_target hy1) k).2.2.2
  rw [e.right_inv hy1] at g5
  show e' (e.symm y) i = ek' k ((ek k).symm fun b : Bl κ k => y (π.symm b.1)) ⟨π' i, hik⟩
  subst hik
  rw [← g5, h3' _ hy2, ePr_apply]

/-- **`𝒮` of `A` is the product of the complex manifolds `𝒮` of the `Ak k`** -/
theorem prod_Pr (hne : ∀ k, Nonempty (Bl κ k)) (hk : ∀ k, Meaning (Ak k)) (hc : ∀ k, Charts (Bl κ k) (Ak k)) (hA : IsAtlas A c) (hAk : ∀ k, IsAtlas (Ak k) (ck k)) (D : Dec κ A Ak)
    [hm : ∀ k, IsManifold 𝓘(ℂ, Bl κ k → ℂ) ω (Ak k).S] : IsProdC (B := B) (Bk := fun k => Bl κ k) (PS D) := by
  have hmA := mfd_Pr hne hk hc hA hAk D
  have hpr : ∀ k (z : A.S), ContMDiffAt 𝓘(ℂ, B → ℂ) 𝓘(ℂ, Bl κ k → ℂ) ω (fun z => PS D z k) z := fun k z => by
    have he : IsChart A (chartAt (B → ℂ) z) := by have : chartAt (B → ℂ) z ∈ c.atlas := chart_mem_atlas _ _; rwa [hA] at this
    have hz := mem_chart_source (B → ℂ) z
    set e := chartAt (B → ℂ) z with hee
    obtain ⟨ek, π, h1, h2, h3⟩ := chart_dec (D := D) hne hk hc he
    have a0 : ContMDiffAt 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω e z := contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _)) hz
    have a1 : ContMDiffAt 𝓘(ℂ, Bl κ k → ℂ) 𝓘(ℂ, Bl κ k → ℂ) ω (ek k).symm (cL (κ := κ) π k (e z)) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (show ek k ∈ (ck k).atlas by rw [hAk k]; exact h1 k)) (symm_at h2 h3 hz k).2.2.1
    have a2 : ContMDiffAt 𝓘(ℂ, B → ℂ) 𝓘(ℂ, Bl κ k → ℂ) ω (fun z => cL (κ := κ) π k (e z)) z := ContMDiffAt.comp z (cL (κ := κ) π k).contDiff.contDiffAt.contMDiffAt a0
    refine (ContMDiffAt.comp z a1 a2).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hz] with z' hz' using (symm_at h2 h3 hz' k).2.2.2
  intro F N _ _ _ _ f x
  constructor
  · intro h k; exact ContMDiffAt.comp x (hpr k (f x)) h
  · intro h
    have he : IsChart A (chartAt (B → ℂ) (f x)) := by have : chartAt (B → ℂ) (f x) ∈ c.atlas := chart_mem_atlas _ _; rwa [hA] at this
    have hz := mem_chart_source (B → ℂ) (f x)
    set e := chartAt (B → ℂ) (f x) with hee
    obtain ⟨ek, π, h1, h2, h3⟩ := chart_dec (D := D) hne hk hc he
    have hcont : ContinuousAt f x := by
      have h4 : ContinuousAt (fun n => (PS D).symm (PS D (f n))) x := (PS D).symm.continuous.continuousAt.comp (continuousAt_pi.2 fun k => (h k).continuousAt)
      simpa using h4
    have hev : ∀ᶠ n in 𝓝 x, f n ∈ e.source := hcont.eventually (e.open_source.mem_nhds hz)
    have a1 : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, B → ℂ) ω (fun n => e (f n)) x := by
      refine contMDiffAt_pi_module_iff.2 fun i => ?_
      have b1 : ContMDiffAt 𝓘(ℂ, Bl κ (κ (π i)) → ℂ) 𝓘(ℂ, Bl κ (κ (π i)) → ℂ) ω (ek (κ (π i))) (PS D (f x) (κ (π i))) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (show ek _ ∈ (ck _).atlas by rw [hAk]; exact h1 _)) (symm_at h2 h3 hz _).1
      have b2 := contMDiffAt_pi_module_iff.1 (ContMDiffAt.comp x b1 (h (κ (π i)))) ⟨π i, rfl⟩
      refine b2.congr_of_eventuallyEq ?_
      filter_upwards [hev] with n hn
      show e (f n) i = _
      rw [h3 _ hn, ePr_apply]; rfl
    have a2 : ContMDiffAt 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω e.symm (e (f x)) := contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _)) (e.map_source hz)
    refine (ContMDiffAt.comp x a2 a1).congr_of_eventuallyEq ?_
    filter_upwards [hev] with n hn using (e.left_inv hn).symm

end Mfd

/-- the charts of the source are an atlas -/
theorem atlas_ex {B : Type} [Fintype B] {A : TropAtlas} (h : Charts B A) : ∃ c : ChartedSpace (B → ℂ) A.S, IsAtlas A c := by
  have hcov : ∀ p : A.S, ∃ e : OpenPartialHomeomorph A.S (B → ℂ), IsChart A e ∧ p ∈ e.source := fun p => by
    obtain ⟨s, τ, h1, h2, h3⟩ := h.1 p.1 p.2
    obtain ⟨⟨o⟩, h4⟩ := h.2 τ h1 s h2
    obtain ⟨e, w, h5, -, h6, -⟩ := h4 o
    exact ⟨e, h5, by rw [h6]; exact h3⟩
  exact ⟨⟨{e | IsChart A e}, fun p => (hcov p).choose, fun p => (hcov p).choose_spec.2, fun p => (hcov p).choose_spec.1⟩, rfl⟩

end PRODALL

end

section

open Topology Filter

open scoped Manifold ContDiff

namespace PRODALL

open F1 F16 F18 F74 CLCHART CLHALF CLFOLDOPP BRCHART

open VIII1STEP (Comp InC facC splitC irrC)

open CLMAXI (rv rv_emb)

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section RegPt

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- the component of a node -/
abbrev kp (M : CoxeterMatrix B) (b : B) : Comp M := (coxeterGraph M).connectedComponentMk b

/-- a node as a node of its component -/
def mkN (b : B) : (facC cs χ (kp M b)).B := (⟨b, rfl⟩ : {b' // InC M (kp M b) b'})

/-- the part of an element of `W` in the factor `W_k` -/
noncomputable def psk (k : Comp M) : W →* (facC cs χ k).G := HXBRGAux.psi cs (splitC k)

/-- `W` is the product of its factors -/
theorem psk_ex (y : ∀ k, (facC cs χ k).G) : ∃ g : W, ∀ k, psk cs χ k g = y k := by
  classical
  obtain ⟨E, hE⟩ := VIII1STEP.prodC cs χ
  have h : MonoidHom.pi (fun k => psk cs χ k) = E.toMonoidHom := by
    refine cs.ext_simple fun b => ?_
    show (fun k => psk cs χ k (cs.simple b)) = E (cs.simple b)
    rw [hE (kp M b) ⟨b, rfl⟩]
    funext l
    show HXBRGAux.psi cs (splitC l) (cs.simple b) = _
    rw [HXBRGAux.psi_simple]
    by_cases h : l = kp M b
    · subst h
      rw [Pi.mulSingle_eq_same]
      unfold HXBRGAux.fC
      rw [dite_eq_left (show InC M (kp M b) b from rfl)]; rfl
    · rw [Pi.mulSingle_eq_of_ne h]
      unfold HXBRGAux.fC
      rw [dite_eq_right fun h' => h (h'.symm)]; rfl
  exact ⟨E.symm y, fun k => (congrFun (DFunLike.congr_fun h (E.symm y)) k).trans (congrFun (E.apply_symm_apply y) k)⟩

/-- the reflection representation acts on each part by the representation of the factor -/
theorem grep_part (g : W) (v : B →₀ ℝ) (k : Comp M) (b : {b // InC M k b}) :
    F16.CoxeterSystem.geometricRepresentation cs g v b.1 = F16.CoxeterSystem.geometricRepresentation (HXBRGAux.restr M (InC M k)).toCoxeterSystem (HXBRGAux.psi cs (splitC k) g) (Finsupp.equivFunOnFinite.symm fun b => v b.1) b := by
  classical
  have sapp : ∀ (f : Comp M → B →₀ ℝ) (c : B), (∑ j, f j) c = ∑ j, f j c := fun f c => map_sum (Finsupp.applyAddHom c) f Finset.univ
  let vp : ∀ j : Comp M, {b // InC M j b} →₀ ℝ := fun j => Finsupp.equivFunOnFinite.symm fun b => v b.1
  have h1 : v = ∑ j, HXBRGAux.emb (InC M j) (vp j) := by
    ext c
    rw [sapp, Finset.sum_eq_single (kp M c)]
    · exact (HXBRGAux.emb_apply_val (vp (kp M c)) ⟨c, rfl⟩).symm
    · intro j _ hj; exact HXBRGAux.emb_apply_not _ fun h => hj h.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [h1, map_sum]
  rw [sapp, Finset.sum_eq_single k]
  · rw [HXBRGAux.grep_emb cs (splitC k)]
    exact HXBRGAux.emb_apply_val _ b
  · intro j _ hj
    rw [HXBRGAux.grep_emb cs (splitC j)]
    exact HXBRGAux.emb_apply_not _ fun h => hj (h.symm.trans b.2)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- the parts of a moved vector -/
theorem rsV_smul (g : W) (e : VC cs) (k : Comp M) : rsV cs χ k (g • e) = psk cs χ k g • rsV cs χ k e := by
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
  · exact grep_part cs g ((toVC cs).symm e).1 k b
  · exact grep_part cs g ((toVC cs).symm e).2 k b

/-- the vector with given parts -/
def asV (y : ∀ k, VC (facC cs χ k).cs) : VC cs := (fun b => (y (kp M b)).1 (mkN cs χ b), fun b => (y (kp M b)).2 (mkN cs χ b))

theorem rsV_asV (y : ∀ k, VC (facC cs χ k).cs) (k : Comp M) : rsV cs χ k (asV cs χ y) = y k := by
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
  · obtain ⟨b, hb⟩ := (show {b // InC M k b} from b); subst hb; rfl
  · obtain ⟨b, hb⟩ := (show {b // InC M k b} from b); subst hb; rfl

theorem asV_rsV (e : VC cs) : asV cs χ (fun k => rsV cs χ k e) = e := rfl

theorem rsV_ext {e e' : VC cs} (h : ∀ k, rsV cs χ k e = rsV cs χ k e') : e = e' := by
  rw [← asV_rsV cs χ e, ← asV_rsV cs χ e', funext h]

/-- the regular points are the points with the trivial stabilizer -/
theorem reg_iff {e : VC cs} : e ∈ Reg cs ↔ ∀ g : W, g • e = e → g = 1 := by
  constructor
  · intro h g hg; exact CLMFD.reg_free cs (e := ⟨e, h⟩) (Subtype.ext hg)
  · intro h t ht h1
    have h2 := ht.odd_length
    rw [h t h1, cs.length_one] at h2
    exact absurd h2 (by decide)

/-- **a vector is regular if and only if each of its parts is** -/
theorem reg_Pr {e : VC cs} : e ∈ Reg cs ↔ ∀ k, rsV cs χ k e ∈ Reg (facC cs χ k).cs := by
  classical
  constructor
  · intro h k
    refine (reg_iff _).2 fun g hg => ?_
    obtain ⟨g', hg'⟩ := psk_ex cs χ (Pi.mulSingle k g)
    have h1 : g' • e = e := rsV_ext cs χ fun j => by
      rw [rsV_smul, hg']
      by_cases hj : j = k
      · subst hj; rw [Pi.mulSingle_eq_same, hg]
      · rw [Pi.mulSingle_eq_of_ne hj, one_smul]
    have h2 := (reg_iff cs).1 h g' h1
    have h3 := hg' k
    rw [h2, map_one, Pi.mulSingle_eq_same] at h3
    exact h3.symm
  · intro h
    refine (reg_iff cs).2 fun g hg => ?_
    have h1 : ∀ k, psk cs χ k g = 1 := fun k => (reg_iff _).1 (h k) _ (by rw [← rsV_smul, hg])
    refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => Finsupp.ext fun b => ?_)
    rw [map_one, grep_part cs g v (kp M b) ⟨b, rfl⟩, show HXBRGAux.psi cs (splitC (kp M b)) g = 1 from h1 _, map_one]
    rfl

/-- the parts of a regular point -/
def rR (k : Comp M) (r : Reg cs) : Reg (facC cs χ k).cs := ⟨rsV cs χ k r.1, (reg_Pr cs χ).1 r.2 k⟩

theorem vc_cont {X : Type} [TopologicalSpace X] {f : X → VC cs} (h : Continuous f) : (Continuous fun x => (f x).1) ∧ Continuous fun x => (f x).2 :=
  ⟨(continuous_fst (X := B → ℝ) (Y := B → ℝ)).comp h, (continuous_snd (X := B → ℝ) (Y := B → ℝ)).comp h⟩

theorem vc_mk {X : Type} [TopologicalSpace X] {f g : X → B → ℝ} (h : Continuous f) (h' : Continuous g) : Continuous fun x => ((f x, g x) : VC cs) := Continuous.prodMk h h'

/-- the regular points of `W` are the families of the regular points of the factors -/
def RR : Reg cs ≃ₜ ∀ k, Reg (facC cs χ k).cs where
  toFun r k := rR cs χ k r
  invFun y := ⟨asV cs χ fun k => (y k).1, (reg_Pr cs χ).2 fun k => by rw [rsV_asV]; exact (y k).2⟩
  left_inv r := Subtype.ext rfl
  right_inv y := funext fun k => Subtype.ext (rsV_asV cs χ (fun k => (y k).1) k)
  continuous_toFun := by
    have h := vc_cont cs (X := Reg cs) continuous_subtype_val
    exact continuous_pi fun k => Continuous.subtype_mk (vc_mk (continuous_pi fun b => (continuous_apply (nd cs χ k b)).comp h.1) (continuous_pi fun b => (continuous_apply (nd cs χ k b)).comp h.2)) _
  continuous_invFun := by
    have h := fun k => vc_cont (facC cs χ k).cs (X := ∀ k, Reg (facC cs χ k).cs) (f := fun y => (y k).1) (continuous_subtype_val.comp (continuous_apply k))
    exact Continuous.subtype_mk (vc_mk (continuous_pi fun b => (continuous_apply (mkN cs χ b)).comp (h (kp M b)).1) (continuous_pi fun b => (continuous_apply (mkN cs χ b)).comp (h (kp M b)).2)) _

theorem oc_parts {r r' : Reg cs} : oc cs r = oc cs r' ↔ ∀ k, oc (facC cs χ k).cs (rR cs χ k r) = oc (facC cs χ k).cs (rR cs χ k r') := by
  rw [oc_eq]
  constructor
  · rintro ⟨g, hg⟩ k
    exact (oc_eq _).2 ⟨psk cs χ k g, by show _ • rsV cs χ k r'.1 = rsV cs χ k r.1; rw [← rsV_smul, hg]⟩
  · intro h
    choose y hy using fun k => (oc_eq _).1 (h k)
    obtain ⟨g, hg⟩ := psk_ex cs χ y
    exact ⟨g, rsV_ext cs χ fun k => by rw [rsV_smul, hg]; exact hy k⟩

/-- the parts of an orbit -/
noncomputable def La0 (u : Orb cs) (k : Comp M) : Orb (facC cs χ k).cs := Quotient.liftOn' u (fun r => oc (facC cs χ k).cs (rR cs χ k r)) fun r r' h => (oc_parts cs χ).1 (Quotient.sound' h) k

theorem La0_oc (r : Reg cs) (k : Comp M) : La0 cs χ (oc cs r) k = oc (facC cs χ k).cs (rR cs χ k r) := rfl

theorem La0_homeo : IsHomeomorph (La0 cs χ) := by
  let G : (∀ k, Reg (facC cs χ k).cs) → ∀ k, Orb (facC cs χ k).cs := fun y k => oc _ (y k)
  have h1 : La0 cs χ ∘ oc cs = G ∘ RR cs χ := rfl
  have hG : IsOpenMap G := IsOpenMap.piMap (fun k => (oc_quot (facC cs χ k).cs).isOpenMap) (Eventually.of_forall fun k => oc_surj _)
  have hGc : Continuous G := continuous_pi fun k => (oc_cont _).comp (continuous_apply k)
  refine ⟨(oc_quot cs).isQuotientMap.continuous_iff.2 (by rw [h1]; exact hGc.comp (RR cs χ).continuous), fun O hO => ?_, ⟨fun u u' h => ?_, fun y => ?_⟩⟩
  · have : La0 cs χ '' O = (G ∘ RR cs χ) '' (oc cs ⁻¹' O) := by
      rw [← h1, Set.image_comp, Set.image_preimage_eq _ (oc_surj cs)]
    rw [this]; exact (hG.comp (RR cs χ).isOpenMap) _ (hO.preimage (oc_cont cs))
  · obtain ⟨r, rfl⟩ := oc_surj cs u
    obtain ⟨r', rfl⟩ := oc_surj cs u'
    exact (oc_parts cs χ).2 fun k => congrFun h k
  · choose r hr using fun k => oc_surj (facC cs χ k).cs (y k)
    refine ⟨oc cs ((RR cs χ).symm r), funext fun k => ?_⟩
    have h2 := congrFun ((RR cs χ).apply_symm_apply r) k
    rw [La0_oc, ← hr k]; exact congrArg _ h2

/-- the orbit space of `W` is homeomorphic to the product of the orbit spaces of the factors -/
noncomputable def La : Orb cs ≃ₜ ∀ k, Orb (facC cs χ k).cs := (La0_homeo cs χ).homeomorph

/-- a map into the regular points is holomorphic if its coordinates are -/
theorem into_reg {F N : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N] [ChartedSpace F N] {g : N → Reg cs} {x : N} (h : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, B → ℂ) ω (fun n => rv cs (g n)) x) :
    ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, B → ℂ) ω g x := by
  obtain ⟨h1, h2⟩ := CLMFD.reg_atlas cs (chart_mem_atlas (B → ℂ) (g x))
  set c := chartAt (B → ℂ) (g x) with hc
  have a1 : ContMDiffAt 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω c.symm (rv cs (g x)) := contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _)) (by
    rw [← h2]; exact c.map_source (mem_chart_source _ _))
  refine (ContMDiffAt.comp x a1 h).congr_of_eventuallyEq (Eventually.of_forall fun n => ?_)
  show g n = c.symm (rv cs (g n))
  rw [← h2, c.left_inv (by rw [h1]; trivial)]

theorem rv_hol (r : Reg cs) : ContMDiffAt 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω (rv cs) r := by
  obtain ⟨-, h2⟩ := CLMFD.reg_atlas cs (chart_mem_atlas (B → ℂ) r)
  exact (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas (B → ℂ) r)) (mem_chart_source _ _)).congr_of_eventuallyEq (Eventually.of_forall fun r' => (h2 r').symm)

theorem rR_hol (k : Comp M) (r : Reg cs) : ContMDiffAt 𝓘(ℂ, B → ℂ) 𝓘(ℂ, (facC cs χ k).B → ℂ) ω (rR cs χ k) r :=
  into_reg _ (contMDiffAt_pi_module_iff.2 fun b => contMDiffAt_pi_module_iff.1 (rv_hol cs r) (nd cs χ k b))

/-- **`V_ℂ^reg / W` is the product of the complex manifolds `V_(k,ℂ)^reg / W_k`** -/
theorem La_prod : IsProdC (B := B) (Bk := fun k => (facC cs χ k).B) (La cs χ) := by
  have hpr : ∀ k (u : Orb cs), ContMDiffAt 𝓘(ℂ, B → ℂ) 𝓘(ℂ, (facC cs χ k).B → ℂ) ω (fun u => La cs χ u k) u := fun k u => by
    obtain ⟨r, rfl⟩ := oc_surj cs u
    exact (CLMFD.oc_univ _ r).2 (ContMDiffAt.comp (g := oc (facC cs χ k).cs) (f := rR cs χ k) r (CLMFD.oc_local (facC cs χ k).cs (rR cs χ k r)).contMDiffAt (rR_hol cs χ k r))
  intro F N _ _ _ _ f x
  constructor
  · intro h k; exact ContMDiffAt.comp x (hpr k (f x)) h
  · intro h
    obtain ⟨r, hr⟩ := oc_surj cs (f x)
    have hx : ∀ k, La cs χ (f x) k = oc (facC cs χ k).cs (rR cs χ k r) := fun k => by rw [← hr]; rfl
    have hl := fun k => CLMFD.oc_local (facC cs χ k).cs (rR cs χ k r)
    let l : ∀ k, Orb (facC cs χ k).cs → Reg (facC cs χ k).cs := fun k => (hl k).localInverse
    have h1 : ∀ k, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, (facC cs χ k).B → ℂ) ω (fun n => l k (La cs χ (f n) k)) x := fun k =>
      ContMDiffAt.comp x (by show ContMDiffAt _ _ _ (l k) (La cs χ (f x) k); rw [hx]; exact (hl k).contMDiffAt_localInverse) (h k)
    have h2 : ∀ᶠ n in 𝓝 x, ∀ k, oc (facC cs χ k).cs (l k (La cs χ (f n) k)) = La cs χ (f n) k := eventually_all.2 fun k => by
      have e := (hl k).localInverse_eventuallyEq_right
      rw [← hx k] at e
      exact (h k).continuousAt.eventually e
    have h3 : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, B → ℂ) ω (fun n => (RR cs χ).symm fun k => l k (La cs χ (f n) k)) x :=
      into_reg cs (contMDiffAt_pi_module_iff.2 fun b => (contMDiffAt_pi_module_iff.1 (ContMDiffAt.comp x (rv_hol _ _) (h1 (kp M b))) (mkN cs χ b)).congr_of_eventuallyEq (Eventually.of_forall fun n => rfl))
    refine (ContMDiffAt.comp x (CLMFD.oc_local cs _).contMDiffAt h3).congr_of_eventuallyEq ?_
    filter_upwards [h2] with n hn
    refine (La cs χ).injective (funext fun k => ?_)
    have e := congrFun ((RR cs χ).apply_symm_apply fun k => l k (La cs χ (f n) k)) k
    show La cs χ (f n) k = oc (facC cs χ k).cs ((RR cs χ) ((RR cs χ).symm fun k => l k (La cs χ (f n) k)) k)
    rw [e]; exact (hn k).symm

end RegPt

/-- biholomorphic maps of the parts give a biholomorphic map of the products -/
theorem prod_diffeo {B K : Type} [Fintype B] {Bk : K → Type} [∀ k, Fintype (Bk k)] {Y Z : Type} [TopologicalSpace Y] [ChartedSpace (B → ℂ) Y] [TopologicalSpace Z] [ChartedSpace (B → ℂ) Z]
    {Yk Zk : K → Type} [∀ k, TopologicalSpace (Yk k)] [∀ k, ChartedSpace (Bk k → ℂ) (Yk k)] [∀ k, TopologicalSpace (Zk k)] [∀ k, ChartedSpace (Bk k → ℂ) (Zk k)]
    {Φ : Y ≃ₜ ∀ k, Yk k} {Λ : Z ≃ₜ ∀ k, Zk k} (hΦ : IsProdC (B := B) (Bk := Bk) Φ) (hΛ : IsProdC (B := B) (Bk := Bk) Λ) (Ψk : ∀ k, Zk k ≃ₘ^ω⟮𝓘(ℂ, Bk k → ℂ), 𝓘(ℂ, Bk k → ℂ)⟯ Yk k) :
    ∃ Ψ : Z ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ Y, ∀ u k, Φ (Ψ u) k = Ψk k (Λ u k) := by
  let E : Z ≃ Y := Λ.toEquiv.trans ((Equiv.piCongrRight fun k => (Ψk k).toEquiv).trans Φ.symm.toEquiv)
  have h1 : ∀ u k, Φ (E u) k = Ψk k (Λ u k) := fun u k => congrFun (Φ.apply_symm_apply _) k
  have h2 : ∀ y k, Λ (E.symm y) k = (Ψk k).symm (Φ y k) := fun y k => by
    obtain ⟨u, rfl⟩ := E.surjective y
    rw [E.symm_apply_apply, h1]; exact ((Ψk k).symm_apply_apply _).symm
  refine ⟨⟨E, fun u => (hΦ _ _ _ u).2 fun k => ?_, fun y => (hΛ _ _ _ y).2 fun k => ?_⟩, h1⟩
  · have h3 := (hΛ _ _ (id : Z → Z) u).1 contMDiffAt_id k
    exact (ContMDiffAt.comp u ((Ψk k).contMDiff _) h3).congr_of_eventuallyEq (Eventually.of_forall fun u' => h1 u' k)
  · have h3 := (hΦ _ _ (id : Y → Y) y).1 contMDiffAt_id k
    exact (ContMDiffAt.comp y ((Ψk k).symm.contMDiff _) h3).congr_of_eventuallyEq (Eventually.of_forall fun y' => h2 y' k)

end PRODALL

end

section

open Topology Filter

open scoped Manifold ContDiff

namespace PRODALL

open F1 F16 F18 F74 CLCHART CLHALF CLFOLDOPP BRCHART

open VIII1STEP (Comp InC facC splitC irrC)

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section Fin

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- two nodes of different components commute -/
theorem m_two {i j : B} (h : kp M i ≠ kp M j) : M i j = 2 := splitC (kp M i) i j rfl fun h' => h h'.symm

/-- each component has a node -/
theorem comp_ne (k : Comp M) : Nonempty (Bl (kp M) k) := by
  obtain ⟨b, hb⟩ := k.exists_rep
  exact ⟨⟨b, hb⟩⟩

end Fin

end PRODALL

end
