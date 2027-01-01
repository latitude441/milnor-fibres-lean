/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevels.RegularRestrict
public import Library.MilnorLevels.SmulContinuous

@[expose] public section

/-!
# A polytope whose shape space is a fixed set, with marked faces

HAND PROOF. The space `Cls q` of a polytope `q` is the space of the realizations of its combinatorial type up to projective maps. The file builds, for a finite group `Γ` that acts on the points of `Cls q` fixed by a group `K`, a polytope `v` whose space is this fixed set.
(1) The solutions of `f(x) = g(x')` for two regular maps on basic sets are a basic set: clear the denominators (`eq_basic`). (2) A restriction map to a face is regular in all biregular coordinates (`regRes_res`). (3) `node`: take biregular
coordinates of `Cls q` and of the spaces of the given face types. For a fixed point `c` record its coordinates and the coordinates of each marked face `(t_a)⁻¹ c`, which exist because the restrictions `R_k` are closed embeddings whose images contain these points.
This is an embedding of the fixed set, and its image is given by the equations "`h` fixes the point" and "the marked coordinates restrict to `(t_a)⁻¹ c`", so by (1) it is a basic set. `Γ` acts on it by regular maps: on the coordinates of `c` by the action on
`Cls q`, on the marked coordinates by a permutation of the labels. The realization theorem `PL.N1.thm_A` gives a polytope in dimension `d` whose space is this set, with `Γ` as its group of combinatorial symmetries and with disjoint
faces of the given types. The map back to `Cls q` is a closed embedding, because the fixed set is closed.

FIDELITY. This is a support file; it states no printed result. It is a step for the theorems on shape spaces of the paper on Milnor fibres, which have their own Lean statements.
-/

noncomputable section

open Module MvPolynomial Set

open PT4.G (Cls Cls0 cl cl0 Reg Basic Biregular FaceAs coord cl_eq cl_surj)

open PU6 (IsPolytope)

open PT4.Syd (Ed IsMirror)

open PT4.Grp (combAut)

open PT4.Mp (RegMap IsRes)

namespace CONN

/-- the solutions of f(x) = g(x') for regular maps f, g on basic sets are a basic set -/
theorem eq_basic {ν n n' m : Type} [Finite m] {T : Set (n → ℝ)} {T' : Set (n' → ℝ)} {T'' : Set (m → ℝ)} (hT : Basic T) (hT' : Basic T') (ι : n → ν) (ι' : n' → ν) {f : T → T''} {g : T' → T''} (hf : RegMap f) (hg : RegMap g) :
    Basic {x : ν → ℝ | ∃ (h : (fun i => x (ι i)) ∈ T) (h' : (fun i => x (ι' i)) ∈ T'), f ⟨_, h⟩ = g ⟨_, h'⟩} := by
  choose p p' hp using hf
  choose u u' hu using hg
  have b1 : Basic {x : ν → ℝ | ∀ k : m, x ∈ {x : ν → ℝ | aeval (fun i => x (ι i)) (p k) * aeval (fun i => x (ι' i)) (u' k) = aeval (fun i => x (ι' i)) (u k) * aeval (fun i => x (ι i)) (p' k)}} := PT4.Equi.Basic.iInter fun k =>
    ⟨{rename ι (p k) * rename ι' (u' k) - rename ι' (u k) * rename ι (p' k)}, ∅, by ext x; simp [sub_eq_zero, MvPolynomial.aeval_rename, Function.comp_def]⟩
  have key : ∀ (x : ν → ℝ) (h : (fun i => x (ι i)) ∈ T) (h' : (fun i => x (ι' i)) ∈ T'), f ⟨_, h⟩ = g ⟨_, h'⟩ ↔ ∀ k, aeval (fun i => x (ι i)) (p k) * aeval (fun i => x (ι' i)) (u' k) = aeval (fun i => x (ι' i)) (u k) * aeval (fun i => x (ι i)) (p' k) := fun x h h' => by
    rw [Subtype.ext_iff, funext_iff]
    refine forall_congr' fun k => ?_
    have h1 := hp k ⟨_, h⟩
    have h2 := hu k ⟨_, h'⟩
    have e1 : (f ⟨_, h⟩).1 k = aeval (fun i => x (ι i)) (p k) / aeval (fun i => x (ι i)) (p' k) := h1.2
    have e2 : (g ⟨_, h'⟩).1 k = aeval (fun i => x (ι' i)) (u k) / aeval (fun i => x (ι' i)) (u' k) := h2.2
    rw [e1, e2]; exact div_eq_div_iff h1.1 h2.1
  have e : {x : ν → ℝ | ∃ (h : (fun i => x (ι i)) ∈ T) (h' : (fun i => x (ι' i)) ∈ T'), f ⟨_, h⟩ = g ⟨_, h'⟩} = ({x | (fun i => x (ι i)) ∈ T} ∩ {x | (fun i => x (ι' i)) ∈ T'}) ∩ {x : ν → ℝ | ∀ k : m, x ∈ {x : ν → ℝ | aeval (fun i => x (ι i)) (p k) * aeval (fun i => x (ι' i)) (u' k) = aeval (fun i => x (ι' i)) (u k) * aeval (fun i => x (ι i)) (p' k)}} := by
    ext x; constructor
    · rintro ⟨h, h', a⟩; exact ⟨⟨h, h'⟩, (key x h h').1 a⟩
    · rintro ⟨⟨h, h'⟩, a⟩; exact ⟨h, h', (key x h h').2 a⟩
  rw [e]; exact PT4.Equi.Basic.inter (PT4.Equi.Basic.inter (PT4.Equi.Basic.pull hT ι) (PT4.Equi.Basic.pull hT' ι')) b1

/-- a map between the spaces of two polytopes that is regular in all pairs of biregular coordinates -/
def RegRes {I J : Type} {r t : ℕ} {q : I → Fin r → ℝ} {p : J → Fin t → ℝ} (R : Cls p → Cls q) : Prop :=
  ∀ (m n : Type) (S : Set (m → ℝ)) (T : Set (n → ℝ)) (Θ : Cls p ≃ₜ S) (Ψ : Cls q ≃ₜ T), Biregular Θ.toEquiv → Biregular Ψ.toEquiv → RegMap fun x => Ψ (R (Θ.symm x))

theorem regRes_res {I J : Type} [Finite J] {r t : ℕ} {q : I → Fin r → ℝ} {p : J → Fin t → ℝ} {R : Cls p → Cls q} {ε : I → J} (hq : IsPolytope q) (hp : IsPolytope p) (h : IsRes q p ε R) : RegRes R :=
  fun m n S T Θ Ψ hΘ hΨ => PT4.Mp.res_regular t r I J q p ε hq hp m n S T Θ Ψ hΘ hΨ R h

theorem regRes_id {I : Type} {r : ℕ} {q : I → Fin r → ℝ} : RegRes (id : Cls q → Cls q) := fun m n S T Θ Ψ hΘ hΨ k => by
  obtain ⟨-, W, hW, hWr⟩ := hΘ
  have a : (fun x : S => (Ψ (id (Θ.symm x))).1 k) = fun x => (Ψ (cl (W x))).1 k := funext fun x => by rw [hW]; rfl
  show Reg _ fun x : S => (Ψ (id (Θ.symm x))).1 k
  rw [a]
  exact PT4.G.Reg.comp' (co' := coord (v := q)) (m := W) (fun i => hWr i.1 i.2) (hΨ.1 k)

section Node

variable {I : Type} {r : ℕ} {q : I → Fin r → ℝ}

theorem node [Finite I] (hq : IsPolytope q) (K : Subgroup (combAut q)) (hK : ∃ c : Cls q, ∀ h ∈ K, h • c = c) {d : ℕ} (hd : 4 ≤ d) (Γ : Type) [Group Γ] [Finite Γ] (φ : Γ →* combAut q) (hφ : ∀ g, ∀ h ∈ K, (φ g)⁻¹ * h * φ g ∈ K)
    (ρ : Γ →* (Ed d ≃ₗᵢ[ℝ] Ed d)) (hρ : Function.Injective ρ) (noref : ∀ g, IsMirror (ρ g) → ∀ c : Cls q, (∀ h ∈ K, h • c = c) → φ g • c ≠ c)
    (κ : Type) [Finite κ] (Ik : κ → Type) [∀ k, Finite (Ik k)] (rk : κ → ℕ) (hrk : ∀ k, rk k < d) (p : ∀ k, Ik k → Fin (rk k) → ℝ) (hp : ∀ k, IsPolytope (p k)) (R : ∀ k, Cls (p k) → Cls q) (hRc : ∀ k, Topology.IsClosedEmbedding (R k)) (hRr : ∀ k, RegRes (R k))
    (A : κ → Type) [∀ k, Finite (A k)] [∀ k, MulAction Γ (A k)] (free : ∀ k (g : Γ) (a : A k), g • a = a → g = 1) (t : ∀ k, A k → combAut q) (ht : ∀ k (g : Γ) (a : A k), t k (g • a) = φ g * t k a)
    (hcov : ∀ k (a : A k) (c : Cls q), (∀ h ∈ K, h • c = c) → (t k a)⁻¹ • c ∈ Set.range (R k)) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : Γ ≃* combAut v) (e : ∀ k, A k → Ik k → V) (ρ' : ∀ k, A k → Cls v → Cls (p k)) (res : Cls v → Cls q), N < Fintype.card V ∧ IsPolytope v ∧
      (∀ i j : Σ k, A k, i ≠ j → Disjoint (Set.range (e i.1 i.2)) (Set.range (e j.1 j.2))) ∧ (∀ k (g : Γ) (a : A k) i, e k (g • a) i = (s g : Equiv.Perm V) (e k a i)) ∧
      (∀ k a, IsRes (p k) v (e k a) (ρ' k a)) ∧ (∀ k a c, R k (ρ' k a c) = (t k a)⁻¹ • res c) ∧
      Topology.IsClosedEmbedding res ∧ Set.range res = {c | ∀ h ∈ K, h • c = c} ∧ ∀ (g : Γ) c, res (s g • c) = φ g • res c := by
  haveI : Finite (combAut q) := inferInstance
  obtain ⟨n, _, T, -, Ψ, hT, -, -, hΨ, -, -⟩ := PT4.Dma.faces_only r Empty (fun _ => Empty) (fun _ => 0) (fun _ _ _ => 0) (fun j => j.elim) I q (fun j => j.elim) hq fun j => j.elim
  have hk := fun k => PT4.Dma.faces_only (rk k) Empty (fun _ => Empty) (fun _ => 0) (fun _ _ _ => 0) (fun j => j.elim) (Ik k) (p k) (fun j => j.elim) (hp k) fun j => j.elim
  choose nk fk Tk Fk Ψk hTk _ _ hΨk _ _ using hk
  let Rt : ∀ k, Tk k → T := fun k x => Ψ (R k ((Ψk k).symm x))
  have hRt : ∀ k, RegMap (Rt k) := fun k => by
    exact hRr k (nk k) n (Tk k) T (Ψk k) Ψ (hΨk k) hΨ
  let FK := {c : Cls q // ∀ h ∈ K, h • c = c}
  let ℓ : ∀ k, A k → FK → Cls (p k) := fun k a c => (hRc k).isEmbedding.toHomeomorph.symm ⟨(t k a)⁻¹ • c.1, hcov k a c.1 c.2⟩
  have hℓ : ∀ k a c, R k (ℓ k a c) = (t k a)⁻¹ • c.1 := fun k a c =>
    congrArg Subtype.val ((hRc k).isEmbedding.toHomeomorph.apply_symm_apply ⟨(t k a)⁻¹ • c.1, hcov k a c.1 c.2⟩)
  have cℓ : ∀ k a, Continuous (ℓ k a) := fun k a => (hRc k).isEmbedding.toHomeomorph.symm.continuous.comp (((PL.N1.smul_cont _).comp continuous_subtype_val).subtype_mk _)
  have ℓu : ∀ k a c x, R k x = (t k a)⁻¹ • c.1 → x = ℓ k a c := fun k a c x h => (hRc k).injective (h.trans (hℓ k a c).symm)
  let ν := n ⊕ Σ j : (Σ k, A k), nk j.1
  let pt : FK → ν → ℝ := fun c => Sum.elim (Ψ c.1).1 fun i => (Ψk i.1.1 (ℓ i.1.1 i.1.2 c)).1 i.2
  have cpt : Continuous pt := by
    refine continuous_pi fun i => ?_
    rcases i with i | i
    · exact (continuous_apply i).comp (continuous_subtype_val.comp (Ψ.continuous.comp continuous_subtype_val))
    · exact (continuous_apply i.2).comp (continuous_subtype_val.comp ((Ψk i.1.1).continuous.comp (cℓ i.1.1 i.1.2)))
  have ept : Topology.IsEmbedding pt := by
    refine Topology.IsEmbedding.of_comp (g := fun (x : ν → ℝ) (i : n) => x (.inl i)) cpt (continuous_pi fun i => continuous_apply _) ?_
    exact Topology.IsEmbedding.subtypeVal.comp (Ψ.isEmbedding.comp Topology.IsEmbedding.subtypeVal)
  let S : Set (ν → ℝ) := Set.range pt
  let Φ : FK ≃ₜ S := ept.toHomeomorph
  have Φv : ∀ c, (Φ c).1 = pt c := fun c => rfl
  have hS : Basic S := by
    have b0 : ∀ h : K, Basic {x : ν → ℝ | ∃ (a : (fun i => x (.inl i)) ∈ T) (b : (fun i => x (.inl i)) ∈ T), actT Ψ h.1 ⟨_, a⟩ = (id : T → T) ⟨_, b⟩} := fun h =>
      eq_basic hT hT _ _ (actT_reg hΨ h.1) fun k => ⟨X k, 1, fun y => by simp⟩
    have b1 : ∀ j : (Σ k, A k), Basic {x : ν → ℝ | ∃ (a : (fun i => x (.inr ⟨j, i⟩)) ∈ Tk j.1) (b : (fun i => x (.inl i)) ∈ T), Rt j.1 ⟨_, a⟩ = actT Ψ (t j.1 j.2)⁻¹ ⟨_, b⟩} := fun j =>
      eq_basic (ν := ν) (hTk j.1) hT (fun i => Sum.inr ⟨j, i⟩) (fun i => Sum.inl i) (hRt j.1) (actT_reg hΨ _)
    have e : S = {x | (fun i => x (.inl i)) ∈ T} ∩ ({x | ∀ h : K, x ∈ {x : ν → ℝ | ∃ (a : (fun i => x (.inl i)) ∈ T) (b : (fun i => x (.inl i)) ∈ T), actT Ψ h.1 ⟨_, a⟩ = (id : T → T) ⟨_, b⟩}} ∩
        {x | ∀ j : (Σ k, A k), x ∈ {x : ν → ℝ | ∃ (a : (fun i => x (.inr ⟨j, i⟩)) ∈ Tk j.1) (b : (fun i => x (.inl i)) ∈ T), Rt j.1 ⟨_, a⟩ = actT Ψ (t j.1 j.2)⁻¹ ⟨_, b⟩}}) := by
      ext x; constructor
      · rintro ⟨c, rfl⟩
        refine ⟨(Ψ c.1).2, fun h => ⟨(Ψ c.1).2, (Ψ c.1).2, ?_⟩, fun j => ⟨(Ψk j.1 (ℓ j.1 j.2 c)).2, (Ψ c.1).2, ?_⟩⟩
        · show Ψ (h.1 • Ψ.symm (Ψ c.1)) = Ψ c.1
          rw [Ψ.symm_apply_apply, c.2 h.1 h.2]
        · show Ψ (R j.1 ((Ψk j.1).symm (Ψk j.1 (ℓ j.1 j.2 c)))) = Ψ ((t j.1 j.2)⁻¹ • Ψ.symm (Ψ c.1))
          rw [Homeomorph.symm_apply_apply, Ψ.symm_apply_apply, hℓ]
      · rintro ⟨h1, h2, h3⟩
        let c : FK := ⟨Ψ.symm ⟨_, h1⟩, fun h hh => by
          obtain ⟨a', b', h4⟩ := h2 ⟨h, hh⟩
          have h5 : Ψ (h • Ψ.symm ⟨_, h1⟩) = ⟨_, h1⟩ := h4
          exact Ψ.injective (h5.trans (Ψ.apply_symm_apply _).symm)⟩
        refine ⟨c, funext fun i => ?_⟩
        rcases i with i | ⟨j, i⟩
        · show (Ψ (Ψ.symm ⟨_, h1⟩)).1 i = _
          rw [Ψ.apply_symm_apply]
        · obtain ⟨a, b, h4⟩ := h3 j
          have h5 : Ψ (R j.1 ((Ψk j.1).symm ⟨_, a⟩)) = Ψ ((t j.1 j.2)⁻¹ • Ψ.symm ⟨_, b⟩) := h4
          have h6 := ℓu j.1 j.2 c _ (Ψ.injective h5)
          show (Ψk j.1 (ℓ j.1 j.2 c)).1 i = _
          rw [← h6, Homeomorph.apply_symm_apply]
    rw [e]
    exact PT4.Equi.Basic.inter (PT4.Equi.Basic.pull hT _) (PT4.Equi.Basic.inter (PT4.Equi.Basic.iInter b0) (PT4.Equi.Basic.iInter b1))
  let A0 : MulAction Γ FK :=
    { smul := fun g c => ⟨φ g • c.1, fun h hh => by
        have h1 := c.2 _ (hφ g h hh)
        rwa [mul_smul, mul_smul, inv_smul_eq_iff] at h1⟩
      one_smul := fun c => Subtype.ext (by show φ 1 • c.1 = c.1; rw [map_one, one_smul])
      mul_smul := fun g h c => Subtype.ext (by show φ (g * h) • c.1 = φ g • φ h • c.1; rw [map_mul, mul_smul]) }
  have A0v : ∀ (g : Γ) (c : FK), (g • c).1 = φ g • c.1 := fun g c => rfl
  let A1 : MulAction Γ S := Φ.symm.toEquiv.mulAction Γ
  have A1v : ∀ (g : Γ) (y : S), Φ.symm (g • y) = g • Φ.symm y := fun g y => Φ.symm_apply_apply _
  have ℓa : ∀ k (g : Γ) (a : A k) c, ℓ k (g • a) (g • c) = ℓ k a c := fun k g a c => by
    refine ℓu k a c _ ?_
    rw [hℓ, A0v, ht, mul_inv_rev, smul_smul, inv_mul_cancel_right]
  have hSn : S.Nonempty := by obtain ⟨c, hc⟩ := hK; exact ⟨_, ⟨⟨c, hc⟩, rfl⟩⟩
  have S0 : ∀ y : S, (fun i => y.1 (.inl i)) = (Ψ (Φ.symm y).1).1 := fun y => by
    have h1 : y.1 = pt (Φ.symm y) := by rw [← Φv, Φ.apply_symm_apply]
    funext i; rw [h1]; rfl
  have S1 : ∀ (y : S) (j : Σ k, A k), (fun i => y.1 (.inr ⟨j, i⟩)) = (Ψk j.1 (ℓ j.1 j.2 (Φ.symm y))).1 := fun y j => by
    have h1 : y.1 = pt (Φ.symm y) := by rw [← Φv, Φ.apply_symm_apply]
    funext i; rw [h1]; rfl
  have cor : ∀ i : ν, Reg (Subtype.val : S → ν → ℝ) fun y => y.1 i := fun i => ⟨X i, 1, fun y => by simp⟩
  haveI : ∀ k, Finite (nk k) := fk
  have hb : ∀ g : Γ, PT4.Equi.BasicMap (S := S) fun y => ((g • y : S) : ν → ℝ) := fun g => reg_basicMap hS fun i => by
    rcases i with i | ⟨j, i⟩
    · have e : (fun y : S => (g • y : S).1 (.inl i)) = fun y : S => (actT Ψ (φ g) (⟨fun i => y.1 (.inl i), by rw [S0]; exact (Ψ _).2⟩ : T)).1 i := funext fun y => by
        have h1 := congrFun (S0 (g • y)) i
        rw [show (g • y : S).1 (.inl i) = _ from h1, A1v, A0v]
        show _ = (Ψ (φ g • Ψ.symm _)).1 i
        have h2 : (⟨fun i => y.1 (.inl i), by rw [S0]; exact (Ψ _).2⟩ : T) = Ψ (Φ.symm y).1 := Subtype.ext (S0 y)
        rw [h2, Ψ.symm_apply_apply]
      rw [e]
      exact PT4.G.Reg.comp' (co' := (Subtype.val : T → n → ℝ)) (fun i => cor (.inl i)) (actT_reg hΨ (φ g) i)
    · have e : (fun y : S => (g • y : S).1 (.inr ⟨j, i⟩)) = fun y : S => y.1 (.inr ⟨⟨j.1, g⁻¹ • j.2⟩, i⟩) := funext fun y => by
        have h1 := congrFun (S1 (g • y) j) i
        have h2 := congrFun (S1 y ⟨j.1, g⁻¹ • j.2⟩) i
        have h3 := ℓa j.1 g (g⁻¹ • j.2) (Φ.symm y)
        rw [smul_inv_smul] at h3
        rw [show (g • y : S).1 (.inr ⟨j, i⟩) = _ from h1, show y.1 (.inr ⟨⟨j.1, g⁻¹ • j.2⟩, i⟩) = _ from h2, A1v, h3]
      rw [e]; exact cor _
  have hΨk' := hΨk
  choose _ Wk hWk hWr using hΨk'
  let tk : ∀ j : (Σ k, A k), S → Tk j.1 := fun j y => ⟨fun i => y.1 (.inr ⟨j, i⟩), by rw [S1]; exact (Ψk j.1 _).2⟩
  have tkv : ∀ j y, tk j y = Ψk j.1 (ℓ j.1 j.2 (Φ.symm y)) := fun j y => Subtype.ext (S1 y j)
  let F : ∀ j : (Σ k, A k), S → PT4.G.Real (p j.1) := fun j y => Wk j.1 (tk j y)
  have hF : ∀ j y, cl (F j y) = ℓ j.1 j.2 (Φ.symm y) := fun j y => by
    show cl (Wk _ _) = _
    rw [hWk]
    show (Ψk j.1).symm (tk j y) = _
    rw [tkv, Homeomorph.symm_apply_apply]
  obtain ⟨V, fV, v, s, Θ, W', e, a1, a2, a3, a4, a5, a6⟩ := PL.N1.thm_A d hd Γ ρ hρ ν S hS hSn hb
    (fun g hg y hy => noref g hg (Φ.symm y).1 (Φ.symm y).2 (by rw [← A0v, ← A1v, hy]))
    (Σ k, A k) (fun h j e => by
      obtain ⟨k, a⟩ := j
      have h1 : (⟨k, h • a⟩ : Σ k, A k) = ⟨k, a⟩ := e
      exact free k h a (eq_of_heq (Sigma.mk.inj h1).2))
    (fun j => Ik j.1) (fun j => rk j.1) (fun j => p j.1) (fun j => hrk j.1) (fun j => hp j.1) F
    (fun j i a => PT4.G.Reg.comp' (co' := (Subtype.val : Tk j.1 → nk j.1 → ℝ)) (m := tk j) (fun k => cor (.inr ⟨j, k⟩)) (hWr j.1 i a))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun h j y i a => by
      have h1 : F (h • j) (h • y) = F j y := by
        show Wk j.1 (tk ⟨j.1, h • j.2⟩ (h • y)) = Wk j.1 (tk j y)
        rw [tkv, tkv, A1v]
        exact congrArg (fun x => Wk j.1 (Ψk j.1 x)) (ℓa j.1 h j.2 _)
      rw [h1]; rfl) N
  have hrange : Set.range (fun c => (Φ.symm (Θ c)).1) = {c | ∀ h ∈ K, h • c = c} := by
    ext c; constructor
    · rintro ⟨b, rfl⟩; exact (Φ.symm (Θ b)).2
    · intro hc
      exact ⟨Θ.symm (Φ ⟨c, hc⟩), by show (Φ.symm (Θ (Θ.symm _))).1 = c; rw [Θ.apply_symm_apply, Φ.symm_apply_apply]⟩
  haveI : T2Space (Cls q) := Ψ.symm.t2Space
  have hclosed : IsClosed {c : Cls q | ∀ h ∈ K, h • c = c} := by
    have : {c : Cls q | ∀ h ∈ K, h • c = c} = ⋂ h ∈ K, {c | h • c = c} := by ext c; simp
    rw [this]; exact isClosed_biInter fun h _ => isClosed_eq (PL.N1.smul_cont h) continuous_id
  refine ⟨V, fV, v, s, fun k a => e ⟨k, a⟩, fun k a c => ℓ k a (Φ.symm (Θ c)), fun c => (Φ.symm (Θ c)).1, a1, a2, fun i j hij => a4 i j hij, fun k g a i => a5 g ⟨k, a⟩ i, fun k a => PT4.Mp.res_of _ fun w => ⟨F ⟨k, a⟩ (Θ (cl w)), a6 w ⟨k, a⟩, (hF ⟨k, a⟩ _).symm⟩,
    fun k a c => hℓ k a _, ⟨?_, hrange ▸ hclosed⟩, hrange, fun g c => ?_⟩
  · exact Topology.IsEmbedding.subtypeVal.comp (Φ.symm.isEmbedding.comp Θ.isEmbedding)
  · show (Φ.symm (Θ (s g • c))).1 = _
    rw [a3.equi, A1v, A0v]

end Node

end CONN

end
