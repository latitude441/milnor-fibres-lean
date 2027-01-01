/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FrHalfDet
public import Library.MilnorTools.NormSqSumExp
public import Library.MilnorTools.CoxLftNegOne
public import Library.MilnorTools.StAApply
public import Library.MilnorTools.MutMMutM
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

@[expose] public section

/-!
# Definitions for the loop on `V_ℂ`; regular points of a convex open set are connected

HAND PROOF. The file has mostly definitions: the covering `pS` from the regular points of `V_ℂ` to the set `S` of the pairs of the coordinates, the point `sg` over a pair in the frame of a cluster `c` and a sheet `g`, the property `IsRho` of a lift of the flow, the explicit flow `Fc` in one frame, the closed pieces `Kc'`, and the list `IsLoop` of the properties of the loop.
`reg_loc`: let `U` be open and convex and let `u`, `v` be regular points of `U`. The map `f(z) = u + z (v - u)` for complex `z` has `f(0) = u`, `f(1) = v`. For each reflection `t` at most one `z` has `t f(z) = f(z)`, because `u` is not fixed by `t` (`line_once`); so only finitely many `z` are bad. Take the arcs `z = s + i η s(1 - s)`, `0 ≤ s ≤ 1`. For small `η` the arc stays in `U`, because the segment is compact and in `U`. Two arcs with different `η` meet only at the ends, so all but finitely many `η` give an arc without a bad point. Such an arc joins `u` and `v` in the regular points of `U`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace CLINJFRAME1
end CLINJFRAME1

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.style.haveILetI false

set_option maxHeartbeats 1600000

namespace CLAVERAGE

open Topology

open Complex Filter Set

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLINJFRAME1 CLINJCODIM1

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow mem_ap Eab)

section

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k)

variable {pr : VC cs → (B → ℝ) × (B → ℝ)} (hp : IsForget cs χ k pr)

include hω hk hp in
/-- the covering `Reg → S` -/
noncomputable def pS (e : Reg cs) : CS χ := ⟨PP cs χ hM pr e.1, (PP_reg cs χ hM hω hk hp e.1).2 e.2⟩

end

end CLAVERAGE

namespace CLAVERAGE

open Topology Complex Filter Set

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLINJFRAME1 CLINJCODIM1

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow mem_ap Eab)

section

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

/-- the point of `V_ℂ` over `(x, y)` in the frame of the cluster `c` in the sheet `g` -/
noncomputable def sg (g : W) (c : B → B →₀ ℝ) (x y : TT χ) : VC cs := g • ell cs χ c (Phi cs χ c y.1 + zeta χ.order • Phi cs χ c x.1)

variable {act : ℂ → CS χ → CS χ}

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k)

variable {pr : VC cs → (B → ℝ) × (B → ℝ)} (hp : IsForget cs χ k pr)

local notation "θ₀" => (Real.pi / ((χ.order : ℝ) + 2))

end

end CLAVERAGE

namespace CLAVERAGE

open Topology Complex Filter Set

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLINJFRAME1 CLINJCODIM1

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow mem_ap Eab)

section

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

variable {act : ℂ → CS χ → CS χ}

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k)

variable {pr : VC cs → (B → ℝ) × (B → ℝ)} (hp : IsForget cs χ k pr)

local notation "θ₀" => (Real.pi / ((χ.order : ℝ) + 2))

/-- the property of the flow on the regular points -/
def IsRho (P : Reg cs → CS χ) (act : ℂ → CS χ → CS χ) (ρ : ℝ × Reg cs → Reg cs) : Prop := Continuous ρ ∧ (∀ s e, P (ρ (s, e)) = act ((s : ℂ) * I) (P e)) ∧ ∀ e, ρ (0, e) = e

variable {ρ : ℝ × Reg cs → Reg cs} (hρ : IsRho cs χ (pS cs χ hM hω hk hp) act ρ)

/-- the explicit flow in the frame of a cluster -/
noncomputable def Fc (pr : VC cs → (B → ℝ) × (B → ℝ)) (g : W) {c : B → B →₀ ℝ} (hc : Lists χ c) (v : VC cs × ℝ) : VC cs := sg cs χ g c (cur cs χ hM hc (PP cs χ hM pr v.1) v.2).1 (cur cs χ hM hc (PP cs χ hM pr v.1) v.2).2

/-- the closed piece of `V_ℂ` of the sheet `g` and the cluster `c` -/
def Kc' (pr : VC cs → (B → ℝ) × (B → ℝ)) (g : W) (c : B → B →₀ ℝ) : Set (VC cs) := {e | (PP cs χ hM pr e).2.1 ∈ TTD χ c ∧ e = sg cs χ g c (PP cs χ hM pr e).1 (PP cs χ hM pr e).2}

end

end CLAVERAGE

namespace CLAVERAGE

open Topology Filter Set

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLINJFRAME1 CLINJCODIM1

section

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

/-- the regular points of an open convex set are connected -/
theorem reg_loc {U : Set (VC cs)} (hU : IsOpen U) (hc : Convex ℝ U) : IsPreconnected (U ∩ Reg cs) := by
  refine isPreconnected_of_forall_pair fun u hu v hv => ?_
  let f : ℂ → VC cs := fun z => u + z.re • (v - u) + z.im • J cs (v - u)
  have hf : Continuous f := by
    have h1 : Continuous fun z : ℂ => z.re • (v - u) := Complex.continuous_re.smul continuous_const
    have h2 : Continuous fun z : ℂ => z.im • J cs (v - u) := Complex.continuous_im.smul continuous_const
    exact (continuous_const.add h1).add h2
  have f0 : f 0 = u := by simp [f]
  have f1 : f 1 = v := by simp [f]
  let bad : Set ℂ := ⋃ t : {t : W // cs.IsReflection t}, {z | t.1 • f z = f z}
  have hbad : bad.Finite := finite_iUnion fun t => (line_once cs (hu.2 t.1 t.2)).finite
  have hg : ∀ z, z ∉ bad ↔ f z ∈ Reg cs := fun z => by
    simp only [bad, Set.mem_iUnion, not_exists]
    exact ⟨fun h t ht => h ⟨t, ht⟩, fun h t => h t.1 t.2⟩
  let pt : ℝ → ℝ → ℂ := fun η t => ⟨t, η * (t * (1 - t))⟩
  have cpt : Continuous fun v : ℝ × ℝ => pt v.1 v.2 := by
    have : (fun v : ℝ × ℝ => pt v.1 v.2) = fun v => Complex.equivRealProdCLM.symm (v.2, v.1 * (v.2 * (1 - v.2))) := by funext v; apply Complex.ext <;> simp [pt]
    rw [this]; fun_prop
  have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, f (pt η t) ∈ U := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    refine (hf.comp cpt).continuousAt.eventually (hU.mem_nhds ?_)
    show f (pt 0 t) ∈ U
    have h2 := hc hu.1 hv.1 (sub_nonneg.2 ht.2) ht.1 (by ring)
    have h3 : f (pt 0 t) = (1 - t) • u + t • v := by simp only [f, pt, zero_mul, zero_smul, add_zero]; module
    rw [h3]; exact h2
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨η, ⟨e1, e2⟩, e3⟩ := ((Ioo_infinite hδ).diff (hbad.image fun b : ℂ => b.im / (b.re * (1 - b.re)))).nonempty
  have h3 := h2 (y := η) (by rw [Real.dist_eq, sub_zero, abs_of_pos e1]; exact e2)
  refine ⟨(fun t => f (pt η t)) '' Icc 0 1, ?_, ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, isPreconnected_Icc.image _ (hf.comp (cpt.comp (by fun_prop : Continuous fun t : ℝ => (η, t)))).continuousOn⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨h3 t ht, (hg _).1 fun hb => ?_⟩
    rcases ht.1.eq_or_lt with h | h
    · have : pt η t = 0 := by rw [← h]; apply Complex.ext <;> simp [pt]
      rw [this] at hb; exact (hg 0).2 (by rw [f0]; exact hu.2) hb
    rcases ht.2.eq_or_lt with h' | h'
    · have : pt η t = 1 := by rw [h']; apply Complex.ext <;> simp [pt]
      rw [this] at hb; exact (hg 1).2 (by rw [f1]; exact hv.2) hb
    · refine e3 ⟨_, hb, ?_⟩
      show η * (t * (1 - t)) / (t * (1 - t)) = η
      have : t * (1 - t) ≠ 0 := (mul_pos h (by linarith)).ne'
      field_simp
  · show f (pt η 0) = u
    have : pt η 0 = 0 := by apply Complex.ext <;> simp [pt]
    rw [this, f0]
  · show f (pt η 1) = v
    have : pt η 1 = 1 := by apply Complex.ext <;> simp [pt]
    rw [this, f1]

end

end CLAVERAGE

namespace CLAVERAGE

open Topology Complex Filter Set MeasureTheory

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLINJFRAME1 CLINJCODIM1

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow mem_ap Eab)

section

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

variable {act : ℂ → CS χ → CS χ}

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k)

variable {pr : VC cs → (B → ℝ) × (B → ℝ)} (hp : IsForget cs χ k pr)

variable {ρ : ℝ × Reg cs → Reg cs} (hρ : IsRho cs χ (pS cs χ hM hω hk hp) act ρ)

local notation "θ₀" => (Real.pi / ((χ.order : ℝ) + 2))

instance : LocallyCompactSpace (VC cs) := inferInstanceAs (LocallyCompactSpace ((B → ℝ) × (B → ℝ)))

end

end CLAVERAGE

namespace CLAVERAGE

open Topology Complex Filter Set MeasureTheory

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLINJFRAME1 CLINJCODIM1

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow mem_ap Eab)

section

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

variable {act : ℂ → CS χ → CS χ}

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k)

variable {pr : VC cs → (B → ℝ) × (B → ℝ)} (hp : IsForget cs χ k pr)

variable {ρ : ℝ × Reg cs → Reg cs} (hρ : IsRho cs χ (pS cs χ hM hω hk hp) act ρ)

local notation "θ₀" => (Real.pi / ((χ.order : ℝ) + 2))

/-- the properties of the loop `L θ e = e^(iεθ) z_θ` on `V_ℂ` -/
structure IsLoop (pr : VC cs → (B → ℝ) × (B → ℝ)) (ρ : ℝ × Reg cs → Reg cs) (L : ℝ → VC cs → VC cs) : Prop where
  cont : Continuous fun v : ℝ × VC cs => L v.1 v.2
  per : ∀ θ e, L (θ + Real.pi / 2) e = L θ e
  zero : ∀ e, L 0 e = e
  reg : ∀ (e : Reg cs) θ, L θ e.1 = zc cs (eps χ.order * θ) (ρ (θ, e)).1
  formula : ∀ (g : W) (c : B → B →₀ ℝ) (hc : Lists χ c), ∀ e ∈ Kc' cs χ hM pr g c, ∀ θ, 0 ≤ θ → θ ≤ Real.pi / 2 → L θ e = zc cs (eps χ.order * θ) (Fc cs χ hM pr g hc (e, θ))

variable {L : ℝ → VC cs → VC cs} (hL : IsLoop cs χ hM pr ρ L)

end

end CLAVERAGE

namespace CLAVERAGE

open Topology Complex Filter Set MeasureTheory

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLINJFRAME1 CLINJCODIM1

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow mem_ap Eab)

section

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

variable {act : ℂ → CS χ → CS χ}

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k)

variable {pr : VC cs → (B → ℝ) × (B → ℝ)} (hp : IsForget cs χ k pr)

variable {ρ : ℝ × Reg cs → Reg cs} (hρ : IsRho cs χ (pS cs χ hM hω hk hp) act ρ)

variable {L : ℝ → VC cs → VC cs} (hL : IsLoop cs χ hM pr ρ L)

instance : T2Space (VC cs) := inferInstanceAs (T2Space ((B → ℝ) × (B → ℝ)))

end

end CLAVERAGE
