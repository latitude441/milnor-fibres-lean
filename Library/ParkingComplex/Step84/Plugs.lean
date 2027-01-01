/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step77.Basic
public import Library.ParkingComplex.Step82.Basic
public import Library.ParkingComplex.Step83.Basic
public import Library.ParkingComplex.Step82.Main
public import Library.ParkingComplex.Tool41.Main
public import Library.ParkingComplex.Tool62.Main
public import Library.ParkingComplex.Tool63.Main
public import Library.ParkingComplex.Tool64.Main
public import Library.ParkingComplex.Tool65.Main
public import Library.ParkingComplex.Tool76.Main
public import Library.ParkingComplex.Tool77.Main
public import Library.ParkingComplex.Tool90.Main
public import Library.ParkingComplex.Tool103.Main
public import Library.ParkingComplex.Tool115.Main
public import Library.ParkingComplex.Step16.Main
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Library.ParkingComplex.Tool190.Main
public import Library.ParkingComplex.Tool191.Main
public import Library.ParkingComplex.Tool192.Main
public import Library.ParkingComplex.Tool193.Main
public import Library.ParkingComplex.Tool194.Main
public import Library.ParkingComplex.Tool195.Main
public import Library.ParkingComplex.Tool196.Main
public import Library.ParkingComplex.Tool197.Main
public import Library.ParkingComplex.Tool198.Main
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Fintype.Sum
public import Library.ParkingComplex.Step48.Basic
public import Library.ParkingComplex.Step16.MainOpt
public import Library.ParkingComplex.Step48.XApi
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

/-!
# Facts on frames, windows and signs, in one notation

HAND PROOF. The file restates theorems of earlier files in the form that later files take as hypotheses, and supplies their inputs. The frame at the
time `t` is the set of the roots `g_t α_i` for the nodes `i` of one colour. The first group says: the roots of one frame are orthogonal; the levels
`0, ..., h + 1` are the frames at these times; `h` consecutive frames form a positive system; and frames repeat with a change of sign after `h` steps.
The input is that `h` consecutive blocks form a reduced word of the longest element. The second group is on clusters: the ordered product of the
reflections of a cluster is the Coxeter element, and the dual roots of a cluster in a window and the coefficients of a root in it. The third group
joins the theorems on the gap of the levels at a flip, the sign of the dual root, the determinant and the sign at a flip, the change of coefficients
at a flip, and the sign of the determinant for two clusters. `ec_plug` is the relation between compatibility and `B(b, x_a) = 0`. The last theorems
supply the elapsed number of levels in a window and the span of the vectors `x_a` of a cluster.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F84.Plugs

open F1 F16

section FRWF

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- the Steinberg word as a named hypothesis. -/
theorem hST (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) : HXT190.SteinbergWord cs χ :=
  HXT103.steinbergWord cs hM χ

/-- `LevOrth` (`frameB_orthogonal` with `lev_eq_frameB`). -/
theorem levOrth (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) : F82.LevOrth cs χ := by
  intro l hl e he f hf hef
  rw [HXT190.lev_eq_frameB cs χ (hST cs hM χ) l hl] at he hf
  exact HXT190.frameB_orthogonal cs χ (l : ℤ) he hf hef

/-- `FRFacts` (eight theorems, `hST` discharged). -/
theorem frFacts (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) : F82.FRFacts cs χ := by
  have hS := hST cs hM χ
  unfold F82.FRFacts
  refine ⟨fun t v => HXT190.posSys_succ cs χ t v,
    fun t S hS' => HXT190.reflProd_frame cs χ t S hS',
    fun t v => HXT190.posSys_eq_frames cs χ hS t v,
    fun t v => HXT190.frameB_add_order cs χ hS t v,
    fun t v => HXT190.frameB_deck cs χ hS t v,
    ?_, fun t ht => HXT190.lev_eq_frameB cs χ hS t ht, ?_⟩
  · intro t t' v hv hv'
    exact HXT190.frameB_time_unique cs χ hS hv hv'
  · intro t u v hu hv huv
    exact HXT190.frameB_orthogonal cs χ t hu hv huv

/-- `FRMore` (`gT_succ`, `cox_xv_frame`). -/
theorem frMore (cs : CoxeterSystem M W) (χ : Bicolouring cs) : F82.FRMore cs χ := by
  unfold F82.FRMore
  exact ⟨fun t => HXT190.gT_succ χ t, fun ω hω s v hv => HXT190.cox_xv_frame cs χ ω hω s v hv⟩

/-- `ClusterFactor` (`clusterFactor_of_proj`). -/
theorem clusterFactor (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) :
    F82.ClusterFactor cs χ :=
  HXT191.clusterFactor_of_proj cs hM χ

theorem levPart (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) : F82.LevPart cs χ :=
  (F82.projAll_holds B W M cs hM χ).1

/-- `WFFacts` (eleven theorems, `hCF`, `hLO`, `hLP` discharged). -/
theorem wfFacts (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) : F82.WFFacts cs χ := by
  have hCF : HXT191.ClusterFactor cs χ := clusterFactor cs hM χ
  have hLO : HXT191.LevOrth cs χ := levOrth cs hM χ
  have hLP : HXT191.LevPart cs χ := levPart cs hM χ
  unfold F82.WFFacts
  exact ⟨fun C hC l hl => HXT191.levProd_mul_self cs χ hLO C hC l hl,
    fun C hC l hl a ha hal => HXT191.levProd_apply_mem cs χ hLO C hC l hl a ha hal,
    fun C hC l v hv => HXT191.levProd_apply_orth cs χ C hC l v hv,
    fun C θ hθ a ha => HXT191.dualRoot_step cs χ C θ hθ a ha,
    fun C hC θ hθ a ha hk => HXT191.dualRoot_step_top cs χ hCF hLO C hC θ hθ a ha hk,
    fun C hC a ha hk => HXT191.dualRoot_wrap cs χ hLO C hC a ha hk,
    fun C hC a ha hk => HXT191.dualRoot_wrap_top cs χ hCF hLO C hC a ha hk,
    fun C hC θ hθ => HXT191.cf0_window cs χ hCF C hC θ hθ,
    fun C hC θ b g hb a ha => HXT191.window_coeff_dualRoot cs χ hCF hLO hLP C hC θ b g hb a ha,
    fun C hC θ e a he ha => HXT191.orth_dualRoot cs χ hCF hLO hLP C hC θ e a he ha,
    fun C hC θ a ha => HXT191.dualRoot_mem_roots cs χ C hC θ a ha⟩

/-- `WindowExpand` (`window_expand`, `hCF`, `hLO`, `hLP` discharged). -/
theorem windowExpand (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) :
    F82.WindowExpand cs χ := by
  have hCF : HXT191.ClusterFactor cs χ := clusterFactor cs hM χ
  have hLO : HXT191.LevOrth cs χ := levOrth cs hM χ
  have hLP : HXT191.LevPart cs χ := levPart cs hM χ
  intro C hC θ b
  exact HXT191.window_expand cs χ hCF hLO hLP C hC θ b

end FRWF

theorem frwfAll : F82.FRWFAll := by
  intro B W _ _ M _ _ cs hM χ
  exact ⟨frFacts cs hM χ, frMore cs χ, levOrth cs hM χ, clusterFactor cs hM χ, wfFacts cs hM χ,
    windowExpand cs hM χ⟩

theorem hx192 : F82.HX192 := by
  unfold F82.HX192 F82.T192Gap F82.T192Sign F82.T192Clock
  exact ⟨fun B W _ _ M _ _ cs χ h1 h2 h3 => HXT192.partner_level_gap cs χ h1 h2 h3,
    fun B W _ _ M _ _ cs hM χ => HXT192.clock_sign cs hM χ,
    fun B W _ _ M _ _ cs hM χ => HXT192.clock_lemma cs hM χ⟩

theorem hx193 : F82.HX193 := by
  unfold F82.HX193 F82.T193Det F82.T193Flip F82.T193Ord
  exact ⟨fun B W _ _ M _ _ cs hM χ => HXT193.flipDet cs hM χ,
    fun B W _ _ M _ _ cs hM χ => HXT193.flipSign cs hM χ,
    fun B W _ _ M _ _ cs hM χ => HXT193.ordSign cs hM χ⟩

theorem hx194 : F82.HX194 := by
  unfold F82.HX194 F82.T194SCG
  exact fun B W _ _ M _ _ cs hM χ => HXT194.scg_of_gram cs hM χ

theorem hx195 : F82.HX195 := by
  unfold F82.HX195 F82.T195Mut
  exact fun B W _ _ M _ _ cs hM χ => HXT195.mut_rule cs hM χ

theorem hx196 : F82.HX196 := by
  unfold F82.HX196 F82.T196Det F82.T196Sign
  exact ⟨fun B W _ _ M _ _ cs hM χ => HXT196.goDet cs hM χ,
    fun B W _ _ M _ _ cs hM χ => HXT196.goSign cs hM χ⟩

theorem hx115 : F82.HX115 := by
  unfold F82.HX115 F82.T115OrG
  exact @HXT115.orG_of_go_nondegCos

theorem hx197 : F82.HX197 := by
  unfold F82.HX197 F82.T197_flipSignAll_of_tasks F82.T197_orG_of_goSign_nondeg F82.T197_goSign_of_tasks
  refine ⟨?_, ?_, ?_⟩
  · intro hEC hP hT t192g t192s t193f
    exact HXT197.flipSignAll_of_tasks hEC hP hT t192g t192s t193f
  · intro B W _ _ _ _ M cs hM χ hT115 hND hGO
    exact HXT197.orG_of_goSign_nondeg cs hM χ hT115 hND hGO
  · intro B W _ _ _ _ M cs hM χ hEC hG2 hP hT t192g t192s t192c t193d t193o t194 t195 t196d t196s
    exact HXT197.goSign_of_tasks cs hM χ hEC hG2 hP hT t192g t192s t192c t193d t193o t194 t195 t196d t196s

theorem go_plugs : F82.GoPlugs := by
  unfold F82.GoPlugs
  exact ⟨frwfAll, hx192, hx193, hx194, hx195, hx196, hx115, hx197⟩

theorem ec_plug : F82.HX198 := by
  unfold F82.HX198 F82.T198_eulerCompatAll
  exact HXT198.eulerCompatAll

section T65

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- `cluster_pairwise` as the named hypothesis `ClusterPairwise`. -/
theorem hPW (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) : HXT63.ClusterPairwise cs χ :=
  fun C hC a b ha hb hab p q hp hqp hap hbq => HXT62.cluster_pairwise cs hM χ C hC a b ha hb hab p q hp hqp hap hbq

end T65

theorem t65_inputs : F83.T65_elapsed_mem ∧ F83.T65_window_support_sine_pos ∧ F83.T65Inputs := by
  unfold F83.T65_elapsed_mem F83.T65_window_support_sine_pos F83.T65Inputs
  refine ⟨fun B W _ _ M _ _ cs χ p hp a => HXT65.elapsed_mem χ p hp a,
    fun B W _ _ M _ _ cs hM χ => HXT65.window_support_sine_pos cs hM χ,
    ?_⟩
  intro B W _ _ M _ _ cs hM χ
  have hP := F82.projAll_holds B W M cs hM χ
  have hCP : HXT90.ClusterPairwise cs χ := hPW cs hM χ
  have hCF : HXT191.ClusterFactor cs χ := clusterFactor cs hM χ
  have hLO : HXT191.LevOrth cs χ := levOrth cs hM χ
  have hLP : HXT191.LevPart cs χ := levPart cs hM χ
  refine ⟨fun ha => HXT41.levIdx_spec cs hM χ ha, hP.2.2.2.1, HXT191.clusterPure_of_gamma cs χ, ?_, ?_, ?_⟩
  · intro C hC b p hp hbp
    exact HXT76.labelY_slack cs hM χ
      (fun hp hqp hpq ha hb hab => HXT90.form_xv_eq_zero_of_lev_adj cs hM χ hCP hp hqp hpq ha hb hab)
      C hC b p hp hbp
  · intro C hC θ v
    exact ⟨fun a => -(2 * F16.CoxeterMatrix.geometricForm M (HXT191.dualRoot cs χ C θ a)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ v))),
      HXT191.window_expand cs χ hCF hLO hLP C hC θ v⟩
  · intro C hC θ v g hv
    exact HXT77.window_label cs χ (fun ha => HXT41.levIdx_spec cs hM χ ha)
      (fun C hC a ha p θ hp hpθ hap => HXT63.chain_fix_low cs hM χ (hPW cs hM χ) C hC a ha p θ hp hpθ hap)
      (fun C hC a ha p θ hp hθp hap => HXT63.chain_fix_high cs hM χ (hPW cs hM χ) C hC a ha p θ hp hθp hap)
      C hC θ v g hv

theorem clusterSpansAll : F83.ClusterSpansAll := by
  intro B W _ _ M _ _ cs hM χ
  exact (F82.projAll_holds B W M cs hM χ).2.2.2.1

end F84.Plugs
