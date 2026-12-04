/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceLimits
import PParabolic.Obstacle.Resolutivity.Dirichlet.BarrierSandwich.NeighborhoodGraphEnergy
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.Equation.Weak.Basic.Integrability
import PParabolic.Analysis.Geometry.EuclideanBall
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Set Wiener Evolution Dirichlet
open scoped ENNReal Topology

private def c29JTPathBody {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ) : Prop :=
  ∀ φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a b),
    ∃ Q : ℝ → PParabolic.FunctionSpaces.ValueLp D, ContDiff ℝ 1 Q ∧
      (∀ t, (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ.val (x,t)) ∧
      ∀ t, ((deriv Q t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t)

private theorem c29JT_path_zero {n : ℕ} {D : Set (PParabolic.Space n)}
    (hDb : Bornology.IsBounded D) (T : ℝ) : c29JTPathBody D 0 T :=
  Eq.mp (congrArg (c29JTPathBody D 0) (_root_.zero_add T))
    (show c29JTPathBody D 0 (0 + T) from
      @PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_test_value_path_C1 n D hDb 0 T)

private theorem c29JT_integral (T : ℝ) (f : ℝ → ℝ) :
    (∫ t, f t ∂PParabolic.FunctionSpaces.timeMeasure T) = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, f t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
  change (∫ t in Ioo (0 : ℝ) T, f t) = _
  exact (integral_subtype_comap measurableSet_Ioo f).symm

private theorem c29JT_zero_endpoints
    {n : ℕ} {D : Set (PParabolic.Space n)} {T : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo 0 T)) (Q : ℝ → PParabolic.FunctionSpaces.ValueLp D)
    (hQ : ∀ t, (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ.val (x,t)) :
    Q 0 = 0 ∧ Q T = 0 := by
  have hzero (t : ℝ) (ht : t = 0 ∨ t = T) (x : PParabolic.Space n) : φ.val (x,t) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have htime := (φ.property.2.2 hm).2
    rcases ht with ht | ht
    · linarith only [ht,htime.1]
    · linarith only [ht,htime.2]
  constructor
  · apply Lp.ext
    filter_upwards [hQ 0,Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
    exact hx.trans ((hzero 0 (Or.inl rfl) x).trans hz.symm)
  · apply Lp.ext
    filter_upwards [hQ T,Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
    exact hx.trans ((hzero T (Or.inr rfl) x).trans hz.symm)

private theorem c29JT_section_at {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (v : PParabolic.MixedGraph p hD) (U : PParabolic.FunctionSpaces.ValueLp D)
    (hv : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v = U) (f : PParabolic.Space n → ℝ)
    (hf : f =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD v : PParabolic.Space n → ℝ)) :
    f =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (U : PParabolic.Space n → ℝ) := by
  filter_upwards [hf,PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue p hD v] with x hx hxv
  exact hx.trans (hxv.symm.trans (congrArg (fun f : PParabolic.FunctionSpaces.ValueLp D => f x) hv))

private theorem c29JT_spatial_pair {n : ℕ} {D : Set (PParabolic.Space n)}
    (f h : PParabolic.Space n → ℝ) (U V : PParabolic.FunctionSpaces.ValueLp D)
    (hf : f =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (U : PParabolic.Space n → ℝ))
    (hh : (V : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] h) :
    (∫ x, f x * h x ∂PParabolic.FunctionSpaces.spatialMeasure D) = inner ℝ V U := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf,hh] with x hx hd
  simp only [RCLike.inner_apply,conj_trivial]
  rw [hx,hd]


/-- The source ball has finite spatial measure, with its literal Euclidean geometry. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_domain_bounded {n : ℕ} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) :
    Bornology.IsBounded g.D := by
  change Bornology.IsBounded (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain g.center g.radius)
  rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataDomain_eq_translate_ball]
  exact (LipschitzWith.mk_one (fun x y : PParabolic.Space n => by simp)).isBounded_image
    (PParabolic.Analysis.isBounded_euclideanBall g.radius)

/-- A `C¹` path in `L²` represents the source test and its physical time
derivative, and vanishes at both endpoints. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_test_value_path {n : ℕ} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    (φ : PParabolic.Analysis.smoothTestSubmodule g.Q) :
    ∃ Q : ℝ → PParabolic.FunctionSpaces.ValueLp g.D, ContDiff ℝ 1 Q ∧
      (∀ t, (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure g.D] fun x => φ.val (x,t)) ∧
      (∀ t, ((deriv Q t : PParabolic.FunctionSpaces.ValueLp g.D) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure g.D]
        fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t)) ∧
      Q 0 = 0 ∧ Q g.T = 0 := by
  let φ0 : PParabolic.Analysis.smoothTestSubmodule (g.D ×ˢ Ioo 0 g.T) :=
    ⟨φ.val,φ.property.1,φ.property.2.1,by
      simpa only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry.Q,PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry.D,PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder] using φ.property.2.2⟩
  obtain ⟨Q,hQc,hQv,hQd⟩ := Wiener.Resolutivity.Obstacle.c29JT_path_zero (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_domain_bounded g) g.T φ0
  have he := Wiener.Resolutivity.Obstacle.c29JT_zero_endpoints φ0 Q hQv
  exact ⟨Q,hQc,hQv,hQd,he.1,he.2⟩

/-- Assuming `hP` represents the source value map by its spatial sections and
`hU` identifies the source class with `U`, their spatial sections agree almost
everywhere in time. -/
private theorem c29_source_value_sections_with_path {n : ℕ} (p : PParabolic.Exponent)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceValueMap p g) (hP : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceValueSections p g P)
    (u : g.X p) (U : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T) (hU : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourcePathAgreement p g u U) :
    ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 g.T,
      (fun x => P u (x,τ.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure g.D]
        (U.interior τ : PParabolic.Space n → ℝ) := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen g.center g.radius
  have hreal : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure g.T,
      (fun x => P u (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure g.D]
        (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD g.T u t : PParabolic.Space n → ℝ) := by
    filter_upwards [hP u,PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p hD g.T u] with t hp ht
    exact c29JT_section_at p hD (u.1 t)
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD g.T u t) ht.symm (fun x => P u (x,t)) hp
  have hsec := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hreal
  have hpath := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hU
  filter_upwards [hsec,hpath] with τ hs ht
  have he : PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD g.T u τ.val = U.interior τ :=
    ht.trans (dif_pos τ.property)
  exact hs.trans (EventuallyEq.of_eq (congrArg
    (fun f : PParabolic.FunctionSpaces.ValueLp g.D => (f : PParabolic.Space n → ℝ)) he))

/-- Genuine time-test integrability for the original source value map. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_time_product_integrable {n : ℕ} (p : PParabolic.Exponent)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceValueMap p g) (u : g.X p)
    (φ : PParabolic.Analysis.smoothTestSubmodule g.Q) :
    Integrable (fun y => P u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y) g.μ := by
  let _ : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure g.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_domain_bounded g).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure g.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hm : IsFiniteMeasure g.μ := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure g.D).prod (PParabolic.FunctionSpaces.timeMeasure g.T))
    infer_instance
  let _ := hm
  exact (Lp.memLp (P u)).integrable_mul
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q g.μ)

/-- Assuming `hP` identifies the source value map with its spatial sections,
`hU` identifies the source class with `U`, and `hQd` represents the test
derivative, the product pairing is integrable and equals the time pairing of
`U` with the derivative of `Q`. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_time_product_identity {n : ℕ} (p : PParabolic.Exponent)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceValueMap p g) (hP : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceValueSections p g P)
    (u : g.X p) (U : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T) (hU : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourcePathAgreement p g u U)
    (φ : PParabolic.Analysis.smoothTestSubmodule g.Q) (Q : ℝ → PParabolic.FunctionSpaces.ValueLp g.D)
    (hQd : ∀ t, ((deriv Q t : PParabolic.FunctionSpaces.ValueLp g.D) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure g.D]
      fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t)) :
    Integrable (fun y => P u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y) g.μ ∧
    (∫ y, P u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y ∂g.μ) =
      ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 g.T, inner ℝ (deriv Q τ.val) (U.interior τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 g.T := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure g.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hi := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_time_product_integrable p g P u φ
  have hs := Wiener.Resolutivity.Obstacle.c29_source_value_sections_with_path p g P hP u U hU
  have hsp : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 g.T,
      (∫ x, P u (x,τ.val) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,τ.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure g.D) = inner ℝ (deriv Q τ.val) (U.interior τ) :=
    hs.mono (fun τ hτ => Wiener.Resolutivity.Obstacle.c29JT_spatial_pair
      (fun x => P u (x,τ.val))
      (fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,τ.val))
      (U.interior τ) (deriv Q τ.val) hτ (hQd τ.val))
  refine ⟨hi,?_⟩
  calc
    _ = ∫ t, ∫ x, P u (x,t) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t)
        ∂PParabolic.FunctionSpaces.spatialMeasure g.D ∂PParabolic.FunctionSpaces.timeMeasure g.T := integral_prod_symm _ hi
    _ = ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 g.T, ∫ x,
        P u (x,τ.val) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,τ.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure g.D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 g.T := Wiener.Resolutivity.Obstacle.c29JT_integral g.T (fun t =>
          ∫ x, P u (x,t) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t)
            ∂PParabolic.FunctionSpaces.spatialMeasure g.D)
    _ = _ := integral_congr_ae hsp

end Wiener.Resolutivity.Obstacle
end
