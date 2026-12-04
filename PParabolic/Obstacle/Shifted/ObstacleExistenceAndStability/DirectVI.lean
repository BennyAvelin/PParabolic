/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolSelected
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.LegacyBridge
import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.PreContact
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.FluxSign
import PParabolic.Obstacle.Shifted.PenaltyProductEnergy.EndpointLowerSemicontinuity
import PParabolic.Analysis.LpDuality.Representation
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000
open MeasureTheory Filter
open PParabolic.Obstacle.Internal.Resolutivity.Obstacle
open PParabolic.Existence.Internal.Resolutivity.Obstacle
open scoped ENNReal Topology
@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local irreducible] PParabolic.MixedGraph
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAdd
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAddCommMonoid
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXSpace
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXTopology
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyModule
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarAdd
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarSpace
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarModule
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyExplicitStarTopology
private local instance (priority := 10000) selectedDirectXAddCommMonoid {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : AddCommMonoid d.X :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAddCommMonoid d
private local instance (priority := 10000) selectedDirectXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyModule d
private local instance (priority := 10000) selectedDirectXStarAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.XStar :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarAdd d
private local instance (priority := 10000) selectedDirectXStarSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.XStar :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarSpace d
private local instance (priority := 10000) selectedDirectXStarModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.XStar :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarModule d
private local instance (priority := 10000) selectedDirectXStarTopology {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : TopologicalSpace d.XStar :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyExplicitStarTopology d
private instance selectedDirectGraphDualGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedAddCommGroup p hD
private instance selectedDirectGraphDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedSpace p hD
private def c30SelectedResidual {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : CDataRegSolMaps d)
    (du : d.XStar) (xi : Lp (PParabolic.HilbertVec n) p.dual.q (cDataProductMeasure d))
    (z : d.X) : ℝ :=
  (∫ t, du.val t (z.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
    (∫ y, inner ℝ (xi y) (maps.G z y) ∂cDataProductMeasure d) -
    ∫ y, d.q y * maps.P z y ∂cDataProductMeasure d

private theorem c30_selected_residual_exists_clm {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : CDataRegSolMaps d)
    (du : d.XStar) (xi : Lp (PParabolic.HilbertVec n) p.dual.q (cDataProductMeasure d)) :
    ∃ A : d.X →L[ℝ] ℝ, ∀ z : d.X, A z = c30SelectedResidual d maps du xi z := by
  let μ := cDataProductMeasure d
  letI : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  letI : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  letI : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  letI : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod
      (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
  have hqtop : MemLp (d.q : PParabolic.Space n × ℝ → ℝ) ∞ μ := by
    change MemLp (d.q : PParabolic.Space n × ℝ → ℝ)
      ∞ ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod
        (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact Lp.memLp d.q
  have hqdual : MemLp (d.q : PParabolic.Space n × ℝ → ℝ) p.dual.q μ :=
    hqtop.mono_exponent le_top
  have hqae : ((hqdual.toLp d.q : Lp ℝ p.dual.q μ) : PParabolic.Space n × ℝ → ℝ) =ᵐ[μ] d.q :=
    hqdual.coeFn_toLp
  let qLp : Lp ℝ p.dual.q μ := hqdual.toLp d.q
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let graphAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  let graphSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  letI : NormedAddCommGroup (PParabolic.MixedGraph p hD) := graphAdd
  letI : NormedSpace ℝ (PParabolic.MixedGraph p hD) := graphSpace
  let dualAdd : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedAddCommGroup p hD
  let dualSpace : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedSpace p hD
  letI : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := dualAdd
  letI : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := dualSpace
  letI : TopologicalSpace d.X := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXTopology d
  letI : Module ℝ d.X := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyModule d
  letI : TopologicalSpace d.XStar := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyExplicitStarTopology d
  letI : Module ℝ d.XStar := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarModule d
  let xAdd := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAdd d
  let xSpace := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXSpace d
  letI : NormedAddCommGroup (d.X →L[ℝ] ℝ) :=
    @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ d.X ℝ xAdd
      (inferInstance : NormedAddCommGroup ℝ) inferInstance inferInstance xSpace
      (inferInstance : NormedSpace ℝ ℝ) (RingHom.id ℝ) inferInstance
  letI : NormedSpace ℝ (d.X →L[ℝ] ℝ) :=
    @ContinuousLinearMap.toNormedSpace ℝ ℝ d.X ℝ xAdd.toSeminormedAddCommGroup
      (inferInstance : SeminormedAddCommGroup ℝ) inferInstance inferInstance xSpace
      (inferInstance : NormedSpace ℝ ℝ) (RingHom.id ℝ) inferInstance ℝ inferInstance
      (inferInstance : NormedSpace ℝ ℝ) inferInstance
  let eval : PParabolic.MixedGraph p hD →L[ℝ]
      StrongDual ℝ (PParabolic.MixedGraph p hD) →L[ℝ] ℝ :=
    @ContinuousLinearMap.apply ℝ (PParabolic.MixedGraph p hD) ℝ
      graphAdd.toSeminormedAddCommGroup (inferInstance : SeminormedAddCommGroup ℝ)
      inferInstance graphSpace (inferInstance : NormedSpace ℝ ℝ)
  let evalFlip : StrongDual ℝ (PParabolic.MixedGraph p hD) →L[ℝ]
      PParabolic.MixedGraph p hD →L[ℝ] ℝ :=
    @ContinuousLinearMap.flip ℝ ℝ ℝ (PParabolic.MixedGraph p hD)
      (StrongDual ℝ (PParabolic.MixedGraph p hD)) ℝ
      graphAdd.toSeminormedAddCommGroup dualAdd.toSeminormedAddCommGroup
      (inferInstance : SeminormedAddCommGroup ℝ) inferInstance inferInstance inferInstance
      graphSpace dualSpace (inferInstance : NormedSpace ℝ ℝ)
      (RingHom.id ℝ) (RingHom.id ℝ) inferInstance inferInstance eval
  let timePair : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
      (PParabolic.FunctionSpaces.timeMeasure d.T) →L[ℝ]
      Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.timeMeasure d.T) →L[ℝ] ℝ :=
    @ContinuousLinearMap.lpPairing ℝ ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD))
      (PParabolic.MixedGraph p hD) ℝ (inferInstance : MeasurableSpace ℝ)
      (PParabolic.FunctionSpaces.timeMeasure d.T) p.dual.q p.q inferInstance
      dualAdd graphAdd (inferInstance : NormedAddCommGroup ℝ) dualSpace graphSpace
      (inferInstance : NormedSpace ℝ ℝ) ⟨p.dual.q_one_lt.le⟩ ⟨p.q_one_lt.le⟩
      p.holder_conjugate.symm (inferInstance : NormedSpace ℝ ℝ)
      (inferInstance : SMulCommClass ℝ ℝ ℝ) (inferInstance : CompleteSpace ℝ) evalFlip
  let time : d.X →L[ℝ] ℝ := timePair du
  let flux : d.X →L[ℝ] ℝ :=
    (PParabolic.Analysis.Internal.fluxLpPairing p xi).comp maps.G
  let force : d.X →L[ℝ] ℝ :=
    (PParabolic.Analysis.Internal.LpDuality.integralPairing p qLp).comp maps.P
  refine ⟨time + flux - force, ?_⟩
  intro z
  have htime : time z =
      ∫ t, du t (z.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    change timePair du z = _
    dsimp only [timePair]
    exact @ContinuousLinearMap.lpPairing_eq_integral ℝ ℝ
      (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.MixedGraph p hD) ℝ
      (inferInstance : MeasurableSpace ℝ) (PParabolic.FunctionSpaces.timeMeasure d.T)
      p.dual.q p.q inferInstance dualAdd graphAdd (inferInstance : NormedAddCommGroup ℝ)
      dualSpace graphSpace (inferInstance : NormedSpace ℝ ℝ) evalFlip
      ⟨p.dual.q_one_lt.le⟩ ⟨p.q_one_lt.le⟩ p.holder_conjugate.symm
      (inferInstance : NormedSpace ℝ ℝ) (inferInstance : SMulCommClass ℝ ℝ ℝ)
      (inferInstance : CompleteSpace ℝ) du z
  have hflux : flux z =
      ∫ y, inner ℝ (xi y) (maps.G z y) ∂μ := by
    change PParabolic.Analysis.Internal.fluxLpPairing p xi (maps.G z) = _
    exact PParabolic.Analysis.Internal.fluxLpPairing_apply p xi (maps.G z)
  have hforce : force z = ∫ y, d.q y * maps.P z y ∂μ := by
    change PParabolic.Analysis.Internal.LpDuality.integralPairing p qLp (maps.P z) = _
    calc
      PParabolic.Analysis.Internal.LpDuality.integralPairing p qLp (maps.P z) =
          ∫ y, qLp y * maps.P z y ∂μ :=
        PParabolic.Analysis.Internal.LpDuality.integralPairing_apply p qLp (maps.P z)
      _ = ∫ y, d.q y * maps.P z y ∂μ := by
        apply integral_congr_ae
        filter_upwards [hqae] with y hy
        exact congrArg (fun a : ℝ => a * maps.P z y) hy
  change time z + flux z - force z = _
  calc
    time z + flux z - force z =
        (∫ t, du t (z.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) + flux z - force z :=
      congrArg (fun x : ℝ => x + flux z - force z) htime
    _ = (∫ t, du t (z.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (xi y) (maps.G z y) ∂μ) - force z :=
      congrArg (fun x : ℝ =>
        (∫ t, du t (z.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) + x - force z) hflux
    _ = (∫ t, du t (z.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (xi y) (maps.G z y) ∂μ) -
        ∫ y, d.q y * maps.P z y ∂μ :=
      congrArg (fun x : ℝ =>
        (∫ t, du t (z.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          (∫ y, inner ℝ (xi y) (maps.G z y) ∂μ) - x) hforce

private theorem c30_selected_residual_tendsto {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : CDataRegSolMaps d)
    (sections : CDataRegSolMapSections d maps) (lim : CDataRegSolC11Limits d)
    (ULimit : ℝ → d.H) (selected : CDataRegSolSelectedLimits d maps sections lim ULimit) :
    (∀ z : d.X, Tendsto (fun k : ℕ => c30SelectedResidual d maps
      (lim.duSource (lim.subseq k)) (lim.xiSource (lim.subseq k)) z) atTop
      (𝓝 (c30SelectedResidual d maps lim.du lim.xi z))) ∧
    Tendsto (fun k : ℕ => c30SelectedResidual d maps lim.du lim.xi
      (lim.uSource (lim.subseq k) - lim.u)) atTop (𝓝 0) := by
  have hValue := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_weak_value d
    (fun k => lim.uSource (lim.subseq k)) lim.u selected.c11_body.2.1
  have hDerivative := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_weak_derivative d
    (fun k => lim.duSource (lim.subseq k)) lim.du selected.c11_body.2.2.1
  have hXi := selected.c11_body.2.2.2.1
  let timeMeasure := PParabolic.FunctionSpaces.timeMeasure d.T
  let μ := cDataProductMeasure d
  letI : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  letI : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  letI : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  refine ⟨?_, ?_⟩
  · intro z
    let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
    let graphAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
      PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
    let graphSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
      PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
    letI : NormedAddCommGroup (PParabolic.MixedGraph p hD) := graphAdd
    letI : NormedSpace ℝ (PParabolic.MixedGraph p hD) := graphSpace
    let graphLpSpace : NormedSpace ℝ (Lp (PParabolic.MixedGraph p hD) p.q timeMeasure) :=
      @Lp.instNormedSpace ℝ (PParabolic.MixedGraph p hD) (inferInstance : MeasurableSpace ℝ)
        p.q timeMeasure graphAdd ℝ (inferInstance : NormedField ℝ) graphSpace
        ⟨p.q_one_lt.le⟩
    letI : NormedSpace ℝ (Lp (PParabolic.MixedGraph p hD) p.q timeMeasure) := graphLpSpace
    let dualAdd : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedAddCommGroup p hD
    let dualSpace : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedSpace p hD
    letI : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := dualAdd
    letI : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := dualSpace
    let dualLpSpace : NormedSpace ℝ
        (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q timeMeasure) :=
      @Lp.instNormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (inferInstance : MeasurableSpace ℝ) p.dual.q timeMeasure dualAdd ℝ
        (inferInstance : NormedField ℝ) dualSpace ⟨p.dual.q_one_lt.le⟩
    letI : NormedSpace ℝ
        (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q timeMeasure) := dualLpSpace
    letI : TopologicalSpace d.X := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXTopology d
    letI : Module ℝ d.X := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyModule d
    letI : TopologicalSpace d.XStar := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyExplicitStarTopology d
    letI : Module ℝ d.XStar := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarModule d
    let xAdd := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAdd d
    let xSpace := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXSpace d
    letI : NormedAddCommGroup (d.X →L[ℝ] ℝ) :=
      @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ d.X ℝ xAdd
        (inferInstance : NormedAddCommGroup ℝ) inferInstance inferInstance xSpace
        (inferInstance : NormedSpace ℝ ℝ) (RingHom.id ℝ) inferInstance
    letI : NormedSpace ℝ (d.X →L[ℝ] ℝ) :=
      @ContinuousLinearMap.toNormedSpace ℝ ℝ d.X ℝ xAdd.toSeminormedAddCommGroup
        (inferInstance : SeminormedAddCommGroup ℝ) inferInstance inferInstance xSpace
        (inferInstance : NormedSpace ℝ ℝ) (RingHom.id ℝ) inferInstance ℝ inferInstance
        (inferInstance : NormedSpace ℝ ℝ) inferInstance
    let eval : PParabolic.MixedGraph p hD →L[ℝ]
        StrongDual ℝ (PParabolic.MixedGraph p hD) →L[ℝ] ℝ :=
      @ContinuousLinearMap.apply ℝ (PParabolic.MixedGraph p hD) ℝ
        graphAdd.toSeminormedAddCommGroup (inferInstance : SeminormedAddCommGroup ℝ)
        inferInstance graphSpace (inferInstance : NormedSpace ℝ ℝ)
    let evalFlip : StrongDual ℝ (PParabolic.MixedGraph p hD) →L[ℝ]
        PParabolic.MixedGraph p hD →L[ℝ] ℝ :=
      @ContinuousLinearMap.flip ℝ ℝ ℝ (PParabolic.MixedGraph p hD)
        (StrongDual ℝ (PParabolic.MixedGraph p hD)) ℝ
        graphAdd.toSeminormedAddCommGroup dualAdd.toSeminormedAddCommGroup
        (inferInstance : SeminormedAddCommGroup ℝ) inferInstance inferInstance inferInstance
        graphSpace dualSpace (inferInstance : NormedSpace ℝ ℝ)
        (RingHom.id ℝ) (RingHom.id ℝ) inferInstance inferInstance eval
    let timePair : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q timeMeasure →L[ℝ]
        Lp (PParabolic.MixedGraph p hD) p.q timeMeasure →L[ℝ] ℝ :=
      @ContinuousLinearMap.lpPairing ℝ ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.MixedGraph p hD) ℝ (inferInstance : MeasurableSpace ℝ) timeMeasure
        p.dual.q p.q inferInstance dualAdd graphAdd (inferInstance : NormedAddCommGroup ℝ)
        dualSpace graphSpace (inferInstance : NormedSpace ℝ ℝ) ⟨p.dual.q_one_lt.le⟩
        ⟨p.q_one_lt.le⟩ p.holder_conjugate.symm (inferInstance : NormedSpace ℝ ℝ)
        (inferInstance : SMulCommClass ℝ ℝ ℝ) (inferInstance : CompleteSpace ℝ) evalFlip
    let timeTest : StrongDual ℝ d.XStar :=
      @ContinuousLinearMap.flip ℝ ℝ ℝ
        (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q timeMeasure)
        (Lp (PParabolic.MixedGraph p hD) p.q timeMeasure) ℝ
        (inferInstance : SeminormedAddCommGroup
          (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q timeMeasure))
        (inferInstance : SeminormedAddCommGroup
          (Lp (PParabolic.MixedGraph p hD) p.q timeMeasure))
        (inferInstance : SeminormedAddCommGroup ℝ)
        (inferInstance : NontriviallyNormedField ℝ)
        (inferInstance : NontriviallyNormedField ℝ)
        (inferInstance : NontriviallyNormedField ℝ)
        dualLpSpace graphLpSpace
        (inferInstance : NormedSpace ℝ ℝ)
        (RingHom.id ℝ) (RingHom.id ℝ) inferInstance inferInstance timePair z
    have hTimePair (f : d.XStar) : timeTest f =
        ∫ t, f.val t (z.1 t) ∂timeMeasure := by
      change timePair f z = _
      dsimp only [timePair]
      exact @ContinuousLinearMap.lpPairing_eq_integral ℝ ℝ
        (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.MixedGraph p hD) ℝ
        (inferInstance : MeasurableSpace ℝ) timeMeasure p.dual.q p.q inferInstance dualAdd
        graphAdd (inferInstance : NormedAddCommGroup ℝ) dualSpace graphSpace
        (inferInstance : NormedSpace ℝ ℝ) evalFlip ⟨p.dual.q_one_lt.le⟩
        ⟨p.q_one_lt.le⟩ p.holder_conjugate.symm (inferInstance : NormedSpace ℝ ℝ)
        (inferInstance : SMulCommClass ℝ ℝ ℝ) (inferInstance : CompleteSpace ℝ) f z
    have hTimeWeak := hDerivative timeTest
    have hTimeSeq : Tendsto (fun k : ℕ =>
        ∫ t, lim.duSource (lim.subseq k) t (z.1 t) ∂timeMeasure) atTop
        (𝓝 (∫ t, lim.du t (z.1 t) ∂timeMeasure)) := by
      rw [← hTimePair lim.du]
      exact hTimeWeak.congr' (Eventually.of_forall fun k => hTimePair _)
    let fluxPair : Lp (PParabolic.HilbertVec n) p.dual.q μ →L[ℝ]
        Lp (PParabolic.HilbertVec n) p.q μ →L[ℝ] ℝ :=
      PParabolic.Analysis.Internal.fluxLpPairing (α := PParabolic.Space n × ℝ) (μ := μ) p
    let fluxTest : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q μ) :=
      fluxPair.flip (maps.G z)
    have hFluxWeak := hXi fluxTest
    have hFluxPair (f : Lp (PParabolic.HilbertVec n) p.dual.q μ) :
        fluxTest f = ∫ y, inner ℝ (f y) (maps.G z y) ∂μ := by
      change PParabolic.Analysis.Internal.fluxLpPairing p f (maps.G z) = _
      exact PParabolic.Analysis.Internal.fluxLpPairing_apply p f (maps.G z)
    have hFluxSeq : Tendsto (fun k : ℕ =>
        ∫ y, inner ℝ (lim.xiSource (lim.subseq k) y) (maps.G z y) ∂μ) atTop
        (𝓝 (∫ y, inner ℝ (lim.xi y) (maps.G z y) ∂μ)) := by
      simpa only [hFluxPair] using
        hFluxWeak.congr' (Eventually.of_forall fun k => hFluxPair _)
    let forceValue : ℝ := ∫ y, d.q y * maps.P z y ∂μ
    have hCombined : Tendsto
        (fun k : ℕ =>
          (∫ t, lim.duSource (lim.subseq k) t (z.1 t) ∂timeMeasure) +
            (∫ y, inner ℝ (lim.xiSource (lim.subseq k) y) (maps.G z y) ∂μ) - forceValue)
        atTop
        (𝓝 ((∫ t, lim.du t (z.1 t) ∂timeMeasure) +
          (∫ y, inner ℝ (lim.xi y) (maps.G z y) ∂μ) - forceValue)) := by
      exact (hTimeSeq.add hFluxSeq).sub_const forceValue
    have hSequencePair (k : ℕ) :
        (∫ t, lim.duSource (lim.subseq k) t (z.1 t) ∂timeMeasure) +
          (∫ y, inner ℝ (lim.xiSource (lim.subseq k) y) (maps.G z y) ∂μ) - forceValue =
        c30SelectedResidual d maps (lim.duSource (lim.subseq k))
          (lim.xiSource (lim.subseq k)) z := by
      rfl
    have hLimitPair :
        (∫ t, lim.du t (z.1 t) ∂timeMeasure) +
          (∫ y, inner ℝ (lim.xi y) (maps.G z y) ∂μ) - forceValue =
        c30SelectedResidual d maps lim.du lim.xi z := by
      rfl
    simpa only [hSequencePair, hLimitPair] using hCombined
  · obtain ⟨A, hA⟩ := c30_selected_residual_exists_clm d maps lim.du lim.xi
    letI : NormedAddCommGroup d.X := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAdd d
    letI : NormedSpace ℝ d.X := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXSpace d
    letI : Module ℝ d.X := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyModule d
    have hAweak := hValue A
    have hAzero : Tendsto (fun k : ℕ => A (lim.uSource (lim.subseq k) - lim.u))
        atTop (𝓝 0) := by
      have h := hAweak.sub_const (A lim.u)
      have h' : Tendsto (fun k : ℕ => A (lim.uSource (lim.subseq k)) - A lim.u)
          atTop (𝓝 0) := by
        simpa only [sub_self] using h
      have hMap (x y : d.X) : A (x-y) = A x-A y :=
        @ContinuousLinearMap.map_sub ℝ (inferInstance : Ring ℝ)
          ℝ (inferInstance : Ring ℝ) d.X
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXTopology d)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAdd d).toAddCommGroup
          ℝ inferInstance (inferInstance : AddCommGroup ℝ)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyModule d)
          (inferInstance : Module ℝ ℝ) (RingHom.id ℝ) A x y
      exact h'.congr' (Eventually.of_forall fun k =>
        (hMap (lim.uSource (lim.subseq k)) lim.u).symm)
    have hZeroEq (k : ℕ) :
        A (lim.uSource (lim.subseq k) - lim.u) =
        c30SelectedResidual d maps lim.du lim.xi
          (lim.uSource (lim.subseq k) - lim.u) := hA _
    exact hAzero.congr' (Eventually.of_forall hZeroEq)

private theorem c30_selected_penalized_vi {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : CDataRegSolMaps d)
    (sections : CDataRegSolMapSections d maps) (lim : CDataRegSolC11Limits d)
    (ULimit : ℝ → d.H) (selected : CDataRegSolSelectedLimits d maps sections lim ULimit) :
    ∀ (k : ℕ) (v : d.X), (∀ᵐ y ∂cDataProductMeasure d, d.psiExtension y ≤ maps.P v y) →
      0 ≤ c30SelectedResidual d maps (lim.duSource (lim.subseq k))
        (lim.xiSource (lim.subseq k)) (v - lim.uSource (lim.subseq k)) := by
  let μ := cDataProductMeasure d
  letI : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  letI : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  letI : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  letI : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod
      (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
  intro k v hfeasible
  let uk := lim.uSource (lim.subseq k)
  let duk := lim.duSource (lim.subseq k)
  let xik := lim.xiSource (lim.subseq k)
  let rho := lim.muSource (lim.subseq k)
  let epsilon := selected.source.epsilon (lim.subseq k)
  let penaltyHeight : PParabolic.Space n × ℝ → ℝ :=
    fun y => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0
  let penaltyBeta : PParabolic.Space n × ℝ → ℝ :=
    fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
      penaltyHeight y (maps.P uk y - d.psiExtension y)
  have hepsilon : 0 < epsilon := selected.source.epsilon_pos (lim.subseq k)
  have hflux := selected.source.source_flux (lim.subseq k)
  have hreac := selected.source.source_reaction (lim.subseq k)
  have hSource := (selected.source.source_c7 (lim.subseq k)).2.2.2.2 (v - uk)
  have hSplit := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_source_test_equation_top
    μ p xik (maps.G (v - uk)) rho (maps.P (v - uk))
    (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
      (maps.G uk y)) penaltyBeta hflux hreac
    (∫ t, duk t ((v - uk).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T)
    (∫ y, d.q y * maps.P (v - uk) y ∂μ) hSource
  have hMapL : maps.P (v - uk) = maps.P v - maps.P uk :=
    @ContinuousLinearMap.map_sub ℝ (inferInstance : Ring ℝ)
      ℝ (inferInstance : Ring ℝ) d.X
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXTopology d)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAdd d).toAddCommGroup
      (Lp ℝ p.q μ) inferInstance (inferInstance : AddCommGroup (Lp ℝ p.q μ))
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyModule d)
      (inferInstance : Module ℝ (Lp ℝ p.q μ)) (RingHom.id ℝ) maps.P v uk
  have hMap : ∀ᵐ y ∂μ, maps.P (v - uk) y = maps.P v y - maps.P uk y := by
    filter_upwards [Lp.coeFn_sub (maps.P v) (maps.P uk)] with y hy
    exact (congrArg (fun f : Lp ℝ p.q μ => f y) hMapL).trans hy
  have hReactionNonneg : ∀ᵐ y ∂μ, 0 ≤ rho y * maps.P (v - uk) y := by
    filter_upwards [hfeasible, hreac, hMap] with y hv hr hm
    have hBeta : rho y = penaltyHeight y *
        min (max (-(maps.P uk y - d.psiExtension y)) 0 / epsilon) 1 := by
      calc
        rho y = -penaltyBeta y := hr
        _ = penaltyHeight y *
            min (max (-(maps.P uk y - d.psiExtension y)) 0 / epsilon) 1 := by
          change -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta
            epsilon penaltyHeight y (maps.P uk y - d.psiExtension y) = _
          rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_eq_source]
          ring
    rw [hm]
    by_cases hGap : d.psiExtension y ≤ maps.P uk y
    · have hMin : min (max (-(maps.P uk y - d.psiExtension y)) 0 / epsilon) 1 = 0 := by
        have hNonpos : -(maps.P uk y - d.psiExtension y) ≤ 0 := by linarith
        have hMax : max (-(maps.P uk y - d.psiExtension y)) 0 = 0 :=
          max_eq_right hNonpos
        calc
          _ = min (0 / epsilon) 1 := by rw [hMax]
          _ = 0 := by simp
      have hEq := congrArg (fun r : ℝ => r * (maps.P v y - maps.P uk y)) hBeta
      have hFactorZero := congrArg
        (fun r : ℝ => (penaltyHeight y * r) * (maps.P v y - maps.P uk y)) hMin
      have hProductZero : (penaltyHeight y *
          min (max (-(maps.P uk y - d.psiExtension y)) 0 / epsilon) 1) *
          (maps.P v y - maps.P uk y) = 0 := by
        calc
          _ = (penaltyHeight y * 0) * (maps.P v y - maps.P uk y) := hFactorZero
          _ = 0 := by ring
      have hZero : rho y * (maps.P v y - maps.P uk y) = 0 := hEq.trans hProductZero
      exact le_of_eq hZero.symm
    · have hGapNeg : maps.P uk y - d.psiExtension y < 0 := by linarith
      have hTest : 0 ≤ maps.P v y - maps.P uk y := by linarith
      have hCap : 0 ≤ min (max (-(maps.P uk y - d.psiExtension y)) 0 / epsilon) 1 :=
        le_min (div_nonneg (le_max_right _ _) (le_of_lt hepsilon)) (by norm_num)
      have hHeight : 0 ≤ penaltyHeight y := le_max_right _ _
      have hScale : 0 ≤ penaltyHeight y *
          min (max (-(maps.P uk y - d.psiExtension y)) 0 / epsilon) 1 :=
        mul_nonneg hHeight hCap
      have hProduct : 0 ≤ (penaltyHeight y *
          min (max (-(maps.P uk y - d.psiExtension y)) 0 / epsilon) 1) *
            (maps.P v y - maps.P uk y) :=
        mul_nonneg hScale hTest
      have hEq := congrArg (fun r : ℝ => r * (maps.P v y - maps.P uk y)) hBeta
      calc
        0 ≤ (penaltyHeight y *
          min (max (-(maps.P uk y - d.psiExtension y)) 0 / epsilon) 1) *
            (maps.P v y - maps.P uk y) := hProduct
        _ = rho y * (maps.P v y - maps.P uk y) := hEq.symm
  have hReactionIntegrable : Integrable (fun y => rho y * maps.P (v - uk) y) μ := by
    have hrho : MemLp (rho : PParabolic.Space n × ℝ → ℝ) p.dual.q μ :=
      (Lp.memLp rho).mono_exponent le_top
    exact hrho.integrable_mul (Lp.memLp (maps.P (v - uk)))
  have hSignIntegral : 0 ≤ ∫ y, rho y * maps.P (v - uk) y ∂μ :=
    integral_nonneg_of_ae hReactionNonneg
  have hFluxPair := PParabolic.Analysis.Internal.fluxLpPairing_apply p xik
    (maps.G (v - uk))
  have hResidualEq : c30SelectedResidual d maps duk xik (v - uk) =
      ∫ y, rho y * maps.P (v - uk) y ∂μ := by
    change (∫ t, duk t ((v - uk).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (xik y) (maps.G (v - uk) y) ∂μ -
        ∫ y, d.q y * maps.P (v - uk) y ∂μ = _
    calc
      _ = (∫ t, duk t ((v - uk).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          PParabolic.Analysis.Internal.fluxLpPairing p xik (maps.G (v - uk)) -
          ∫ y, d.q y * maps.P (v - uk) y ∂μ :=
        congrArg (fun x : ℝ =>
          (∫ t, duk t ((v - uk).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) + x -
            ∫ y, d.q y * maps.P (v - uk) y ∂μ) hFluxPair.symm
      _ = ∫ y, rho y * maps.P (v - uk) y ∂μ := by
        linarith only [hSplit]
  rw [hResidualEq]
  exact hSignIntegral

private theorem c30_selected_residual_diagonal {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : CDataRegSolMaps d)
    (sections : CDataRegSolMapSections d maps) (lim : CDataRegSolC11Limits d)
    (ULimit : ℝ → d.H) (selected : CDataRegSolSelectedLimits d maps sections lim ULimit) :
    ∀ k : ℕ, c30SelectedResidual d maps lim.du lim.xi
        (lim.uSource (lim.subseq k) - lim.u) ≤
      c30SelectedResidual d maps (lim.duSource (lim.subseq k))
        (lim.xiSource (lim.subseq k)) (lim.uSource (lim.subseq k) - lim.u) := by
  intro k
  let μ := cDataProductMeasure d
  let uk := lim.uSource (lim.subseq k)
  let duk := lim.duSource (lim.subseq k)
  let xik := lim.xiSource (lim.subseq k)
  let z := uk - lim.u
  letI : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  letI : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  letI : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hTerminal := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_selected_terminal_pairing
    d maps sections lim ULimit selected k
  have hTime : (∫ t, lim.du t (z.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) ≤
      ∫ t, duk t (z.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    rw [hTerminal]
    exact le_add_of_nonneg_left
      (mul_nonneg (by norm_num) (sq_nonneg ‖lim.USource (lim.subseq k) d.T - ULimit d.T‖))
  have hFluxMono := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_source_flux_nonnegative
    d (fun j => maps.G (lim.uSource (lim.subseq j))) (maps.G lim.u)
    (fun j => lim.xiSource (lim.subseq j)) lim.xi
    (fun j => selected.source.source_flux (lim.subseq j))
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_selected_precontact_equation
      d maps sections lim ULimit selected).1
  have hGmap : maps.G z = maps.G uk - maps.G lim.u :=
    @ContinuousLinearMap.map_sub ℝ (inferInstance : Ring ℝ)
      ℝ (inferInstance : Ring ℝ) d.X
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXTopology d)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAdd d).toAddCommGroup
      (Lp (PParabolic.HilbertVec n) p.q μ)
      (inferInstance : TopologicalSpace (Lp (PParabolic.HilbertVec n) p.q μ))
      (inferInstance : AddCommGroup (Lp (PParabolic.HilbertVec n) p.q μ))
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyModule d)
      (inferInstance : Module ℝ (Lp (PParabolic.HilbertVec n) p.q μ))
      (RingHom.id ℝ) maps.G uk lim.u
  have hGrad : ∀ᵐ y ∂μ,
      maps.G z y = maps.G uk y - maps.G lim.u y := by
    filter_upwards [Lp.coeFn_sub (maps.G uk) (maps.G lim.u)] with y hy
    have hval : (maps.G z).val y = (maps.G uk - maps.G lim.u).val y :=
      congrArg (fun f : Lp (PParabolic.HilbertVec n) p.q μ => f.val y) hGmap
    exact hval.trans hy
  have hIntSeq : Integrable (fun y => inner ℝ (xik y) (maps.G z y)) μ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (Lp.memLp xik) (Lp.memLp (maps.G z))
  have hIntLim : Integrable (fun y => inner ℝ (lim.xi y) (maps.G z y)) μ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (Lp.memLp lim.xi) (Lp.memLp (maps.G z))
  have hFluxDiff :
      (∫ y, inner ℝ (xik y - lim.xi y) (maps.G uk y - maps.G lim.u y) ∂μ) =
        (∫ y, inner ℝ (xik y) (maps.G z y) ∂μ) -
          ∫ y, inner ℝ (lim.xi y) (maps.G z y) ∂μ := by
    calc
      _ = ∫ y, inner ℝ (xik y - lim.xi y) (maps.G z y) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hGrad] with y hy
        exact congrArg (fun w => inner ℝ (xik y - lim.xi y) w) hy.symm
      _ = ∫ y, (inner ℝ (xik y) (maps.G z y) -
          inner ℝ (lim.xi y) (maps.G z y)) ∂μ := by
        apply integral_congr_ae
        filter_upwards with y
        exact inner_sub_left _ _ _
      _ = _ := integral_sub hIntSeq hIntLim
  have hFlux : (∫ y, inner ℝ (lim.xi y) (maps.G z y) ∂μ) ≤
      ∫ y, inner ℝ (xik y) (maps.G z y) ∂μ := by
    have hnonneg := hFluxMono k
    rw [hFluxDiff] at hnonneg
    linarith
  change c30SelectedResidual d maps lim.du lim.xi z ≤
    c30SelectedResidual d maps duk xik z
  unfold c30SelectedResidual
  dsimp only [duk, xik, z] at hTime hFlux
  linarith

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_selected_direct_vi
    {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : CDataRegSolMaps d)
    (sections : CDataRegSolMapSections d maps) (lim : CDataRegSolC11Limits d)
    (ULimit : ℝ → d.H) (selected : CDataRegSolSelectedLimits d maps sections lim ULimit) :
    ∀ v : d.X, (∀ᵐ y ∂cDataProductMeasure d, d.psiExtension y ≤ maps.P v y) →
      0 ≤ c14RegSolVIResidual d maps.P maps.G lim.u lim.du v := by
  intro v hfeasible
  let z := v - lim.u
  letI : NormedAddCommGroup d.X :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAdd d
  letI : NormedSpace ℝ d.X :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXSpace d
  letI : Module ℝ d.X :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyModule d
  have hTend := c30_selected_residual_tendsto d maps sections lim ULimit selected
  have hFixed : Tendsto (fun k : ℕ => c30SelectedResidual d maps
      (lim.duSource (lim.subseq k)) (lim.xiSource (lim.subseq k)) z) atTop
      (𝓝 (c30SelectedResidual d maps lim.du lim.xi z)) := hTend.1 z
  have hZero : Tendsto (fun k : ℕ => c30SelectedResidual d maps lim.du lim.xi
      (lim.uSource (lim.subseq k) - lim.u)) atTop (𝓝 0) := hTend.2
  have hOrder : ∀ k : ℕ,
      c30SelectedResidual d maps lim.du lim.xi (lim.uSource (lim.subseq k) - lim.u) ≤
        c30SelectedResidual d maps (lim.duSource (lim.subseq k))
          (lim.xiSource (lim.subseq k)) (lim.uSource (lim.subseq k) - lim.u) := by
    intro k
    exact c30_selected_residual_diagonal d maps sections lim ULimit selected k
  have hLimitNonneg : 0 ≤ c30SelectedResidual d maps lim.du lim.xi z := by
    apply le_of_tendsto_of_tendsto hZero hFixed
    filter_upwards with k
    have hPen := c30_selected_penalized_vi d maps sections lim ULimit selected k v hfeasible
    obtain ⟨Ak, hAk⟩ := c30_selected_residual_exists_clm d maps
      (lim.duSource (lim.subseq k)) (lim.xiSource (lim.subseq k))
    have hMapSubk (x y : d.X) : Ak (x-y) = Ak x-Ak y :=
      @ContinuousLinearMap.map_sub ℝ (inferInstance : Ring ℝ)
        ℝ (inferInstance : Ring ℝ) d.X
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXTopology d)
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAdd d).toAddCommGroup
        ℝ inferInstance (inferInstance : AddCommGroup ℝ)
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyModule d)
        (inferInstance : Module ℝ ℝ) (RingHom.id ℝ) Ak x y
    have hSplit : c30SelectedResidual d maps (lim.duSource (lim.subseq k))
          (lim.xiSource (lim.subseq k)) (v - lim.uSource (lim.subseq k)) +
        c30SelectedResidual d maps (lim.duSource (lim.subseq k))
          (lim.xiSource (lim.subseq k)) (lim.uSource (lim.subseq k) - lim.u) =
        c30SelectedResidual d maps (lim.duSource (lim.subseq k))
          (lim.xiSource (lim.subseq k)) z := by
      calc
        _ = Ak (v - lim.uSource (lim.subseq k)) +
            Ak (lim.uSource (lim.subseq k) - lim.u) :=
          congrArg₂ (fun a b : ℝ => a + b)
            (hAk (v - lim.uSource (lim.subseq k))).symm
            (hAk (lim.uSource (lim.subseq k) - lim.u)).symm
        _ = Ak (v - lim.u) := by
          calc
            _ = (Ak v - Ak (lim.uSource (lim.subseq k))) +
                (Ak (lim.uSource (lim.subseq k)) - Ak lim.u) :=
              congrArg₂ (fun a b : ℝ => a + b)
                (hMapSubk v (lim.uSource (lim.subseq k)))
                (hMapSubk (lim.uSource (lim.subseq k)) lim.u)
            _ = Ak v - Ak lim.u := by ring
            _ = _ := (hMapSubk v lim.u).symm
        _ = _ := hAk z
    have hDiag := hOrder k
    linarith
  have hXi := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_selected_precontact_equation
    d maps sections lim ULimit selected).1
  have hFluxEq : (∫ y, inner ℝ (lim.xi y) (maps.G z y) ∂cDataProductMeasure d) =
      ∫ y, inner ℝ
        (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G lim.u y))
        (maps.G z y) ∂cDataProductMeasure d := by
    apply integral_congr_ae
    filter_upwards [hXi] with y hy
    exact congrArg (fun ξ => inner ℝ ξ (maps.G z y)) hy
  have hResidual : c14RegSolVIResidual d maps.P maps.G lim.u lim.du v =
      c30SelectedResidual d maps lim.du lim.xi z := by
    unfold c14RegSolVIResidual c30SelectedResidual
    exact congrArg (fun a : ℝ =>
      (∫ t, lim.du t (z.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) + a -
        ∫ y, d.q y * maps.P z y ∂cDataProductMeasure d) hFluxEq.symm
  rw [hResidual]
  exact hLimitNonneg

end Wiener.Resolutivity.Obstacle
end
