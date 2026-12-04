/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.CarrierSupport
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.CarrierTransport
import PParabolic.Obstacle.Shifted.OrderedObstacleComparison
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory
open scoped ENNReal Topology
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28ComparisonXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

private theorem c28_second_vi_of_carriers {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (psi2 : PParabolic.Space n × ℝ → ℝ)
    (hs : ContDiff ℝ (⊤ : ℕ∞) psi2) (hc : HasCompactSupport psi2)
    (hsp : tsupport psi2 ⊆ d.Q) (hn : ∀ y ∈ d.Q, psi2 y ≤ 0)
    (z1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (z2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol
      ({ d with
        psiExtension := psi2
        psiExtension_smooth := hs
        psiExtension_compact := hc
        psiExtension_support := hsp
        psi_nonpos := hn } : PParabolic.ShiftedObstacleData n p))
 :
    let w2 : d.X := z2.base.objects.w
    let du2 : d.XStar := z2.base.objects.derivative
    ∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, psi2 y ≤ z1.base.maps.P v y) →
      0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d z1.base.maps.P z1.base.maps.G w2 du2 v := by
  let d2 : PParabolic.ShiftedObstacleData n p := { d with
    psiExtension := psi2
    psiExtension_smooth := hs
    psiExtension_compact := hc
    psiExtension_support := hsp
    psi_nonpos := hn }
  let P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d := z1.base.maps.P
  let G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d := z1.base.maps.G
  let P2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d2 := P
  let G2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d2 := G
  have hP2 : P2 = z2.base.maps.P := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_obstacle_value_map_eq d psi2
    hs hc hsp hn z1 z2
  have hG2 : G2 = z2.base.maps.G := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_obstacle_gradient_map_eq d psi2
    hs hc hsp hn z1 z2
  let w2 : d.X := z2.base.objects.w
  let du2 : d.XStar := z2.base.objects.derivative
  change ∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, psi2 y ≤ P v y) →
    0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d P G w2 du2 v
  intro v hv
  have h2 : 0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d2 P2 G2 w2 du2 v :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_carrier_vi_with_maps d2 z2 P2 G2 hP2 hG2 v hv
  have heq := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_second_residual_eq d psi2 hs hc
    hsp hn P G w2 du2 v
  exact h2.trans heq.le

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_regsol_C18_order {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (psi2 : PParabolic.Space n × ℝ → ℝ)
    (hs : ContDiff ℝ (⊤ : ℕ∞) psi2) (hc : HasCompactSupport psi2)
    (hsp : tsupport psi2 ⊆ d.Q) (hn : ∀ y ∈ d.Q, psi2 y ≤ 0)
    (z1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (z2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol
      ({ d with
        psiExtension := psi2
        psiExtension_smooth := hs
        psiExtension_compact := hc
        psiExtension_support := hsp
        psi_nonpos := hn } : PParabolic.ShiftedObstacleData n p))
    (horder : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ psi2 y) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      z1.base.maps.P z1.base.objects.w y ≤ z2.base.maps.P z2.base.objects.w y := by
  let P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d := z1.base.maps.P
  let G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d := z1.base.maps.G
  let w2 : d.X := z2.base.objects.w
  let du2 : d.XStar := z2.base.objects.derivative
  let mu2 : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := z2.c14.reaction
  have hsecond : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18C14SecondObstaclePair d psi2 hs hc
      hsp hn P G w2 du2 mu2 :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_second_pair_of_carriers d psi2 hs hc
      hsp hn z1 z2
  have hfirst : ∃ U : ℝ → d.H,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d {P := P, G := G} z1.base.objects.w
        z1.base.objects.derivative z1.c14.reaction U :=
    ⟨_, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_c14_witness_of_carrier d z1⟩
  have hVI1 := fun (v : d.X)
      (hv : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P v y) =>
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_vi_display d P G z1.base.objects.w z1.base.objects.derivative v
      (z1.c15.variational.holds v hv)
  have hVI2 := fun (v : d.X)
      (hv : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, psi2 y ≤ P v y) =>
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_vi_display d P G w2 du2 v
      (Wiener.Resolutivity.Obstacle.c28_second_vi_of_carriers d psi2 hs hc
        hsp hn z1 z2 v hv)
  have hcmp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_ordered_obstacles_comparison d psi2 hs hc
    hsp hn P G z1.base.map_sections.value_sections.holds
    z1.base.map_sections.gradient_sections.holds z1.base.objects.w w2
    z1.base.objects.derivative du2 z1.c14.reaction mu2 hfirst hsecond hVI1 hVI2 horder
  have hpw : P w2 = z2.base.maps.P w2 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_regsol_value_maps_agree d psi2
    hs hc hsp hn z1 z2 w2
  filter_upwards [hcmp, Lp.ext_iff.mp hpw] with y hy heq
  exact hy.trans heq.le

end Wiener.Resolutivity.Obstacle
end
