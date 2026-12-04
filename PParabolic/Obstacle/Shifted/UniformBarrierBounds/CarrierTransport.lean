/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.PairPredicates
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.CarrierSupport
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28TransportXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

/-- Equality of the two value-map fields. -/
private theorem c28_maps_ext {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (m1 m2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (hP : m1.P = m2.P) (hG : m1.G = m2.G) :
    m1 = m2 := by
  cases m1
  cases m2
  cases hP
  cases hG
  rfl

private theorem c28_value_map_ext {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P1 P2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d) (h : ∀ u, P1 u = P2 u) : P1 = P2 :=
  DFunLike.ext P1 P2 h

private theorem c28_gradient_map_ext {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G1 G2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d) (h : ∀ u, G1 u = G2 u) : G1 = G2 :=
  DFunLike.ext G1 G2 h

private theorem c28_carrier_witness_with_maps {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (m : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (hm : m = z.base.maps) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d m z.base.objects.w z.base.objects.derivative
      z.c14.reaction (fun t => if ht : t ∈ Set.Icc 0 d.T then
        z.base.objects.U ⟨t, ht.1, ht.2⟩ else 0) := by
  exact Eq.mp (congrArg (fun maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d =>
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d maps z.base.objects.w z.base.objects.derivative
      z.c14.reaction (fun t => if ht : t ∈ Set.Icc 0 d.T then
        z.base.objects.U ⟨t, ht.1, ht.2⟩ else 0)) hm.symm)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_c14_witness_of_carrier d z)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_carrier_vi_with_maps {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d) (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d)
    (hP : P = z.base.maps.P) (hG : G = z.base.maps.G)
    (v : d.X) (hv : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P v y) :
    0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d P G z.base.objects.w z.base.objects.derivative v := by
  cases hP
  cases hG
  exact z.c15.variational.holds v hv

private theorem c28_second_pair_mk {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (psi2 : PParabolic.Space n × ℝ → ℝ)
    (hs : ContDiff ℝ (⊤ : ℕ∞) psi2) (hc : HasCompactSupport psi2)
    (hsp : tsupport psi2 ⊆ d.Q) (hn : ∀ y ∈ d.Q, psi2 y ≤ 0)
    (P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d) (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d)
    (w : d.X) (du : d.XStar) (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (U : ℝ → d.H)
    (h : let d2 : PParabolic.ShiftedObstacleData n p := { d with
      psiExtension := psi2
      psiExtension_smooth := hs
      psiExtension_compact := hc
      psiExtension_support := hsp
      psi_nonpos := hn }
      let P2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d2 := P
      let G2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d2 := G
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d2 {P := P2, G := G2} w du mu U) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18C14SecondObstaclePair d psi2 hs hc hsp hn P G w du mu := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18C14SecondObstaclePair
  exact ⟨U, h⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_second_residual_eq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (psi2 : PParabolic.Space n × ℝ → ℝ)
    (hs : ContDiff ℝ (⊤ : ℕ∞) psi2) (hc : HasCompactSupport psi2)
    (hsp : tsupport psi2 ⊆ d.Q) (hn : ∀ y ∈ d.Q, psi2 y ≤ 0)
    (P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d) (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d)
    (w : d.X) (du : d.XStar) (v : d.X) :
    (let d2 : PParabolic.ShiftedObstacleData n p := { d with
      psiExtension := psi2
      psiExtension_smooth := hs
      psiExtension_compact := hc
      psiExtension_support := hsp
      psi_nonpos := hn }
      let P2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d2 := P
      let G2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d2 := G
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d2 P2 G2 w du v) =
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d P G w du v := rfl


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_vi_display {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d) (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d)
    (w : d.X) (du : d.XStar) (v : d.X)
    (h : 0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d P G w du v) :
    (∫ s, du s ((v-w).val s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w y))
        (G (v-w) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≥
      ∫ y, d.q y * P (v-w) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d :=
  sub_nonneg.mp h

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_obstacle_value_map_eq {n : ℕ} {p : PParabolic.Exponent}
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
    let d2 : PParabolic.ShiftedObstacleData n p := { d with
      psiExtension := psi2
      psiExtension_smooth := hs
      psiExtension_compact := hc
      psiExtension_support := hsp
      psi_nonpos := hn }
    let M : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d2 := z1.base.maps.P
    M = z2.base.maps.P := by
  let d2 : PParabolic.ShiftedObstacleData n p := { d with
    psiExtension := psi2
    psiExtension_smooth := hs
    psiExtension_compact := hc
    psiExtension_support := hsp
    psi_nonpos := hn }
  let M : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d2 := z1.base.maps.P
  exact Wiener.Resolutivity.Obstacle.c28_value_map_ext d2 M z2.base.maps.P (fun u =>
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_regsol_value_maps_agree d psi2 hs hc hsp hn z1 z2 u)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_obstacle_gradient_map_eq {n : ℕ} {p : PParabolic.Exponent}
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
    let d2 : PParabolic.ShiftedObstacleData n p := { d with
      psiExtension := psi2
      psiExtension_smooth := hs
      psiExtension_compact := hc
      psiExtension_support := hsp
      psi_nonpos := hn }
    let M : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d2 := z1.base.maps.G
    M = z2.base.maps.G := by
  let d2 : PParabolic.ShiftedObstacleData n p := { d with
    psiExtension := psi2
    psiExtension_smooth := hs
    psiExtension_compact := hc
    psiExtension_support := hsp
    psi_nonpos := hn }
  let M : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d2 := z1.base.maps.G
  exact Wiener.Resolutivity.Obstacle.c28_gradient_map_ext d2 M z2.base.maps.G (fun u =>
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_regsol_gradient_maps_agree d psi2 hs hc hsp hn z1 z2 u)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_second_pair_of_carriers {n : ℕ} {p : PParabolic.Exponent}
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
    let mu2 : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := z2.c14.reaction
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18C14SecondObstaclePair d psi2 hs hc hsp hn z1.base.maps.P z1.base.maps.G
      w2 du2 mu2 := by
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
  have hP2 : P2 = z2.base.maps.P :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_obstacle_value_map_eq d psi2 hs hc hsp hn z1 z2
  have hG2 : G2 = z2.base.maps.G :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_obstacle_gradient_map_eq d psi2 hs hc hsp hn z1 z2
  have hm2 : ({P := P2, G := G2} : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d2) = z2.base.maps :=
    Wiener.Resolutivity.Obstacle.c28_maps_ext d2 {P := P2, G := G2} z2.base.maps hP2 hG2
  let w2 : d.X := z2.base.objects.w
  let du2 : d.XStar := z2.base.objects.derivative
  let mu2 : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := z2.c14.reaction
  let U2 : ℝ → d.H := fun t => if ht : t ∈ Set.Icc 0 d.T then
    z2.base.objects.U ⟨t, ht.1, ht.2⟩ else 0
  have hw2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d2 {P := P2, G := G2} w2 du2 mu2 U2 :=
    Wiener.Resolutivity.Obstacle.c28_carrier_witness_with_maps d2 z2 {P := P2, G := G2} hm2
  exact Wiener.Resolutivity.Obstacle.c28_second_pair_mk d psi2 hs hc hsp hn P G w2 du2 mu2 U2 hw2

end Wiener.Resolutivity.Obstacle
end
