/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RemovingRegularization.GraphFamilyLimit
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
local notation "C24Parameter" => {δ : NNReal // 0 < δ ∧ δ ≤ 1}
local notation "C24Limit" => Filter.comap (Subtype.val : C24Parameter → NNReal)
  (nhdsWithin 0 (Set.Ioi (0 : NNReal)))

/-- Remove regularization for the given canonical solution family. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24_removing_regularization {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hp : p.val ≤ 2)
    (z : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ)) :
    (∃! lim : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T ×
        Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      ∀ δseq : ℕ → C24Parameter,
        Tendsto (fun k => (δseq k).val) atTop (𝓝 (0 : NNReal)) →
        Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z (δseq k)) atTop (𝓝 lim.1) ∧
        Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z (δseq k)) atTop (𝓝 lim.2)) ∧
    ∀ lim : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T ×
        Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      (∀ δseq : ℕ → C24Parameter,
        Tendsto (fun k => (δseq k).val) atTop (𝓝 (0 : NNReal)) →
        Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z (δseq k)) atTop (𝓝 lim.1) ∧
        Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z (δseq k)) atTop (𝓝 lim.2)) →
      Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z) C24Limit (𝓝 lim.1) ∧
      Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z) C24Limit (𝓝 lim.2) ∧
      ∃ w : d.X,
        Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z) C24Limit (𝓝 w) ∧
        (((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d w : Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T)) : ℝ → d.H) =ᵐ[
          PParabolic.FunctionSpaces.timeMeasure d.T] (fun t => if ht : t ∈ Set.Ioo 0 d.T then
            lim.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0)) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
          lim.2 (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ ht : t ∈ Set.Ioo 0 d.T,
          ∃ v : PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius),
            (v.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
              (lim.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) : PParabolic.Space n → ℝ)) ∧
        Cauchy (Filter.map (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyValue d hp z) C24Limit) ∧
        ∀ δseq : ℕ → C24Parameter,
          Tendsto (fun k => (δseq k).val) atTop (𝓝 (0 : NNReal)) →
          Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyX d hp z (δseq k)) atTop (𝓝 w) := by
  have h := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24_carrier_family_step2 d hp z).2.2.2
  let lim := Classical.choose h
  have hlim := Classical.choose_spec h
  have hPath := hlim.1
  have hGrad := hlim.2.1
  have hseq := hlim.2.2.1
  have hGraph := hlim.2.2.2.1
  have hunique := hlim.2.2.2.2
  refine ⟨⟨lim, hseq, hunique⟩, ?_⟩
  intro other hother
  have heq : other = lim := hunique other hother
  subst other
  exact ⟨hPath, hGrad, hGraph.exists⟩

end Wiener.Resolutivity.Obstacle
end
