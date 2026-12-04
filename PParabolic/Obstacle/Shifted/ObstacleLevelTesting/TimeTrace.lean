/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
import PParabolic.Analysis.PositivePartEnergy
import PParabolic.FunctionSpaces.ParabolicSobolev.SourceGraph
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

private theorem traceSection {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)] (k : ℝ)
    (z v : PParabolic.MixedGraph p hD)
    (hv : (v.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max (z.val.snd x - k) 0)) :
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v = Lp.posPart
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z - PParabolic.Analysis.Internal.Analysis.constantThreshold (μ := PParabolic.FunctionSpaces.spatialMeasure D) k) := by
  apply Lp.ext
  let c : PParabolic.FunctionSpaces.ValueLp D := PParabolic.Analysis.Internal.Analysis.constantThreshold k
  have hprop := v.property
  have hp := Lp.coeFn_posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z - c)
  have hs := Lp.coeFn_sub (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) c
  have hc : (c : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => k) :=
    PParabolic.Analysis.Internal.Analysis.coeFn_constantThreshold (μ := PParabolic.FunctionSpaces.spatialMeasure D) k
  filter_upwards [hv,hprop,hp,hs,hc] with x hx hxp hpx hsx hcx
  change v.val.snd x = (Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z - c)) x
  calc
    _ = v.val.fst.val.fst x := hxp.symm
    _ = max (z.val.snd x - k) 0 := hx
    _ = max ((PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z - c) x) 0 := by rw [hsx]; simp only [Pi.sub_apply, hcx]; rfl
    _ = (Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z - c)) x := hpx.symm
private theorem traceAssemble {α A B : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : α → A) (h j : α → B) (F : A → B)
    (h1 : ∀ᵐ x ∂μ, h x = F (f x))
    (h2 : ∀ᵐ x ∂μ, f x = g x)
    (h3 : ∀ᵐ x ∂μ, j x = F (g x)) :
    ∀ᵐ x ∂μ, h x = j x := by
  filter_upwards [h1,h2,h3] with x hx hy hz
  rw [hx,hy,hz]
/-- A continuous representative of the level test with zero initial trace. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_level_continuous_trace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (z v : d.X) (k : ℝ) (hk : 0 ≤ k) (Z : ℝ → d.H)
    (hZ : ContinuousOn Z (Icc 0 d.T)) (hZ0 : Z 0 = 0)
    (hZae : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      Z t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T z t)
    (hv : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (v.val t).val.fst.val.fst x = max ((z.val t).val.snd x - k) 0) :
    ∃ V : ℝ → d.H, ContinuousOn V (Icc 0 d.T) ∧ V 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        V t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T v t) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) := isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let c : PParabolic.FunctionSpaces.ValueLp d.D := PParabolic.Analysis.Internal.Analysis.constantThreshold (μ := μ) k
  let V : ℝ → d.H := fun t => Lp.posPart (Z t - c)
  have hcont : ContinuousOn V (Icc 0 d.T) :=
    Lp.continuous_posPart.comp_continuousOn (hZ.sub continuousOn_const)
  have h0 : V 0 = 0 := by
    change Lp.posPart (Z 0 - c) = 0
    rw [hZ0]
    apply (PParabolic.Analysis.Internal.Analysis.positivePart_sub_eq_zero_iff _ _).2
    have hc := PParabolic.Analysis.Internal.Analysis.coeFn_constantThreshold (μ := μ) k
    have hz := Lp.coeFn_zero ℝ 2 μ
    filter_upwards [hc,hz] with x hcx hzx
    change (0 : PParabolic.FunctionSpaces.ValueLp d.D) x ≤ c x
    rw [hzx,hcx]
    exact hk
  have hvsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v.val t) =
        Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z.val t) - c) :=
    hv.mono (fun t ht => Wiener.Resolutivity.Obstacle.traceSection p hD k (z.val t) (v.val t) ht)
  have hzsec := PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p hD d.T z
  have hvtime := PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p hD d.T v
  have hZeq : Z =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T z : ℝ → d.H) := hZae
  have hpath : (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T v : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] V := by
    apply @Wiener.Resolutivity.Obstacle.traceAssemble ℝ d.H d.H _ (PParabolic.FunctionSpaces.timeMeasure d.T)
      (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z.val t)) Z
      (fun t => PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T v t) V
      (fun a => Lp.posPart (a - c))
    · exact (Filter.EventuallyEq.trans hvtime hvsec)
    · exact (Filter.EventuallyEq.trans hzsec.symm hZeq.symm)
    · exact Filter.Eventually.of_forall (fun _ => rfl)
  exact ⟨V,hcont,h0,hpath.symm⟩
end Wiener.Resolutivity.Obstacle
end
