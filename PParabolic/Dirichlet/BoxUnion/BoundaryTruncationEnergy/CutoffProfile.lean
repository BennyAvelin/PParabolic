/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
import PParabolic.FunctionSpaces.Sobolev.Restriction.ZeroExtension
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The fixed cutoff profile is identified with the original solution and its original gradient. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_cutoff_global_profile_original {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] U.interior)
    (uraw : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (huident : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      uraw (x,t.val) = (u t).val.snd x + F.toFun (x,t.val))
    (hGident : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      ∀ i : Fin n, G (x,t.val) i = (u t).val.fst.val.snd x i +
        fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a b → F.toFun z ≤ k)
    (χ : PParabolic.Space n × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ N) :
    ∃ Z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p (isOpen_univ : IsOpen (univ : Set (PParabolic.Space n))),
      MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        ((Z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume] D.indicator (fun x =>
          χ (x,t.val) * max (uraw (x,t.val)-k) 0)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ i : Fin n,
        (fun x => (Z t).val.snd x i) =ᵐ[volume] D.indicator (fun x =>
          χ (x,t.val) * (if k < uraw (x,t.val) then G (x,t.val) i else 0) +
          max (uraw (x,t.val)-k) 0 * fderiv ℝ (fun y => χ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))) := by
  obtain ⟨Z,hZ,hZv,hZg,_C,_hC,_hbound⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_cutoff_global_energy_and_bound hn hD hDb hab p F u hu U hUrep N hN k horder χ hχ hcχ hsχ
  refine ⟨Z,hZ,?_,?_⟩
  · filter_upwards [hZv, huident] with t hval hu'
    have he : (fun x => χ (x,t.val) * max ((u t).val.snd x + F.toFun (x,t.val)-k) 0)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => χ (x,t.val) * max (uraw (x,t.val)-k) 0 := by
      filter_upwards [hu'] with x hx
      rw [hx]
    have hi := PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae
      (D := (univ : Set (PParabolic.Space n))) (hoU := hD) he
    exact hval.trans (by simpa only [PParabolic.FunctionSpaces.spatialMeasure, Measure.restrict_univ] using hi)
  · filter_upwards [hZg, huident, hGident] with t hgrad hu' hG'
    intro i
    have he : (fun x => χ (x,t.val) * (if k < (u t).val.snd x + F.toFun (x,t.val) then
        (u t).val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0) +
        max ((u t).val.snd x + F.toFun (x,t.val)-k) 0 * fderiv ℝ (fun y => χ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => χ (x,t.val) * (if k < uraw (x,t.val) then G (x,t.val) i else 0) +
          max (uraw (x,t.val)-k) 0 * fderiv ℝ (fun y => χ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
      filter_upwards [hu', hG'] with x hx hg
      rw [hx, hg i]
    have hi := PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae
      (D := (univ : Set (PParabolic.Space n))) (hoU := hD) he
    exact (hgrad i).trans (by simpa only [PParabolic.FunctionSpaces.spatialMeasure, Measure.restrict_univ] using hi)
end Wiener.Resolutivity.Dirichlet
