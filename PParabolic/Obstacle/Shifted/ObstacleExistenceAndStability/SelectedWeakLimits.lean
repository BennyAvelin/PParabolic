/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.CanonicalSections
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolSelected
import PParabolic.Obstacle.Shifted.CappedPenaltyEvolution
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.WeakLimitComposition
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Wiener
open scoped ENNReal Topology
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30C11AdapterModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d).toModule

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30DedicatedDualModuleC30C11Adapter {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.XStar :=
  @NormedSpace.toModule ℝ d.XStar (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11XStarNormedAddCommGroup d).toSeminormedAddCommGroup
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11XStarNormedSpace d)

/-- The selected limits for the fixed joint value and gradient maps. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_c11_selected_limits {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℕ → ℝ) (he : ∀ j, 0 < epsilon j) (he0 : Tendsto epsilon atTop (𝓝 0))
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (R : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (hR : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualLpFacts d R)
    (hXi : ∀ j, xi j =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y =>
      PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d (u j) y))
    (hMu : ∀ j, mu j =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y =>
      -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon j) (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0)
        y (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d (u j) y - d.psiExtension y))
    (hC7 : ∀ j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d (epsilon j) (u j) (du j) (U j)) :
    ∃ lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d, ∃ ULimit : ℝ → d.H,
      ∃ selected : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolSelectedLimits d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_c11_canonical_maps d)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_c11_canonical_sections d) lim ULimit,
        selected.source.epsilon = epsilon ∧ lim.uSource = u ∧ lim.duSource = du ∧
        lim.muSource = mu ∧ lim.xiSource = xi ∧ lim.USource = U := by
  have h := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent d epsilon he he0 u du U xi mu R hR hXi hMu hC7
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDConclusion at h
  obtain ⟨_hP, _hG, ul, dul, xil, mul, sigma, hsigma, hu, hdu, hxi, hmu,
    UL, hc, hz, ha, ht, hd, ho, hb, hEq⟩ := h
  have hC7expanded := hC7
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data at hC7expanded
  let Uc : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T :=
    ⟨fun t => UL t.val, continuousOn_iff_continuous_domRestrict.mp hc⟩
  let Usc (j : ℕ) : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T :=
    ⟨fun t => U j t.val,
      continuousOn_iff_continuous_domRestrict.mp (hC7expanded j).1⟩
  let lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d := {
    subseq := sigma
    uSource := u
    uSeq := fun k => u (sigma k)
    u := ul
    duSource := du
    duSeq := fun k => du (sigma k)
    du := dul
    xiSource := xi
    xiSeq := fun k => xi (sigma k)
    xi := xil
    muSource := mu
    muSeq := fun k => mu (sigma k)
    mu := mul
    USource := U
    USeq := fun k => Usc (sigma k)
    U := Uc
    selected_u := fun _ => rfl
    selected_du := fun _ => rfl
    selected_xi := fun _ => Filter.Eventually.of_forall (fun _ => rfl)
    selected_mu := fun _ => rfl
    selected_path := fun _ _ => rfl }
  let hSource : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC7SourceData d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_c11_canonical_maps d) lim := by
    refine ⟨epsilon, he, he0, hXi, ?_, hMu⟩
    intro j
    exact hC7expanded j
  have hBody : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolSelectedC11Body d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_c11_canonical_maps d) lim UL :=
    ⟨hsigma, hu, hdu, hxi, hmu, hc, hz, ha, ht, hd, ho, hb, hEq⟩
  let selected := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRegSolSelectedLimits_of_C11_body d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_c11_canonical_maps d)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_c11_canonical_sections d) lim UL hSource (fun _ => rfl) hBody
  exact ⟨lim, UL, selected, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Wiener.Resolutivity.Obstacle
end
