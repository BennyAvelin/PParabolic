/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Capacity.API.ParabolicCapacity
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.ObstacleDatum
public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.HasZeroReferenceValues
public import PParabolic.Equation.Weak.CarrierAdapters
public import PParabolic.Obstacle.Reduction.ContinuousEnvelope
public import PParabolic.Obstacle.Reduction.GlobalZeroTraceProfile
public import PParabolic.Obstacle.Reduction.InitialZeroStrip
public import PParabolic.Obstacle.Reduction.OffSupportReplacement

/-! A single real representative realizes the weak and comparison properties, bounds, zero data,
and off-support equation of the reference balayage. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open PParabolic.GeneralReference
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace PParabolic.Internal.TierC

private theorem c_balayage_superparabolic_congr_on {n : ℕ} {p : Exponent}
    {U : Set (Space n × ℝ)} {v w : Space n × ℝ → EReal}
    (hv : IsSuperparabolic p U v) (he : EqOn v w U) :
    IsSuperparabolic p U w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he hy
  · intro z hz
    rw [← he hz]
    exact hv.2.1 z hz
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfinite⟩
    exact ⟨hz, he hz ▸ hfinite⟩
  · intro a b s t hab hst hbox h hcont hpara hbd z hz
    rw [← he (hbox (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hbox h hcont hpara ?_ z hz
    intro y hy
    rw [he (hbox (Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box
      a b s t hst hy))]
    exact hbd y hy

private theorem c_balayage_weakSolution_congr_on {n : ℕ} (p : Exponent)
    (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (f g : Space n × ℝ → ℝ) (hf : IsWeakSolution p U f)
    (hfg : ∀ z ∈ U, f z = g z) : IsWeakSolution p U g := by
  rcases hf with ⟨hloc, G, hG, heq⟩
  have hAE : f =ᵐ[volume.restrict U] g := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact hfg z hz
  have hfull (D : Set (Space n)) (hD : IsOpen D) (a b : ℝ) (hab : a < b)
      (hc : IsCompact (closure (spaceTimeCylinder D a b)))
      (hs : closure (spaceTimeCylinder D a b) ⊆ U) :
      Equation.LocalEnergy.Weak.HasEnergyOn p D a b g G := by
    apply (Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      (h := hG.2 D hD a b hab hc hs) _ EventuallyEq.rfl)
    have hμ : Equation.LocalEnergy.Weak.cylinderMeasure D a b =
        (volume : Measure (Space n × ℝ)).restrict (spaceTimeCylinder D a b) := by
      change (volume.restrict D).prod (volume.restrict (Ioo a b)) =
        (volume : Measure (Space n × ℝ)).restrict (D ×ˢ Ioo a b)
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [hμ]
    filter_upwards [ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)] with z hz
    exact hfg z (hs (subset_closure hz))
  refine ⟨⟨hloc.1.congr hAE, ?_⟩, G, ⟨hG.1, hfull⟩, ?_⟩
  · intro D hD a b hab hc hs
    obtain ⟨z, hz, hshare⟩ :=
      (Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile
        (h := hfull D hD a b hab hc hs) hD
        (Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder hab hc))
    exact ⟨z, hz, hshare.mono (fun _ h => h.1)⟩
  · intro φ
    have hEq : Equation.LocalEnergy.Weak.weakIntegrand p f G φ.val =ᵐ[volume.restrict U]
        Equation.LocalEnergy.Weak.weakIntegrand p g G φ.val := by
      filter_upwards [hAE] with y hy
      simp only [Equation.LocalEnergy.Weak.weakIntegrand, hy]
    rw [← integral_congr_ae hEq]
    exact heq φ

private theorem c_balayage_pParabolic_congr_on {n : ℕ} (p : Exponent)
    (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (f g : Space n × ℝ → ℝ) (hf : IsPParabolic p U f)
    (hfg : ∀ z ∈ U, f z = g z) : IsPParabolic p U g := by
  refine ⟨hf.1.congr (fun z hz => (hfg z hz).symm),
    c_balayage_weakSolution_congr_on p U hU f g hf.2 hfg⟩

/-- In dimension at least two and the Wiener exponent range, the real representative of the
reference balayage is a nonnegative superparabolic function and weak supersolution, inherits the
obstacle's upper bounds, has zero reference values and an initial zero strip, and is parabolic
away from the support. -/
theorem balayage_properties {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : ReferenceDomain n) (b : ℝ)
    (ψ : ObstacleDatum D b) :
    ∃ u : Space n × ℝ → ℝ,
      (∀ z : continuation D b, (u z.val : EReal) = GeneralReference.balayage p D b ψ z) ∧
      IsSuperparabolic p (continuation D b) (fun z => (u z : EReal)) ∧
      IsWeakSupersolution p (continuation D b) u ∧
      (∀ z ∈ continuation D b, 0 ≤ u z) ∧
      (∀ a : ℝ, (∀ z, ψ.function z ≤ a) → ∀ z ∈ continuation D b, u z ≤ a) ∧
      HasZeroReferenceValues p D b u ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ spaceTimeCylinder D.carrier b (b+ε), u z = 0) ∧
      IsPParabolic p (continuation D b \ tsupport ψ.function) u := by
  classical
  let U : Set (Space n × ℝ) := continuation D b
  obtain ⟨u₀, hu₀, hsuper₀, hweak₀, hnonneg₀, hbound₀⟩ :=
    PParabolic.GeneralReference.exists_bounded_weakSupersolution_eq_balayage hn p hp D b ψ
  obtain ⟨u, hu, hzero⟩ :=
    PParabolic.GeneralReference.obstacle_global_zero_profile hn p hp D b ψ
  obtain ⟨u₁, hu₁, _, _, _, _, ⟨ε, a, V₀, hε, _, _, _, _, hstrip₁⟩⟩ :=
    PParabolic.GeneralReference.obstacle_initial_strip hn p hp D b ψ
  have hEq₀ (z : U) : u₀ z.val = u z.val := by
    apply EReal.coe_injective
    exact (hu₀ z).trans (hu z).symm
  have hEq₁ (z : U) : u₁ z.val = u z.val := by
    apply EReal.coe_injective
    exact (hu₁ z).trans (hu z).symm
  have hUopen : IsOpen U := by
    change IsOpen (D.carrier ×ˢ Ioi b)
    exact D.geometry.1.prod isOpen_Ioi
  have hAE : u₀ =ᵐ[volume.restrict U] u := by
    filter_upwards [ae_restrict_mem hUopen.measurableSet] with z hz
    exact hEq₀ ⟨z, hz⟩
  have hweak : IsWeakSupersolution p U u :=
    IsWeakSupersolution.congr_ae_open p U hUopen u₀ u hweak₀ hAE
  have hsuper : IsSuperparabolic p U (fun z => (u z : EReal)) := by
    apply c_balayage_superparabolic_congr_on hsuper₀
    intro z hz
    exact congrArg (fun r : ℝ => (r : EReal)) (hEq₀ ⟨z, hz⟩)
  have hnonneg : ∀ z ∈ U, 0 ≤ u z := by
    intro z hz
    rw [← hEq₀ ⟨z, hz⟩]
    exact hnonneg₀ ⟨z, hz⟩
  have hbound (a : ℝ) (ha : ∀ z, ψ.function z ≤ a) (z : Space n × ℝ)
      (hz : z ∈ continuation D b) : u z ≤ a := by
    rw [← hEq₀ ⟨z, hz⟩]
    exact hbound₀ a ha ⟨z, hz⟩
  have hstrip : ∀ z ∈ spaceTimeCylinder D.carrier b (b + ε), u z = 0 := by
    intro z hz
    have hz' : z.1 ∈ D.carrier ∧ z.2 ∈ Ioo b (b + ε) := by
      simpa [spaceTimeCylinder] using hz
    have hzU : (z : Space n × ℝ) ∈ U := by
      change z.1 ∈ D.carrier ∧ b < z.2
      exact ⟨hz'.1, hz'.2.1⟩
    calc
      u z = u₁ z := (hEq₁ ⟨z, hzU⟩).symm
      _ = 0 := hstrip₁ z hz
  let V : Set (Space n × ℝ) := U \ tsupport ψ.function
  let uCan : Space n × ℝ → ℝ := fun z =>
    if hz : z ∈ U then (GeneralReference.balayage p D b ψ ⟨z, hz⟩).toReal else 0
  have hPCan : IsPParabolic p V uCan := by
    simpa only [V, U, uCan] using
      (PParabolic.GeneralReference.isPParabolic_balayage_off_support hn p hp D b ψ)
  have huCan (z : Space n × ℝ) (hz : z ∈ V) : uCan z = u z := by
    have hzU : z ∈ U := hz.1
    have hreal : u z = (GeneralReference.balayage p D b ψ ⟨z, hzU⟩).toReal := by
      simpa only [EReal.toReal_coe] using congrArg EReal.toReal (hu ⟨z, hzU⟩)
    dsimp [uCan]
    rw [dif_pos hzU]
    exact hreal.symm
  have hP : IsPParabolic p V u :=
    c_balayage_pParabolic_congr_on p V (hUopen.sdiff (isClosed_tsupport ψ.function))
      uCan u hPCan (fun z hz => huCan z hz)
  refine ⟨u, hu, hsuper, hweak, hnonneg, hbound, hzero, ⟨ε, hε, hstrip⟩, ?_⟩
  simpa only [V, U] using hP

end PParabolic.Internal.TierC
