/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.CompactObstacle
public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.Continuation
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties

/-! Bounds and real representatives for compact-obstacle balayage. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace PParabolic.GeneralReference

/-- Nonnegativity of the balayage of a compact obstacle. -/
theorem balayage_nonneg_of_compactObstacle {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n)
    (z : GeneralReference.continuation d.domain d.bottom) :
    0 ≤ GeneralReference.balayage p d.domain d.bottom
      (GeneralReference.compactObstacle d) z := by
  obtain ⟨u,huBal,_,_,hnonneg,_,_,_,_⟩ :=
    PParabolic.Internal.TierC.balayage_properties hn p (Or.inr hp)
      d.domain d.bottom (GeneralReference.compactObstacle d)
  rw [← huBal z]
  exact EReal.coe_le_coe_iff.mpr (hnonneg z.val z.property)

/-- The compact-obstacle balayage is bounded above by the obstacle height. -/
theorem balayage_le_height_of_compactObstacle {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) (z : GeneralReference.continuation d.domain d.bottom) :
    GeneralReference.balayage p d.domain d.bottom
      (GeneralReference.compactObstacle d) z ≤ (d.height : EReal) := by
  have hψBound : ∀ y, (GeneralReference.compactObstacle d).function y ≤ d.height := by
    intro y
    by_cases hy : y ∈ d.compactSet <;>
      simp [GeneralReference.compactObstacle, hy, d.height_pos.le]
  obtain ⟨u, huBal, _, _, _, huBound, _, _, _⟩ :=
    PParabolic.Internal.TierC.balayage_properties hn p (Or.inr hp)
      d.domain d.bottom (GeneralReference.compactObstacle d)
  rw [← huBal z]
  exact EReal.coe_le_coe_iff.mpr (huBound d.height hψBound z.val z.property)

/-- Time sections of a real-valued superparabolic function are a.e. strongly
measurable after the continuation's bottom time. -/
theorem aestronglyMeasurable_time_section_of_superparabolic
    {n : ℕ} (p : Exponent) (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (u : Space n × ℝ → ℝ)
    (hsuper : IsSuperparabolic p (GeneralReference.continuation D b)
      (fun z => (u z : EReal)))
    (x : Space n) (hx : x ∈ D.carrier) :
    AEStronglyMeasurable (fun t => u (x,t)) (volume.restrict (Ioi b)) := by
  let U := GeneralReference.continuation D b
  have hU : IsOpen U := by
    change IsOpen (D.carrier ×ˢ Ioi b)
    exact D.geometry.1.prod isOpen_Ioi
  let T := Ioi b
  let φ : T → Space n × ℝ := fun t => (x,t.val)
  have hφ : Continuous φ := continuous_const.prodMk continuous_subtype_val
  have hφmap : MapsTo φ univ U := by
    intro t _
    exact ⟨hx,t.property⟩
  have hls : LowerSemicontinuous (fun t : T => (u (φ t) : EReal)) := by
    apply lowerSemicontinuousOn_univ_iff.mp
    exact hsuper.1.comp hφ.continuousOn hφmap
  let f : T → ℝ := fun t => (u (φ t) : EReal).toReal
  have hf : Measurable f := hls.measurable.ereal_toReal
  let ext : ℝ → ℝ := Function.extend (Subtype.val : T → ℝ) f (fun _ => 0)
  have hext : Measurable ext :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurable_extend hf measurable_const
  apply hext.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact Subtype.coe_injective.extend_apply f (fun _ => 0) ⟨t,ht⟩

/-- The ambient real representative of compact-obstacle balayage, extended by zero off its continuation carrier. -/
noncomputable def compactBalayageToReal {n : ℕ} (p : Exponent)
    (d : GeneralReference.CapacityDatum n) (z : Space n × ℝ) : ℝ := by
  classical
  exact if hz : z ∈ GeneralReference.continuation d.domain d.bottom then
    (GeneralReference.balayage p d.domain d.bottom
      (GeneralReference.compactObstacle d) ⟨z, hz⟩).toReal
  else 0

/-- Continuity at a point where a superparabolic function attains its upper height. -/
theorem continuousAt_of_eq_height {n : ℕ}
    (p : Exponent) (d : GeneralReference.CapacityDatum n)
    (u : Space n × ℝ → ℝ)
    (hsuper : IsSuperparabolic p (GeneralReference.continuation d.domain d.bottom)
      (fun z => (u z : EReal)))
    (hupper : ∀ z ∈ GeneralReference.continuation d.domain d.bottom, u z ≤ d.height)
    (z : Space n × ℝ) (hz : z ∈ GeneralReference.continuation d.domain d.bottom)
    (hcontact : u z = d.height) : ContinuousAt u z := by
  let U := GeneralReference.continuation d.domain d.bottom
  have hU : IsOpen U := by
    change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
    exact d.domain.geometry.1.prod isOpen_Ioi
  have hpoint : (u z : EReal) = (d.height : EReal) :=
    congrArg (fun x : ℝ => (x : EReal)) hcontact
  change Tendsto u (𝓝 z) (𝓝 (u z))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hgt : ((d.height - ε : ℝ) : EReal) < (u z : EReal) := by
    rw [hpoint]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  have hlocal : ∀ᶠ y in 𝓝 z, ((d.height - ε : ℝ) : EReal) < (u y : EReal) := by
    have h := (lowerSemicontinuousWithinAt_iff.mp (hsuper.1 z hz)) _ hgt
    rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hz)] at h
    exact h
  filter_upwards [hlocal, hU.mem_nhds hz] with y hy hyU
  have hy' : y ∈ U := hyU
  have hbelow : d.height - ε < u y := EReal.coe_lt_coe_iff.mp hy
  have habove : u y ≤ d.height := hupper y hy'
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end PParabolic.GeneralReference
