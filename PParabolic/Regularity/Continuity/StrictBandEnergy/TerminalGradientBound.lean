/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Order.Filter.Defs
public import PParabolic.Equation.Scaling.Definitions
public import PParabolic.Equation.Scaling.Geometry
public import PParabolic.Regularity.Degenerate.MeasureToPointBackwardEnergy
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PParabolic.Equation.Weak.JointTest
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import PParabolic.Regularity.Continuity.StrictBandEnergy.StrictSliceVectorBands
import PParabolic.Regularity.Continuity.StrictBandEnergy.EndpointEnergyEstimate
import Mathlib.Tactic
namespace Wiener
end Wiener


public section

open Set MeasureTheory
open Filter
open scoped ENNReal NNReal Topology

namespace Wiener

private theorem dr64_terminal_lintegral_bound_of_endpoints {n : ℕ} {S : ℝ}
    (hS : 0 < S) (F : PParabolic.Space n × ℝ → ℝ≥0∞) (B : ℝ≥0∞)
    (hFm : AEMeasurable F
      (volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S)))
    (hbound : ∀ a S' : ℝ, 0 < a → a < S/16 → S/8 < S' → S' < S →
      (∫⁻ z in {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S', F z ∂volume) ≤ B) :
    (∫⁻ z in {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S, F z ∂volume) ≤ B := by
  classical
  let E : Set (PParabolic.Space n × ℝ) :=
    {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S
  let l₂ : Filter ℝ := nhdsWithin S (Iio S)
  let l₁ : Filter ℝ := nhdsWithin (0 : ℝ) (Ioi 0)
  let l : Filter (ℝ × ℝ) := l₁ ×ˢ l₂
  let Q : ℝ → Set (PParabolic.Space n × ℝ) := fun s' =>
    {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) s'
  have hEmeas : MeasurableSet E := by
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n)
      (by norm_num : (0 : ℝ) < 4)).1.measurableSet.prod measurableSet_Ioo
  have hK4meas : MeasurableSet {x : PParabolic.Space n | ∀ i, |x i| < 4} :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n)
      (by norm_num : (0 : ℝ) < 4)).1.measurableSet
  have hS' : Tendsto id l₂ (𝓝 S) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hcover : AECover (volume.restrict E) l₂ Q := by
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem hEmeas] with z hz
      filter_upwards [hS'.eventually (eventually_gt_nhds hz.2.2)] with s' hs'
      exact ⟨hz.1, hz.2.1, hs'⟩
    · intro s'
      exact hK4meas.prod measurableSet_Ioo
  have hlim' := hcover.lintegral_tendsto_of_countably_generated hFm
  have hsnd : Tendsto Prod.snd l l₂ := by
    change Tendsto Prod.snd (l₁ ×ˢ l₂) l₂
    exact tendsto_snd
  have hlim := hlim'.comp hsnd
  have hA : ∀ᶠ a in l₁, a ∈ Ioo (0 : ℝ) (S/16) := by
    have hlt : ∀ᶠ a in 𝓝 (0 : ℝ), a < S/16 :=
      eventually_lt_nhds (by positivity : (0 : ℝ) < S/16)
    filter_upwards [self_mem_nhdsWithin,
      hlt.filter_mono nhdsWithin_le_nhds] with a ha hlt
    exact ⟨ha, hlt⟩
  have hB : ∀ᶠ s' in l₂, s' ∈ Ioo (S/8) S := by
    have hgt : ∀ᶠ s' in 𝓝 S, S/8 < s' :=
      eventually_gt_nhds (by linarith : S/8 < S)
    filter_upwards [hgt.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s' hgt hlt
    exact ⟨hgt, hlt⟩
  have heventBound : ∀ᶠ e in l,
      (∫⁻ z in Q e.2, F z ∂volume.restrict E) ≤ B := by
    change ∀ᶠ e in l₁ ×ˢ l₂,
      (∫⁻ z in Q e.2, F z ∂volume.restrict E) ≤ B
    rw [eventually_prod_iff]
    refine ⟨fun a => a ∈ Ioo (0 : ℝ) (S/16), hA,
      fun s' => s' ∈ Ioo (S/8) S, hB, ?_⟩
    intro a ha s' hs'
    have hQsubset : Q s' ⊆ E := by
      intro z hz
      exact ⟨hz.1, hz.2.1, lt_trans hz.2.2 hs'.2⟩
    have hEq :
        (∫⁻ z in Q s', F z ∂volume.restrict E) =
          (∫⁻ z in Q s', F z ∂volume) := by
      rw [Measure.restrict_restrict_of_subset hQsubset]
    rw [hEq]
    exact hbound a s' ha.1 ha.2 hs'.1 hs'.2
  have hterminal :
      (∫⁻ z in E, F z ∂volume) ≤ B := by
    have hle := le_of_tendsto hlim heventBound
    simpa only [E] using hle
  simpa only [E] using hterminal

/-- The terminal gradient estimate follows by taking the endpoint limits
`a → 0+` and `S' → S-` and applying monotone convergence to the nonnegative
gradient integrals. -/
theorem _root_.PParabolic.Regularity.Internal.dr64_step1_claim1_terminal_gradient_bound {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ (L0 : ℝ), 0 < L0 →
      ∀ (S : ℝ), S = 8*(L0/(2:ℝ)^m)^(2-p.val) →
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0 : ℝ) S ⊆ U →
      ∀ (w : PParabolic.Space n × ℝ → ℝ),
        PParabolic.IsWeakSupersolution p U w →
        (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S, 0 ≤ w z) →
        ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.IsWeakSupersolutionWith p U w G ∧
          ∀ j ≤ m,
            (∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
              PParabolic.FunctionSpaces.HasWeakGradientOn {x : PParabolic.Space n | ∀ i, |x i| < 4}
                (fun x => max (L0/(2:ℝ)^j-w (x,t)) 0)
                (fun x i => if w (x,t)<L0/(2:ℝ)^j then -G (x,t) i else 0)) ∧
            (∫⁻ z in {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S,
              ENNReal.ofReal
                (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val) ∂volume ≤
              ENNReal.ofReal (C*(L0/(2:ℝ)^j)^p.val*S)) := by
  obtain ⟨Cdr1, Cbase, η, θ, Lη, Lθ, hCdr1, hCbase,
      hη, hcη, hsη, hη01, hηone, hηlip, hηderiv,
      hθ, hcθ, hsθ, hθ01, hθone, hθlip, hθderiv, hAll⟩ :=
    PParabolic.Regularity.Internal.dr64_step1_claim1_all_endpoints hn p hp
  refine ⟨2*Cbase, by positivity, ?_⟩
  intro m hm L0 hL0 S hS U hU hcontain w hw hnon
  have hSpos : 0 < S := by rw [hS]; positivity
  have hStage := hAll m hm L0 hL0 S hS
  rcases hStage with
    ⟨hZ01, hZlip, hZsupport, hZsp, hZtime, hZone, hZbottom, hEndpoints, hData⟩
  rcases hData U hU hcontain w hw hnon with ⟨G, hRaw, hLevels⟩
  let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
  let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i - (0:PParabolic.Space n) i| < 16}
  let Z : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest η (fun t => θ (S⁻¹*t))
  have hEsubU : K4 ×ˢ Ioo (S/8) S ⊆ U := by
    intro z hz
    apply hcontain
    refine ⟨?_, ?_⟩
    · intro i
      have hi := hz.1 i
      rw [abs_lt] at hi ⊢
      exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith [hz.2.1, hSpos], hz.2.2⟩
  have hrestrict : volume.restrict (K4 ×ˢ Ioo (S/8) S) ≤ volume.restrict U :=
    Measure.restrict_mono hEsubU le_rfl
  have hWmeas : AEStronglyMeasurable w (volume.restrict (K4 ×ˢ Ioo (S/8) S)) :=
    hRaw.1.1.mono_measure hrestrict
  have hGmeas : AEStronglyMeasurable G (volume.restrict (K4 ×ˢ Ioo (S/8) S)) :=
    hRaw.1.2.1.mono_measure hrestrict
  refine ⟨G, hRaw, ?_⟩
  intro j hj
  have hLevel := hLevels j hj
  have hGradient := hLevel.1
  have hEndpointEstimates := hLevel.2.2.2.2
  let k : ℝ := L0/(2:ℝ)^j
  let F : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (‖if w z < k then -G z else 0‖^p.val)
  let weightedF : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (Z z^p.val * ‖if w z < k then -G z else 0‖^p.val)
  have htrunc : AEMeasurable
      (fun z => if w z < k then -G z else 0)
      (volume.restrict (K4 ×ˢ Ioo (S/8) S)) := by
    have hset : NullMeasurableSet {z | w z < k}
        (volume.restrict (K4 ×ˢ Ioo (S/8) S)) :=
      hWmeas.nullMeasurableSet_lt aestronglyMeasurable_const
    have hneg : AEMeasurable (fun z => -G z)
        (volume.restrict (K4 ×ˢ Ioo (S/8) S)) := hGmeas.aemeasurable.neg
    have hindicator : AEMeasurable
        ({z | w z < k}.indicator (fun z => -G z))
        (volume.restrict (K4 ×ˢ Ioo (S/8) S)) :=
      hneg.indicator₀ hset
    have heq : (fun z => if w z < k then -G z else 0) =
        {z | w z < k}.indicator (fun z => -G z) := by
      funext z
      by_cases hz : w z < k <;> simp [hz]
    rw [heq]
    exact hindicator
  have hpowFm : AEMeasurable
      (fun z => ‖if w z < k then -G z else 0‖^p.val)
      (volume.restrict (K4 ×ˢ Ioo (S/8) S)) := by
    exact htrunc.norm.pow_const p.val
  have hFm : AEMeasurable F
      (volume.restrict (K4 ×ˢ Ioo (S/8) S)) := by
    dsimp [F]
    exact ENNReal.measurable_ofReal.comp_aemeasurable hpowFm
  have hbound : ∀ a S' : ℝ, 0 < a → a < S/16 → S/8 < S' → S' < S →
      (∫⁻ z in K4 ×ˢ Ioo (S/8) S', F z ∂volume) ≤
        ENNReal.ofReal (Cbase*(k^p.val*S+k^2)) := by
    intro a S' ha ha16 hS' hS'lt
    have hEnd := hEndpointEstimates a S' ha ha16 hS' hS'lt
    have hDR1 := hEnd.2.1
    have hRHS := hEnd.2.2
    have hMeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a S' =
        volume.restrict (D ×ˢ Ioo a S') := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, Measure.volume_eq_prod]
    have hK4sub : K4 ⊆ D := by
      intro x hx i
      have hi := hx i
      simpa [D, Pi.zero_apply] using (lt_trans hi (by norm_num : (4:ℝ)<16))
    have hQsub : K4 ×ˢ Ioo (S/8) S' ⊆ D ×ˢ Ioo a S' := by
      intro z hz
      refine ⟨hK4sub hz.1, ?_⟩
      exact ⟨by linarith [ha16, hSpos, hz.2.1], hz.2.2⟩
    have hQmeas : MeasurableSet (K4 ×ˢ Ioo (S/8) S') := by
      exact (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n)
        (by norm_num : (0:ℝ)<4)).1.measurableSet.prod measurableSet_Ioo
    have hZoneQ : ∀ z ∈ K4 ×ˢ Ioo (S/8) S', Z z = 1 := by
      intro z hz
      apply hZone z.1 (subset_closure hz.1)
      exact ⟨le_of_lt hz.2.1, le_of_lt (lt_trans hz.2.2 hS'lt)⟩
    have hF_eq_weightedF :
        (∫⁻ z in K4 ×ˢ Ioo (S/8) S', F z ∂volume) =
          ∫⁻ z in K4 ×ˢ Ioo (S/8) S', weightedF z ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hQmeas] with z hz
      simp [F, weightedF, hZoneQ z hz]
    have hweighted := hDR1
    change
      essSup (fun t => ∫⁻ x in D,
          ENNReal.ofReal (Z (x,t)^p.val*(max (k-w (x,t)) 0)^2))
        (volume.restrict (Ioo a S')) +
      (∫⁻ z, weightedF z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a S') ≤
        ENNReal.ofReal Cdr1 * _ at hweighted
    have hessNonneg : 0 ≤ essSup (fun t => ∫⁻ x in D,
        ENNReal.ofReal (Z (x,t)^p.val*(max (k-w (x,t)) 0)^2))
          (volume.restrict (Ioo a S')) := bot_le
    have hsecondLe :
        (∫⁻ z, weightedF z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a S') ≤
          essSup (fun t => ∫⁻ x in D,
            ENNReal.ofReal (Z (x,t)^p.val*(max (k-w (x,t)) 0)^2))
            (volume.restrict (Ioo a S')) +
          (∫⁻ z, weightedF z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a S') := by
      exact le_add_of_nonneg_left hessNonneg
    have hweightedBound :
        (∫⁻ z, weightedF z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a S') ≤
          ENNReal.ofReal (Cbase*(k^p.val*S+k^2)) := by
      calc
        _ ≤ _ := hsecondLe.trans hweighted
        _ ≤ _ := by simpa [D, k] using hRHS
    have hconvert :
        (∫⁻ z in K4 ×ˢ Ioo (S/8) S', weightedF z ∂volume) ≤
          (∫⁻ z, weightedF z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a S') := by
      rw [hMeasure]
      exact lintegral_mono_set hQsub
    calc
      _ = _ := hF_eq_weightedF
      _ ≤ _ := hconvert
      _ ≤ _ := hweightedBound
  have hterminal := Wiener.dr64_terminal_lintegral_bound_of_endpoints hSpos F
    (ENNReal.ofReal (Cbase*(k^p.val*S+k^2))) hFm hbound
  have hscale := PParabolic.Regularity.Internal.dr64_level_scale_export p.val L0 hp hL0 j m hj
  have hkscale : k^2 ≤ k^p.val*S := by
    dsimp [k]
    simpa [hS] using hscale.2.2
  have htargetScale : Cbase*(k^p.val*S+k^2) ≤ (2*Cbase)*(k^p.val*S) := by
    have hpos : 0 ≤ k^p.val*S := by positivity
    nlinarith [hCbase.le, hkscale]
  have hterminal' :
      (∫⁻ z in K4 ×ˢ Ioo (S/8) S, F z ∂volume) ≤
        ENNReal.ofReal ((2*Cbase)*(k^p.val*S)) :=
    hterminal.trans (ENNReal.ofReal_le_ofReal htargetScale)
  refine ⟨hGradient, ?_⟩
  simpa [F, k, K4, mul_assoc] using hterminal'

end Wiener
