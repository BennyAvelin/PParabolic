/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.ObstaclePotential
public import PParabolic.Supersolutions.Majorants
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.BallIndicatorApproximation
public import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.JumpDatum

import PParabolic.Analysis.Geometry.ComparisonTopology
import PParabolic.Analysis.Geometry.EuclideanBall

/-! Proof-specific cutoff construction for the  added-time-slice argument. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false
noncomputable section

open Set MeasureTheory Filter
open Classical
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.Internal.TierC.CapacityAddedTimeSlice

private def c10sLowerCutoff {n : ℕ} (x₀ : Space n) (ρ : ℝ) (m : ℕ) :
    Space n → ℝ := fun x =>
  max 0 (min 1 (((m : ℝ) + 1) * (ρ - spatialLength (x - x₀))))

private theorem c10sLowerCutoff_distance {n : ℕ} (x y : Space n) :
    dist (HilbertVec.ofVec x) (HilbertVec.ofVec y) = spatialLength (x - y) := by
  exact PParabolic.Analysis.dist_ofVec_eq_spatialLength x y

private theorem c10sLowerCutoff_mem_iff {n : ℕ} (x₀ : Space n) (ρ : ℝ)
    (x : Space n) :
    x ∈ HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ ↔
      spatialLength (x - x₀) ≤ ρ := by
  exact PParabolic.FunctionSpaces.mem_closedBall_image_toVec_iff x₀ ρ x

private theorem c10sLowerCutoff_continuous {n : ℕ} (x₀ : Space n) (ρ : ℝ)
    (m : ℕ) : Continuous (c10sLowerCutoff x₀ ρ m) := by
  exact PParabolic.FunctionSpaces.continuous_closedBallInnerCutoff x₀ ρ m

private theorem c10sLowerCutoff_bounds {n : ℕ} (x₀ : Space n) (ρ : ℝ)
    (m : ℕ) (x : Space n) :
    0 ≤ c10sLowerCutoff x₀ ρ m x ∧
      c10sLowerCutoff x₀ ρ m x ≤ 1 := by
  exact PParabolic.FunctionSpaces.closedBallInnerCutoff_bounds x₀ ρ m x

private theorem c10sLowerCutoff_le_indicator {n : ℕ} (x₀ : Space n) (ρ : ℝ)
    (m : ℕ) (x : Space n) :
    c10sLowerCutoff x₀ ρ m x ≤
      (HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ).indicator
        (fun _ => (1 : ℝ)) x := by
  exact PParabolic.FunctionSpaces.closedBallInnerCutoff_le_indicator x₀ ρ m x

private theorem c10sLowerCutoff_mono {n : ℕ} (x₀ : Space n) (ρ : ℝ)
    (m : ℕ) (x : Space n) :
    c10sLowerCutoff x₀ ρ m x ≤ c10sLowerCutoff x₀ ρ (m + 1) x := by
  exact PParabolic.FunctionSpaces.monotone_closedBallInnerCutoff x₀ ρ m x

private theorem c10sLowerCutoff_tendsto {n : ℕ} (x₀ : Space n) (ρ : ℝ)
    (x : Space n) (hneq : spatialLength (x - x₀) ≠ ρ) :
    Tendsto (fun m => c10sLowerCutoff x₀ ρ m x) atTop
      (𝓝 ((HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ).indicator
        (fun _ => (1 : ℝ)) x)) := by
  exact PParabolic.FunctionSpaces.tendsto_closedBallInnerCutoff x₀ ρ x hneq

private theorem c10sLowerCutoff_sphere_null {n : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (x₀ : Space n) :
    volume {x : Space n | spatialLength (x - x₀) = ρ} = 0 := by
  let hhaar : (volume : Measure (Space n)).IsAddHaarMeasure :=
    MeasureTheory.isAddHaarMeasure_volume_pi (Fin n)
  letI := hhaar
  let S : Set (Space n) := {x | spatialLength x = ρ}
  have hm := (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
    ((Metric.isClosed_sphere : IsClosed
      (Metric.sphere (0 : HilbertVec n) ρ)).measurableSet.nullMeasurableSet)
  have he : S = HilbertVec.ofVec ⁻¹' Metric.sphere (0 : HilbertVec n) ρ := by
    ext x
    simp [S, Analysis.spatialLength_eq_norm]
  have hS : volume S = 0 := by
    rw [he]
    exact hm.trans (Measure.addHaar_sphere_of_ne_zero volume 0 hρ.ne')
  have hshift : {x : Space n | spatialLength (x - x₀) = ρ} =
      (fun x : Space n => x + -x₀) ⁻¹' S := by
    ext x
    simp [S, sub_eq_add_neg]
  rw [hshift, MeasureTheory.measure_preimage_add_right volume (-x₀) S, hS]

private theorem c10sLowerCutoff_level_null {n : ℕ} (hn : 2 ≤ n)
    (x₀ : Space n) (ρ : ℝ) :
    volume {x : Space n | spatialLength (x - x₀) = ρ} = 0 := by
  exact PParabolic.Analysis.volume_spatialLength_levelSet_eq_zero hn x₀ ρ

private theorem c10sLowerCutoff_frontier_iff {n : ℕ} (hn : 2 ≤ n)
    (x₀ : Space n) (ρ : ℝ)
    (x : Space n) :
    x ∈ frontier (HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ) ↔
      spatialLength (x - x₀) = ρ := by
  exact PParabolic.Analysis.frontier_closedBall_image_toVec hn x₀ ρ x

private theorem c10sLowerCutoff_boundary_null {n : ℕ} (hn : 2 ≤ n)
    (x₀ : Space n) (ρ : ℝ) :
    volume (frontier (HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ)) = 0 := by
  exact PParabolic.FunctionSpaces.volume_frontier_closedBall_image_zero hn x₀ ρ

/-- (arXiv:2610.26466v1, `lem:capacity-time-slice`):
one increasing family of continuous inner cutoffs of the corrected Euclidean
ball, with its fixed jump datum, boundary-null and L² limits, and comparison at
the jump slice against every genuine mixed-obstacle majorant. -/
theorem lower_cutoffs {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : GeneralReference.ReferenceDomain n)
    (b T a : ℝ) (hbT : b < T) (ha : 0 ≤ a)
    (ψ : GeneralReference.ObstacleDatum D b) (hψcont : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a)
    (hψT : ∀ z ∈ tsupport ψ.function, z.2 < T)
    (x₀ : Space n) (ρ : ℝ)
    (hF : HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ ⊆ D.carrier) :
    let F : Set (Space n) := HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ
    let μ := FunctionSpaces.spatialMeasure D.carrier
    ∃ v : Space n × ℝ → ℝ,
      ContinuousOn v (GeneralReference.continuation D b) ∧
      (∀ z hz, v z = GeneralReference.obstaclePotential hn p hp D b ψ ⟨z, hz⟩) ∧
      (∀ x ∈ D.carrier, 0 ≤ v (x, T) ∧ v (x, T) ≤ a) ∧
      (∃ hmem : MemLp (PParabolic.FunctionSpaces.heightReplacedSlice D v T a F) 2 μ,
       ∃ g : FunctionSpaces.ValueLp D.carrier,
         g = hmem.toLp (PParabolic.FunctionSpaces.heightReplacedSlice D v T a F) ∧
         (g : Space n → ℝ) =ᵐ[μ] PParabolic.FunctionSpaces.heightReplacedSlice D v T a F ∧
         (∀ᵐ x ∂μ, 0 ≤ g x ∧ g x ≤ a) ∧
         (∀ᵐ x ∂μ, x ∉ F → g x = v (x, T)) ∧
         ∃ ε : ℝ, 0 < ε ∧
           (∀ x ∈ D.carrier, ∀ t ∈ Ioo b (b + ε), v (x, t) = 0) ∧
           ∃ χ : ℕ → Space n → ℝ,
             (∀ m, Continuous (χ m) ∧ ∀ x, 0 ≤ χ m x ∧
               χ m x ≤ F.indicator (fun _ => (1 : ℝ)) x) ∧
             (∀ m x, χ m x ≤ χ (m + 1) x) ∧
             (∀ x, x ∉ frontier F → Tendsto (fun m => χ m x) atTop
               (𝓝 (F.indicator (fun _ => (1 : ℝ)) x))) ∧
             volume (frontier F) = 0 ∧
             ∃ gfun : ℕ → Space n → ℝ,
               (∀ m, ContinuousOn (gfun m) D.carrier) ∧
               (∀ m x, x ∈ D.carrier → gfun m x =
                 v (x, T) + (a - v (x, T)) * χ m x) ∧
               (∀ w ∈ Supersolutions.Comparison.pointwiseMajorants p
                   (GeneralReference.continuation D b)
                   (fun z => max (ψ.function z)
                     (a * (F ×ˢ ({T} : Set ℝ)).indicator (fun _ => (1 : ℝ)) z)),
                 ∀ m x, x ∈ D.carrier → (gfun m x : EReal) ≤ w (x, T)) ∧
               ∃ hgm : ∀ m, MemLp (gfun m) 2 μ,
                 Tendsto (fun m => (hgm m).toLp (gfun m)) atTop (𝓝 g)) := by
  classical
  let F : Set (Space n) := HilbertVec.toVec ''
    Metric.closedBall (HilbertVec.ofVec x₀) ρ
  let μ : Measure (Space n) := FunctionSpaces.spatialMeasure D.carrier
  let Ω : Set (Space n × ℝ) := GeneralReference.continuation D b
  let S : Set (Space n × ℝ) := F ×ˢ ({T} : Set ℝ)
  let mixed : Space n × ℝ → ℝ := fun z =>
    max (ψ.function z) (a * S.indicator (fun _ => (1 : ℝ)) z)
  obtain ⟨v, hvcont, hvpot, hvbound,
      ⟨_hvTmem, _hvTbound, ⟨hmix, g, hgeq, hgeqfun, hgbound, hgoff,
        ε, hε, hstrip⟩⟩⟩ :=
    PParabolic.Internal.TierC.CapacityTimeSlice.jump_datum hn p hp D b T a hbT ha ψ hψcont hψa hψT x₀ ρ hF
  let f : Space n → ℝ := PParabolic.FunctionSpaces.heightReplacedSlice D v T a F
  let gfun : ℕ → Space n → ℝ := fun m x =>
    if hx : x ∈ D.carrier then
      v (x, T) + (a - v (x, T)) * c10sLowerCutoff x₀ ρ m x
    else 0
  have hFiff (x : Space n) : x ∈ F ↔ spatialLength (x - x₀) ≤ ρ := by
    exact c10sLowerCutoff_mem_iff x₀ ρ x
  have hboundary : volume (frontier F) = 0 := by
    exact c10sLowerCutoff_boundary_null hn x₀ ρ
  have hlevel : volume {x : Space n | spatialLength (x - x₀) = ρ} = 0 :=
    c10sLowerCutoff_level_null hn x₀ ρ
  have hnotVolume : ∀ᵐ x ∂(volume : Measure (Space n)),
      spatialLength (x - x₀) ≠ ρ := by
    apply ae_iff.mpr
    simpa only [not_not] using hlevel
  have hμfinite : IsFiniteMeasure μ := by
    dsimp [μ, FunctionSpaces.spatialMeasure]
    exact isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  letI := hμfinite
  have hslice : ContinuousOn (fun x : Space n => v (x, T)) D.carrier := by
    apply hvcont.comp (continuousOn_id.prodMk continuousOn_const)
    intro x hx
    exact ⟨hx, hbT⟩
  have hgmcont (m : ℕ) : ContinuousOn (gfun m) D.carrier := by
    have hbase : ContinuousOn
        (fun x : Space n => v (x, T) + (a - v (x, T)) *
          c10sLowerCutoff x₀ ρ m x) D.carrier := by
      exact hslice.add ((continuousOn_const.sub hslice).mul
        ((c10sLowerCutoff_continuous x₀ ρ m).continuousOn))
    apply hbase.congr
    intro x hx
    simp [gfun, hx]
  have hgmformula (m : ℕ) (x : Space n) (hx : x ∈ D.carrier) :
      gfun m x = v (x, T) + (a - v (x, T)) * c10sLowerCutoff x₀ ρ m x := by
    simp [gfun, hx]
  have hchi (m : ℕ) : Continuous (c10sLowerCutoff x₀ ρ m) :=
    c10sLowerCutoff_continuous x₀ ρ m
  have hchiBounds (m : ℕ) (x : Space n) :
      0 ≤ c10sLowerCutoff x₀ ρ m x ∧
      c10sLowerCutoff x₀ ρ m x ≤ F.indicator (fun _ => (1 : ℝ)) x := by
    constructor
    · exact c10sLowerCutoff_bounds x₀ ρ m x |>.1
    · exact c10sLowerCutoff_le_indicator x₀ ρ m x
  have hchiMono (m : ℕ) (x : Space n) :
      c10sLowerCutoff x₀ ρ m x ≤ c10sLowerCutoff x₀ ρ (m + 1) x :=
    c10sLowerCutoff_mono x₀ ρ m x
  have hchiLimit (x : Space n) (hx : x ∉ frontier F) :
      Tendsto (fun m => c10sLowerCutoff x₀ ρ m x) atTop
        (𝓝 (F.indicator (fun _ => (1 : ℝ)) x)) := by
    have hneq : spatialLength (x - x₀) ≠ ρ := by
      intro heq
      exact hx ((c10sLowerCutoff_frontier_iff hn x₀ ρ x).2 heq)
    exact c10sLowerCutoff_tendsto x₀ ρ x hneq
  have hOldMajorant {w : Space n × ℝ → EReal}
      (hw : w ∈ Supersolutions.Comparison.pointwiseMajorants p Ω mixed) :
      w ∈ Supersolutions.Comparison.pointwiseMajorants p Ω ψ.function := by
    refine ⟨hw.1, ?_⟩
    intro z hz
    constructor
    · exact hw.2 z hz |>.1
    · exact (EReal.coe_le_coe_iff.mpr (le_max_left _ _)).trans (hw.2 z hz).2
  have hpotentialBelow {w : Space n × ℝ → EReal}
      (hw : w ∈ Supersolutions.Comparison.pointwiseMajorants p Ω mixed)
      (x : Space n) (hx : x ∈ D.carrier) :
      (v (x, T) : EReal) ≤ w (x, T) := by
    let z : GeneralReference.continuation D b := ⟨(x, T), hx, hbT⟩
    have henv := Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope
      Ω (by
        change IsOpen (D.carrier ×ˢ Ioi b)
        exact D.geometry.1.prod isOpen_Ioi)
      (Supersolutions.Comparison.pointwiseReduction p Ω ψ.function)
    have hpotBal (y : GeneralReference.continuation D b) :
        ((GeneralReference.obstaclePotential hn p hp D b ψ y : ℝ) : EReal) =
          GeneralReference.balayage p D b ψ y :=
      Classical.choose_spec
        (GeneralReference.existsUnique_obstaclePotential hn p hp D b ψ).exists y
    have hred : Supersolutions.Comparison.pointwiseReduction p Ω ψ.function (x, T) ≤
        w (x, T) := by
      change (⨅ u : Supersolutions.Comparison.pointwiseMajorants p Ω ψ.function,
        u.val (x, T)) ≤ w (x, T)
      exact iInf_le_of_le ⟨w, hOldMajorant hw⟩ le_rfl
    have hval : (v (x, T) : EReal) =
        GeneralReference.balayage p D b ψ z := by
      rw [hvpot (x, T) ⟨hx, hbT⟩, hpotBal z]
    rw [hval]
    exact (henv.2.1 (x, T) ⟨hx, hbT⟩).trans hred
  have hcomparison {w : Space n × ℝ → EReal}
      (hw : w ∈ Supersolutions.Comparison.pointwiseMajorants p Ω mixed)
      (m : ℕ) (x : Space n) (hx : x ∈ D.carrier) :
      (gfun m x : EReal) ≤ w (x, T) := by
    by_cases hxF : x ∈ F
    · have hgmle : gfun m x ≤ a := by
        rw [hgmformula m x hx]
        have hv := hvbound x hx
        have hχ := hchiBounds m x
        have hχone : c10sLowerCutoff x₀ ρ m x ≤ 1 :=
          (c10sLowerCutoff_bounds x₀ ρ m x).2
        have hmul : (a - v (x, T)) * c10sLowerCutoff x₀ ρ m x ≤ a - v (x, T) := by
          calc
            _ ≤ (a - v (x, T)) * 1 :=
              mul_le_mul_of_nonneg_left hχone (sub_nonneg.mpr hv.2)
            _ = a - v (x, T) := by ring
        nlinarith [hχ.1]
      have hS : (x, T) ∈ S := ⟨hxF, rfl⟩
      have hheight : (a : EReal) ≤ w (x, T) := by
        have hobs := (hw.2 (x, T) ⟨hx, hbT⟩).2
        have hle : (a : EReal) ≤ (mixed (x, T) : EReal) := by
          apply EReal.coe_le_coe_iff.mpr
          dsimp [mixed]
          rw [Set.indicator_of_mem hS]
          calc
            a = a * 1 := by ring
            _ ≤ max (ψ.function (x, T)) (a * 1) := le_max_right _ _
        exact hle.trans hobs
      exact (EReal.coe_le_coe_iff.mpr hgmle).trans hheight
    · have hχzero : c10sLowerCutoff x₀ ρ m x = 0 := by
        have hχ := hchiBounds m x
        have hind : F.indicator (fun _ : Space n => (1 : ℝ)) x = 0 := by
          simp [hxF]
        rw [hind] at hχ
        linarith
      rw [hgmformula m x hx, hχzero, mul_zero, add_zero]
      exact hpotentialBelow hw x hx
  have hgmStrong (m : ℕ) : AEStronglyMeasurable (gfun m) μ := by
    have hvmeas : AEStronglyMeasurable (fun x : Space n => v (x, T)) μ :=
      hslice.aestronglyMeasurable D.geometry.1.measurableSet
    have hcoeff : AEStronglyMeasurable
        (fun x : Space n => a - v (x, T)) μ :=
      (continuous_const.sub continuous_id).comp_aestronglyMeasurable hvmeas
    have hbase : AEStronglyMeasurable
        (fun x : Space n => v (x, T) + (a - v (x, T)) *
          c10sLowerCutoff x₀ ρ m x) μ :=
      hvmeas.add (hcoeff.mul (hchi m).aestronglyMeasurable)
    apply hbase.congr
    filter_upwards [ae_restrict_mem D.geometry.1.measurableSet] with x hx
    simp [gfun, hx]
  have hgmBound (m : ℕ) (x : Space n) : ‖gfun m x‖ ≤ a := by
    by_cases hx : x ∈ D.carrier
    · have hv := hvbound x hx
      have hχ := hchiBounds m x
      have hχone := (c10sLowerCutoff_bounds x₀ ρ m x).2
      have hmul0 : 0 ≤ (a - v (x, T)) * c10sLowerCutoff x₀ ρ m x :=
        mul_nonneg (sub_nonneg.mpr hv.2) hχ.1
      have hmul1 : (a - v (x, T)) * c10sLowerCutoff x₀ ρ m x ≤ a - v (x, T) :=
        (by
          calc
            _ ≤ (a - v (x, T)) * 1 :=
              mul_le_mul_of_nonneg_left hχone (sub_nonneg.mpr hv.2)
            _ = a - v (x, T) := by ring)
      rw [hgmformula m x hx, Real.norm_eq_abs, abs_of_nonneg (by linarith [hv.1, hmul0])]
      nlinarith [hmul0, hmul1, hv.1, hv.2]
    · have hz : gfun m x = 0 := by simp [gfun, hx]
      rw [hz, norm_zero]
      exact ha
  have hgmMem (m : ℕ) : MemLp (gfun m) 2 μ :=
    MemLp.of_bound (hgmStrong m) a
      (Filter.Eventually.of_forall fun x => hgmBound m x)
  have hgmUniform : UnifIntegrable gfun 2 μ := by
    apply MeasureTheory.unifIntegrable_of (by norm_num) (by norm_num) hgmStrong
    intro ε hε
    let C : ℝ≥0 := ⟨a + 1, by linarith⟩
    refine ⟨C, ?_⟩
    intro m
    have hempty : {x : Space n | C ≤ ‖gfun m x‖₊} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      have hx' : a + 1 ≤ ‖gfun m x‖ := by exact_mod_cast hx
      linarith [hgmBound m x]
    rw [hempty]
    simp
  have hlimPoint (x : Space n) (hx : spatialLength (x - x₀) ≠ ρ) :
      Tendsto (fun m => gfun m x) atTop (𝓝
        (if hD : x ∈ D.carrier then
          v (x, T) + (a - v (x, T)) * F.indicator (fun _ => (1 : ℝ)) x else 0)) := by
    by_cases hxD : x ∈ D.carrier
    · have hχlim := c10sLowerCutoff_tendsto x₀ ρ x hx
      have hbase : Tendsto (fun _ : ℕ => v (x, T)) atTop (𝓝 (v (x, T))) :=
        tendsto_const_nhds
      have hcoeff : Tendsto (fun _ : ℕ => a - v (x, T)) atTop
          (𝓝 (a - v (x, T))) := tendsto_const_nhds
      have hsum := hbase.add (hcoeff.mul hχlim)
      simpa [gfun, hxD] using hsum
    · have hseq : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop] fun m => gfun m x := by
        filter_upwards [] with m
        simp [gfun, hxD]
      have htarget : (if hD : x ∈ D.carrier then
          v (x, T) + (a - v (x, T)) * F.indicator (fun _ => (1 : ℝ)) x else 0) = 0 := by
        simp [hxD]
      rw [htarget]
      exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr' hseq
  have hlimAe : ∀ᵐ x ∂μ, Tendsto (fun m => gfun m x) atTop (𝓝
      (if hD : x ∈ D.carrier then
        v (x, T) + (a - v (x, T)) * F.indicator (fun _ => (1 : ℝ)) x else 0)) := by
    have hnot : ∀ᵐ x ∂μ, spatialLength (x - x₀) ≠ ρ := ae_restrict_of_ae hnotVolume
    filter_upwards [hnot] with x hx
    exact hlimPoint x hx
  have hnorm : Tendsto (fun m => eLpNorm (gfun m -
      f) 2 μ)
      atTop (𝓝 0) := by
    exact MeasureTheory.tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num)
      hgmStrong hmix hgmUniform hlimAe
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hlimLp : Tendsto (fun m => (hgmMem m).toLp (gfun m)) atTop (𝓝 g) := by
    have hclass : hmix.toLp f = g := by
      apply Lp.ext
      filter_upwards [hmix.coeFn_toLp, hgeqfun] with x hx₁ hx₂
      exact hx₁.trans hx₂.symm
    have hE : Tendsto (fun m => eLpNorm (gfun m - f) 2 μ)
        atTop (𝓝 0) := hnorm
    have ht := (MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm'' gfun hgmMem f hmix).2 hE
    simpa [hclass] using ht
  refine ⟨v, hvcont, hvpot, hvbound, ?_⟩
  refine ⟨hmix, g, hgeq, hgeqfun, hgbound, hgoff, ε, hε, hstrip, ?_⟩
  refine ⟨c10sLowerCutoff x₀ ρ, ?_, ?_, ?_, hboundary, gfun, ?_, ?_, ?_, ?_⟩
  · intro m
    exact ⟨hchi m, fun x => hchiBounds m x⟩
  · exact hchiMono
  · exact hchiLimit
  · exact hgmcont
  · intro m x hx
    exact hgmformula m x hx
  · intro w hw m x hx
    exact hcomparison hw m x hx
  · exact ⟨hgmMem, hlimLp⟩

end PParabolic.Internal.TierC.CapacityAddedTimeSlice
