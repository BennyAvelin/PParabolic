/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Regularity.Degenerate.WeakHarnack.WeakHarnackDegenerateAeWithEnergyConstants.BoundedFrame
public import PParabolic.Regularity.Degenerate.WeakHarnack.WeakHarnackDegenerateAeWithEnergyConstants.InnerGeometry
import PParabolic.Regularity.Degenerate.WeakHarnack.WeakHarnackDegenerateAeWithEnergyConstants.PenaltyComparison
public import PParabolic.Regularity.Hot.Delayed
public import PParabolic.Regularity.WeakHarnack.CylinderAverages
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PParabolic.Analysis.EssentialLowerLimit
import PParabolic.Analysis.Topology.SupportedMinorants
import PParabolic.Supersolutions.LocalEnergy.Weak.CanonicalSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Intrinsic waiting clocks and the final inner-cylinder weak Harnack estimate. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ContDiff ENNReal

namespace PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants

/-- (manuscript, `full:normalized-harnack-assembly`): the common intrinsic waiting time for positive
radius, horizon, and slice mass. -/
def intrinsicClock (p C₁ r S M : ℝ) : ℝ :=
  min S (C₁ * r ^ p * M ^ (2 - p))

/-- (manuscript, `full:normalized-harnack-assembly`): the common bounded-Harnack correction for
positive radius and horizon. -/
def intrinsicCorrection (p C₁ r S : ℝ) : ℝ :=
  (C₁ * r ^ p / S) ^ (1 / (p - 2))

/-- (manuscript, `full:normalized-harnack-assembly`): the open receiver centered at `x₀` with the
given radius and clock. -/
def intrinsicReceiver {n : ℕ} (x₀ : PParabolic.Space n)
    (t r θ : ℝ) : Set (PParabolic.Space n × ℝ) :=
  PParabolic.Regularity.LocalEnergy.Hot.spatialBall x₀ (4 * r) ×ˢ
    Ioo (t + θ / 2) (t + θ)

/-- (manuscript, `full:normalized-harnack-assembly`). For fixed `p > 2` and `C₁ > 0`, positive
limiting data give positive intrinsic clock and correction. The two minimum branches are
characterized including their equality case. Along any convergent positive-data sequence, the
clocks and corrections converge, and every point of the limiting open receiver lies in all
sufficiently late receivers. Its upper endpoint may equal the cylinder top: openness still
places every receiver point strictly below that top. -/
theorem tendsto_intrinsic_clock_and_receiver {n : ℕ} (p C₁ t : ℝ)
    (hp : 2 < p) (hC₁ : 0 < C₁) (x₀ : PParabolic.Space n)
    {r S M : ℝ} (hr : 0 < r) (hS : 0 < S) (hM : 0 < M)
    (rseq Sseq Mseq : ℕ → ℝ)
    (hrseq : Tendsto rseq atTop (𝓝 r))
    (hSseq : Tendsto Sseq atTop (𝓝 S))
    (hMseq : Tendsto Mseq atTop (𝓝 M)) :
    let θ := intrinsicClock p C₁ r S M
    let A := intrinsicCorrection p C₁ r S
    let θseq := fun j => intrinsicClock p C₁ (rseq j) (Sseq j) (Mseq j)
    let Aseq := fun j => intrinsicCorrection p C₁ (rseq j) (Sseq j)
    0 < p - 2 ∧
    0 < θ ∧
    θ ≤ S ∧
    0 < A ∧
    (θ = S ↔ S ≤ C₁ * r ^ p * M ^ (2 - p)) ∧
    (θ = C₁ * r ^ p * M ^ (2 - p) ↔ C₁ * r ^ p * M ^ (2 - p) ≤ S) ∧
    (∀ᶠ j in atTop,
      0 < rseq j ∧ 0 < Sseq j ∧ 0 < Mseq j ∧ 0 < θseq j ∧ 0 < Aseq j) ∧
    Tendsto θseq atTop (𝓝 θ) ∧
    Tendsto Aseq atTop (𝓝 A) ∧
    intrinsicReceiver x₀ t r θ ⊆
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall x₀ (4 * r) ×ˢ Ioo t (t + S) ∧
    ∀ z ∈ intrinsicReceiver x₀ t r θ,
      ∀ᶠ j in atTop, z ∈ intrinsicReceiver x₀ t (rseq j) (θseq j) := by
  dsimp only
  let θ : ℝ := intrinsicClock p C₁ r S M
  let A : ℝ := intrinsicCorrection p C₁ r S
  let θseq : ℕ → ℝ := fun j => intrinsicClock p C₁ (rseq j) (Sseq j) (Mseq j)
  let Aseq : ℕ → ℝ := fun j => intrinsicCorrection p C₁ (rseq j) (Sseq j)
  have hpGap : 0 < p - 2 := by linarith [hp]
  have hmassPowPos : 0 < M ^ (2 - p) := Real.rpow_pos_of_pos hM _
  have hclockTermPos : 0 < C₁ * r ^ p * M ^ (2 - p) := by
    exact mul_pos (mul_pos hC₁ (Real.rpow_pos_of_pos hr _)) hmassPowPos
  have hθpos : 0 < θ := by
    dsimp [θ, intrinsicClock]
    exact lt_min hS hclockTermPos
  have hθle : θ ≤ S := by
    dsimp [θ, intrinsicClock]
    exact min_le_left _ _
  have hAbase : 0 < C₁ * r ^ p / S :=
    div_pos (mul_pos hC₁ (Real.rpow_pos_of_pos hr _)) hS
  have hApos : 0 < A := by
    dsimp [A, intrinsicCorrection]
    exact Real.rpow_pos_of_pos hAbase _
  have hbranchLeft : θ = S ↔ S ≤ C₁ * r ^ p * M ^ (2 - p) := by
    dsimp [θ, intrinsicClock]
    exact min_eq_left_iff
  have hbranchRight : θ = C₁ * r ^ p * M ^ (2 - p) ↔
      C₁ * r ^ p * M ^ (2 - p) ≤ S := by
    dsimp [θ, intrinsicClock]
    exact min_eq_right_iff

  have hrseqPos : ∀ᶠ j in atTop, 0 < rseq j := by
    exact hrseq.eventually (Ioi_mem_nhds hr)
  have hSseqPos : ∀ᶠ j in atTop, 0 < Sseq j := by
    exact hSseq.eventually (Ioi_mem_nhds hS)
  have hMseqPos : ∀ᶠ j in atTop, 0 < Mseq j := by
    exact hMseq.eventually (Ioi_mem_nhds hM)
  have hdataPos : ∀ᶠ j in atTop,
      0 < rseq j ∧ 0 < Sseq j ∧ 0 < Mseq j ∧ 0 < θseq j ∧ 0 < Aseq j := by
    filter_upwards [hrseqPos, hSseqPos, hMseqPos] with j hjr hjs hjm
    have hjr' : 0 < rseq j := hjr
    have hjs' : 0 < Sseq j := hjs
    have hjm' : 0 < Mseq j := hjm
    have hterm : 0 < C₁ * (rseq j) ^ p * (Mseq j) ^ (2 - p) := by
      exact mul_pos (mul_pos hC₁ (Real.rpow_pos_of_pos hjr' _))
        (Real.rpow_pos_of_pos hjm' _)
    have hθj : 0 < θseq j := by
      dsimp [θseq, intrinsicClock]
      exact lt_min hjs' hterm
    have hAbasej : 0 < C₁ * (rseq j) ^ p / (Sseq j) :=
      div_pos (mul_pos hC₁ (Real.rpow_pos_of_pos hjr' _)) hjs'
    have hAj : 0 < Aseq j := by
      dsimp [Aseq, intrinsicCorrection]
      exact Real.rpow_pos_of_pos hAbasej _
    exact ⟨hjr', hjs', hjm', hθj, hAj⟩

  have hrpow : Tendsto (fun j => (rseq j) ^ p) atTop (𝓝 (r ^ p)) := by
    have hcont := Real.continuousAt_rpow_const r p (Or.inl hr.ne')
    exact hcont.tendsto.comp hrseq
  have hMpow : Tendsto (fun j => (Mseq j) ^ (2 - p)) atTop (𝓝 (M ^ (2 - p))) := by
    have hcont := Real.continuousAt_rpow_const M (2 - p) (Or.inl hM.ne')
    exact hcont.tendsto.comp hMseq
  have hclockTerm : Tendsto (fun j => C₁ * (rseq j) ^ p * (Mseq j) ^ (2 - p))
      atTop (𝓝 (C₁ * r ^ p * M ^ (2 - p))) := by
    exact (tendsto_const_nhds.mul hrpow).mul hMpow
  have hθseq : Tendsto θseq atTop (𝓝 θ) := by
    dsimp [θseq, θ, intrinsicClock]
    exact hSseq.min hclockTerm

  have hratio : Tendsto (fun j => C₁ * (rseq j) ^ p / (Sseq j)) atTop
      (𝓝 (C₁ * r ^ p / S)) := by
    exact (tendsto_const_nhds.mul hrpow).div hSseq hS.ne'
  have hAseq : Tendsto Aseq atTop (𝓝 A) := by
    have hcont := Real.continuousAt_rpow_const (C₁ * r ^ p / S)
      (1 / (p - 2)) (Or.inl hAbase.ne')
    have hpow := hcont.tendsto.comp hratio
    dsimp [Aseq, A, intrinsicCorrection]
    exact hpow

  have hreceiverTop :
      intrinsicReceiver x₀ t r θ ⊆
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall x₀ (4 * r) ×ˢ Ioo t (t + S) := by
    intro z hz
    rcases hz with ⟨hzx, hzt⟩
    rcases hzt with ⟨hzt₁, hzt₂⟩
    refine ⟨hzx, ⟨?_, ?_⟩⟩
    · linarith [hθpos]
    · linarith [hθle]

  have hradseq : Tendsto (fun j => (4 : ℝ) * rseq j) atTop (𝓝 ((4 : ℝ) * r)) :=
    hrseq.const_mul 4
  have htimeLower : Tendsto (fun j => t + θseq j / 2) atTop
      (𝓝 (t + θ / 2)) := tendsto_const_nhds.add (hθseq.div_const 2)
  have htimeUpper : Tendsto (fun j => t + θseq j) atTop (𝓝 (t + θ)) :=
    tendsto_const_nhds.add hθseq
  have hreceiverEventually : ∀ z ∈ intrinsicReceiver x₀ t r θ,
      ∀ᶠ j in atTop, z ∈ intrinsicReceiver x₀ t (rseq j) (θseq j) := by
    intro z hz
    change z.1 ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x₀ (4 * r) ∧
      z.2 ∈ Ioo (t + θ / 2) (t + θ) at hz
    have hspace : PParabolic.spatialLength (z.1 - x₀) < 4 * r := by
      simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall, Set.mem_ofPred_eq]
        using hz.1
    have hspaceEventual : ∀ᶠ j in atTop,
        PParabolic.spatialLength (z.1 - x₀) < (4 : ℝ) * rseq j := by
      exact hradseq.eventually (Ioi_mem_nhds hspace)
    have htimeLowerEventual : ∀ᶠ j in atTop, t + θseq j / 2 < z.2 := by
      exact htimeLower.eventually (Iio_mem_nhds hz.2.1)
    have htimeUpperEventual : ∀ᶠ j in atTop, z.2 < t + θseq j := by
      exact htimeUpper.eventually (Ioi_mem_nhds hz.2.2)
    filter_upwards [hspaceEventual, htimeLowerEventual, htimeUpperEventual]
      with j hspacej htimeloj htimeupj
    change z.1 ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x₀
        (4 * rseq j) ∧ z.2 ∈ Ioo (t + θseq j / 2) (t + θseq j)
    exact ⟨hspacej, ⟨htimeloj, htimeupj⟩⟩

  exact ⟨hpGap, hθpos, hθle, hApos, hbranchLeft, hbranchRight, hdataPos,
    hθseq, hAseq, hreceiverTop, hreceiverEventually⟩

/-- (manuscript, `full:normalized-harnack-assembly`). At a fixed good time and on one compactly
contained inner cylinder, apply the same bounded-energy frame to the selected penalty paths,
pass their slice averages and intrinsic clocks to the limit, and transfer the essential lower
bound across the moving receivers. -/
theorem weak_harnack_on_inner_cylinders {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    {R b c : ℝ} (hR : 0 < R) (hbc : b < c)
    (geometry : InnerCylinderExhaustion n R b c) (k : ℕ) (t : ℝ)
    (ht : t ∈ Ioo b c)
    (frame : BoundedHarnackFrame n hn p hp)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8 * R)) b c) u)
    (hu_nonneg : ∀ᵐ z ∂volume.restrict
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8 * R)) b c),
      0 ≤ u z) :
    let r' := geometry.radius k
    let c' := geometry.innerUpper t k
    let Ω := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8 * R)) b c
    let M' := PParabolic.Regularity.spatialAverage u r' t
    let S := c' - t
    let θ' := intrinsicClock p.val frame.C1 r' S M'
    let A := intrinsicCorrection p.val frame.C1 r' S
    ∀ (_hgood : Integrable (fun x => u (x, t))
          (volume.restrict
            (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8 * r'))) ∧
        (∀ᵐ x ∂volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8 * r')),
          0 ≤ u (x, t)) ∧
        (∀ᵐ x ∂volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8 * r')),
          ∀ hz : (x, t) ∈ Ω,
            PParabolic.essLiminf Ω u ⟨(x, t), hz⟩ = (u (x, t) : EReal))),
      0 < M' →
        (M' : EReal) ≤ (A : EReal) + (frame.C2 : EReal) *
          essInf (fun z => (u z : EReal))
            (volume.restrict
              (intrinsicReceiver (0 : PParabolic.Space n) t r' θ')) := by
  classical
  dsimp only
  intro _hgood hM'
  let r' := geometry.radius k
  let b' := geometry.innerLower t
  let c' := geometry.innerUpper t k
  let Q := PParabolic.spaceTimeCylinder (n := n) (PParabolic.euclideanBall (8 * r')) b' c'
  let Ω := PParabolic.spaceTimeCylinder (n := n) (PParabolic.euclideanBall (8 * R)) b c
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hinner : b' < c' :=
    (geometry.innerLower_bounds t ht).2.trans (geometry.innerUpper_bounds t ht k).1
  have hQsubset : Q ⊆ Ω := by
    intro z hz
    have hzHot : z ∈
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8 * r') ×ˢ Ioo b' c' := by
      simpa only [Q, PParabolic.spaceTimeCylinder,
        PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hz
    have hzOuter := (geometry.inner_compact t ht k).2 (subset_closure hzHot)
    simpa only [Ω, PParabolic.spaceTimeCylinder,
      PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hzOuter
  have hr' : 0 < r' := by
    dsimp [r']
    exact lt_trans (half_pos hR) (geometry.radius_bounds k).1

  have hΩopen : IsOpen Ω := by
    exact (PParabolic.Analysis.isOpen_euclideanBall (8 * R)).prod isOpen_Ioo
  have hQopen : IsOpen Q := by
    exact (PParabolic.Analysis.isOpen_euclideanBall (8 * r')).prod isOpen_Ioo
  have hQeq : Q =
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8 * r') ×ˢ Ioo b' c' := by
    ext z
    simp only [Q, PParabolic.spaceTimeCylinder,
      PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq]
  have hQclosure : closure Q ⊆ Ω := by
    have hclosure : closure Q = closure
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8 * r') ×ˢ Ioo b' c') := by
      rw [hQeq]
    rw [hclosure]
    simpa only [Ω, PParabolic.spaceTimeCylinder,
      PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using
        (geometry.inner_compact t ht k).2
  have hQnonempty : Q.Nonempty := by
    refine ⟨(0, (b' + c') / 2), ?_⟩
    change PParabolic.spatialLength (0 : PParabolic.Space n) < 8 * r' ∧
      (b' + c') / 2 ∈ Ioo b' c'
    constructor
    · have hr8 : 0 < 8 * r' := by positivity
      simpa [PParabolic.Analysis.spatialLength_eq_norm] using hr8
    · constructor <;> linarith

  let q : {z : PParabolic.Space n × ℝ // z ∈ Q} → EReal := fun z =>
    PParabolic.essLiminf Ω u ⟨z.1, hQsubset z.2⟩
  have hcanonical := PParabolic.Supersolutions.Internal.LocalEnergy.Weak.essLiminf_nonneg_and_lowerSemicontinuous_and_ae_eq hn p hp Ω hΩopen u hu hu_nonneg
  dsimp only at hcanonical
  have hq : ∀ z, 0 ≤ q z := by
    intro z
    dsimp [q]
    exact hcanonical.1 ⟨z.1, hQsubset z.2⟩
  have hqLsc : LowerSemicontinuous q := by
    have h := hcanonical.2.2.2 Q hQopen hQclosure
    simpa only [q] using h

  have hcontinuousData := PParabolic.Analysis.exists_monotone_continuous_minorants_with_compact_support Q hQopen hQnonempty q hq hqLsc
  dsimp only at hcontinuousData
  rcases hcontinuousData with
    ⟨χ, h, L, _hχ, _hχmono, _hχeventually_one, _hhform, hcont, hnonneg,
      hcompact, hbelow, _hhmono, hlimit, hcollar⟩
  have hsmoothData := PParabolic.Analysis.exists_smooth_minorants_of_compactly_supported_minorants Q q h L hcont
      (fun j => (hcompact j).1) hnonneg hbelow hcollar
  dsimp only at hsmoothData
  rcases hsmoothData with ⟨ψ, a, hψproperties, _hεpositive, _hψapprox, hψbounds⟩
  have hψsmooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) :=
    fun j => (hψproperties j).1
  have hψcompact : ∀ j, HasCompactSupport (ψ j) :=
    fun j => (hψproperties j).2.1
  have hψsupport : ∀ j, tsupport (ψ j) ⊆ Q :=
    fun j => (hψproperties j).2.2.2.1
  have ha : ∀ j, 0 ≤ a j := fun j => (hψproperties j).2.2.2.2.2
  have hψbound : ∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ a j :=
    fun j z => (hψproperties j).2.2.2.2.1 z
  have hlimit' : ∀ z (hz : z ∈ Q),
      Tendsto (fun j => ((h j z : ℝ) : EReal)) atTop
        (𝓝 (PParabolic.essLiminf Ω u ⟨z, hQsubset hz⟩)) := by
    intro z hz
    simpa only [q] using hlimit z hz
  have hψlower : ∀ j z (_hz : z ∈ Q),
      ((h j z - ε j : ℝ) : EReal) ≤ (ψ j z : EReal) := by
    intro j z hz
    exact (hψbounds j z hz).1
  have hψupper : ∀ j z (hz : z ∈ Q),
      (ψ j z : EReal) ≤
        PParabolic.essLiminf Ω u ⟨z, hQsubset hz⟩ + (ε j : EReal) := by
    intro j z hz
    simpa only [q] using (hψbounds j z hz).2

  have hSelected := PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.exists_selected_penalty_paths hn p hp r' b' c' hr' hinner ψ a
    hψsmooth hψcompact hψsupport ha hψbound
  rcases hSelected with
    ⟨J, N, P, Z, d, U, w, hN, hsolution, hWit, hwcont, hwpath,
      hwbounds, herror, hUbound, _hselected⟩
  have hNge : ∀ j, 1 ≤ N j := fun j => (hN j).2
  let M' := PParabolic.Regularity.spatialAverage u r' t
  let S := c' - t
  let θ' := intrinsicClock p.val frame.C1 r' S M'
  let A := intrinsicCorrection p.val frame.C1 r' S
  have htimeTop : b' + (c' - b') = c' := by ring

  have hpointwise :=
    PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.tendsto_penalty_values_of_minorant_bounds hn p hp hR hbc geometry k t ht u hu hu_nonneg
      h hlimit' ψ a hψsmooth hψcompact hψsupport ha hψbound hψlower hψupper
      N P w U hNge hsolution hwpath hwcont herror hUbound

  have hmass := PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.tendsto_inner_slice_averages geometry k t ht u w _hgood hwcont
      (fun j z hz => (hwbounds j z hz).1)
      (by
        intro j z hz
        have hpw := hpointwise j z hz
        exact ⟨hpw.2.1, hpw.2.2⟩)

  have hmajorant :=
    PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.selected_penalty_paths_le_shifted_supersolution hn p hp hR hbc geometry k t ht u hu hu_nonneg
      ψ a hψsmooth hψcompact hψsupport ha hψbound hψupper N P w hNge hsolution
      hwpath hwcont

  have hmass_nonneg : 0 ≤ M' := hmass.1
  have hmass_seq_nonneg : ∀ j, 0 ≤ PParabolic.Regularity.spatialAverage (w j) r' t := hmass.2.1
  have hmass_tendsto : Tendsto (fun j => PParabolic.Regularity.spatialAverage (w j) r' t)
      atTop (𝓝 M') := hmass.2.2.1
  have hmass_eventually_pos : ∀ᶠ j in atTop,
      0 < PParabolic.Regularity.spatialAverage (w j) r' t := hmass.2.2.2 hM'

  have hS : 0 < S := sub_pos.mpr (geometry.innerUpper_bounds t ht k).1
  rcases frame.constants_spec with ⟨_, _, _, _, _, hC1, hC2⟩
  let m : ℕ → ℝ := fun j => PParabolic.Regularity.spatialAverage (w j) r' t
  let θseq : ℕ → ℝ := fun j => intrinsicClock p.val frame.C1 r' S (m j)
  let Aseq : ℕ → ℝ := fun _ => A
  have hclock := tendsto_intrinsic_clock_and_receiver p.val frame.C1 t hp hC1
      (0 : PParabolic.Space n) hr' hS hM' (fun _ => r') (fun _ => S) m
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => r') atTop (𝓝 r'))
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => S) atTop (𝓝 S))
      (by simpa only [m] using hmass_tendsto)
  rcases hclock with ⟨_, _, _, _, _, _, _, hθseq, hAseq, _, hcover⟩
  have hθ_tendsto : Tendsto θseq atTop (𝓝 θ') := by
    simpa [θseq, m, θ', intrinsicClock] using hθseq
  have hA_tendsto : Tendsto Aseq atTop (𝓝 A) := by
    simpa only [Aseq, A, intrinsicCorrection] using hAseq
  have hreceiver_cover : ∀ z ∈ intrinsicReceiver
      (0 : PParabolic.Space n) t r' θ',
        ∀ᶠ j in atTop, z ∈ intrinsicReceiver (0 : PParabolic.Space n) t r' (θseq j) := by
    intro z hz
    have hcover' := hcover z hz
    simpa only [θseq, intrinsicReceiver] using hcover'

  have hestimate : ∀ j, PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.bounded_harnack_estimate p frame.C1 frame.C2
      (0 : PParabolic.Space n) r' b' (c' - b') t (w j) (fun y => w j (y, t)) := by
    intro j
    rcases PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.selected_penalty_paths_energy hn p hp r' b' c' hr'
        ((geometry.innerLower_bounds t ht).2.trans (geometry.innerUpper_bounds t ht k).1)
        a ψ N P Z d w hNge hψsmooth hψbound hWit hwcont hwpath hwbounds j with
      ⟨G, _hEnergy, hWeak, hNonneg, hBounded, hPaths, hTrace, _hrest⟩
    have hT : 0 < c' - b' := sub_pos.mpr hinner
    have htrace' : ∀ ρ : ℝ, 0 < ρ → ρ < 8 * r' → ∀ s ∈ Ioo b' (b' + (c' - b')),
        MemLp (fun y => w j (y, s)) 2
          (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 ρ)) ∧
        Tendsto (fun a0 => eLpNorm (fun y => w j (y, a0) - w j (y, s)) 2
          (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 ρ)))
          (𝓝[Ioo b' (b' + (c' - b'))] s) (𝓝 0) := by
      intro ρ hρ hρ8 s hs
      have hs' : s ∈ Ioo b' c' := by simpa only [htimeTop] using hs
      simpa only [htimeTop] using hTrace ρ hρ hρ8 s hs'
    have hEstimate := frame.interior (0 : PParabolic.Space n) r' b' (c' - b')
      hr' hT (w j) G
      (by
        simpa only [PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.boundedHarnackCylinder,
          PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.boundedHarnackBall, PParabolic.spaceTimeCylinder,
          PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq,
          htimeTop] using hWeak)
      (by
        simpa only [PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.boundedHarnackCylinder,
          PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.boundedHarnackBall, PParabolic.spaceTimeCylinder,
          PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq,
          htimeTop] using hNonneg)
      (by
        simpa only [PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.boundedHarnackCylinder,
          PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.boundedHarnackBall, PParabolic.spaceTimeCylinder,
          PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq,
          htimeTop] using hBounded)
      (by simpa only [PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.boundedHarnackBall,
        PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq, htimeTop] using hPaths)
      htrace'
      t (by
        rw [htimeTop]
        exact ⟨(geometry.innerLower_bounds t ht).2,
          (geometry.innerUpper_bounds t ht k).1⟩)
    exact hEstimate

  have hineq : ∀ᶠ j in atTop,
      (m j : EReal) ≤ (Aseq j : EReal) + (frame.C2 : EReal) *
        essInf (fun z => (w j z : EReal))
          (volume.restrict (intrinsicReceiver (0 : PParabolic.Space n) t r' (θseq j))) := by
    filter_upwards [hmass_eventually_pos] with j hj
    have h := hestimate j
    simp only [PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.bounded_harnack_estimate] at h
    rw [htimeTop] at h
    change (m j = 0 ∨
      (0 < m j ∧
        (m j : EReal) ≤ (Aseq j : EReal) + (frame.C2 : EReal) *
          essInf (fun z => (w j z : EReal))
            (volume.restrict
              (intrinsicReceiver (0 : PParabolic.Space n) t r' (θseq j))))) at h
    rcases h with hzero | ⟨_hpos, hbound⟩
    · exact False.elim ((ne_of_gt hj) hzero)
    · exact hbound

  let V : Set (PParabolic.Space n × ℝ) :=
    intrinsicReceiver (0 : PParabolic.Space n) t r' θ'
  let Vseq : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    intrinsicReceiver (0 : PParabolic.Space n) t r' (θseq j)
  have hVopen : ∀ j, IsOpen (Vseq j) := by
    intro j
    change IsOpen
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (4 * r') ×ˢ
        Ioo (t + θseq j / 2) (t + θseq j))
    exact (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall _ _).prod isOpen_Ioo
  have hVseq_meas : ∀ j, MeasurableSet (Vseq j) := fun j => (hVopen j).measurableSet
  have hV_meas : MeasurableSet V := by
    change MeasurableSet
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (4 * r') ×ˢ
        Ioo (t + θ' / 2) (t + θ'))
    exact ((PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall _ _).prod
      isOpen_Ioo).measurableSet
  have hVsubset : ∀ j, Vseq j ⊆ Q := by
    intro j z hz
    rcases hz with ⟨hzx, hzt⟩
    have hθle : θseq j ≤ S := by
      dsimp [θseq, intrinsicClock]
      exact min_le_left _ _
    have hspaceBall : z.1 ∈
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8 * r') :=
      PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono 0
        (by nlinarith [hr']) hzx
    have hspace : z.1 ∈ PParabolic.euclideanBall (8 * r') := by
      simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq]
        using hspaceBall
    have htime : z.2 ∈ Ioo b' c' := by
      have hc' : t + S = c' := by
        dsimp [S, c']
        ring
      have hθnonneg : 0 ≤ θseq j := by
        dsimp [θseq, intrinsicClock]
        have hterm : 0 ≤ frame.C1 * r' ^ p.val * (m j) ^ (2 - p.val) :=
          mul_nonneg (mul_nonneg hC1.le (Real.rpow_nonneg hr'.le _))
            (Real.rpow_nonneg (hmass_seq_nonneg j) _)
        exact le_min hS.le hterm
      have hlow : b' < z.2 := by
        linarith [(geometry.innerLower_bounds t ht).2, hθnonneg, hzt.1]
      constructor
      · exact hlow
      · have hupper : t + θseq j ≤ t + S := by linarith
        rw [← hc']
        exact hzt.2.trans_le hupper
    change z ∈ PParabolic.euclideanBall (8 * r') ×ˢ Ioo b' c'
    exact ⟨hspace, htime⟩
  have hupper : ∀ᶠ j in atTop,
      ∀ᵐ z ∂volume.restrict (Vseq j), w j z ≤ u z + ε j := by
    filter_upwards with j
    have hsub : Vseq j ⊆ Q := hVsubset j
    exact ae_restrict_of_ae_restrict_of_subset hsub (hmajorant j)

  have hε_nonneg : ∀ j, 0 ≤ ε j := by
    intro j
    dsimp [ε]
    positivity
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε] using tendsto_one_div_add_atTop_nhds_zero_nat

  have hlimit := PParabolic.Analysis.le_add_mul_essInf_of_eventually_le volume V Vseq hVseq_meas
      (by
        intro z hz
        simpa only [V, Vseq, θseq, intrinsicReceiver] using
          hreceiver_cover z hz)
      u w m Aseq ε M' A frame.C2 hC2 hmass_tendsto hA_tendsto
      hε_nonneg hε_tendsto hineq hupper hV_meas
  simpa only [V, M', A] using hlimit

end PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants
end
