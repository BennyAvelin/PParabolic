/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.PerronOrder
public import PParabolic.Dirichlet.Comparison.Pasting
public import PParabolic.Boundary.Sufficiency.DivergenceRegularityLocalPerronBound
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialProperties
public import PParabolic.Supersolutions.SuperConstantFutureExtension
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency

public section
noncomputable section
namespace Wiener.Sufficiency
open Set Filter Wiener
open scoped Topology ENNReal

private theorem pastedMinimum_const_lsc_of_collar {n : ℕ}
    (U G : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U) (hG : IsOpen G) (_hGU : G ⊆ U)
    (v : PParabolic.Space n × ℝ → EReal) (hv : LowerSemicontinuousOn v G) (c : ℝ)
    (hpatch : ∀ z ∈ U, z ∈ closure G → z ∉ G →
      ∀ᶠ y in 𝓝 z, y ∈ G → v y = (c : EReal)) :
    LowerSemicontinuousOn (PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G
      (fun _ => (c : EReal)) v) U := by
  intro z hz
  apply lowerSemicontinuousWithinAt_iff.mpr
  intro a ha
  by_cases hzG : z ∈ G
  · have hGnhds : G ∈ 𝓝 z := hG.mem_nhds hzG
    have hpair : a < (c : EReal) ∧ a < v z := by
      simpa [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzG] using ha
    have hvev := (lowerSemicontinuousWithinAt_iff.mp (hv z hzG)) a hpair.2
    have hvev' : ∀ᶠ y in 𝓝 z, a < v y := by
      simpa only [nhdsWithin_eq_nhds.mpr hGnhds] using hvev
    have hvevU : ∀ᶠ y in 𝓝[U] z, a < v y :=
      hvev'.filter_mono nhdsWithin_le_nhds
    have hGevU : ∀ᶠ y in 𝓝[U] z, y ∈ G :=
      (Filter.eventually_of_mem hGnhds (fun _ hy => hy)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hvevU, hGevU] with y hyv hyG
    simpa [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hyG] using lt_min hpair.1 hyv
  · by_cases hzcl : z ∈ closure G
    · have hsevent := hpatch z hz hzcl hzG
      have hseventU : ∀ᶠ y in 𝓝[U] z, y ∈ G → v y = (c : EReal) :=
        hsevent.filter_mono nhdsWithin_le_nhds
      have hval : PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (c : EReal)) v z =
          (c : EReal) := by simp [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzG]
      have hac : a < (c : EReal) := by simpa [hval] using ha
      filter_upwards [hseventU] with y hy
      by_cases hyG : y ∈ G
      · simp [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hyG, hy hyG, hac]
      · simpa [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hyG] using hac
    · have hOpen : IsOpen (closure G)ᶜ := isClosed_closure.isOpen_compl
      have hnevent : ∀ᶠ y in 𝓝[U] z, y ∉ G :=
        (Filter.eventually_of_mem (hOpen.mem_nhds hzcl)
          (fun y hy => fun hyG => hy (subset_closure hyG))).filter_mono nhdsWithin_le_nhds
      have hval : PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (c : EReal)) v z =
          (c : EReal) := by simp [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzG]
      have hac : a < (c : EReal) := by simpa [hval] using ha
      filter_upwards [hnevent] with y hy
      simpa [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hy] using hac

private theorem compactPotential_local_paste_collar {n : ℕ}
    (d : PParabolic.CapacityDatum n) (U : Set (PParabolic.Space n × ℝ))
    (G : Set (PParabolic.Space n × ℝ))
    (hUneg : ∀ z ∈ U, z.2 < 0)
    (htop : 0 < d.top)
    (hG : G = U ∩ PParabolic.Capacity.cylinder d)
    (b M : ℝ) (hmargin : M < b + d.height)
    (P : PParabolic.Space n × ℝ → ℝ)
    (hstrip : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ PParabolic.euclideanBall d.radius,
      ∀ t ∈ Ioo d.bottom (d.bottom + η), P (x,t) = 0)
    (hlateral : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ PParabolic.euclideanBall d.radius, d.radius-δ < PParabolic.spatialLength x →
        ∀ t : ℝ, d.bottom < t → |P (x,t)| < η) :
    ∀ z ∈ U, z ∈ closure G → z ∉ G →
      ∀ᶠ y in 𝓝 z, y ∈ G →
        ((min M (b + d.height - P y) : ℝ) : EReal) = (M : EReal) := by
  intro z hz hzcl hznot
  have hzCylinderClosure : z ∈ closure (PParabolic.Capacity.cylinder d) :=
    (closure_mono (by rw [hG]; exact inter_subset_right)) hzcl
  have hzProduct : z ∈ closure (PParabolic.euclideanBall d.radius) ×ˢ Icc d.bottom d.top := by
    simpa [PParabolic.Capacity.cylinder, PParabolic.spaceTimeCylinder,
      closure_prod_eq, closure_Ioo d.bottom_lt_top.ne] using hzCylinderClosure
  have hzLenLe : PParabolic.spatialLength z.1 ≤ d.radius := by
    have hcont : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    have hclosure : closure (PParabolic.euclideanBall d.radius) ⊆
        {x : PParabolic.Space n | PParabolic.spatialLength x ≤ d.radius} :=
      closure_minimal (by intro x hx; change PParabolic.spatialLength x < d.radius at hx; exact le_of_lt hx)
        (isClosed_Iic.preimage hcont)
    exact hclosure hzProduct.1
  by_cases hbottomEq : z.2 = d.bottom
  · obtain ⟨η, hη, hzero⟩ := hstrip
    let s : Set (PParabolic.Space n × ℝ) := {y | y.2 < d.bottom + η}
    have hsOpen : IsOpen s := isOpen_Iio.preimage continuous_snd
    have hs : s ∈ 𝓝 z := hsOpen.mem_nhds (by
      change z.2 < d.bottom + η
      rw [hbottomEq]
      linarith)
    filter_upwards [hs] with y hy hyG
    rw [hG] at hyG
    have hyBall : y.1 ∈ PParabolic.euclideanBall d.radius := by
      have h := hyG.2
      change y.1 ∈ PParabolic.euclideanBall d.radius ∧ y.2 ∈ Ioo d.bottom d.top at h
      exact h.1
    have hyTime : y.2 ∈ Ioo d.bottom (d.bottom + η) := by
      constructor
      · have h := hyG.2
        change y.1 ∈ PParabolic.euclideanBall d.radius ∧ y.2 ∈ Ioo d.bottom d.top at h
        exact h.2.1
      · exact hy
    have hPzero : P y = 0 := hzero y.1 hyBall y.2 hyTime
    have hmin : min M (b + d.height - P y) = M := by
      rw [hPzero]
      exact min_eq_left (by linarith [hmargin])
    exact congrArg (fun r : ℝ => (r : EReal)) hmin
  · have hBottomNe : d.bottom ≠ z.2 := fun he => hbottomEq he.symm
    have hTimeBottom : d.bottom < z.2 := lt_of_le_of_ne hzProduct.2.1 hBottomNe
    have hTimeTop : z.2 < d.top := by linarith [hUneg z hz, htop, hzProduct.2.2]
    have hzNotBall : z.1 ∉ PParabolic.euclideanBall d.radius := by
      intro hx
      apply hznot
      rw [hG]
      refine ⟨hz, ?_⟩
      exact ⟨hx, hTimeBottom, hTimeTop⟩
    have hzLengthEq : PParabolic.spatialLength z.1 = d.radius := by
      apply le_antisymm hzLenLe
      exact le_of_not_gt hzNotBall
    obtain ⟨δ, hδ, hsmall⟩ := hlateral (b + d.height - M) (by linarith)
    let s : Set (PParabolic.Space n × ℝ) := {y | d.radius - δ < PParabolic.spatialLength y.1}
    have hcont : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    have hsOpen : IsOpen s := isOpen_Ioi.preimage (hcont.comp continuous_fst)
    have hs : s ∈ 𝓝 z := hsOpen.mem_nhds (by
      change d.radius - δ < PParabolic.spatialLength z.1
      rw [hzLengthEq]
      linarith)
    filter_upwards [hs] with y hy hyG
    rw [hG] at hyG
    have hyBall : y.1 ∈ PParabolic.euclideanBall d.radius := by
      have h := hyG.2
      change y.1 ∈ PParabolic.euclideanBall d.radius ∧ y.2 ∈ Ioo d.bottom d.top at h
      exact h.1
    have hyTime : d.bottom < y.2 := by
      have h := hyG.2
      change y.1 ∈ PParabolic.euclideanBall d.radius ∧ y.2 ∈ Ioo d.bottom d.top at h
      exact h.2.1
    have hsmallY := hsmall y.1 hyBall (by
      change d.radius - δ < PParabolic.spatialLength y.1 at hy
      exact hy) y.2 hyTime
    have hPY : P y < b + d.height - M := (abs_lt.mp hsmallY).2
    have hmin : min M (b + d.height - P y) = M := by
      apply min_eq_left
      linarith
    exact congrArg (fun r : ℝ => (r : EReal)) hmin

/-- Collar condition for pasting the truncated competitor into the constant `M` when every point of `U` lies before
the top of the cylinder: near each point of `U` on the boundary of `G`, the competitor equals `M` on `G`. This is
`compactPotential_local_paste_collar` with the hypothesis `t < top` in place of `t < 0` (proof of `prop:sufficiency`). -/
private theorem compactPotential_local_paste_collar_of_lt_top {n : ℕ}
    (d : PParabolic.CapacityDatum n) (U : Set (PParabolic.Space n × ℝ))
    (G : Set (PParabolic.Space n × ℝ))
    (hUtop : ∀ z ∈ U, z.2 < d.top)
    (hG : G = U ∩ PParabolic.Capacity.cylinder d)
    (b M : ℝ) (hmargin : M < b + d.height)
    (P : PParabolic.Space n × ℝ → ℝ)
    (hstrip : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ PParabolic.euclideanBall d.radius,
      ∀ t ∈ Ioo d.bottom (d.bottom + η), P (x,t) = 0)
    (hlateral : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ PParabolic.euclideanBall d.radius, d.radius-δ < PParabolic.spatialLength x →
        ∀ t : ℝ, d.bottom < t → |P (x,t)| < η) :
    ∀ z ∈ U, z ∈ closure G → z ∉ G →
      ∀ᶠ y in 𝓝 z, y ∈ G →
        ((min M (b + d.height - P y) : ℝ) : EReal) = (M : EReal) := by
  intro z hz hzcl hznot
  have hzCylinderClosure : z ∈ closure (PParabolic.Capacity.cylinder d) :=
    (closure_mono (by rw [hG]; exact inter_subset_right)) hzcl
  have hzProduct : z ∈ closure (PParabolic.euclideanBall d.radius) ×ˢ Icc d.bottom d.top := by
    simpa [PParabolic.Capacity.cylinder, PParabolic.spaceTimeCylinder,
      closure_prod_eq, closure_Ioo d.bottom_lt_top.ne] using hzCylinderClosure
  have hzLenLe : PParabolic.spatialLength z.1 ≤ d.radius := by
    have hcont : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    have hclosure : closure (PParabolic.euclideanBall d.radius) ⊆
        {x : PParabolic.Space n | PParabolic.spatialLength x ≤ d.radius} :=
      closure_minimal (by intro x hx; change PParabolic.spatialLength x < d.radius at hx; exact le_of_lt hx)
        (isClosed_Iic.preimage hcont)
    exact hclosure hzProduct.1
  by_cases hbottomEq : z.2 = d.bottom
  · obtain ⟨η, hη, hzero⟩ := hstrip
    let s : Set (PParabolic.Space n × ℝ) := {y | y.2 < d.bottom + η}
    have hsOpen : IsOpen s := isOpen_Iio.preimage continuous_snd
    have hs : s ∈ 𝓝 z := hsOpen.mem_nhds (by
      change z.2 < d.bottom + η
      rw [hbottomEq]
      linarith)
    filter_upwards [hs] with y hy hyG
    rw [hG] at hyG
    have hyBall : y.1 ∈ PParabolic.euclideanBall d.radius := by
      have h := hyG.2
      change y.1 ∈ PParabolic.euclideanBall d.radius ∧ y.2 ∈ Ioo d.bottom d.top at h
      exact h.1
    have hyTime : y.2 ∈ Ioo d.bottom (d.bottom + η) := by
      constructor
      · have h := hyG.2
        change y.1 ∈ PParabolic.euclideanBall d.radius ∧ y.2 ∈ Ioo d.bottom d.top at h
        exact h.2.1
      · exact hy
    have hPzero : P y = 0 := hzero y.1 hyBall y.2 hyTime
    have hmin : min M (b + d.height - P y) = M := by
      rw [hPzero]
      exact min_eq_left (by linarith [hmargin])
    exact congrArg (fun r : ℝ => (r : EReal)) hmin
  · have hBottomNe : d.bottom ≠ z.2 := fun he => hbottomEq he.symm
    have hTimeBottom : d.bottom < z.2 := lt_of_le_of_ne hzProduct.2.1 hBottomNe
    have hTimeTop : z.2 < d.top := hUtop z hz
    have hzNotBall : z.1 ∉ PParabolic.euclideanBall d.radius := by
      intro hx
      apply hznot
      rw [hG]
      refine ⟨hz, ?_⟩
      exact ⟨hx, hTimeBottom, hTimeTop⟩
    have hzLengthEq : PParabolic.spatialLength z.1 = d.radius := by
      apply le_antisymm hzLenLe
      exact le_of_not_gt hzNotBall
    obtain ⟨δ, hδ, hsmall⟩ := hlateral (b + d.height - M) (by linarith)
    let s : Set (PParabolic.Space n × ℝ) := {y | d.radius - δ < PParabolic.spatialLength y.1}
    have hcont : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    have hsOpen : IsOpen s := isOpen_Ioi.preimage (hcont.comp continuous_fst)
    have hs : s ∈ 𝓝 z := hsOpen.mem_nhds (by
      change d.radius - δ < PParabolic.spatialLength z.1
      rw [hzLengthEq]
      linarith)
    filter_upwards [hs] with y hy hyG
    rw [hG] at hyG
    have hyBall : y.1 ∈ PParabolic.euclideanBall d.radius := by
      have h := hyG.2
      change y.1 ∈ PParabolic.euclideanBall d.radius ∧ y.2 ∈ Ioo d.bottom d.top at h
      exact h.1
    have hyTime : d.bottom < y.2 := by
      have h := hyG.2
      change y.1 ∈ PParabolic.euclideanBall d.radius ∧ y.2 ∈ Ioo d.bottom d.top at h
      exact h.2.1
    have hsmallY := hsmall y.1 hyBall (by
      change d.radius - δ < PParabolic.spatialLength y.1 at hy
      exact hy) y.2 hyTime
    have hPY : P y < b + d.height - M := (abs_lt.mp hsmallY).2
    have hmin : min M (b + d.height - P y) = M := by
      apply min_eq_left
      linarith
    exact congrArg (fun r : ℝ => (r : EReal)) hmin

private theorem real_neg_min_identity (M b H P : ℝ) :
    -min M (-b + H - P) = max (-M) (b - H + P) := by
  by_cases h : M ≤ -b + H - P
  · have hMax : b - H + P ≤ -M := by linarith
    rw [min_eq_left h, max_eq_left hMax]
  · have h' : -b + H - P < M := lt_of_not_ge h
    have hMax : -M ≤ b - H + P := by linarith
    rw [min_eq_right h'.le, max_eq_right hMax]
    linarith

/-- Perron application to the globally pasted source competitors. The source
choice inequalities and local oscillation are explicit inputs; Perron-class
membership follows from the compact potential, its boundary traces, and the
pasting comparison estimate. -/
theorem _root_.PParabolic.Boundary.Internal.Sufficiency.divergenceRegularity_sourcePotential_globalPerronUseSite {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Theta : Set (PParabolic.Space n × ℝ)) (hTheta : IsOpen Theta)
    (hThetaBdd : Bornology.IsBounded Theta)
    (d : PParabolic.CapacityDatum n) (htop : 0 < d.top)
    (hKoutside : d.compactSet ⊆ Thetaᶜ)
    (f : ContinuousMap (frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Theta)) ℝ)
    (hOrigin : ((0 : PParabolic.Space n), 0) ∈ frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Theta))
    (f0 ε M : ℝ)
    (hMbound : ∀ ξ, |f ξ| < M)
    (hUpperMargin : M < f0 + ε + d.height)
    (hLowerMargin : M < -f0 + ε + d.height)
    (hOsc : ∀ ξ : frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Theta),
      (ξ : PParabolic.Space n × ℝ) ∈ closure (PParabolic.Capacity.cylinder d) → |f ξ - f0| < ε) :
    let D := PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Theta
    let G := D ∩ PParabolic.Capacity.cylinder d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle d) z).toReal
    let U : PParabolic.Space n × ℝ → EReal := fun z =>
      PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (M : EReal))
        (fun y => ((min M (f0 + ε + d.height - P y) : ℝ) : EReal)) z
    let V : PParabolic.Space n × ℝ → EReal := fun z =>
      -PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (M : EReal))
        (fun y => ((min M (-f0 + ε + d.height - P y) : ℝ) : EReal)) z
    U ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p D f ∧
    V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p D f ∧
    (∀ z ∈ D, z ∈ G → U z =
      ((min M (f0 + ε + d.height - P z) : ℝ) : EReal)) ∧
    (∀ z ∈ D, z ∉ G → U z = (M : EReal)) ∧
    (∀ z ∈ D, z ∈ G → V z =
      ((max (-M) (f0 - ε - d.height + P z) : ℝ) : EReal)) ∧
    (∀ z ∈ D, z ∉ G → V z = (-M : EReal)) ∧
    ∀ z ∈ D,
      V z ≤ PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p D f z ∧
      PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p D f z ≤
        PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p D f z ∧
      PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p D f z ≤ U z := by
  classical
  let D : Set (PParabolic.Space n × ℝ) := PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Theta
  let G : Set (PParabolic.Space n × ℝ) := D ∩ PParabolic.Capacity.cylinder d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom
      (PParabolic.Capacity.obstacle d) z).toReal
  let Uloc : PParabolic.Space n × ℝ → EReal := fun y =>
    ((min M (f0 + ε + d.height - P y) : ℝ) : EReal)
  let Wloc : PParabolic.Space n × ℝ → EReal := fun y =>
    ((min M (-f0 + ε + d.height - P y) : ℝ) : EReal)
  let U : PParabolic.Space n × ℝ → EReal :=
    PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (M : EReal)) Uloc
  let V : PParabolic.Space n × ℝ → EReal := fun y =>
    -PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (M : EReal)) Wloc y
  have hDopen : IsOpen D := by
    change IsOpen (Theta ∩ {z : PParabolic.Space n × ℝ | z.2 < 0})
    exact hTheta.inter (isOpen_Iio.preimage continuous_snd)
  have hDbdd : Bornology.IsBounded D := hThetaBdd.subset inter_subset_left
  have hDne : D.Nonempty := by
    by_contra hne
    have hDempty : PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Theta = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp (by simpa [D] using hne)
    have hcl := frontier_subset_closure hOrigin
    rw [hDempty] at hcl
    simp at hcl
  have hGU : G ⊆ D := inter_subset_left
  have hGopen : IsOpen G := by
    change IsOpen (D ∩ (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom d.top))
    exact hDopen.inter ((PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioo)
  have hProps := PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p hp d
  dsimp only at hProps
  rcases hProps with ⟨_, hBounds, _, _, hStrip, _, hLateral⟩
  have hLocalUp := PParabolic.Boundary.Internal.Sufficiency.divergenceRegularity_sourcePotential_perronUseSite
    hn p hp Theta hTheta d hKoutside M f0 ε |>.1
  have hLocalDown := PParabolic.Boundary.Internal.Sufficiency.divergenceRegularity_sourcePotential_perronUseSite
    hn p hp Theta hTheta d hKoutside M (-f0) ε |>.1
  have hLocalUp' : PParabolic.IsSuperparabolic p G Uloc := by
    simpa [G, D, Uloc, P, PParabolic.Supersolutions.Internal.Comparison.negativeTimePart,
      PParabolic.Capacity.cylinder, PParabolic.spaceTimeCylinder,
      PParabolic.Capacity.obstacle] using hLocalUp
  have hLocalDown' : PParabolic.IsSuperparabolic p G Wloc := by
    simpa [G, D, Wloc, P, PParabolic.Supersolutions.Internal.Comparison.negativeTimePart,
      PParabolic.Capacity.cylinder, PParabolic.spaceTimeCylinder,
      PParabolic.Capacity.obstacle] using hLocalDown
  have hDneg : ∀ z ∈ D, z.2 < 0 := fun _ hz => hz.2
  have hCollarUp := Wiener.Sufficiency.compactPotential_local_paste_collar d D G hDneg htop rfl
    (f0 + ε) M hUpperMargin P hStrip hLateral
  have hCollarDown := Wiener.Sufficiency.compactPotential_local_paste_collar d D G hDneg htop rfl
    (-f0 + ε) M hLowerMargin P hStrip hLateral
  have hLscUp : LowerSemicontinuousOn U D :=
    Wiener.Sufficiency.pastedMinimum_const_lsc_of_collar D G hDopen hGopen hGU Uloc hLocalUp'.1 M
      (by
        intro z hz hzcl hznot
        exact hCollarUp z hz hzcl hznot)
  have hLscDown : LowerSemicontinuousOn
      (PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (M : EReal)) Wloc) D :=
    Wiener.Sufficiency.pastedMinimum_const_lsc_of_collar D G hDopen hGopen hGU Wloc hLocalDown'.1 M
      (by
        intro z hz hzcl hznot
        exact hCollarDown z hz hzcl hznot)
  have hPasteUp := PParabolic.Dirichlet.Internal.Comparison.pasted_minimum_comparison_step
    hn p hp D G hDopen hGopen hGU (fun _ => (M : EReal)) Uloc
    (PParabolic.IsSuperparabolic.const p D hDopen M)
    hLocalUp' hLscUp
  have hCompareUp : ∀ (lo hi : PParabolic.Space n) (s t : ℝ), (∀ i, lo i < hi i) → s < t →
      closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) ⊆ D →
      ∀ h, ContinuousOn h (closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)) →
        PParabolic.IsPParabolic p
          (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) h →
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t, (h z : EReal) ≤ U z) →
        ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi s t, (h z : EReal) ≤ U z := by
    rcases hPasteUp with ⟨hNoBot, _, _, hDense, hCompare⟩
    intro lo hi s t hlohi hst hbox h hc hpara hbd z hz
    have hparts := hCompare lo hi s t hlohi hst hbox h hc hpara hbd
    by_cases hzG : z ∈ G
    · have hconst := hparts.1 z hz
      have hlocal := hparts.2 z ⟨hz, hzG⟩
      change (h z : EReal) ≤
        PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (M : EReal)) Uloc z
      simp only [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, if_pos hzG]
      exact le_min hconst hlocal
    · simpa [U, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzG] using hparts.1 z hz
  have hSuperUp : PParabolic.IsSuperparabolic p D U := by
    rcases hPasteUp with ⟨hNoBot, _, _, hDense, _⟩
    exact ⟨hLscUp, hNoBot, hDense, hCompareUp⟩
  have hPasteDown := PParabolic.Dirichlet.Internal.Comparison.pasted_minimum_comparison_step
    hn p hp D G hDopen hGopen hGU (fun _ => (M : EReal)) Wloc
    (PParabolic.IsSuperparabolic.const p D hDopen M)
    hLocalDown' hLscDown
  have hNegIdentity : (fun z => -V z) =
      PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (M : EReal)) Wloc := by
    funext z
    simp [V]
  have hSubDown : PParabolic.IsSubparabolic p D V := by
    change PParabolic.IsSuperparabolic p D (fun z => -V z)
    have hCompareDown : ∀ (lo hi : PParabolic.Space n) (s t : ℝ), (∀ i, lo i < hi i) → s < t →
        closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) ⊆ D →
        ∀ h, ContinuousOn h (closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)) →
          PParabolic.IsPParabolic p
            (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) h →
          (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t, (h z : EReal) ≤
            PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (M : EReal)) Wloc z) →
          ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi s t, (h z : EReal) ≤
            PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (M : EReal)) Wloc z := by
      rcases hPasteDown with ⟨_, _, _, _, hCompare⟩
      intro lo hi s t hlohi hst hbox h hc hpara hbd z hz
      have hparts := hCompare lo hi s t hlohi hst hbox h hc hpara hbd
      by_cases hzG : z ∈ G
      · have hconst := hparts.1 z hz
        have hlocal := hparts.2 z ⟨hz, hzG⟩
        change (h z : EReal) ≤
          PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (M : EReal)) Wloc z
        simp only [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, if_pos hzG]
        exact le_min hconst hlocal
      · simpa [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzG] using hparts.1 z hz
    rcases hPasteDown with ⟨hNoBot, _, _, hDense, _⟩
    rw [hNegIdentity]
    exact ⟨hLscDown, hNoBot, hDense, hCompareDown⟩
  have hPbounds (y : G) : 0 ≤ P y.val ∧ P y.val ≤ d.height := by
    have hcont : y.val ∈ PParabolic.Capacity.continuation d := by
      change y.val.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < y.val.2
      have hy := y.property.2
      change y.val.1 ∈ PParabolic.euclideanBall d.radius ∧ y.val.2 ∈ Ioo d.bottom d.top at hy
      exact ⟨hy.1, hy.2.1⟩
    exact hBounds y.val hcont
  have hUbddBelow : ∃ c : ℝ, ∀ z ∈ D, (c : EReal) ≤ U z := by
    refine ⟨min M (f0 + ε), ?_⟩
    intro z hz
    by_cases hzG : z ∈ G
    · have hP := hPbounds ⟨z, hzG⟩
      have hP' : P z ≤ d.height := by simpa using hP.2
      change (min M (f0 + ε) : EReal) ≤
        PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (M : EReal)) Uloc z
      simp only [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, if_pos hzG]
      apply le_min
      · exact EReal.coe_le_coe_iff.mpr (min_le_left M (f0 + ε))
      · apply EReal.coe_le_coe_iff.mpr
        exact min_le_min le_rfl (by linarith [hP'])
    · simp [U, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzG]
  have hVbddAbove : ∃ c : ℝ, ∀ z ∈ D, V z ≤ (c : EReal) := by
    refine ⟨max (-M) (f0 - ε), ?_⟩
    intro z hz
    by_cases hzG : z ∈ G
    · have hP := hPbounds ⟨z, hzG⟩
      have hP' : P z ≤ d.height := by simpa using hP.2
      have hid := Wiener.Sufficiency.real_neg_min_identity M (f0 - ε) d.height (P z)
      have hid' : -min M (-f0 + ε + d.height - P z) =
          max (-M) (f0 - ε - d.height + P z) := by
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hid
      have hreal : -min M (-f0 + ε + d.height - P z) ≤ max (-M) (f0 - ε) := by
        rw [hid']
        exact max_le_max le_rfl (by linarith [hP'])
      simpa [V, Wloc, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzG, EReal.coe_neg,
        min_assoc, min_self] using
        (EReal.coe_le_coe_iff.mpr hreal)
    · simp [V, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzG]
      exact EReal.coe_le_coe_iff.mpr (le_max_left (-M) (f0 - ε))
  have hBoundaryUp : ∀ ξ : frontier D,
      Filter.liminf U (𝓝[D] (ξ : PParabolic.Space n × ℝ)) ≥ (f ξ : EReal) := by
    intro ξ
    by_cases hcl : (ξ : PParabolic.Space n × ℝ) ∈ closure G
    · have hosc := hOsc ξ (closure_mono (show G ⊆ PParabolic.Capacity.cylinder d from inter_subset_right) hcl)
      have hev : ∀ᶠ y in 𝓝[D] (ξ : PParabolic.Space n × ℝ), (f ξ : EReal) ≤ U y := by
        filter_upwards [eventually_mem_nhdsWithin] with y hy
        by_cases hyG : y ∈ G
        · have hP := hPbounds ⟨y, hyG⟩
          have hbase : f ξ < f0 + ε + d.height - P y := by
            have hosc' : f ξ < f0 + ε := by
              have hp := (abs_lt.mp hosc).2
              linarith
            linarith [hP.2]
          have hMf : f ξ < M := (abs_lt.mp (hMbound ξ)).2
          have hloc' : f ξ ≤ min M (f0 + ε + d.height - P y) :=
            le_min hMf.le hbase.le
          change (f ξ : EReal) ≤
            PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (M : EReal)) Uloc y
          simp only [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, if_pos hyG]
          simpa [Uloc, min_assoc, min_self] using EReal.coe_le_coe_iff.mpr hloc'
        · have hfM : f ξ ≤ M := (abs_lt.mp (hMbound ξ)).2.le
          simp only [U, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, if_neg hyG]
          exact EReal.coe_le_coe_iff.mpr hfM
      exact Filter.le_liminf_of_le (h := hev)
    · have hev : ∀ᶠ y in 𝓝[D] (ξ : PParabolic.Space n × ℝ), (f ξ : EReal) ≤ U y := by
        have hOpen : IsOpen (closure G)ᶜ := isClosed_closure.isOpen_compl
        have hAway : ∀ᶠ y in 𝓝[D] (ξ : PParabolic.Space n × ℝ), y ∈ (closure G)ᶜ :=
          (Filter.eventually_of_mem (hOpen.mem_nhds hcl) (fun _ hy => hy)).filter_mono
            nhdsWithin_le_nhds
        filter_upwards [hAway, eventually_mem_nhdsWithin] with y hyOpen hyD
        have hyG : y ∉ G := by
          intro hyG
          exact hyOpen (subset_closure hyG)
        have hfM : f ξ ≤ M := (abs_lt.mp (hMbound ξ)).2.le
        simp only [U, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, if_neg hyG]
        exact EReal.coe_le_coe_iff.mpr hfM
      exact Filter.le_liminf_of_le (h := hev)
  have hBoundaryDown : ∀ ξ : frontier D,
      Filter.limsup V (𝓝[D] (ξ : PParabolic.Space n × ℝ)) ≤ (f ξ : EReal) := by
    intro ξ
    by_cases hcl : (ξ : PParabolic.Space n × ℝ) ∈ closure G
    · have hosc := hOsc ξ (closure_mono (show G ⊆ PParabolic.Capacity.cylinder d from inter_subset_right) hcl)
      have hev : ∀ᶠ y in 𝓝[D] (ξ : PParabolic.Space n × ℝ), V y ≤ (f ξ : EReal) := by
        filter_upwards [eventually_mem_nhdsWithin] with y hy
        by_cases hyG : y ∈ G
        · have hP := hPbounds ⟨y, hyG⟩
          have hbase : f0 - ε - d.height + P y < f ξ := by
            have hosc' : f0 - ε < f ξ := by
              have hp := (abs_lt.mp hosc).1
              linarith
            linarith
          have hmin : max (-M) (f0 - ε - d.height + P y) ≤ f ξ :=
            max_le (by linarith [(abs_lt.mp (hMbound ξ)).1]) (le_of_lt hbase)
          have hreal : -min M (-f0 + ε + d.height - P y) ≤ f ξ := by
            have hid := Wiener.Sufficiency.real_neg_min_identity M (f0 - ε) d.height (P y)
            have hid' : -min M (-f0 + ε + d.height - P y) =
                max (-M) (f0 - ε - d.height + P y) := by
              simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hid
            rw [hid']
            exact hmin
          simpa [V, Wloc, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hyG, EReal.coe_neg,
            min_assoc, min_self] using (EReal.coe_le_coe_iff.mpr hreal)
        · have hMneg : -M < f ξ := (abs_lt.mp (hMbound ξ)).1
          simp [V, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hyG]
          exact EReal.coe_le_coe_iff.mpr hMneg.le
      exact Filter.limsup_le_of_le (h := hev)
    · have hev : ∀ᶠ y in 𝓝[D] (ξ : PParabolic.Space n × ℝ), V y ≤ (f ξ : EReal) := by
        have hOpen : IsOpen (closure G)ᶜ := isClosed_closure.isOpen_compl
        have hAway : ∀ᶠ y in 𝓝[D] (ξ : PParabolic.Space n × ℝ), y ∈ (closure G)ᶜ :=
          (Filter.eventually_of_mem (hOpen.mem_nhds hcl) (fun _ hy => hy)).filter_mono
            nhdsWithin_le_nhds
        filter_upwards [hAway, eventually_mem_nhdsWithin] with y hyOpen hyD
        have hyG : y ∉ G := by
          intro hyG
          exact hyOpen (subset_closure hyG)
        have hMneg : -M < f ξ := (abs_lt.mp (hMbound ξ)).1
        simp [V, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hyG]
        exact EReal.coe_le_coe_iff.mpr hMneg.le
      exact Filter.limsup_le_of_le (h := hev)
  have hUclass : U ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p D f := by
    change PParabolic.IsSuperparabolic p D U ∧
      (∃ c : ℝ, ∀ z ∈ D, (c : EReal) ≤ U z) ∧
      ∀ ξ : frontier D, Filter.liminf U (𝓝[D] (ξ : PParabolic.Space n × ℝ)) ≥ (f ξ : EReal)
    exact ⟨hSuperUp, hUbddBelow, hBoundaryUp⟩
  have hVclass : V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p D f := by
    change PParabolic.IsSubparabolic p D V ∧
      (∃ c : ℝ, ∀ z ∈ D, V z ≤ (c : EReal)) ∧
      ∀ ξ : frontier D, Filter.limsup V (𝓝[D] (ξ : PParabolic.Space n × ℝ)) ≤ (f ξ : EReal)
    exact ⟨hSubDown, hVbddAbove, hBoundaryDown⟩
  have hSourceUpperIn : ∀ z : PParabolic.Space n × ℝ, z ∈ D → z ∈ G → U z =
      ((min M (f0 + ε + d.height - P z) : ℝ) : EReal) := by
    intro z hz hzG
    simp only [U, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, if_pos hzG]
    rw [min_eq_right (EReal.coe_le_coe_iff.mpr (min_le_left M _))]
  have hSourceUpperOut : ∀ z : PParabolic.Space n × ℝ, z ∈ D → z ∉ G → U z =
      (M : EReal) := by
    intro z hz hzG
    change PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (M : EReal)) Uloc z =
      (M : EReal)
    simp only [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, if_neg hzG]
  have hSourceUpper : (∀ z ∈ D, z ∈ G → U z =
      ((min M (f0 + ε + d.height - P z) : ℝ) : EReal)) ∧
      (∀ z ∈ D, z ∉ G → U z = (M : EReal)) :=
    ⟨hSourceUpperIn, hSourceUpperOut⟩
  have hSourceLowerIn : ∀ z : PParabolic.Space n × ℝ, z ∈ D → z ∈ G → V z =
      ((max (-M) (f0 - ε - d.height + P z) : ℝ) : EReal) := by
    intro z hz hzG
    simp only [V, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, if_pos hzG]
    have hWloc : Wloc z ≤ (M : EReal) :=
      EReal.coe_le_coe_iff.mpr (min_le_left M (-f0 + ε + d.height - P z))
    have hid := Wiener.Sufficiency.real_neg_min_identity M (f0 - ε) d.height (P z)
    have hid' : -min M (-f0 + ε + d.height - P z) =
        max (-M) (f0 - ε - d.height + P z) := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hid
    rw [min_eq_right hWloc]
    change -((min M (-f0 + ε + d.height - P z) : ℝ) : EReal) =
      ((max (-M) (f0 - ε - d.height + P z) : ℝ) : EReal)
    rw [← EReal.coe_neg]
    exact congrArg (fun r : ℝ => (r : EReal)) hid'
  have hSourceLowerOut : ∀ z : PParabolic.Space n × ℝ, z ∈ D → z ∉ G → V z =
      (-M : EReal) := by
    intro z hz hzG
    change -(PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (M : EReal)) Wloc z) =
      (-M : EReal)
    simp only [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, if_neg hzG]
  have hSourceLower : (∀ z ∈ D, z ∈ G → V z =
      ((max (-M) (f0 - ε - d.height + P z) : ℝ) : EReal)) ∧
      (∀ z ∈ D, z ∉ G → V z = (-M : EReal)) :=
    ⟨hSourceLowerIn, hSourceLowerOut⟩
  have hOrder := PParabolic.Perron.Internal.PotentialTheory.perron_order_source hn p hp D hDne hDopen hDbdd f
  refine ⟨hUclass, hVclass, hSourceUpper.1, hSourceUpper.2,
    hSourceLower.1, hSourceLower.2, ?_⟩
  intro z hz
  exact hOrder.2.2.2 V hVclass U hUclass z hz

/-- The truncated competitor pasted into the constant `M` is superparabolic in `Θ ∩ {t < top}`, lies between
`min M b` and `M` there, equals the competitor on `Θ ∩ Q*` and `M` off it (proof of `prop:sufficiency`). -/
private theorem divergenceRegularity_upperCompetitor_past {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Theta : Set (PParabolic.Space n × ℝ)) (hTheta : IsOpen Theta)
    (d : PParabolic.CapacityDatum n) (hKoutside : d.compactSet ⊆ Thetaᶜ)
    (b M : ℝ) (hmargin : M < b + d.height) :
    let G := Theta ∩ PParabolic.Capacity.cylinder d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let W : PParabolic.Space n × ℝ → EReal :=
      PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (M : EReal))
        (fun y => ((min M (b + d.height - P y) : ℝ) : EReal))
    PParabolic.IsSuperparabolic p (Theta ∩ {z | z.2 < d.top}) W ∧
    (∀ z ∈ Theta ∩ {z | z.2 < d.top}, ((min M b : ℝ) : EReal) ≤ W z ∧ W z ≤ (M : EReal)) ∧
    (∀ z ∈ G, W z = ((min M (b + d.height - P z) : ℝ) : EReal)) ∧
    (∀ z ∈ Theta ∩ {z | z.2 < d.top}, z ∉ G → W z = (M : EReal)) := by
  intro G P W
  let U : Set (PParabolic.Space n × ℝ) := Theta ∩ {z | z.2 < d.top}
  let w : PParabolic.Space n × ℝ → EReal :=
    fun z => ((min M (b + d.height - P z) : ℝ) : EReal)
  have hUopen : IsOpen U := hTheta.inter (isOpen_Iio.preimage continuous_snd)
  have hGopen : IsOpen G := by
    change IsOpen (Theta ∩ (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom d.top))
    exact hTheta.inter ((PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioo)
  have hGU : G ⊆ U := by
    intro z hz
    have hzCylinder := hz.2
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ z.2 ∈ Ioo d.bottom d.top at hzCylinder
    exact ⟨hz.1, hzCylinder.2.2⟩
  have hG : G = U ∩ PParabolic.Capacity.cylinder d :=
    Subset.antisymm (fun _ hz => ⟨hGU hz, hz.2⟩) (fun _ hz => ⟨hz.1.1, hz.2⟩)
  have hLocal : PParabolic.IsSuperparabolic p G w := by
    simpa only [add_zero] using
      (PParabolic.Boundary.Internal.Sufficiency.divergenceRegularity_sourcePotential_perronUseSite_cylinder
        hn p hp Theta hTheta d hKoutside M b 0).1
  obtain ⟨_, hBounds, _, _, hStrip, _, hLateral⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p hp d
  have hCollar := compactPotential_local_paste_collar_of_lt_top d U G
    (fun _ hz => hz.2) hG b M hmargin P hStrip hLateral
  have hLsc : LowerSemicontinuousOn W U :=
    pastedMinimum_const_lsc_of_collar U G hUopen hGopen hGU w hLocal.1 M hCollar
  obtain ⟨hNoBot, _, _, hDense, hCompare⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.pasted_minimum_comparison_step
      hn p hp U G hUopen hGopen hGU (fun _ => (M : EReal)) w
      (PParabolic.IsSuperparabolic.const p U hUopen M) hLocal hLsc
  have hInside (z) (hzG : z ∈ G) : W z = w z := by
    change PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (M : EReal)) w z =
      w z
    simp only [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, if_pos hzG]
    exact min_eq_right (EReal.coe_le_coe_iff.mpr (min_le_left M _))
  have hOutside (z) (hzG : z ∉ G) : W z = (M : EReal) := by
    change PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (M : EReal)) w z =
      (M : EReal)
    simp only [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, if_neg hzG]
  have hSuper : PParabolic.IsSuperparabolic p U W := by
    refine ⟨hLsc, hNoBot, hDense, ?_⟩
    intro lo hi s t hlohi hst hbox h hcont hpara hbd z hz
    obtain ⟨hConst, hLocalBox⟩ := hCompare lo hi s t hlohi hst hbox h hcont hpara hbd
    by_cases hzG : z ∈ G
    · rw [hInside z hzG]
      exact hLocalBox z ⟨hz, hzG⟩
    · rw [hOutside z hzG]
      exact hConst z hz
  refine ⟨hSuper, ?_, hInside, fun z _ hzG => hOutside z hzG⟩
  intro z _
  by_cases hzG : z ∈ G
  · have hzCylinder := hzG.2
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ z.2 ∈ Ioo d.bottom d.top at hzCylinder
    have hzCont : z ∈ PParabolic.Capacity.continuation d := ⟨hzCylinder.1, hzCylinder.2.1⟩
    have hP : P z ≤ d.height := (hBounds z hzCont).2
    rw [hInside z hzG]
    exact ⟨EReal.coe_le_coe_iff.mpr (min_le_min le_rfl (by linarith only [hP])),
      EReal.coe_le_coe_iff.mpr (min_le_left M _)⟩
  · rw [hOutside z hzG]
    exact ⟨EReal.coe_le_coe_iff.mpr (min_le_left M b), le_rfl⟩

/-- The upper competitor `V⁺`, the pasted competitor extended across the top of `Q*` by `M`, belongs to the upper Perron
class of `f` on `Θ` and equals `min M (f₀ + ε + H - R)` on `Θ ∩ Q*` (proof of `prop:sufficiency`). -/
theorem _root_.PParabolic.Boundary.Internal.Sufficiency.divergenceRegularity_upperCompetitor_perronClass {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Theta : Set (PParabolic.Space n × ℝ)) (hTheta : IsOpen Theta)
    (d : PParabolic.CapacityDatum n) (hKoutside : d.compactSet ⊆ Thetaᶜ)
    (f : ContinuousMap (frontier Theta) ℝ) (f0 ε M : ℝ)
    (hMbound : ∀ ξ, |f ξ| < M)
    (hUpperMargin : M < f0 + ε + d.height)
    (hOsc : ∀ ξ : frontier Theta,
      (ξ : PParabolic.Space n × ℝ) ∈ closure (PParabolic.Capacity.cylinder d) → |f ξ - f0| < ε) :
    let G := Theta ∩ PParabolic.Capacity.cylinder d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let U : PParabolic.Space n × ℝ → EReal :=
      PParabolic.Supersolutions.Internal.Comparison.superConstantFutureExtension Theta d.top
        (PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (M : EReal))
          (fun y => ((min M (f0 + ε + d.height - P y) : ℝ) : EReal))) M
    U ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p Theta f ∧
    ∀ z ∈ G, U z = ((min M (f0 + ε + d.height - P z) : ℝ) : EReal) := by
  intro G P U
  let W : PParabolic.Space n × ℝ → EReal :=
    PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (M : EReal))
      (fun y => ((min M (f0 + ε + d.height - P y) : ℝ) : EReal))
  obtain ⟨hPast, hPastBounds, hInside, hOutside⟩ :=
    divergenceRegularity_upperCompetitor_past hn p hp Theta hTheta d hKoutside
      (f0 + ε) M hUpperMargin
  have hSuper : PParabolic.IsSuperparabolic p Theta U :=
    PParabolic.Supersolutions.Internal.Comparison.superConstantFutureExtension_isSuperparabolic
      hn p hp Theta hTheta d.top W (min M (f0 + ε)) M hPast hPastBounds
  have hBounds : ∀ z ∈ Theta, ((min M (f0 + ε) : ℝ) : EReal) ≤ U z ∧ U z ≤ (M : EReal) :=
    PParabolic.Supersolutions.Internal.Comparison.superConstantFutureExtension_bounds
      Theta hTheta d.top W (min M (f0 + ε)) M (min_le_left _ _) hPastBounds
  let N := (closure (PParabolic.Capacity.cylinder d))ᶜ
  have hNopen : IsOpen N := isClosed_closure.isOpen_compl
  have hAway : ∀ z ∈ Theta, z ∈ N → U z = (M : EReal) :=
    PParabolic.Supersolutions.Internal.Comparison.superConstantFutureExtension_eq_const_of_eq_on_open
      Theta hTheta d.top W M N hNopen (fun z hz hzN =>
        hOutside z hz fun hzG => hzN (subset_closure hzG.2))
  have hBoundary (ξ : frontier Theta) :
      (f ξ : EReal) ≤ Filter.liminf U (𝓝[Theta] (ξ : PParabolic.Space n × ℝ)) := by
    have hfM : f ξ < M := (abs_lt.mp (hMbound ξ)).2
    refine Filter.le_liminf_of_le (h := ?_)
    have hMem : ∀ᶠ z in 𝓝[Theta] (ξ : PParabolic.Space n × ℝ), z ∈ Theta :=
      eventually_mem_nhdsWithin
    by_cases hξ : (ξ : PParabolic.Space n × ℝ) ∈ closure (PParabolic.Capacity.cylinder d)
    · have hOscUpper : f ξ < f0 + ε := by
        have hDiff := (abs_lt.mp (hOsc ξ hξ)).2
        linarith only [hDiff]
      have hDatum : (f ξ : EReal) ≤ ((min M (f0 + ε) : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.mpr (le_min hfM.le hOscUpper.le)
      filter_upwards [hMem] with z hz
      exact hDatum.trans (hBounds z hz).1
    · have hNear : ∀ᶠ z in 𝓝[Theta] (ξ : PParabolic.Space n × ℝ), z ∈ N :=
        (eventually_of_mem (hNopen.mem_nhds hξ) fun _ hz => hz).filter_mono nhdsWithin_le_nhds
      filter_upwards [hMem, hNear] with z hz hzN
      rw [hAway z hz hzN]
      exact EReal.coe_le_coe_iff.mpr hfM.le
  refine ⟨⟨hSuper, ⟨min M (f0 + ε), fun z hz => (hBounds z hz).1⟩, hBoundary⟩, ?_⟩
  intro z hz
  have hzCylinder := hz.2
  change z.1 ∈ PParabolic.euclideanBall d.radius ∧ z.2 ∈ Ioo d.bottom d.top at hzCylinder
  change PParabolic.Supersolutions.Internal.Comparison.superConstantFutureExtension Theta d.top W M z =
    ((min M (f0 + ε + d.height - P z) : ℝ) : EReal)
  rw [PParabolic.Supersolutions.Internal.Comparison.superConstantFutureExtension, if_pos hzCylinder.2.2]
  exact hInside z hz

end Wiener.Sufficiency
