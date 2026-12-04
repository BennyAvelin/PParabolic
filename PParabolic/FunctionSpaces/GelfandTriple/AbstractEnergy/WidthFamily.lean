/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.Reflection
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandSmoothApproximation
public import PParabolic.Analysis.BanachLpMollification
public import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.EnergyLimit
public import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.Smoothing
public import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.EnergyPath
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Banach
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.AbstractEnergy
end Wiener.Evolution.AbstractEnergy
namespace Wiener.Evolution.AbstractEnergy.R2WorkConvolution
end Wiener.Evolution.AbstractEnergy.R2WorkConvolution


@[expose] public section
noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Wiener.Evolution.AbstractEnergy.R2WorkConvolution
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {p : PParabolic.Exponent} {b T : ℝ}

section WidthTransport
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Zero extension preserves the Lq norm on an interval for every finite q in
the stated range. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_zero_extension {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    {g : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hg : MemLp g q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    MemLp (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g) q volume ∧
      eLpNorm (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g) q volume = eLpNorm g q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  by_cases hbt : b < T
  · exact (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translation_density_isometry q hq (0 : ℝ → X) MemLp.zero).2.2.2.1
      b T hbt g hg
  · have : IsEmpty (PParabolic.FunctionSpaces.Evolution.Time b T) := ⟨fun t => hbt (lt_trans t.property.1 t.property.2)⟩
    have hg0 : g = 0 := Subsingleton.elim _ _
    have he0 : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g = 0 := by
      funext r
      simp only [PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, hg0, Pi.zero_apply, dite_eq_ite, ite_self]
    rw [he0, hg0]
    exact ⟨MemLp.zero, by simp only [eLpNorm_zero]⟩


/-- Restriction to an interval preserves Lq membership and does not increase the
Lq norm. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_restriction {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    {g : ℝ → X} (hg : MemLp g q volume) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => g t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => g t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ eLpNorm g q volume := by
  refine ⟨?_, (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translation_density_isometry q hq g hg).2.2.2.2 b T⟩
  apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff.mp
  rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
  exact hg.mono_measure (Measure.restrict_le_self (s := Ioo b T))

omit [CompleteSpace X] in
/-- Integration of a zero extension, with an arbitrary scalar weight. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_weighted_zero_extension (g : PParabolic.FunctionSpaces.Evolution.Time b T → X) (k : ℝ → ℝ) :
    (∫ x : ℝ, k x • PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g x) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, k t.val • g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  have hs : ∀ x ∉ Ioo b T, k x • PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g x = 0 := by
    intro x hx
    simp only [PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_neg hx, smul_zero]
  calc
    _ = ∫ x in Ioo b T, k x • PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hs).symm
    _ = _ := by
      rw [← integral_subtype_comap measurableSet_Ioo]
      congr 1
      funext t
      simp only [PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_pos t.property]

/-- Both transport identities follow from public convolution calculus. -/
private theorem width_smoothing_transport (ε : {r : ℝ // 0 < r})
    {g : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    (∀ t, PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g) t =
      ∫ s : PParabolic.FunctionSpaces.Evolution.Time b T, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε (t-s.val) • g s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    (∀ t, deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g)) t =
      ∫ s : PParabolic.FunctionSpaces.Evolution.Time b T, deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) (t-s.val) • g s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have hvalue : PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g) =
      fun t => ∫ s : PParabolic.FunctionSpaces.Evolution.Time b T, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε (t-s.val) • g s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    funext t
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing, convolution_eq_swap]
    exact PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_weighted_zero_extension g (fun s => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε (t-s))
  refine ⟨congrFun hvalue, ?_⟩
  intro t
  rw [hvalue]
  exact HasDerivAt.deriv (PParabolic.FunctionSpaces.Internal.Evolution.hasDerivAt_kernel_average hg (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε)
    (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε) t)

/-- Time convolution approximates every Lq function in norm as the kernel width
tends to zero along the given filter. -/
private theorem width_smoothing_strong {ι : Type*} {l : Filter ι} (q : PParabolic.Exponent)
    (ε : ι → {r : ℝ // 0 < r}) (hε : Tendsto (fun i => (ε i).val) l (𝓝 0))
    {g : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hg : MemLp g q.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Tendsto (fun i => eLpNorm (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε i) (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g)-
      PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g) q.q volume) l (𝓝 0) := by
  let : Fact (1 ≤ q.q) := ⟨q.q_one_lt.le⟩
  refine PParabolic.Analysis.Internal.tendsto_eLpNorm_convolution_sub q (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_zero_extension (q := q.q) (show ENNReal.ofReal q.val ≠ ∞ from ENNReal.ofReal_ne_top) hg).1
    (fun i => (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (ε i)).continuous)
    (fun i => PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel (ε i))
    (fun i => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg (ε i)) (fun i => PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel (ε i)) hε ?_
  intro i x hx
  exact abs_le.mpr (by
    have hx' : x ∈ Ioo (-(ε i).val) (ε i).val := (PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel (ε i)) ▸ hx
    exact ⟨hx'.1.le, hx'.2.le⟩)
end WidthTransport

/-- Generic commutation, derived from the public vector distribution identity,
without repeating the scalar-dual evaluation argument in Smoothing. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_kernel_commutation [CompleteSpace V]
    {a₀ b₀ a c R : ℝ} (j : V →L[ℝ] H)
    {z : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀ → V} {d : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀ → StrongDual ℝ V}
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀)) (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀))
    (hw : ∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a₀ b₀ →
      (∫ s : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀, inner ℝ (j (z s)) (j v) * deriv φ s.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀) =
        -(∫ s : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀, d s v * φ s.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀))
    {k : ℝ → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hc : HasCompactSupport k)
    (hsupp : tsupport k ⊆ Icc (-R) R) (ha : R < a-a₀) (hb : R < b₀-c)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) :
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (∫ s : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀, deriv k (t.val-s.val) • z s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀)) =
      ∫ s : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀, k (t.val-s.val) • d s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀ := by
  have htest := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.vector_distributional_identity j p hz hd hw
    (fun r => k (t.val-r)) (hk.comp (contDiff_const.sub contDiff_id))
    (hc.comp_homeomorph (Homeomorph.subLeft t.val))
    (PParabolic.FunctionSpaces.Internal.Evolution.tsupport_kernel_test_subset hsupp ha hb t.property)
  have hphi (r : ℝ) : deriv (fun s => k (t.val-s)) r = -deriv k (t.val-r) :=
    deriv_comp_const_sub k t.val r
  have hRewrite : (fun s : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀ => deriv (fun r => k (t.val-r)) s.val • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (z s))) =
      fun s : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀ => -(deriv k (t.val-s.val) • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (z s))) := by
    funext s
    rw [hphi]
    exact neg_smul (deriv k (t.val-s.val)) (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (z s)))
  rw [hRewrite, integral_neg, neg_inj] at htest
  let A : V →L[ℝ] StrongDual ℝ V := (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j).comp j
  have hintegrable := PParabolic.FunctionSpaces.Internal.Evolution.integrable_kernel_smul (hz.integrable p.q_one_lt.le)
    (hk.continuous_deriv (by norm_num)) hc.deriv t.val
  change A (∫ s : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀, deriv k (t.val-s.val) • z s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀) = _
  rw [← A.integral_comp_comm hintegrable]
  simpa only [A, ContinuousLinearMap.comp_apply, map_smul] using htest

/-- Strong-filter two-index norm convergence, proved through the ENNReal triangle inequality. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_pair_lpNorm {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X]
    {μ : Measure α} {q : ℝ≥0∞} (hq : 1 ≤ q) {ι : Type*} {l : Filter ι}
    {F : ι → α → X} {z : α → X} (hF : ∀ i, MemLp (F i) q μ) (hz : MemLp z q μ)
    (h : Tendsto (fun i => eLpNorm (F i-z) q μ) l (𝓝 0)) :
    Tendsto (fun ij : ι × ι => lpNorm (F ij.1-F ij.2) q μ) (l ×ˢ l) (𝓝 0) := by
  have hu : Tendsto (fun ij : ι × ι => eLpNorm (F ij.1-F ij.2) q μ) (l ×ˢ l) (𝓝 0) := by
    have hsum := (h.comp tendsto_fst).add (h.comp tendsto_snd)
    simp only [zero_add] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) (fun ij => ?_)
    have he : F ij.1-F ij.2 = (F ij.1-z)-(F ij.2-z) := by abel
    rw [he]
    exact eLpNorm_sub_le ((hF _).sub hz).aestronglyMeasurable
      ((hF _).sub hz).aestronglyMeasurable hq
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hu
  simpa only [Function.comp_def, ENNReal.toReal_zero, toReal_eLpNorm ((hF _).sub (hF _)).aestronglyMeasurable] using hr

/-- Integral squares via the public scalar rpow formula for lpNorm. -/
private theorem width_integral_square {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X]
    {μ : Measure α} {g : α → X} (hg : MemLp g 2 μ) :
    (∫ x, ‖g x‖^2 ∂μ) = lpNorm g 2 μ ^ 2 := by
  have he := lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞))
    (by norm_num) (by norm_num) hg.aestronglyMeasurable
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow] at he
  rw [he, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg ‖g x‖)]

/-- Public path bound for ONE smooth profile, expressed in actual Lp norms. -/
private theorem width_path_norm_bound (j : V →L[ℝ] H) (hbt : b < T)
    {g : ℝ → V} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ‖PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandPath (b := b) (T := T) j g hg.continuous‖ ≤
      Real.sqrt ((T-b)⁻¹ * lpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => j (g t.val)) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)^2 +
        2 * lpNorm (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative j g) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) *
          lpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => g t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
  apply (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr
  intro t
  have hb := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smooth_gelfand_norm_sq_le_average_add_Lp (p := p) j hbt hg t
  have hV := PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (b := b) (T := T) hg.continuous p.q
  have hD := PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (b := b) (T := T)
    ((PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j).continuous.comp (j.continuous.comp (hg.continuous_deriv (by norm_num)))) p.dual.q
  have hH := PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (b := b) (T := T) (j.continuous.comp hg.continuous) 2
  dsimp only [Function.comp_def] at hH hD
  rw [width_integral_square hH, toReal_eLpNorm hD.aestronglyMeasurable,
    toReal_eLpNorm hV.aestronglyMeasurable] at hb
  exact Real.le_sqrt_of_sq_le hb

section MoreTransport
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedSpace ℝ X] [CompleteSpace X] in
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_value (g : PParabolic.FunctionSpaces.Evolution.Time b T → X) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g t.val = g t := by
  exact dif_pos t.property

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_integrable {g : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Integrable (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g) volume :=
  memLp_one_iff_integrable.mp
    (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_zero_extension (q := 1) (by norm_num) (memLp_one_iff_integrable.mpr hg)).1

omit [CompleteSpace X] in
private theorem width_extension_bound (A : X →L[ℝ] Y) {g : PParabolic.FunctionSpaces.Evolution.Time b T → X} {K : ℝ}
    (hK : 0 ≤ K) (hg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖A (g t)‖ ≤ K) :
    ∀ᵐ r ∂volume, ‖A (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g r)‖ ≤ K := by
  have hinner : ∀ᵐ r ∂volume.restrict (Ioo b T), ‖A (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g r)‖ ≤ K := by
    apply (ae_restrict_iff_subtype measurableSet_Ioo).mpr
    simpa only [PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_value, PParabolic.FunctionSpaces.Evolution.timeMeasure] using hg
  have himp := (ae_restrict_iff' measurableSet_Ioo).mp hinner
  apply himp.mono
  intro r hr
  by_cases h : r ∈ Ioo b T
  · exact hr h
  · simpa only [PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_neg h, map_zero, norm_zero] using hK

private theorem width_strong_restriction {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    {ι : Type*} {l : Filter ι} {F : ι → ℝ → X} {g : ℝ → X}
    (hF : ∀ i, MemLp (F i) q volume) (hg : MemLp g q volume)
    (hlim : Tendsto (fun i => eLpNorm (F i-g) q volume) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => F i t.val-g t.val)
      q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) (fun i => (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_restriction hq ((hF i).sub hg)).2)
end MoreTransport

section BanachSmoothing
variable [CompleteSpace V] [CompleteSpace H]
private theorem arbitrary_width_approximation
    {ι : Type*} {l : Filter ι}
    (ε : ι → {r : ℝ // 0 < r})
    (hε : Tendsto (fun i => (ε i).val) l (𝓝 0))
    (hsmall : ∀ i, (ε i).val < T-b)
    (Jmap : V →L[ℝ] H) (hbt : b < T)
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → V}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (V)}
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hH : MemLp (fun t => Jmap (z t)) ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (Jmap (z t))
        (Jmap v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ f : ι → ℝ → V,
      (∀ j t, f j t = ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
        PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j) (t-s.val) • PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z s
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
      (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
        (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap)
          (Jmap (deriv (f j) t.val)) =
          ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
            PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j) (t.val-s.val) • PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d s
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j)) ∧
      (∀ j, MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f j t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
      (∀ j, MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
        (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap)
          (Jmap (deriv (f j) t.val))) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
      (∀ j, MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => Jmap (f j t.val)) 2
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
      MemLp (fun t => Jmap (z t)) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      Tendsto (fun j => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f j t.val - z t)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) l (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
        (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap)
          (Jmap (deriv (f j) t.val)) - d t)
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) l (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
        Jmap (f j t.val) - Jmap (z t))
        2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) l (𝓝 0) ∧
      ∃ K : ℝ, 0 ≤ K ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖Jmap (z t)‖ ≤ K) ∧
        (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T), ‖Jmap (f j t.val)‖ ≤ K) := by
  obtain ⟨_, _, _, _, hzExt, hdExt, _, hzInt, hdInt, _, _, hRefBound, _, _, _, _, _, _, hRefWeak⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.exists_reflection Jmap hbt hz hd hH hweak
  let Z := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z)
  let D := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d)
  have hZ : MemLp Z p.q volume := (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_zero_extension (by exact ENNReal.ofReal_ne_top) hzExt).1
  have hD : MemLp D p.dual.q volume := (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_zero_extension (by exact ENNReal.ofReal_ne_top) hdExt).1
  have hZi : Integrable Z volume := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_integrable hzInt
  have hDi : Integrable D volume := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_integrable hdInt
  let f (i : ι) := PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε i) Z
  have hsmooth (i : ι) := PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeSmoothing (ε i) hZi.locallyIntegrable
  have hmap (i : ι) := (width_smoothing_transport (ε i) hzInt).1
  have hderiv (i : ι) := (width_smoothing_transport (ε i) hzInt).2
  have hdual (i : ι) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap (Jmap (deriv (f i) t.val)) = PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε i) D t.val := by
    have hsup : tsupport (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε i)) ⊆ Icc (-(ε i).val) (ε i).val :=
      closure_minimal ((PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel (ε i)) ▸ Ioo_subset_Icc_self) isClosed_Icc
    have hleft : (ε i).val < b-(2*b-T) := by linarith only [hsmall i]
    have hright : (ε i).val < (2*T-b)-T := by linarith only [hsmall i]
    change PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap (Jmap (deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε i) Z) t.val)) = _
    rw [hderiv i t.val, (width_smoothing_transport (ε i) hdInt).1 t.val]
    exact PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_kernel_commutation Jmap hzExt hdExt hRefWeak (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (ε i))
      (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel (ε i)) hsup hleft hright t
  have hconvZ (i : ι) : MemLp (f i) p.q volume :=
    PParabolic.Analysis.Internal.memLp_convolution p hZ (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (ε i)).continuous
      (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel (ε i)) (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg (ε i)) (PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel (ε i))
  have hconvD (i : ι) : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε i) D) p.dual.q volume :=
    PParabolic.Analysis.Internal.memLp_convolution p.dual hD (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (ε i)).continuous
      (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel (ε i)) (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg (ε i)) (PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel (ε i))
  have hmid (t : PParabolic.FunctionSpaces.Evolution.Time b T) : Z t.val = z t ∧ D t.val = d t := by
    have ht : t.val ∈ Ioo (2*b-T) (2*T-b) := ⟨by linarith [t.property.1], by linarith [t.property.2]⟩
    constructor
    · exact (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_value _ ⟨t.val, ht⟩).trans (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile_middle hbt z t)
    · exact (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_value _ ⟨t.val, ht⟩).trans (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative_middle hbt d t)
  have hVlim : Tendsto (fun i => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f i t.val-z t)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) l (𝓝 0) := by
    simpa only [fun t => (hmid t).1] using
      width_strong_restriction (b := b) (T := T) (by exact ENNReal.ofReal_ne_top) hconvZ hZ
        (width_smoothing_strong p ε hε hzExt)
  have hDualLim : Tendsto (fun i => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap (Jmap (deriv (f i) t.val))-d t) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) l (𝓝 0) := by
    have hc := width_strong_restriction (b := b) (T := T) (by exact ENNReal.ofReal_ne_top) hconvD hD
      (width_smoothing_strong p.dual ε hε hdExt)
    have he (i : ι) (t : PParabolic.FunctionSpaces.Evolution.Time b T) : PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap (Jmap (deriv (f i) t.val)) =
        PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε i) D t.val := hdual i (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    simpa only [he, fun t => (hmid t).2] using hc
  obtain ⟨B, hB⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hH.eLpNorm_lt_top
  have hzBound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖Jmap (z t)‖ ≤ (B : ℝ) :=
    by
      filter_upwards [hB] with t ht
      exact_mod_cast ht
  have hextBound := width_extension_bound Jmap B.coe_nonneg (hRefBound (B : ℝ) hzBound)
  have hfBound (i : ι) (r : ℝ) : ‖Jmap (f i r)‖ ≤ (B : ℝ) := by
    change ‖Jmap (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε i) Z r)‖ ≤ _
    rw [PParabolic.FunctionSpaces.Internal.Evolution.map_timeSmoothing (ε i) Jmap hZi.locallyIntegrable r]
    exact PParabolic.FunctionSpaces.Internal.Evolution.norm_timeSmoothing_le (ε i) hextBound r
  have hVmem (i : ι) : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f i t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_restriction (by exact ENNReal.ofReal_ne_top) (hconvZ i)).1
  have hDmem (i : ι) : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap
      (Jmap (deriv (f i) t.val))) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction ((PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap).continuous.comp
      (Jmap.continuous.comp ((hsmooth i).continuous_deriv (by norm_num)))) p.dual.q
  have hzTwo : MemLp (fun t => Jmap (z t)) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    MemLp.of_bound hH.aestronglyMeasurable (B : ℝ) hzBound
  have hfTwo (i : ι) : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => Jmap (f i t.val)) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (Jmap.continuous.comp (hsmooth i).continuous) 2
  have hLpH : Tendsto (fun i => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      Jmap (f i t.val)-Jmap (z t)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) l (𝓝 0) := by
    have hupper := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖Jmap‖) hVlim
      (Or.inr ENNReal.ofReal_ne_top)
    simp only [mul_zero] at hupper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ => zero_le) (fun i => ?_)
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ p.q
    exact Eventually.of_forall fun t => by simpa only [← map_sub] using Jmap.le_opNorm (f i t.val-z t)
  have hL2 := PParabolic.FunctionSpaces.Internal.Evolution.tendsto_time_L2_of_Lp_uniform_bound (K := 2*(B : ℝ)) p
    (fun i => (Jmap.comp_memLp' (hVmem i)).sub (Jmap.comp_memLp' hz))
    (fun i => hzBound.mono fun t ht => by
      change ‖Jmap (f i t.val)-Jmap (z t)‖ ≤ 2*(B : ℝ)
      exact (norm_sub_le _ _).trans (by linarith only [hfBound i t.val, ht])) hLpH
  refine ⟨f, hmap, ?_, hsmooth, hVmem, hDmem, hfTwo, hzTwo, hVlim, hDualLim, hL2,
    (B : ℝ), B.coe_nonneg, hzBound, fun i t => hfBound i t.val⟩
  intro i t
  exact (hdual i t).trans ((width_smoothing_transport (ε i) hdInt).1 t.val)

end BanachSmoothing
private theorem width_pair_distance_limit
    (Jmap : V →L[ℝ] H) (hbt : b < T)
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → V}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (V)}
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hJz : MemLp (fun t => Jmap (z t)) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {ι : Type*} {l : Filter ι}
    (f : ι → ℝ → V)
    (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j))
    (hzlim : Tendsto (fun j => eLpNorm ((fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f j t.val) - z)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) l (𝓝 0))
    (hdlim : Tendsto (fun j => eLpNorm (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative Jmap (f j) - d)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) l (𝓝 0))
    (hJlim : Tendsto (fun j => eLpNorm ((fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      Jmap (f j t.val)) -
      (fun t => Jmap (z t))) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) l (𝓝 0)) :
    Tendsto (fun ij : ι × ι => dist
      (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandPath (b := b) (T := T) Jmap (f ij.1) (hf ij.1).continuous)
      (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandPath (b := b) (T := T) Jmap (f ij.2) (hf ij.2).continuous))
      (l ×ˢ l) (𝓝 0) := by
  let F (i : ι) (τ : PParabolic.FunctionSpaces.Evolution.Time b T) := f i τ.val
  let G (i : ι) := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative (b := b) (T := T) Jmap (f i)
  let Y (i : ι) (τ : PParabolic.FunctionSpaces.Evolution.Time b T) := Jmap (f i τ.val)
  have hmF (i) : MemLp (F i) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (hf i).continuous p.q
  have hmG (i) : MemLp (G i) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
    ((PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap).continuous.comp (Jmap.continuous.comp ((hf i).continuous_deriv (by norm_num)))) p.dual.q
  have hmY (i) : MemLp (Y i) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (Jmap.continuous.comp (hf i).continuous) 2
  have ha := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_pair_lpNorm p.q_one_lt.le hmF hz hzlim
  have hb := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_pair_lpNorm p.dual.q_one_lt.le hmG hd hdlim
  have hc := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_pair_lpNorm (by norm_num : (1 : ℝ≥0∞) ≤ 2) hmY hJz hJlim
  have hup := (((hc.pow 2).const_mul (T-b)⁻¹).add ((hb.const_mul 2).mul ha)).sqrt
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, Real.sqrt_zero] at hup
  refine squeeze_zero (fun _ => dist_nonneg) (fun ij => ?_) hup
  have hds : deriv (f ij.1-f ij.2) = deriv (f ij.1)-deriv (f ij.2) :=
    funext fun r => deriv_sub ((hf ij.1).differentiable (by norm_num)).differentiableAt
      ((hf ij.2).differentiable (by norm_num)).differentiableAt
  have hD : PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative (b := b) (T := T) Jmap (f ij.1-f ij.2) = G ij.1-G ij.2 := by
    ext τ
    simp only [PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative, hds, Pi.sub_apply, map_sub, G]
  have hY : (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => Jmap ((f ij.1-f ij.2) τ.val)) = Y ij.1-Y ij.2 :=
    funext fun τ => Jmap.map_sub _ _
  have hP : PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandPath (b := b) (T := T) Jmap (f ij.1-f ij.2) ((hf ij.1).sub (hf ij.2)).continuous =
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandPath Jmap (f ij.1) (hf ij.1).continuous -
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandPath Jmap (f ij.2) (hf ij.2).continuous := by
    ext τ
    exact Jmap.map_sub _ _
  have hsingle := width_path_norm_bound (g := f ij.1-f ij.2) (p := p) Jmap hbt ((hf ij.1).sub (hf ij.2))
  change ‖PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandPath (b := b) (T := T) Jmap (f ij.1-f ij.2) ((hf ij.1).sub (hf ij.2)).continuous‖ ≤
    Real.sqrt ((T-b)⁻¹ * lpNorm (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => Jmap ((f ij.1-f ij.2) τ.val)) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)^2 +
      2 * lpNorm (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative Jmap (f ij.1-f ij.2)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) *
        lpNorm (F ij.1-F ij.2) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) at hsingle
  rw [hP, hD, hY] at hsingle
  simpa only [dist_eq_norm] using hsingle

/-- The public sequence pairing theorem induces continuity on the product of
actual Lp spaces. Composing this continuity proves the same L1 limit for EVERY
index filter, without a countable-generation premise on that filter. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.tendsto_pairing_L1_of_strong_filter {b T : ℝ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (p : PParabolic.Exponent)
    {ι : Type*} {l : Filter ι}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ X} {z : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {F : ι → PParabolic.FunctionSpaces.Evolution.Time b T → X} {G : ι → PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ X}
    (hF : ∀ i, MemLp (F i) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hG : ∀ i, MemLp (G i) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hFlim : Tendsto (fun i => eLpNorm (F i-z) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) l (𝓝 0))
    (hGlim : Tendsto (fun i => eLpNorm (G i-d) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) l (𝓝 0)) :
    Tendsto (fun i => ∫ t, ‖G i t (F i t)-d t (z t)‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) l (𝓝 0) := by
  let : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  let : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  let P := Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) × Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  let B : P → ℝ := fun u => ∫ t, ‖u.2 t (u.1 t)-d t (z t)‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  have hB : Tendsto B (𝓝 (hz.toLp z, hd.toLp d)) (𝓝 0) := by
    apply tendsto_nhds_iff_seq_tendsto.mpr
    intro u hu
    exact PParabolic.FunctionSpaces.Internal.Evolution.tendsto_integral_norm_dual_pairing_sub_of_strong p hd hz
      (fun n => Lp.memLp (u n).1) (fun n => Lp.memLp (u n).2)
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm (fun n => (u n).1) z hz).mp ((continuous_fst.tendsto _).comp hu))
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm (fun n => (u n).2) d hd).mp ((continuous_snd.tendsto _).comp hu))
  have hLpF := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF z hz).mpr hFlim
  have hLpG := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' G hG d hd).mpr hGlim
  have hlim := hB.comp (hLpF.prodMk_nhds hLpG)
  apply hlim.congr
  intro i
  apply integral_congr_ae
  filter_upwards [(hF i).coeFn_toLp, (hG i).coeFn_toLp] with t htF htG
  simp only [htF, htG]

/-- The same full-filter L1 limit controls EVERY ordered closed slice. -/
private theorem tendsto_pairing_slice_of_strong_filter {b T : ℝ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (p : PParabolic.Exponent)
    {ι : Type*} {l : Filter ι}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ X} {z : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {F : ι → PParabolic.FunctionSpaces.Evolution.Time b T → X} {G : ι → PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ X}
    (hF : ∀ i, MemLp (F i) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hG : ∀ i, MemLp (G i) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hFlim : Tendsto (fun i => eLpNorm (F i-z) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) l (𝓝 0))
    (hGlim : Tendsto (fun i => eLpNorm (G i-d) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) l (𝓝 0))
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    Tendsto (fun i => ∫ τ, G i τ (F i τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) l
      (𝓝 (∫ τ, d τ (z τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)) := by
  have hL1 := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.tendsto_pairing_L1_of_strong_filter p hd hz hF hG hFlim hGlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ hL1
  intro i
  have hi := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p (hG i) (hF i)
  have h0 := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd hz
  change ‖(∫ τ, G i τ (F i τ) ∂(PParabolic.FunctionSpaces.Evolution.timeMeasure b T).restrict (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t)) -
    (∫ τ, d τ (z τ) ∂(PParabolic.FunctionSpaces.Evolution.timeMeasure b T).restrict (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t))‖ ≤ _
  rw [← integral_sub hi.integrableOn h0.integrableOn]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral (hi.sub h0).norm (Eventually.of_forall fun _ => norm_nonneg _))

/-- Assuming `z` and `d` have the stated Lp integrability, each `f i` is smooth,
the family and its `j`-derivatives converge in their stated Lp norms, and
`j (f i t)` converges to `U t` at every closed time (`hd`, `hz`, `hf`, `hFlim`,
`hGlim`, and `hpoint`), the pairing error tends to zero and the energy identity
holds for every pair of ordered time slices. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.energy_identity_of_strong_filter
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b T : ℝ} (p : PParabolic.Exponent) (j : V →L[ℝ] H)
    {ι : Type*} {l : Filter ι} [NeBot l]
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ V} {z : PParabolic.FunctionSpaces.Evolution.Time b T → V}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (f : ι → ℝ → V) (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (hFlim : Tendsto (fun i => eLpNorm ((fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f i t.val)-z)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) l (𝓝 0))
    (hGlim : Tendsto (fun i => eLpNorm (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative j (f i)-d)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) l (𝓝 0))
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, H))
    (hpoint : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, Tendsto (fun i => j (f i t.val)) l (𝓝 (U t))) :
    Tendsto (fun i => ∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative j (f i) τ (f i τ.val)-d τ (z τ)‖
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) l (𝓝 0) ∧
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
      (1/2 : ℝ)*‖U t‖^2-(1/2 : ℝ)*‖U s‖^2 =
        ∫ τ, d τ (z τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hF (i) : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f i t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (hf i).continuous p.q
  have hG (i) : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative j (f i)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction ((PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j).continuous.comp
      (j.continuous.comp ((hf i).continuous_deriv (by norm_num)))) p.dual.q
  refine ⟨PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.tendsto_pairing_L1_of_strong_filter p hd hz hF hG hFlim hGlim, ?_⟩
  intro s t hst
  have hleft := (((hpoint t).norm.pow 2).const_mul (1/2 : ℝ)).sub
    (((hpoint s).norm.pow 2).const_mul (1/2 : ℝ))
  have hright := Wiener.Evolution.AbstractEnergy.R2WorkConvolution.tendsto_pairing_slice_of_strong_filter p hd hz hF hG hFlim hGlim s t
  have he (i) := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smooth_gelfand_energy_identity j (hf i) s t hst
  exact tendsto_nhds_unique hleft
    (hright.congr' (Eventually.of_forall fun i => (he i).symm))

/-- Literal normalized reflected convolution, with no selected widths. -/
private def reflectedConvolution (ε : ℝ) (z : PParabolic.FunctionSpaces.Evolution.Time b T → V) (t : ℝ) : V :=
  ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
    (expNegInvGlue (ε^2 - (t-s.val)^2) /
      ∫ r : ℝ, expNegInvGlue (ε^2-r^2)) • PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z s
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)

private theorem reflectedConvolution_eq (ε : {r : ℝ // 0 < r})
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → V) (t : ℝ) :
    reflectedConvolution ε.val z t = ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
      PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε (t-s.val) • PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z s
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b) := rfl

/-- Original-data, arbitrary real widths on the right-hand zero filter. -/
private theorem original_data_real_widths [CompleteSpace V] [CompleteSpace H]
    (Jmap : V →L[ℝ] H) (hj : Injective Jmap) (hdense : DenseRange Jmap) (hbt : b < T)
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → V} {d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ V}
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hH : MemLp (fun t => Jmap (z t)) ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (Jmap (z t)) (Jmap v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    (∀ ε, 0 < ε → ContDiff ℝ (⊤ : ℕ∞) (reflectedConvolution ε z)) ∧
    (∀ ε, 0 < ε → ε < T-b → ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap (Jmap (deriv (reflectedConvolution ε z) t.val)) =
        ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
          (expNegInvGlue (ε^2-(t.val-s.val)^2) /
            ∫ r : ℝ, expNegInvGlue (ε^2-r^2)) • PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d s
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
    MemLp (fun t => Jmap (z t)) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Tendsto (fun ε : ℝ => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => reflectedConvolution ε z t.val-z t)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
    Tendsto (fun ε : ℝ => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap (Jmap (deriv (reflectedConvolution ε z) t.val))-d t)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
    Tendsto (fun ε : ℝ => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      Jmap (reflectedConvolution ε z t.val)-Jmap (z t))
      2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
    (∃ K : ℝ, 0 ≤ K ∧ (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖Jmap (z t)‖ ≤ K) ∧
      ∀ ε, 0 < ε → ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        ‖Jmap (reflectedConvolution ε z t.val)‖ ≤ K) ∧
    Tendsto (fun εη : ℝ × ℝ => ⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ‖Jmap (reflectedConvolution εη.1 z t.val)-
        Jmap (reflectedConvolution εη.2 z t.val)‖)
      (nhdsWithin 0 (Ioi 0) ×ˢ nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
    ∃ U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, H),
      (fun t => Jmap (z t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      Tendsto (fun ε : ℝ => ⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        ‖Jmap (reflectedConvolution ε z t.val)-U t‖)
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
      Integrable (fun t => d t (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        (1/2 : ℝ)*‖U t‖^2-(1/2 : ℝ)*‖U s‖^2 =
          ∫ τ, d τ (z τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let S := Ioo (0 : ℝ) (T-b)
  let L := nhdsWithin (0 : ℝ) (Ioi 0)
  let l : Filter S := Filter.comap Subtype.val L
  have hS : S ∈ L := by
    filter_upwards [self_mem_nhdsWithin, (show ∀ᶠ ε : ℝ in L, ε < T-b from
      ((gt_mem_nhds (sub_pos.mpr hbt)).filter_mono nhdsWithin_le_nhds))] with ε hε he
    exact ⟨hε, he⟩
  have hmap : Filter.map (Subtype.val : S → ℝ) l = L :=
    Filter.map_comap_of_mem (by simpa only [Subtype.range_coe] using hS)
  change Filter.map (Subtype.val : S → ℝ) l = nhdsWithin 0 (Ioi 0) at hmap
  let ε : S → {r : ℝ // 0 < r} := fun i => ⟨i.val, i.property.1⟩
  have hε : Tendsto (fun i => (ε i).val) l (𝓝 0) :=
    nhdsWithin_le_nhds.trans' (Filter.map_comap_le)
  obtain ⟨f, hformula, hder, hf, hfLp, hdfLp, hHLp, hH2, hzlim, hdlim, hHlim, K, hK, hzK, hfK⟩ :=
    arbitrary_width_approximation ε hε (fun i => i.property.2) Jmap hbt hz hd hH hweak
  obtain ⟨_, _, _, _, hzR, _, _, hziR, _, _, _, hboundR, _⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.exists_reflection Jmap hbt hz hd hH hweak
  let z0 := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z)
  have hz0 : MemLp z0 p.q volume := (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_zero_extension (by exact ENNReal.ofReal_ne_top) hzR).1
  have hzi0 : Integrable z0 volume := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_integrable hziR
  have hraw (r : ℝ) (hr : 0 < r) : reflectedConvolution r z =
      PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ⟨r, hr⟩ z0 := by
    funext t
    exact (reflectedConvolution_eq ⟨r, hr⟩ z t).trans
      ((width_smoothing_transport ⟨r, hr⟩ hziR).1 t).symm
  have hK0 : ∀ᵐ x ∂volume, ‖Jmap (z0 x)‖ ≤ K :=
    width_extension_bound Jmap hK (hboundR K hzK)
  have hAllK (r : ℝ) (hr : 0 < r) (t : ℝ) :
      ‖Jmap (reflectedConvolution r z t)‖ ≤ K := by
    rw [hraw r hr, PParabolic.FunctionSpaces.Internal.Evolution.map_timeSmoothing ⟨r, hr⟩ Jmap hzi0.locallyIntegrable t]
    exact PParabolic.FunctionSpaces.Internal.Evolution.norm_timeSmoothing_le ⟨r, hr⟩ hK0 t
  have heq (i : S) : f i = reflectedConvolution i.val z := by
    funext t
    exact (hformula i t).trans (reflectedConvolution_eq (ε i) z t).symm
  have hpair := width_pair_distance_limit Jmap hbt hz hH2 hd f hf hzlim hdlim hHlim
  have hpair' : Tendsto (fun ij : S × S => ⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ‖Jmap (reflectedConvolution ij.1.val z t.val)-
        Jmap (reflectedConvolution ij.2.val z t.val)‖) (l ×ˢ l) (𝓝 0) := by
    simpa only [dist_eq_norm, ContinuousMap.norm_eq_iSup_norm,
      ContinuousMap.sub_apply, PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandPath, ContinuousMap.coe_mk, heq] using hpair
  have : NeBot l := by
    apply (Filter.map_neBot_iff (f := (Subtype.val : S → ℝ))).mp
    rw [hmap]
    infer_instance
  have hc : Cauchy (Filter.map (fun i => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandPath (b := b) (T := T)
      Jmap (f i) (hf i).continuous) l) := by
    apply cauchy_map_iff'.mpr
    rw [Metric.uniformity_eq_comap_nhds_zero, tendsto_comap_iff]
    exact hpair
  obtain ⟨U, hU⟩ := cauchy_map_iff_exists_tendsto.mp hc
  let seq : ℕ → S := fun n => ⟨(PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt n).val,
    (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt n).property, by
      have hh := PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth_lt hbt n
      linarith only [hh, hbt]⟩
  have hseq : Tendsto seq atTop l := by
    apply tendsto_comap_iff.mpr
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨PParabolic.FunctionSpaces.Internal.Evolution.tendsto_gelfandSmoothingWidth hbt,
      Eventually.of_forall fun n => (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt n).property⟩
  have hpoint (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      Tendsto (fun n => Jmap (f (seq n) t.val)) atTop (𝓝 (U t)) :=
    ((continuous_eval_const t).tendsto U).comp (hU.comp hseq)
  have hAE : (fun t => Jmap (z t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    apply tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (fun n => (hHLp (seq n)).aestronglyMeasurable) hH2.aestronglyMeasurable
        (hHlim.comp hseq))
    exact tendstoInMeasure_of_tendsto_ae (fun n => (hHLp (seq n)).aestronglyMeasurable)
      (Eventually.of_forall fun t => hpoint (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  have hUniform : Tendsto (fun i : S => ⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ‖Jmap (reflectedConvolution i.val z t.val)-U t‖) l (𝓝 0) := by
    have hh := (hU.sub (tendsto_const_nhds (x := U))).norm
    simpa only [sub_self, norm_zero, ContinuousMap.norm_eq_iSup_norm,
      ContinuousMap.sub_apply, PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandPath, ContinuousMap.coe_mk, heq] using hh
  obtain ⟨W, hW, _⟩ := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.existsUnique_energy_path Jmap hj hdense hbt p hz hd hH hweak
  have hWU : W = U := PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbt W U (hW.1.symm.trans hAE)
  rw [hWU] at hW
  refine ⟨?_, ?_, hH2, ?_, ?_, ?_, ⟨K, hK, hzK, ?_⟩, ?_, U, hAE, ?_, hW.2.1, hW.2.2.2.1⟩
  · intro r hr
    rw [hraw r hr]
    exact PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeSmoothing ⟨r, hr⟩ (hz0.locallyIntegrable p.q_one_lt.le)
  · intro r hr hs t
    simpa only [heq, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel, PParabolic.FunctionSpaces.Internal.Evolution.timeBump] using hder ⟨r, hr, hs⟩ t
  · rw [← hmap]
    apply tendsto_map'_iff.mpr
    simpa only [Function.comp_def, heq] using hzlim
  · rw [← hmap]
    apply tendsto_map'_iff.mpr
    simpa only [Function.comp_def, heq] using hdlim
  · rw [← hmap]
    apply tendsto_map'_iff.mpr
    simpa only [Function.comp_def, heq] using hHlim
  · intro r hr t
    exact hAllK r hr t.val
  · rw [← hmap, Filter.prod_map_map_eq]
    exact tendsto_map'_iff.mpr hpair'
  · rw [← hmap]
    exact tendsto_map'_iff.mpr hUniform

private theorem original_data_two_width_estimates [CompleteSpace V] [CompleteSpace H]
    (Jmap : V →L[ℝ] H) (hj : Injective Jmap) (hdense : DenseRange Jmap) (hbt : b < T)
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → V} {d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ V}
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hH : MemLp (fun t => Jmap (z t)) ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (Jmap (z t)) (Jmap v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∀ ε η : ℝ, 0 < ε → 0 < η →
      let w := reflectedConvolution ε z - reflectedConvolution η z
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        ‖Jmap (w t.val)‖^2-‖Jmap (w s.val)‖^2 =
          2 * ∫ r : PParabolic.FunctionSpaces.Evolution.Time b T, PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap (Jmap (deriv w r.val)) (w r.val)
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ‖Jmap (w t.val)‖^2) ≤
        (T-b)⁻¹*(∫ s : PParabolic.FunctionSpaces.Evolution.Time b T, ‖Jmap (w s.val)‖^2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
        2*(eLpNorm (fun s : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap (Jmap (deriv w s.val)))
          p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal *
          (eLpNorm (fun s : PParabolic.FunctionSpaces.Evolution.Time b T => w s.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal := by
  have hsmooth := (original_data_real_widths Jmap hj hdense hbt hz hd hH hweak).1
  intro ε η hε hη
  dsimp only
  have hw := (hsmooth ε hε).sub (hsmooth η hη)
  constructor
  · intro s t hst
    have h := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smooth_gelfand_energy_identity Jmap hw s t hst
    change (1/2 : ℝ)*‖Jmap ((reflectedConvolution ε z-reflectedConvolution η z) t.val)‖^2 -
      (1/2 : ℝ)*‖Jmap ((reflectedConvolution ε z-reflectedConvolution η z) s.val)‖^2 =
        (∫ r : PParabolic.FunctionSpaces.Evolution.Time b T, PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap
          (Jmap (deriv (reflectedConvolution ε z-reflectedConvolution η z) r.val))
          ((reflectedConvolution ε z-reflectedConvolution η z) r.val) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) at h
    linarith only [h]
  · have : Nonempty (PParabolic.FunctionSpaces.Evolution.ClosedTime b T) := ⟨PParabolic.FunctionSpaces.Evolution.initialTime hbt⟩
    apply ciSup_le
    intro t
    exact PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smooth_gelfand_norm_sq_le_average_add_Lp Jmap hbt hw t

private theorem original_data_two_width_rhs_limits [CompleteSpace V] [CompleteSpace H]
    (Jmap : V →L[ℝ] H) (hj : Injective Jmap) (hdense : DenseRange Jmap) (hbt : b < T)
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → V} {d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ V}
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hH : MemLp (fun t => Jmap (z t)) ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (Jmap (z t)) (Jmap v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Tendsto (fun εη : ℝ × ℝ => (T-b)⁻¹ *
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖Jmap ((reflectedConvolution εη.1 z-
        reflectedConvolution εη.2 z) t.val)‖^2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
      (nhdsWithin 0 (Ioi 0) ×ˢ nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
    Tendsto (fun εη : ℝ × ℝ =>
      2 * (eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap (Jmap
        (deriv (reflectedConvolution εη.1 z-reflectedConvolution εη.2 z) t.val)))
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal *
      (eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
        (reflectedConvolution εη.1 z-reflectedConvolution εη.2 z) t.val)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal)
      (nhdsWithin 0 (Ioi 0) ×ˢ nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have hreal := original_data_real_widths Jmap hj hdense hbt hz hd hH hweak
  let S := Ioo (0 : ℝ) (T-b)
  let L := nhdsWithin (0 : ℝ) (Ioi 0)
  let l : Filter S := Filter.comap Subtype.val L
  have hS : S ∈ L := by
    filter_upwards [self_mem_nhdsWithin, (show ∀ᶠ ε : ℝ in L, ε < T-b from
      ((gt_mem_nhds (sub_pos.mpr hbt)).filter_mono nhdsWithin_le_nhds))] with ε hε he
    exact ⟨hε, he⟩
  have hmap : Filter.map (Subtype.val : S → ℝ) l = nhdsWithin 0 (Ioi 0) :=
    Filter.map_comap_of_mem (by simpa only [Subtype.range_coe] using hS)
  have hval : Tendsto (Subtype.val : S → ℝ) l L := Filter.map_comap_le
  let f : S → ℝ → V := fun i => reflectedConvolution i.val z
  have hf (i : S) := hreal.1 i.val i.property.1
  let F (i : S) (t : PParabolic.FunctionSpaces.Evolution.Time b T) := f i t.val
  let G (i : S) := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative (b := b) (T := T) Jmap (f i)
  let K (i : S) (t : PParabolic.FunctionSpaces.Evolution.Time b T) := Jmap (f i t.val)
  have hF (i) : MemLp (F i) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (hf i).continuous p.q
  have hG (i) : MemLp (G i) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction ((PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap).continuous.comp
      (Jmap.continuous.comp ((hf i).continuous_deriv (by norm_num)))) p.dual.q
  have hK (i) : MemLp (K i) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (Jmap.continuous.comp (hf i).continuous) 2
  have hA := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_pair_lpNorm p.q_one_lt.le hF hz
    (hreal.2.2.2.1.comp hval)
  have hB := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_pair_lpNorm p.dual.q_one_lt.le hG hd
    (hreal.2.2.2.2.1.comp hval)
  have hC := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_pair_lpNorm (by norm_num : (1 : ℝ≥0∞) ≤ 2) hK hreal.2.2.1
    (hreal.2.2.2.2.2.1.comp hval)
  have hder (ij : S × S) : deriv (f ij.1-f ij.2) = deriv (f ij.1)-deriv (f ij.2) := by
    funext x
    exact deriv_sub ((hf ij.1).differentiable (by norm_num)).differentiableAt
      ((hf ij.2).differentiable (by norm_num)).differentiableAt
  constructor
  · rw [← hmap, Filter.prod_map_map_eq]
    apply tendsto_map'_iff.mpr
    have hh := (hC.pow 2).const_mul (T-b)⁻¹
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at hh
    convert hh using 1
    funext ij
    change (T-b)⁻¹ * (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖Jmap ((f ij.1-f ij.2) t.val)‖^2
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = (T-b)⁻¹ * lpNorm (K ij.1-K ij.2) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)^2
    apply congrArg (fun r : ℝ => (T-b)⁻¹*r)
    have he : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => Jmap ((f ij.1-f ij.2) t.val)) = K ij.1-K ij.2 := by
      funext t
      exact Jmap.map_sub _ _
    rw [show (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖Jmap ((f ij.1-f ij.2) t.val)‖^2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖(K ij.1-K ij.2) t‖^2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T from
        integral_congr_ae (Eventually.of_forall fun t => congrArg (fun v => ‖v‖^2) (congrFun he t))]
    exact width_integral_square ((hK ij.1).sub (hK ij.2))
  · rw [← hmap, Filter.prod_map_map_eq]
    apply tendsto_map'_iff.mpr
    have hh := (hB.const_mul 2).mul hA
    simp only [mul_zero] at hh
    convert hh using 1
    funext ij
    change 2 * (eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap
      (Jmap (deriv (f ij.1-f ij.2) t.val))) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal *
      (eLpNorm (F ij.1-F ij.2) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal = _
    simp only [hder, Pi.sub_apply, map_sub]
    change 2 * (eLpNorm (G ij.1-G ij.2) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal *
      (eLpNorm (F ij.1-F ij.2) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal = _
    rw [toReal_eLpNorm ((hG ij.1).sub (hG ij.2)).aestronglyMeasurable,
      toReal_eLpNorm ((hF ij.1).sub (hF ij.2)).aestronglyMeasurable]


private theorem original_data_width_FTC [CompleteSpace V] [CompleteSpace H]
    (Jmap : V →L[ℝ] H) (hj : Injective Jmap) (hdense : DenseRange Jmap) (hbt : b < T)
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → V} {d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ V}
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hH : MemLp (fun t => Jmap (z t)) ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (Jmap (z t)) (Jmap v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, H),
      (fun t => Jmap (z t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      Tendsto (fun ε : ℝ => ⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        ‖Jmap (reflectedConvolution ε z t.val)-U t‖) (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
      Tendsto (fun ε : ℝ => ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
        ‖PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap (Jmap (deriv (reflectedConvolution ε z) t.val))
          (reflectedConvolution ε z t.val)-d t (z t)‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, Tendsto (fun ε : ℝ => Jmap (reflectedConvolution ε z t.val))
        (nhdsWithin 0 (Ioi 0)) (𝓝 (U t))) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, Tendsto (fun ε : ℝ => ∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T,
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap (Jmap (deriv (reflectedConvolution ε z) τ.val))
          (reflectedConvolution ε z τ.val) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
        (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ τ, d τ (z τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t))) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        (1/2 : ℝ)*‖U t‖^2-(1/2 : ℝ)*‖U s‖^2 =
          ∫ τ, d τ (z τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  obtain ⟨hs, _, _, hV, hD, _, _, _, W, hWae, hWunif, _, _⟩ :=
    original_data_real_widths Jmap hj hdense hbt hz hd hH hweak
  obtain ⟨U, hU, _⟩ := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.existsUnique_energy_path Jmap hj hdense hbt p hz hd hH hweak
  have hWU : W = U := PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbt W U (hWae.symm.trans hU.1)
  subst W
  let S := Ioi (0 : ℝ)
  let L := nhdsWithin (0 : ℝ) S
  let l : Filter S := Filter.comap Subtype.val L
  have hmap : Filter.map (Subtype.val : S → ℝ) l = nhdsWithin 0 (Ioi 0) :=
    Filter.map_comap_of_mem (by simpa only [Subtype.range_coe] using (self_mem_nhdsWithin : S ∈ L))
  have hval : Tendsto (Subtype.val : S → ℝ) l L := Filter.map_comap_le
  have : NeBot l := by
    apply (Filter.map_neBot_iff (f := (Subtype.val : S → ℝ))).mp
    rw [hmap]
    infer_instance
  let f (i : S) := reflectedConvolution i.val z
  have hf (i : S) : ContDiff ℝ (⊤ : ℕ∞) (f i) := hs i.val i.property
  have hF (i : S) : MemLp (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => f i τ.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (hf i).continuous p.q
  have hG (i : S) : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative Jmap (f i)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction ((PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual Jmap).continuous.comp
      (Jmap.continuous.comp ((hf i).continuous_deriv (by norm_num)))) p.dual.q
  have hPath : Tendsto (fun i => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandPath Jmap (f i) (hf i).continuous) l (𝓝 U) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Function.comp_def, f, ContinuousMap.norm_eq_iSup_norm, ContinuousMap.sub_apply,
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandPath, ContinuousMap.coe_mk] using hWunif.comp hval
  have hPoint (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : Tendsto (fun i => Jmap (f i t.val)) l (𝓝 (U t)) :=
    ((continuous_eval_const t).tendsto U).comp hPath
  have hLimit := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.energy_identity_of_strong_filter p Jmap hd hz f hf
    (hV.comp hval) (hD.comp hval) U hPoint
  refine ⟨U, hU.1, hWunif, ?_, ?_, ?_, hLimit.2⟩
  · rw [← hmap]
    exact tendsto_map'_iff.mpr hLimit.1
  · intro t
    rw [← hmap]
    exact tendsto_map'_iff.mpr (hPoint t)
  · intro s t
    rw [← hmap]
    exact tendsto_map'_iff.mpr
      (tendsto_pairing_slice_of_strong_filter p hd hz hF hG (hV.comp hval) (hD.comp hval) s t)

end Wiener.Evolution.AbstractEnergy.R2WorkConvolution
end

