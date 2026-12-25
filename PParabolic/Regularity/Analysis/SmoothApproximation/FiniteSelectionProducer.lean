/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Analysis.SmoothApproximation.TimeConvolutionLp
public import PParabolic.Analysis.SmoothApproximation.MixedSupport
public import PParabolic.Regularity.Analysis.SmoothApproximation.MixedCompact
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open Wiener.LocalEnergy.Weak
open scoped ENNReal Topology Convolution
namespace Wiener

private theorem integrable_finiteSpatialTimeProfile {ι : Type*} [Fintype ι] {n : ℕ}
    (A : ι → Set ℝ) (v : ι → PParabolic.Space n → ℝ)
    (hA : ∀ i, MeasurableSet (A i)) {a c : ℝ} (hs : ∀ i, A i ⊆ Icc a c)
    (hv : ∀ i, Continuous (v i)) (hvc : ∀ i, HasCompactSupport (v i)) :
    Integrable (PParabolic.Equation.Internal.finiteSpatialTimeProfile A v) volume := by
  change Integrable (fun z : PParabolic.Space n × ℝ => ∑ i, v i z.1*(A i).indicator (fun _ => 1) z.2) volume
  apply integrable_finsetSum
  intro i _hi
  have hvi : Integrable (v i) (volume : Measure (PParabolic.Space n)) :=
    (hv i).integrable_of_hasCompactSupport (hvc i)
  have hp := hvi.mul_prod (PParabolic.Equation.Internal.integrable_timeIndicator_of_subset (hA i) (hs i))
  simpa only [← Measure.volume_eq_prod] using hp

theorem _root_.PParabolic.Regularity.Internal.exists_smooth_mixed_approximation_of_finite_spatial_selections
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (b T a c : ℝ) (hba : b < a) (hac : a < c) (hcT : c < T)
    {f : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} {h : PParabolic.Space n × ℝ → ℝ}
    (hf : MemLp f p.q volume) (hg : MemLp g p.q volume)
    (hf1 : Integrable f volume) (hh : Integrable h volume)
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ᵐ z ∂volume, ‖f z‖ ≤ M)
    (htime : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ z, f z*fderiv ℝ φ z (0,1)) = -(∫ z, h z*φ z))
    (ι : ℕ → Type*) [∀ k, Fintype (ι k)]
    (A : ∀ k, ι k → Set ℝ) (v : ∀ k, ι k → PParabolic.Space n → ℝ) (K : ℕ → Set (PParabolic.Space n))
    (hA : ∀ k i, MeasurableSet (A k i)) (hAs : ∀ k i, A k i ⊆ Icc a c)
    (hpart : ∀ k t, (∑ i, (A k i).indicator (fun _ => (1 : ℝ)) t) ≤ 1)
    (hv : ∀ k i, ContDiff ℝ (⊤ : ℕ∞) (v k i))
    (hvc : ∀ k i, HasCompactSupport (v k i))
    (hK : ∀ k, IsCompact (K k)) (hKD : ∀ k, K k ⊆ D)
    (hvs : ∀ k i, tsupport (v k i) ⊆ K k) (hcap : ∀ k i x, |v k i x| ≤ M)
    (hRp : ∀ k, MemLp (PParabolic.Equation.Internal.finiteSpatialTimeProfile (A k) (v k)) p.q volume)
    (hSp : ∀ k j, MemLp (PParabolic.Equation.Internal.finiteSpatialTimeProfile (A k)
      (fun i x => fderiv ℝ (v k i) x (PParabolic.FunctionSpaces.Internal.basisVec j))) p.q volume)
    (hRlim : Tendsto (fun k => eLpNorm (fun z => PParabolic.Equation.Internal.finiteSpatialTimeProfile (A k) (v k) z-f z)
      p.q volume) atTop (𝓝 0))
    (hSlim : ∀ j, Tendsto (fun k => eLpNorm (fun z => PParabolic.Equation.Internal.finiteSpatialTimeProfile (A k)
      (fun i x => fderiv ℝ (v k i) x (PParabolic.FunctionSpaces.Internal.basisVec j)) z-g z j) p.q volume) atTop (𝓝 0))
    (hR1lim : Tendsto (fun k => eLpNorm (fun z => PParabolic.Equation.Internal.finiteSpatialTimeProfile (A k) (v k) z-f z)
      1 volume) atTop (𝓝 0))
    (nonneg : Bool) (hpos : nonneg = true → ∀ k i x, 0 ≤ v k i x) :
    ∃ (a' c' : ℝ) (φ : ℕ → PParabolic.Space n × ℝ → ℝ), b < a' ∧ a' < c' ∧ c' < T ∧
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k) ∧ HasCompactSupport (φ k) ∧
        tsupport (φ k) ⊆ D ×ˢ Icc a' c' ∧ ∀ z, |φ k z| ≤ M) ∧
      Tendsto (fun k => eLpNorm (fun z => φ k z-f z) p.q volume) atTop (𝓝 0) ∧
      (∀ j, Tendsto (fun k => eLpNorm
        (fun z => fderiv ℝ (φ k) z (PParabolic.FunctionSpaces.Internal.basisVec j,0)-g z j) p.q volume) atTop (𝓝 0)) ∧
      Tendsto (fun k => eLpNorm (fun z => fderiv ℝ (φ k) z (0,1)-h z) 1 volume) atTop (𝓝 0) ∧
      (nonneg = true → ∀ k z, 0 ≤ φ k z) := by
  classical
  let δ := min (a-b) (T-c)/2
  have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr hba) (sub_pos.mpr hcT))
  have hba' : b < a-δ := by
    dsimp only [δ]
    have hm := min_le_left (a-b) (T-c)
    linarith only [hba,hm]
  have hc'T : c+δ < T := by
    dsimp only [δ]
    have hm := min_le_right (a-b) (T-c)
    linarith only [hcT,hm]
  have ha'c' : a-δ < c+δ := by linarith only [hac,hδ]
  let τ : ℕ → {r : ℝ // 0 < r} := fun k =>
    ⟨δ/((k:ℝ)+2),div_pos hδ (by positivity)⟩
  have hτδ (k : ℕ) : (τ k).val ≤ δ := by
    exact div_le_self hδ.le (by linarith only [Nat.cast_nonneg (α := ℝ) k])
  have hτlim : Tendsto (fun k => (τ k).val) atTop (𝓝 0) := by
    have ht := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) δ).comp (tendsto_add_atTop_nat 2)
    simpa only [τ,Function.comp_def,Nat.cast_add,Nat.cast_ofNat] using ht
  have hκr (k : ℕ) (s : ℝ) (hs : PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (τ k) s ≠ 0) : |s| ≤ (τ k).val := by
    have hm := congrArg (fun B : Set ℝ => s ∈ B) (PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel (τ k)) |>.mp hs
    exact abs_le.mpr ⟨hm.1.le,hm.2.le⟩
  let U := fun k (z : PParabolic.Space n × ℝ) => ∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (τ k) s*f (z.1,z.2-s)
  let G := fun k j (z : PParabolic.Space n × ℝ) => ∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (τ k) s*g (z.1,z.2-s) j
  let H := fun k (z : PParabolic.Space n × ℝ) => ∫ s, deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (τ k)) s*f (z.1,z.2-s)
  have hUp (k : ℕ) : MemLp (U k) p.q volume := by
    have hfprod : MemLp f p.q ((volume : Measure (PParabolic.Space n)).prod volume) := by
      simpa only [← Measure.volume_eq_prod] using hf
    simpa only [← Measure.volume_eq_prod,smul_eq_mul] using
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution (volume : Measure (PParabolic.Space n)) p hfprod
        (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (τ k)).continuous (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel (τ k))
        (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg (τ k)) (PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel (τ k))).1
  have hGp (k : ℕ) (j : Fin n) : MemLp (G k j) p.q volume := by
    have hgprod : MemLp (fun z => g z j) p.q ((volume : Measure (PParabolic.Space n)).prod volume) := by
      simpa only [← Measure.volume_eq_prod] using hg.eval_piLp j
    simpa only [← Measure.volume_eq_prod,smul_eq_mul] using
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution (volume : Measure (PParabolic.Space n)) p hgprod
        (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (τ k)).continuous (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel (τ k))
        (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg (τ k)) (PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel (τ k))).1
  have hH1 (k : ℕ) : Integrable (H k) volume :=
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.integrable_signed_joint_time_convolution hf1
      (((PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (τ k)).continuous_deriv (by norm_num)).integrable_of_hasCompactSupport
        (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel (τ k)).deriv)).1
  have hUlim : Tendsto (fun k => eLpNorm (fun z => U k z-f z) p.q volume) atTop (𝓝 0) := by
    have hfp : MemLp f p.q ((volume : Measure (PParabolic.Space n)).prod volume) := by
      simpa only [← Measure.volume_eq_prod] using hf
    simpa only [← Measure.volume_eq_prod,smul_eq_mul] using
      PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_time_convolution_sub (volume : Measure (PParabolic.Space n)) p hfp
        (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (τ k)).continuous)
        (fun k => PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel (τ k))
        (fun k => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg (τ k)) (fun k => PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel (τ k))
        hτlim hκr
  have hGlim (j : Fin n) : Tendsto (fun k => eLpNorm (fun z => G k j z-g z j) p.q volume)
      atTop (𝓝 0) := by
    have hgp : MemLp (fun z => g z j) p.q ((volume : Measure (PParabolic.Space n)).prod volume) := by
      simpa only [← Measure.volume_eq_prod] using hg.eval_piLp j
    simpa only [← Measure.volume_eq_prod,smul_eq_mul] using
      PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_time_convolution_sub (volume : Measure (PParabolic.Space n)) p hgp
        (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (τ k)).continuous)
        (fun k => PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel (τ k))
        (fun k => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg (τ k)) (fun k => PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel (τ k))
        hτlim hκr
  have hHlim : Tendsto (fun k => eLpNorm (fun z => H k z-h z) 1 volume) atTop (𝓝 0) :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_time_convolution_derivative_sub_one p hf hf1 hh hfM htime
      (fun k => PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (τ k)) (fun k => PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel (τ k))
      (fun k => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg (τ k)) (fun k => PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel (τ k))
      hτlim hκr
  have hRI (k : ℕ) : Integrable (PParabolic.Equation.Internal.finiteSpatialTimeProfile (A k) (v k)) volume :=
    Wiener.integrable_finiteSpatialTimeProfile (A k) (v k) (hA k) (hAs k)
      (fun i => (hv k i).continuous) (hvc k)
  let ε : ℕ → ℝ≥0∞ := fun k => (↑(k+1) : ℝ≥0∞)⁻¹
  have hεpos (k : ℕ) : 0 < ε k := ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (k+1))
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hchoose (k : ℕ) : ∃ m,
      eLpNorm (fun z => PParabolic.Equation.Internal.finiteSpatialTimeProfile (A m) (v m) z-f z) p.q volume < ε k ∧
      (∀ j, eLpNorm (fun z => PParabolic.Equation.Internal.finiteSpatialTimeProfile (A m)
        (fun i x => fderiv ℝ (v m i) x (PParabolic.FunctionSpaces.Internal.basisVec j)) z-g z j) p.q volume < ε k) ∧
      eLpNorm (fun z : PParabolic.Space n × ℝ =>
        (∫ s, deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (τ k)) s*PParabolic.Equation.Internal.finiteSpatialTimeProfile (A m) (v m) (z.1,z.2-s))-
        H k z) 1 volume < ε k := by
    have hfixed := PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_fixed_time_kernel_sub_one hRI hf1 hR1lim
      ((PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (τ k)).continuous_deriv (by norm_num))
      (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel (τ k)).deriv
    have hp' := hRlim.eventually_lt_const (hεpos k)
    have hg' := Filter.eventually_all.2 (fun j => (hSlim j).eventually_lt_const (hεpos k))
    have hh' := hfixed.eventually_lt_const (hεpos k)
    exact (hp'.and (hg'.and hh')).exists
  choose m hm using hchoose
  let φ := fun k => PParabolic.Equation.Internal.finiteSpatialTimeSmoothing (τ k) (A (m k)) (v (m k))
  have hφ (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (φ k) :=
    PParabolic.Equation.Internal.contDiff_finiteSpatialTimeSmoothing (τ k) (A (m k)) (v (m k)) (hA (m k)) (hAs (m k)) (hv (m k))
  have hφc (k : ℕ) : HasCompactSupport (φ k) :=
    PParabolic.Equation.Internal.hasCompactSupport_finiteSpatialTimeSmoothing (τ k) (A (m k)) (v (m k))
      (hAs (m k)) (hK (m k)) (hvs (m k))
  have hvalue (k : ℕ) : eLpNorm (fun z => φ k z-U k z) p.q volume ≤ ε k := by
    change eLpNorm (fun z => PParabolic.Equation.Internal.finiteSpatialTimeSmoothing (τ k) (A (m k)) (v (m k)) z-U k z) p.q volume ≤ _
    simp_rw [PParabolic.Equation.Internal.finiteSpatialTimeSmoothing_eq_time_convolution (τ k) (A (m k)) (v (m k)) (hA (m k)) (hAs (m k))]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Weak.eLpNorm_joint_time_convolution_sub_le p (hRp (m k)) hf
      (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (τ k)).continuous (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel (τ k))
      (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg (τ k)) (PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel (τ k))).trans (hm k).1.le
  have hgrad (k : ℕ) (j : Fin n) : eLpNorm
      (fun z => fderiv ℝ (φ k) z (PParabolic.FunctionSpaces.Internal.basisVec j,0)-G k j z) p.q volume ≤ ε k := by
    change eLpNorm (fun z => fderiv ℝ (PParabolic.Equation.Internal.finiteSpatialTimeSmoothing (τ k) (A (m k)) (v (m k)))
      z (PParabolic.FunctionSpaces.Internal.basisVec j,0)-G k j z) p.q volume ≤ _
    simp_rw [PParabolic.Equation.Internal.finiteSpatialTimeSmoothing_spatialDerivative (τ k) (A (m k)) (v (m k))
      (hA (m k)) (hAs (m k)) (hv (m k))]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Weak.eLpNorm_joint_time_convolution_sub_le p (hSp (m k) j) (hg.eval_piLp j)
      (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (τ k)).continuous (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel (τ k))
      (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg (τ k)) (PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel (τ k))).trans ((hm k).2.1 j).le
  have htimeerr (k : ℕ) : eLpNorm (fun z => fderiv ℝ (φ k) z (0,1)-H k z) 1 volume ≤ ε k := by
    change eLpNorm (fun z => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.finiteSpatialTimeSmoothing (τ k) (A (m k)) (v (m k))) z-H k z)
      1 volume ≤ _
    simp_rw [PParabolic.Equation.Internal.finiteSpatialTimeSmoothing_timeDerivative (τ k) (A (m k)) (v (m k))
      (hA (m k)) (hAs (m k)) (hv (m k))]
    exact (hm k).2.2.le
  have hdm (k : ℕ) (w : PParabolic.Space n × ℝ) : AEStronglyMeasurable
      (fun z => fderiv ℝ (φ k) z w) volume :=
    (((hφ k).continuous_fderiv (by norm_num)).clm_apply continuous_const).aestronglyMeasurable
  refine ⟨a-δ,c+δ,φ,hba',ha'c',hc'T,?_,?_,?_,?_,?_⟩
  · intro k
    refine ⟨hφ k,hφc k,?_,PParabolic.Equation.Internal.abs_finiteSpatialTimeSmoothing_le (τ k) (A (m k)) (v (m k))
      (hA (m k)) (hAs (m k)) (hpart (m k)) hM (hcap (m k))⟩
    intro z hz
    have hmz := PParabolic.Equation.Internal.tsupport_finiteSpatialTimeSmoothing_subset (τ k) (A (m k)) (v (m k))
      (hAs (m k)) (hK (m k)).isClosed (hvs (m k)) hz
    exact ⟨hKD (m k) hmz.1,by constructor <;> linarith only [hmz.2.1,hmz.2.2,hτδ k]⟩
  · exact PParabolic.Analysis.Internal.tendsto_eLpNorm_sub_of_diagonal_error (show 1 ≤ p.q from Fact.out) hεlim
      (fun k => (hφ k).continuous.aestronglyMeasurable.sub (hUp k).aestronglyMeasurable)
      (fun k => ((hUp k).sub hf).aestronglyMeasurable) hvalue hUlim
  · intro j
    exact PParabolic.Analysis.Internal.tendsto_eLpNorm_sub_of_diagonal_error (show 1 ≤ p.q from Fact.out) hεlim
      (fun k => (hdm k (PParabolic.FunctionSpaces.Internal.basisVec j,0)).sub (hGp k j).aestronglyMeasurable)
      (fun k => ((hGp k j).sub (hg.eval_piLp j)).aestronglyMeasurable) (fun k => hgrad k j) (hGlim j)
  · exact PParabolic.Analysis.Internal.tendsto_eLpNorm_sub_of_diagonal_error le_rfl hεlim
      (fun k => (hdm k (0,1)).sub (hH1 k).1)
      (fun k => ((hH1 k).sub hh).1) htimeerr hHlim
  · intro hn k z
    exact PParabolic.Equation.Internal.finiteSpatialTimeSmoothing_nonneg (τ k) (A (m k)) (v (m k)) (hpos hn (m k)) z

end Wiener
end
