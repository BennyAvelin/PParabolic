/- ----------------------------------------------------------------------------
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-----------------------------------------------------------------------------/

module

public import PParabolic.Equation.Resolutivity.Data.Periodic.MinimizerTranslation
public import PParabolic.Equation.Resolutivity.Data.Periodic.ConstantComparison
public import PParabolic.FunctionSpaces.Sobolev.Periodic.PeriodicSmoothing
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

@[expose] public section

open MeasureTheory Set Topology Filter
open scoped ENNReal Topology Convolution

noncomputable section

namespace PParabolic.Equation.Internal.Resolutivity.Periodic

open PParabolic.FunctionSpaces.Internal.Periodic
open PParabolic.Analysis.Internal.SpatialLpMollification

private theorem periodicLift_locallyIntegrable {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {f : FlatTorus n ℓ → ℝ}
    (hf : MemLp f 2 (torusVolume n ℓ)) : LocallyIntegrable (f ∘ quotient ℓ) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  let μ : Measure (Space n) := volume.restrict K
  have hfinite : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    change (volume.restrict K) Set.univ < ∞
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top
  letI := hfinite
  have hmem : MemLp (f ∘ quotient ℓ) 2 μ := by
    simpa [μ] using memLp_quotient_restrict_of_isBounded hf hK.isBounded
  exact hmem.integrable Fact.out

set_option maxHeartbeats 800000 in
theorem periodicSmooth_shift_le {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    (v : ValueL2 n ℓ) (y : FlatTorus n ℓ) (c : ℝ)
    (hy : ∀ᵐ z ∂torusVolume n ℓ, |v (z + y) - v z| ≤ c) :
    ∀ k z, |periodicSmooth k (v : FlatTorus n ℓ → ℝ) (z + y) -
      periodicSmooth k (v : FlatTorus n ℓ → ℝ) z| ≤ c := by
  intro k z
  let r := sequenceRadius k
  let κ := kernel n r
  let F : Space n → ℝ := (v : FlatTorus n ℓ → ℝ) ∘ quotient ℓ
  let x := chartRep ℓ z
  let a := chartRep ℓ y
  have hqx : quotient ℓ x = z := quotient_chartRep ℓ z
  have hqa : quotient ℓ a = y := quotient_chartRep ℓ y
  have hqadd : quotient ℓ (x + a) = z + y := by
    funext i
    have hi := congrFun hqx i
    have ha := congrFun hqa i
    change (x i : AddCircle ℓ) = z i at hi
    change (a i : AddCircle ℓ) = y i at ha
    change ((x i + a i : ℝ) : AddCircle ℓ) = z i + y i
    rw [AddCircle.coe_add, hi, ha]
  have hbase : periodicSmooth k (v : FlatTorus n ℓ → ℝ) z = smooth r F x := by
    rw [← hqx]
    simpa [r, F, x] using periodicSmooth_pullback k (v : FlatTorus n ℓ → ℝ) x
  have hshift : periodicSmooth k (v : FlatTorus n ℓ → ℝ) (z + y) = smooth r F (x + a) := by
    calc
      _ = periodicSmooth k (v : FlatTorus n ℓ → ℝ) (quotient ℓ (x + a)) := by rw [hqadd]
      _ = smooth r F (x + a) := by
        simpa [r, F] using periodicSmooth_pullback k (v : FlatTorus n ℓ → ℝ) (x + a)
  have hF : LocallyIntegrable F volume := periodicLift_locallyIntegrable (Lp.memLp v)
  have hκc : Continuous κ := contDiff_kernel n r |>.continuous
  have hκs : HasCompactSupport κ := hasCompactSupport_kernel n r
  have hconv₁ : ConvolutionExistsAt κ F (x + a) (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    hκs.convolutionExists_left (L := ContinuousLinearMap.lsmul ℝ ℝ) hκc hF (x + a)
  have hconv₀ : ConvolutionExistsAt κ F x (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    hκs.convolutionExists_left (L := ContinuousLinearMap.lsmul ℝ ℝ) hκc hF x
  have hconv₁' : Integrable (fun s => κ s * F (x + a - s)) volume := by
    have htmp := hconv₁.integrable
    change Integrable (fun s => κ s • F (x + a - s)) volume at htmp
    simpa [smul_eq_mul] using htmp
  have hconv₀' : Integrable (fun s => κ s * F (x - s)) volume := by
    have htmp := hconv₀.integrable
    change Integrable (fun s => κ s • F (x - s)) volume at htmp
    simpa [smul_eq_mul] using htmp
  have hrepr₁ : smooth r F (x + a) = ∫ s, κ s * F (x + a - s) := by
    change (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) (x + a) = _
    rw [convolution_lsmul]
    apply integral_congr_ae
    filter_upwards with s
    simp only [smul_eq_mul]
  have hrepr₀ : smooth r F x = ∫ s, κ s * F (x - s) := by
    change (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) x = _
    rw [convolution_lsmul]
    apply integral_congr_ae
    filter_upwards with s
    simp only [smul_eq_mul]
  let hneg : MeasurePreserving (fun s : Space n => -s) volume volume :=
    Measure.measurePreserving_neg volume
  have htrans₁ : MeasurePreserving (fun s : Space n => x + a - s) volume volume := by
    change MeasurePreserving (fun s : Space n => x + a + -s) volume volume
    exact (measurePreserving_add_left volume (x + a)).comp hneg
  have htrans₀ : MeasurePreserving (fun s : Space n => x - s) volume volume := by
    change MeasurePreserving (fun s : Space n => x + -s) volume volume
    exact (measurePreserving_add_left volume x).comp hneg
  let hmap₁ := QuasiMeasurePreserving.comp (quasiMeasurePreserving_quotient ℓ) htrans₁.quasiMeasurePreserving
  let hmap₀ := QuasiMeasurePreserving.comp (quasiMeasurePreserving_quotient ℓ) htrans₀.quasiMeasurePreserving
  have hqshift (s : Space n) : quotient ℓ (x + a - s) = quotient ℓ (x - s) + y := by
    funext i
    have ha := congrFun hqa i
    change (a i : AddCircle ℓ) = y i at ha
    simp only [quotient, Pi.add_apply, Pi.sub_apply]
    change ((x i + a i - s i : ℝ) : AddCircle ℓ) =
      ((x i - s i : ℝ) : AddCircle ℓ) + y i
    rw [AddCircle.coe_sub, AddCircle.coe_add, AddCircle.coe_sub, ha]
    abel
  have hae : ∀ᵐ s ∂volume,
      |F (x + a - s) - F (x - s)| ≤ c := by
    filter_upwards [hmap₀.ae hy] with s hs
    have hqs := hqshift s
    change |v (quotient ℓ (x + a - s)) - v (quotient ℓ (x - s))| ≤ c
    rw [hqs]
    exact hs
  have hdiffInt : Integrable (fun s => κ s * (F (x + a - s) - F (x - s))) volume := by
    have h₁ := hconv₁.integrable
    have h₀ := hconv₀.integrable
    have hsum : Integrable (fun s => κ s * F (x + a - s) - κ s * F (x - s)) volume :=
      h₁.sub h₀
    convert hsum using 1 <;> ext s <;> ring
  have hkernelInt : Integrable κ volume :=
    integrable_of_integral_eq_one (integral_kernel n r)
  have habs :
      |∫ s, κ s * (F (x + a - s) - F (x - s))| ≤ c := by
    calc
      _ ≤ ∫ s, |κ s * (F (x + a - s) - F (x - s))| :=
        abs_integral_le_integral_abs
      _ ≤ ∫ s, c * κ s := by
        apply integral_mono_ae (hdiffInt.abs)
          (hkernelInt.const_mul c)
        filter_upwards [hae] with s hs
        rw [abs_mul, abs_of_nonneg (kernel_nonneg n r s)]
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hs (kernel_nonneg n r s)
      _ = c := by rw [integral_const_mul, integral_kernel, mul_one]
  have hdiff :
      periodicSmooth k (v : FlatTorus n ℓ → ℝ) (z + y) -
        periodicSmooth k (v : FlatTorus n ℓ → ℝ) z =
        ∫ s, κ s * (F (x + a - s) - F (x - s)) := by
    rw [hshift, hbase, hrepr₁, hrepr₀, ← integral_sub hconv₁' hconv₀']
    apply integral_congr_ae
    filter_upwards with s
    ring
  rw [hdiff]
  exact habs

private theorem periodicSmooth_abs_le {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    (v : ValueL2 n ℓ) (M : ℝ)
    (hM : ∀ᵐ z ∂torusVolume n ℓ, |v z| ≤ M) :
    ∀ k z, |periodicSmooth k (v : FlatTorus n ℓ → ℝ) z| ≤ M := by
  intro k z
  let r := sequenceRadius k
  let κ := kernel n r
  let F : Space n → ℝ := (v : FlatTorus n ℓ → ℝ) ∘ quotient ℓ
  let x := chartRep ℓ z
  have hqx : quotient ℓ x = z := quotient_chartRep ℓ z
  have hbase : periodicSmooth k (v : FlatTorus n ℓ → ℝ) z = smooth r F x := by
    rw [← hqx]
    simpa [r, F, x] using periodicSmooth_pullback k (v : FlatTorus n ℓ → ℝ) x
  have hF : LocallyIntegrable F volume := periodicLift_locallyIntegrable (Lp.memLp v)
  have hκc : Continuous κ := contDiff_kernel n r |>.continuous
  have hκs : HasCompactSupport κ := hasCompactSupport_kernel n r
  have hconv : ConvolutionExistsAt κ F x (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    hκs.convolutionExists_left (L := ContinuousLinearMap.lsmul ℝ ℝ) hκc hF x
  have hconvInt : Integrable (fun s => κ s * F (x - s)) volume := by
    have htmp := hconv.integrable
    change Integrable (fun s => κ s • F (x - s)) volume at htmp
    simpa [smul_eq_mul] using htmp
  have hrepr : smooth r F x = ∫ s, κ s * F (x - s) := by
    change (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) x = _
    rw [convolution_lsmul]
    apply integral_congr_ae
    filter_upwards with s
    simp only [smul_eq_mul]
  let hneg : MeasurePreserving (fun s : Space n => -s) volume volume :=
    Measure.measurePreserving_neg volume
  have htrans : MeasurePreserving (fun s : Space n => x - s) volume volume := by
    change MeasurePreserving (fun s : Space n => x + -s) volume volume
    exact (measurePreserving_add_left volume x).comp hneg
  let hmap := QuasiMeasurePreserving.comp (quasiMeasurePreserving_quotient ℓ) htrans.quasiMeasurePreserving
  have hae : ∀ᵐ s ∂volume, |F (x - s)| ≤ M := by
    filter_upwards [hmap.ae hM] with s hs
    exact hs
  have hkernelInt : Integrable κ volume :=
    integrable_of_integral_eq_one (integral_kernel n r)
  have hbound : |∫ s, κ s * F (x - s)| ≤ M := by
    calc
      _ ≤ ∫ s, |κ s * F (x - s)| := abs_integral_le_integral_abs
      _ ≤ ∫ s, M * κ s := by
        apply integral_mono_ae (hconvInt.abs) (hkernelInt.const_mul M)
        filter_upwards [hae] with s hs
        rw [abs_mul, abs_of_nonneg (kernel_nonneg n r s)]
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hs (kernel_nonneg n r s)
      _ = M := by rw [integral_const_mul, integral_kernel, mul_one]
  rw [hbase, hrepr]
  exact hbound

set_option maxHeartbeats 800000 in
theorem exists_torus_lipschitz_representative {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    (v : ValueL2 n ℓ) (M L : ℝ) (hL : 0 ≤ L)
    (hM : ∀ᵐ z ∂torusVolume n ℓ, |v z| ≤ M)
    (hshifts : ∀ y : FlatTorus n ℓ, ∀ᵐ z ∂torusVolume n ℓ,
      |v (z + y) - v z| ≤ L * dist y 0) :
    ∃ V : FlatTorus n ℓ → ℝ, (v : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ] V ∧
      Continuous V ∧ (∀ z, |V z| ≤ M) ∧
      ∀ z w, dist (V z) (V w) ≤ L * dist z w := by
  let p2 : Exponent := ⟨2, by norm_num⟩
  have hv2 : MemLp (v : FlatTorus n ℓ → ℝ) p2.q (torusVolume n ℓ) := by
    simpa [p2, Exponent.q, ENNReal.ofReal_ofNat] using Lp.memLp v
  have hμ : IsFiniteMeasure (torusVolume n ℓ) := by
    refine ⟨?_⟩
    rw [torusVolume_univ]
    finiteness
  letI : IsFiniteMeasure (torusVolume n ℓ) := hμ
  have happrox := tendsto_periodicSmooth_sub p2 hv2
  have happrox2 : Tendsto
      (fun k => eLpNorm
        (periodicSmooth k (v : FlatTorus n ℓ → ℝ) - (v : FlatTorus n ℓ → ℝ)) 2
        (torusVolume n ℓ)) atTop (𝓝 0) := by
    simpa [p2, Exponent.q, ENNReal.ofReal_ofNat] using happrox
  have hcont (k : ℕ) :
      Continuous (periodicSmooth k (v : FlatTorus n ℓ → ℝ)) :=
    continuous_of_continuous_quotient_lift (periodicSmooth_contDiff p2 hv2 k).continuous
  let f : ℕ → BoundedContinuousFunction (FlatTorus n ℓ) ℝ := fun k =>
    BoundedContinuousFunction.mkOfCompact
      ⟨periodicSmooth k (v : FlatTorus n ℓ → ℝ), hcont k⟩
  have hfvalue (k : ℕ) (z : FlatTorus n ℓ) :
      f k z = periodicSmooth k (v : FlatTorus n ℓ → ℝ) z := rfl
  have hfbound (k : ℕ) (z : FlatTorus n ℓ) : |f k z| ≤ M := by
    rw [hfvalue]
    exact periodicSmooth_abs_le v M hM k z
  have hflipschitz (k : ℕ) (z w : FlatTorus n ℓ) :
      dist (f k z) (f k w) ≤ L * dist z w := by
    rw [hfvalue, hfvalue]
    have hshift := periodicSmooth_shift_le v (w - z) (L * dist (w - z) 0)
      (hshifts (w - z)) k z
    have hadd : z + (w - z) = w := by abel
    have hdist : dist (w - z) 0 = dist z w := by
      rw [dist_eq_norm, dist_eq_norm]
      simp [norm_sub_rev]
    simpa [Real.dist_eq, hadd, hdist, abs_sub_comm] using hshift
  let A : Set (BoundedContinuousFunction (FlatTorus n ℓ) ℝ) := Set.range f
  have hEval (z : FlatTorus n ℓ) :
      Continuous (fun g : BoundedContinuousFunction (FlatTorus n ℓ) ℝ => g z) := by
    exact continuous_eval_const z
  have hAinS : A ⊆ {g | ∀ z, g z ∈ Metric.closedBall (0 : ℝ) M} := by
    rintro g ⟨k, rfl⟩ z
    simpa [Metric.mem_closedBall, Real.dist_eq] using hfbound k z
  have hSclosed : IsClosed {g : BoundedContinuousFunction (FlatTorus n ℓ) ℝ |
      ∀ z, g z ∈ Metric.closedBall (0 : ℝ) M} := by
    rw [Set.setOf_forall]
    refine isClosed_iInter fun z => ?_
    change IsClosed ((fun g : BoundedContinuousFunction (FlatTorus n ℓ) ℝ => g z) ⁻¹'
      Metric.closedBall (0 : ℝ) M)
    exact IsClosed.preimage (hEval z) Metric.isClosed_closedBall
  have hAlip : A ⊆ {g | ∀ z w, dist (g z) (g w) ≤ L * dist z w} := by
    rintro g ⟨k, rfl⟩ z w
    exact hflipschitz k z w
  have hLipclosed : IsClosed {g : BoundedContinuousFunction (FlatTorus n ℓ) ℝ |
      ∀ z w, dist (g z) (g w) ≤ L * dist z w} := by
    simpa only [Set.setOf_forall] using
      (isClosed_iInter fun z : FlatTorus n ℓ =>
        isClosed_iInter fun w : FlatTorus n ℓ =>
          isClosed_le ((hEval z).dist (hEval w)) continuous_const)
  have hEquicont : Equicontinuous ((↑) : A → FlatTorus n ℓ → ℝ) := by
    apply Metric.equicontinuous_of_continuity_modulus
      (fun r : ℝ => L * r)
      (by
        have hconst : Tendsto (fun _ : ℝ => L) (𝓝 (0 : ℝ)) (𝓝 L) := tendsto_const_nhds
        have hid : Tendsto (fun r : ℝ => r) (𝓝 (0 : ℝ)) (𝓝 0) := tendsto_id
        simpa using hconst.mul hid)
      (fun g : A => (g : FlatTorus n ℓ → ℝ))
    intro z w g
    rcases g.property with ⟨k, hk⟩
    simpa [hk] using hflipschitz k z w
  have hAcompact : IsCompact (closure A) := by
    have hAinS' : ∀ g z, g ∈ A → g z ∈ Metric.closedBall (0 : ℝ) M := by
      intro g z hg
      exact hAinS hg z
    exact BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) M)
      (isCompact_closedBall (0 : ℝ) M) A hAinS' hEquicont
  have hseqmem : ∀ k, f k ∈ closure A := fun k => subset_closure ⟨k, rfl⟩
  obtain ⟨V, hVclosure, σ, hσ, hlim⟩ := hAcompact.tendsto_subseq hseqmem
  have hVbound : V ∈ {g : BoundedContinuousFunction (FlatTorus n ℓ) ℝ |
      ∀ z, g z ∈ Metric.closedBall (0 : ℝ) M} :=
    closure_minimal hAinS hSclosed hVclosure
  have hVlip : V ∈ {g : BoundedContinuousFunction (FlatTorus n ℓ) ℝ |
      ∀ z w, dist (g z) (g w) ≤ L * dist z w} :=
    closure_minimal hAlip hLipclosed hVclosure
  letI : NeBot (atTop : Filter ℕ) := inferInstance
  have hnorm : Tendsto (fun k => dist (f (σ k)) V) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hlim) ε hε] with k hk
    simpa [Real.dist_eq, dist_nonneg] using hk
  let C : ℝ≥0∞ := eLpNorm (fun _ : FlatTorus n ℓ => (1 : ℝ)) 2 (torusVolume n ℓ)
  have hCtop : C ≠ ∞ := by
    change eLpNorm (fun _ : FlatTorus n ℓ => (1 : ℝ)) 2 (torusVolume n ℓ) ≠ ∞
    exact (MeasureTheory.memLp_const (μ := torusVolume n ℓ) (p := 2) (c := (1 : ℝ))).eLpNorm_ne_top
  have hfactor : Tendsto (fun k => ENNReal.ofReal (dist (f (σ k)) V)) atTop (𝓝 0) := by
    change Tendsto (ENNReal.ofReal ∘ fun k => dist (f (σ k)) V) atTop (𝓝 0)
    simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
  have hprod : Tendsto
      (fun k => ENNReal.ofReal (dist (f (σ k)) V) * C) atTop (𝓝 0) := by
    change Tendsto ((fun x : ℝ≥0∞ => x * C) ∘
      fun k => ENNReal.ofReal (dist (f (σ k)) V)) atTop (𝓝 0)
    simpa using (ENNReal.continuous_mul_const hCtop).continuousAt.tendsto.comp hfactor
  have happroxV : Tendsto
      (fun k => eLpNorm
        (periodicSmooth (σ k) (v : FlatTorus n ℓ → ℝ) - (V : FlatTorus n ℓ → ℝ)) 2
        (torusVolume n ℓ)) atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    filter_upwards [hprod.eventually (Iio_mem_nhds hε)] with k hk
    have hpoint : ∀ z, ‖periodicSmooth (σ k) (v : FlatTorus n ℓ → ℝ) z - V z‖ ≤
        dist (f (σ k)) V := by
      intro z
      rw [← hfvalue (σ k) z]
      simpa only [Real.dist_eq, Real.norm_eq_abs, abs_sub_comm] using
        (BoundedContinuousFunction.dist_coe_le_dist (f := f (σ k)) (g := V) z)
    have hmono : eLpNorm
        (periodicSmooth (σ k) (v : FlatTorus n ℓ → ℝ) - (V : FlatTorus n ℓ → ℝ)) 2
          (torusVolume n ℓ) ≤
        eLpNorm (fun _ : FlatTorus n ℓ => dist (f (σ k)) V) 2 (torusVolume n ℓ) :=
      eLpNorm_mono_ae_real ((hcont (σ k)).aestronglyMeasurable.sub V.continuous.aestronglyMeasurable)
        (Eventually.of_forall hpoint)
    have hconst : eLpNorm (fun _ : FlatTorus n ℓ => dist (f (σ k)) V) 2
        (torusVolume n ℓ) = ENNReal.ofReal (dist (f (σ k)) V) * C := by
      rw [show (fun _ : FlatTorus n ℓ => dist (f (σ k)) V) =
          dist (f (σ k)) V • (fun _ : FlatTorus n ℓ => (1 : ℝ)) by
            funext z
            simp]
      rw [eLpNorm_const_smul]
      simp [C, Real.enorm_eq_ofReal, dist_nonneg]
    exact (hmono.trans_eq hconst).trans (le_of_lt hk)
  have happroxSub : Tendsto
      (fun k => eLpNorm
        (periodicSmooth (σ k) (v : FlatTorus n ℓ → ℝ) - (v : FlatTorus n ℓ → ℝ)) 2
        (torusVolume n ℓ)) atTop (𝓝 0) := happrox2.comp hσ.tendsto_atTop
  have hmeasV : AEStronglyMeasurable (V : FlatTorus n ℓ → ℝ) (torusVolume n ℓ) :=
    V.continuous.aestronglyMeasurable
  have hmeasv : AEStronglyMeasurable (v : FlatTorus n ℓ → ℝ) (torusVolume n ℓ) :=
    (Lp.memLp v).aestronglyMeasurable
  have hzero : eLpNorm
      ((v : FlatTorus n ℓ → ℝ) - (V : FlatTorus n ℓ → ℝ)) 2
      (torusVolume n ℓ) = 0 := by
    have hsum : Tendsto
        (fun k => eLpNorm
          ((v : FlatTorus n ℓ → ℝ) - periodicSmooth (σ k) (v : FlatTorus n ℓ → ℝ)) 2
            (torusVolume n ℓ) +
          eLpNorm
          (periodicSmooth (σ k) (v : FlatTorus n ℓ → ℝ) - (V : FlatTorus n ℓ → ℝ)) 2
            (torusVolume n ℓ)) atTop (𝓝 0) := by
      have hfirst : Tendsto
          (fun k => eLpNorm
            ((v : FlatTorus n ℓ → ℝ) - periodicSmooth (σ k) (v : FlatTorus n ℓ → ℝ)) 2
              (torusVolume n ℓ)) atTop (𝓝 0) := by
        simpa [eLpNorm_sub_comm] using happroxSub
      simpa using hfirst.add happroxV
    have hle (k : ℕ) :
        eLpNorm ((v : FlatTorus n ℓ → ℝ) - (V : FlatTorus n ℓ → ℝ)) 2
          (torusVolume n ℓ) ≤
        eLpNorm ((v : FlatTorus n ℓ → ℝ) - periodicSmooth (σ k) (v : FlatTorus n ℓ → ℝ)) 2
          (torusVolume n ℓ) +
        eLpNorm (periodicSmooth (σ k) (v : FlatTorus n ℓ → ℝ) - (V : FlatTorus n ℓ → ℝ)) 2
          (torusVolume n ℓ) := by
      have haes₁ : AEStronglyMeasurable
          ((v : FlatTorus n ℓ → ℝ) - periodicSmooth (σ k) (v : FlatTorus n ℓ → ℝ))
          (torusVolume n ℓ) := hmeasv.sub (hcont (σ k)).aestronglyMeasurable
      have haes₂ : AEStronglyMeasurable
          (periodicSmooth (σ k) (v : FlatTorus n ℓ → ℝ) - (V : FlatTorus n ℓ → ℝ))
          (torusVolume n ℓ) := (hcont (σ k)).aestronglyMeasurable.sub hmeasV
      calc
        _ = eLpNorm
            (((v : FlatTorus n ℓ → ℝ) - periodicSmooth (σ k) (v : FlatTorus n ℓ → ℝ)) +
              (periodicSmooth (σ k) (v : FlatTorus n ℓ → ℝ) - (V : FlatTorus n ℓ → ℝ))) 2
            (torusVolume n ℓ) := by
          congr 1
          funext z
          change v z - V z = (v z - periodicSmooth (σ k) (v : FlatTorus n ℓ → ℝ) z) +
            (periodicSmooth (σ k) (v : FlatTorus n ℓ → ℝ) z - V z)
          ring
        _ ≤ _ := eLpNorm_add_le Fact.out
    have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds hsum
      (Eventually.of_forall hle)
    exact le_antisymm hlim bot_le
  have hAE : (fun z : FlatTorus n ℓ => v z - V z) =ᵐ[torusVolume n ℓ] 0 :=
    (eLpNorm_eq_zero_iff (by norm_num)).mp hzero
  refine ⟨V, ?_, V.continuous, ?_, ?_⟩
  · filter_upwards [hAE] with z hz
    exact sub_eq_zero.mp hz
  · intro z
    have hz := hVbound z
    simpa [Metric.mem_closedBall, Real.dist_eq] using hz
  · intro z w
    exact hVlip z w

end PParabolic.Equation.Internal.Resolutivity.Periodic

end
