/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
import PParabolic.FunctionSpaces.Sobolev.CompactSobolevLocality
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Renormalized
end Wiener.LocalEnergy.Weak.Renormalized


/-! Actual compact nonlinear joint tests and their physical spatial gradients.
No nonlinear test membership or distribution identity is an input. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak.Renormalized

def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue {n : ℕ} (q : PParabolic.Space n × ℝ → ℝ) (N : ℝ → ℝ)
    (V : PParabolic.Space n × ℝ → ℝ) (y : PParabolic.Space n × ℝ) : ℝ := q y * N (V y)

def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient {n : ℕ} (q : PParabolic.Space n × ℝ → ℝ) (N : ℝ → ℝ)
    (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  (q y * deriv N (V y)) • G y + N (V y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q y

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue_support {n : ℕ} (q : PParabolic.Space n × ℝ → ℝ)
    (N : ℝ → ℝ) (V : PParabolic.Space n × ℝ → ℝ) :
    Function.support (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue q N V) ⊆ tsupport q := by
  intro y hy
  exact subset_tsupport q (left_ne_zero_of_mul hy)

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient_eq_zero {n : ℕ} (q : PParabolic.Space n × ℝ → ℝ)
    (N : ℝ → ℝ) (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    {y : PParabolic.Space n × ℝ} (hy : y ∉ tsupport q) : PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient q N V G y = 0 := by
  have hd : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q y = 0 := by
    apply PiLp.ext
    intro i
    change fderiv ℝ q y (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = 0
    exact image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ q z (PParabolic.FunctionSpaces.Internal.basisVec i, 0))
      (fun hm => hy (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i, 0) hm))
  simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient, image_eq_zero_of_notMem_tsupport hy, zero_mul,
    zero_smul, hd, smul_zero, add_zero]

/-- Local raw energy and a genuine compact joint cutoff construct both global
mixed memberships of the nonlinear test. Boundedness supplies L2 independently
of the source energy exponent. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearTest_memLp {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c V G)
    (B : ℝ) (hB : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c, ‖V y‖ ≤ B)
    (q : PParabolic.Space n × ℝ → ℝ) (hq : ContDiff ℝ 1 q)
    (hcq : HasCompactSupport q) (hsq : tsupport q ⊆ PParabolic.spaceTimeCylinder D a c) (N : ℝ → ℝ)
    (hN : ContDiff ℝ 1 N) {A : ℝ} (hA : ∀ s, |deriv N s| ≤ A) :
    MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue q N V) 2 volume ∧
      MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient q N V G) p.q volume := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a c))))
  have hqm : MemLp q ∞ μ :=
    hq.continuous.memLp_of_hasCompactSupport hcq
  have hdq : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q) ∞ μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1 hq hcq ∞ μ
  have hv2 : MemLp V 2 μ := MemLp.of_bound hE.value_memLp.aestronglyMeasurable B hB
  have hNv2 : MemLp (fun y => N (V y)) 2 μ :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hv2 hN hA
  have hNv : MemLp (fun y => N (V y)) p.q μ :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hE.value_memLp hN hA
  have hmain := PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound
    hE.value_memLp.aestronglyMeasurable hE.gradient_memLp hN hA
  have hf : MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue q N V) 2 μ := hqm.mul hNv2
  have hg : MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient q N V G) p.q μ := by
    have h₁ : MemLp (fun y => q y • (deriv N (V y) • G y)) p.q μ := hqm.smul hmain
    have h₂ : MemLp (fun y => N (V y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q y) p.q μ := hNv.smul hdq
    convert h₁.add h₂ using 1
    funext y
    simp only [Pi.add_apply, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient, smul_smul]
  have hμ : μ = volume.restrict (PParabolic.spaceTimeCylinder D a c) := Measure.prod_restrict D (Ioo a c)
  rw [hμ] at hf hg
  refine ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_global_of_support (hD.measurableSet.prod measurableSet_Ioo) hf
    ((PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue_support _ _ _).trans hsq), ?_⟩
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_global_of_support (hD.measurableSet.prod measurableSet_Ioo) hg
  intro y hy
  by_contra hyΩ
  exact hy (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient_eq_zero q N V G
    (fun hyt => hyΩ (hsq hyt)))

/-- The joint compact nonlinear test has its actual global spatial
distribution gradient. The nonlinear chain and zero extension are proved
internally from the original raw energy data. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearTest_spatialDistribution {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c V G)
    (B : ℝ) (hB : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c, ‖V y‖ ≤ B)
    (q : PParabolic.Space n × ℝ → ℝ) (hq : ContDiff ℝ 1 q)
    (hcq : HasCompactSupport q) (hsq : tsupport q ⊆ PParabolic.spaceTimeCylinder D a c) (N : ℝ → ℝ)
    (hN : ContDiff ℝ 1 N) {A : ℝ} (hA : ∀ s, |deriv N s| ≤ A) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue q N V)
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient q N V G) := by
  obtain ⟨hf, hg⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearTest_memLp hD hb hE B hB q hq hcq hsq N hN hA
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.spatialDistribution_of_ae_sections p hf hg
  obtain ⟨z, _, hzs⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hE) hD hb)
  have hzs' := (ae_restrict_iff' measurableSet_Ioo).mp hzs
  let K : Set (PParabolic.Space n) := Prod.fst '' tsupport q
  have hK : IsCompact K := hcq.image continuous_fst
  have hKD : K ⊆ D := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hsq hy).1
  filter_upwards [hzs'] with t ht
  by_cases htime : t ∈ Ioo a c
  · have htshare := ht htime
    let qt : PParabolic.Space n → ℝ := fun x => q (x,t)
    have hqt : ContDiff ℝ 1 qt :=
      hq.comp (contDiff_id.prodMk contDiff_const)
    have hcqt : HasCompactSupport qt := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section hcq t
    have hsqt : tsupport qt ⊆ D :=
      fun x hx => (hsq (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tsupport_spatial_section_subset q t hx)).1
    let nz := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb N hN hA (z t)
    let w := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair nz qt hqt hcqt
    have hw := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_mem_sobolev nz qt hqt hcqt hsqt
    let u : PParabolic.FunctionSpaces.W1pFunction D p.q :=
      { toFun := w.fst
        grad := fun x i => w.snd x i
        memLp := Lp.memLp w.fst
        gradMemLp := fun i => (Lp.memLp w.snd).eval_piLp i
        hasWeakGradient := hw }
    have huv : u.toFun =ᵐ[volume.restrict D]
        fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue q N V (x,t) := by
      filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_value_ae nz qt hqt hcqt,
        PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_value_ae hb N hN hA (z t),
        htshare.1] with x hx hnz hz
      change w.fst x = _ at hx
      change nz.val.fst x = _ at hnz
      change w.fst x = _
      rw [hx, hnz, hz]
      rfl
    have hug : ∀ i, (fun x => u.grad x i) =ᵐ[volume.restrict D]
        fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient q N V G (x,t) i := by
      intro i
      filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_gradient_ae nz qt hqt hcqt,
        PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_value_ae hb N hN hA (z t),
        PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_gradient_ae hb N hN hA (z t),
        htshare.1, htshare.2] with x hx hnv hng hvx hgx
      change w.snd x = _ at hx
      change nz.val.fst x = _ at hnv
      change nz.val.snd x = _ at hng
      change w.snd x i = _
      rw [hx, hnv, hng, hvx, hgx]
      change qt x * (deriv N (V (x,t)) * G (x,t) i) +
        N (V (x,t)) * fderiv ℝ qt x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.fderiv_spatial_section (hq.differentiable (by simp))]
      simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient, PParabolic.HilbertVec.ofVec]
      ring
    have huK : ∀ᵐ x ∂volume.restrict D, x ∉ K → u.toFun x = 0 := by
      filter_upwards [huv] with x hx hxK
      rw [hx]
      have hqxt : (x,t) ∉ tsupport q := fun hy => hxK ⟨(x,t), hy, rfl⟩
      simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue, image_eq_zero_of_notMem_tsupport hqxt, zero_mul]
    have hext := PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_zeroExtension p hD hK hKD u huK
    have hval : D.indicator u.toFun =ᵐ[volume]
        fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue q N V (x,t) := by
      filter_upwards [(ae_restrict_iff' hD.measurableSet).mp huv] with x hx
      by_cases hxD : x ∈ D
      · rw [indicator_of_mem hxD]
        exact hx hxD
      · rw [indicator_of_notMem hxD]
        have hqxt : (x,t) ∉ tsupport q := fun hy => hxD (hsq hy).1
        simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue, image_eq_zero_of_notMem_tsupport hqxt, zero_mul]
    have hgrad (i : Fin n) : D.indicator (fun x => u.grad x i) =ᵐ[volume]
        fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient q N V G (x,t) i := by
      filter_upwards [(ae_restrict_iff' hD.measurableSet).mp (hug i)] with x hx
      by_cases hxD : x ∈ D
      · rw [indicator_of_mem hxD]
        exact hx hxD
      · rw [indicator_of_notMem hxD]
        exact (congrArg (fun g : PParabolic.HilbertVec n => g i)
          (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient_eq_zero q N V G
            (fun hy => hxD (hsq hy).1))).symm
    exact (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hext) (by simpa only [Measure.restrict_univ] using hval)
      (fun i => by simpa only [Measure.restrict_univ] using hgrad i))
  · have hvzero : (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue q N V (x,t)) = 0 := by
      funext x
      have hqxt : (x,t) ∉ tsupport q := fun hy => htime (hsq hy).2
      simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue, image_eq_zero_of_notMem_tsupport hqxt, zero_mul,
        Pi.zero_apply]
    have hgzero : (fun x i => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient q N V G (x,t) i) = 0 := by
      funext x i
      exact congrArg (fun g : PParabolic.HilbertVec n => g i)
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient_eq_zero q N V G
          (fun hy => htime (hsq hy).2))
    rw [hvzero, hgzero]
    intro i φ _ _ _
    simp only [Pi.zero_apply, zero_mul, integral_zero, neg_zero]

end Wiener.LocalEnergy.Weak.Renormalized
