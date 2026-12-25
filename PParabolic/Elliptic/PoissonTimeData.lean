/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.Supersolutions.Explicit.BottomPowerBarriers
public import PParabolic.Equation.ExplicitSolutions.TimeKink
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Restriction
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.ZeroTraceIdeal
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison

theorem _root_.PParabolic.Elliptic.Internal.Comparison.poisson_subtract_time_is_weak_solution {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (heq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D ho hb hl b) :
    PParabolic.IsWeakSolution p (D ×ˢ (univ : Set ℝ))
      (fun z => b.toFun z.1-z.2) ∧
    ∀ a d : ℝ, a < d → PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d
      (fun z => b.toFun z.1-z.2) (fun z => PParabolic.HilbertVec.ofVec (b.grad z.1)) := by
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ (univ : Set ℝ)
  let u : PParabolic.Space n × ℝ → ℝ := fun z => b.toFun z.1-z.2
  let Gx : PParabolic.Space n → PParabolic.HilbertVec n := fun x => PParabolic.HilbertVec.ofVec (b.grad x)
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => Gx z.1
  let w : PParabolic.Space n → ℝ := fun x => -b.toFun x
  let Gw : PParabolic.Space n → PParabolic.HilbertVec n := fun x => -Gx x
  have hw : MemLp w p.q (volume.restrict D) := by
    exact (memLp_congr_ae (f := w) (g := -b.toFun)
      (Eventually.of_forall (fun x => rfl))).2 b.memLp.neg
  have hGx : MemLp Gx p.q (volume.restrict D) := MemLp.of_eval_piLp b.gradMemLp
  have hGw : MemLp Gw p.q (volume.restrict D) := by
    exact (memLp_congr_ae (f := Gw) (g := -Gx)
      (Eventually.of_forall (fun x => rfl))).2 hGx.neg
  have hgradw : PParabolic.FunctionSpaces.HasWeakGradientOn D w (fun x i => Gw x i) := by
    simpa [w, Gw, Gx, Pi.smul_apply, smul_eq_mul, neg_one_mul] using
      PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) b.hasWeakGradient
  have hEnergy : ∀ a d : ℝ, a < d →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d u G := by
    intro a d had
    have h := PParabolic.Elliptic.Internal.Comparison.affine_stationary_energy_interval p D ho hb w Gw hw hGw hgradw 0 (-1) a d
    simpa [u, G, Gx, w, Gw, sub_eq_add_neg] using h
  have huMeas : AEStronglyMeasurable u (volume.restrict U) := by
    rw [show U = D ×ˢ (univ : Set ℝ) by rfl, Measure.volume_eq_prod,
      ← Measure.prod_restrict, Measure.restrict_univ]
    exact (b.memLp.aestronglyMeasurable.comp_fst).sub continuous_snd.aestronglyMeasurable
  have hGMeas : AEStronglyMeasurable G (volume.restrict U) := by
    rw [show U = D ×ˢ (univ : Set ℝ) by rfl, Measure.volume_eq_prod,
      ← Measure.prod_restrict, Measure.restrict_univ]
    exact hGx.aestronglyMeasurable.comp_fst
  have hRaw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G := by
    refine ⟨huMeas, hGMeas, ?_⟩
    intro E hE hEc a d had hsub
    have hED : E ⊆ D := by
      intro x hx
      have hmid : (x, (a+d)/2) ∈ closure E ×ˢ Icc a d := by
        exact ⟨subset_closure hx, by constructor <;> dsimp <;> linarith⟩
      exact (hsub hmid).1
    have hEb : Bornology.IsBounded E := hEc.isBounded.subset subset_closure
    have hwE : MemLp w p.q (volume.restrict E) :=
      hw.mono_measure (Measure.restrict_mono hED le_rfl)
    have hGwE : MemLp Gw p.q (volume.restrict E) :=
      hGw.mono_measure (Measure.restrict_mono hED le_rfl)
    have hgradE : PParabolic.FunctionSpaces.HasWeakGradientOn E w (fun x i => Gw x i) :=
      PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono hED hgradw
    have h := PParabolic.Elliptic.Internal.Comparison.affine_stationary_energy_interval p E hE hEb w Gw hwE hGwE hgradE 0 (-1) a d
    simpa [u, G, Gx, w, Gw, sub_eq_add_neg] using h
  refine ⟨?_, ?_⟩
  · change PParabolic.IsWeakSolution p U u
    refine ⟨hRaw.hasLocalBochnerSobolev, G, hRaw.hasCoherentSpatialGradient, ?_⟩
    intro φ
    let f := (φ : PParabolic.Space n × ℝ → ℝ)
    obtain ⟨B, hB⟩ := (φ.property.2.1.image continuous_snd).bddAbove
    obtain ⟨C, hC⟩ := (φ.property.2.1.image continuous_snd).bddBelow
    have hB' : ∀ y ∈ Prod.snd '' tsupport f, y ≤ B := by
      change B ∈ upperBounds (Prod.snd '' tsupport f) at hB
      exact hB
    have hC' : ∀ y ∈ Prod.snd '' tsupport f, C ≤ y := by
      change C ∈ lowerBounds (Prod.snd '' tsupport f) at hC
      exact hC
    let a := min C B - 1
    let d := max C B + 1
    have had : a < d := by
      dsimp [a, d]
      have hm : min C B ≤ max C B := min_le_max
      linarith
    have hsupport : tsupport f ⊆ D ×ˢ Ioo a d := by
      intro z hz
      have hzU : z ∈ U := φ.property.2.2 hz
      refine ⟨hzU.1, ?_, ?_⟩
      · have hmem : z.2 ∈ Prod.snd '' tsupport f := mem_image_of_mem Prod.snd hz
        dsimp [a]
        linarith [hC' z.2 hmem, min_le_left C B]
      · have hmem : z.2 ∈ Prod.snd '' tsupport f := mem_image_of_mem Prod.snd hz
        dsimp [d]
        linarith [hB' z.2 hmem, le_max_right C B]
    have htime := PParabolic.Elliptic.Internal.Comparison.affine_stationary_time_pairing p D ho hb w Gw hw hGw hgradw
      0 (-1) a d f φ.property.1 φ.property.2.1 hsupport
    have htimeEq : (∫ z, -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z
        ∂(volume.restrict D).prod volume) = -(∫ z, f z
          ∂(volume.restrict D).prod volume) := by
      simpa [u, w, sub_eq_add_neg] using htime
    have hfluxInt := PParabolic.Elliptic.Internal.Comparison.stationary_flux_pairing_integrable p D hb Gx hGx a d
      f φ.property.1 φ.property.2.1 hsupport
    have htestInt : Integrable f ((volume.restrict D).prod volume) :=
      φ.property.1.continuous.integrable_of_hasCompactSupport φ.property.2.1
    have hfluxEq : (∫ z, inner ℝ (PParabolic.Equation.pFlux p (Gx z.1))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z)
        ∂(volume.restrict D).prod volume) =
        ∫ z, f z ∂(volume.restrict D).prod volume := by
      rw [integral_prod_symm _ hfluxInt, integral_prod_symm _ htestInt]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro t
      let ψ : PParabolic.Space n → ℝ := fun x => f (x,t)
      have hψ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) ψ := by
        dsimp [ψ, f]
        exact φ.property.1.comp (contDiff_id.prodMk contDiff_const)
      have hcψ : HasCompactSupport ψ := by
        apply HasCompactSupport.intro (φ.property.2.1.image continuous_fst)
        intro x hx
        exact image_eq_zero_of_notMem_tsupport (fun hs =>
          hx ⟨(x,t), tsupport_comp_subset_preimage
            (f := fun y : PParabolic.Space n => (y,t)) f
            (continuous_id.prodMk continuous_const) hs, rfl⟩)
      have hsψ : tsupport ψ ⊆ D := by
        intro x hx
        have hpre : (x,t) ∈ tsupport f := tsupport_comp_subset_preimage
          (f := fun y : PParabolic.Space n => (y,t)) f
          (continuous_id.prodMk continuous_const) hx
        exact (φ.property.2.2 hpre).1
      obtain ⟨T, hTv, hTg⟩ := PParabolic.Elliptic.Internal.Comparison.exists_w10p_compact_smooth_comp p ho hb b
        (fun _ : ℝ => 1) (by fun_prop) 0 (by intro s; simp) ψ hψ hcψ hsψ
      have hgradSection (x : PParabolic.Space n) :
          PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f (x,t) := by
        have hd : fderiv ℝ (fun y : PParabolic.Space n => f (y,t)) x =
            (fderiv ℝ f (x,t)).comp
              ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod (0 : PParabolic.Space n →L[ℝ] ℝ)) :=
          ((φ.property.1.differentiable (by norm_num) (x,t)).hasFDerivAt.comp x
            ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))).fderiv
        apply PiLp.ext
        intro i
        change fderiv ℝ (fun y => f (y,t)) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
        rw [hd]
        rfl
      have hPoisson := heq T
      have hTgradVector (x : PParabolic.Space n) :
          PParabolic.HilbertVec.ofVec (T.toW1pFunction.grad x) =
            PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
        apply congrArg PParabolic.HilbertVec.ofVec
        funext i
        have hi := congrFun (congrFun hTg x) i
        simpa [deriv_const] using hi
      have hpoint : (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (Gx x))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f (x,t))) = ∫ x in D, f (x,t) := by
        calc
          _ = ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)))
              (PParabolic.HilbertVec.ofVec (T.toW1pFunction.grad x)) := by
                apply setIntegral_congr_ae
                · exact ho.measurableSet
                · filter_upwards [] with x hx
                  rw [← hgradSection x, hTgradVector x]
          _ = ∫ x in D, T.toW1pFunction.toFun x := hPoisson
          _ = ∫ x in D, f (x,t) := by
                apply setIntegral_congr_ae
                · exact ho.measurableSet
                · filter_upwards [] with x hx
                  have hTvalx := congrFun hTv x
                  simpa [ψ, f] using hTvalx
      simpa [G, Gx] using hpoint
    have hMeasure : volume.restrict U = (volume.restrict D).prod volume := by
      change volume.restrict (D ×ˢ (univ : Set ℝ)) = _
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    let : IsFiniteMeasure (volume.restrict D) :=
      isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (Ioo a d)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let : IsFiniteMeasure (volume.restrict D) :=
      isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d) := inferInstanceAs
      (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a d))))
    let : ENNReal.HolderConjugate p.q (ENNReal.ofReal p.conjugate) :=
      (Real.HolderConjugate.conjExponent p.one_lt).ennrealOfReal
    have htd := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1
      (ENNReal.ofReal p.conjugate) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d)
    have htimeInt : Integrable (fun z => -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z)
        ((volume.restrict D).prod volume) := by
      apply PParabolic.Elliptic.Internal.Comparison.integrable_full_time_of_slab (volume.restrict D) a d _
        ((hEnergy a d had).value_memLp.neg.integrable_mul htd)
      intro z hz
      have hd := fderiv_of_notMem_tsupport ℝ (fun h => hz (hsupport h).2)
      change -u z * fderiv ℝ f z (0,1) = 0
      rw [hd, zero_apply, mul_zero]
    have hfluxWeak : Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z)) ((volume.restrict D).prod volume) := by
      simpa [G] using hfluxInt
    have hfluxEqG : (∫ z, inner ℝ (PParabolic.Equation.pFlux p (G z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z)
        ∂(volume.restrict D).prod volume) =
        ∫ z, f z ∂(volume.restrict D).prod volume := by
      simpa [G] using hfluxEq
    have hsplit : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G f =
        (fun z => -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z) +
          (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z)) := by
      funext z
      rfl
    change (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G f z ∂volume.restrict U) = 0
    rw [hMeasure]
    calc
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G f z
          ∂(volume.restrict D).prod volume) =
          ∫ z, ((fun z => -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z) +
            (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z))) z
            ∂(volume.restrict D).prod volume := by rw [hsplit]
      _ = (∫ z, -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z
            ∂(volume.restrict D).prod volume) +
          ∫ z, inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z)
            ∂(volume.restrict D).prod volume := integral_add htimeInt hfluxWeak
      _ = 0 := by rw [htimeEq, hfluxEqG]; ring
  · intro a d had
    exact hEnergy a d had

private theorem exists_compact_smooth_class_with_values_and_trace {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) g) :
    ∃ z : PParabolic.Sobolev p ho,
      (z.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] g ∧
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl z : PParabolic.HilbertVec n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D] (fun ξ => g ξ.toVec) := by
  obtain ⟨χ, hχ, hc, _, _, hone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
    hb.isCompact_closure isOpen_univ (subset_univ (closure D))
  let ψ : PParabolic.Space n → ℝ := fun x => χ x*g x
  have hψ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) ψ := hχ.mul hg
  have hcψ : HasCompactSupport ψ := hc.mul_right
  let z := PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p ho ψ hψ hcψ
  have hv : (z.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] g := by
    filter_upwards [(PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p ho ψ hψ hcψ).1,
      ae_restrict_mem ho.measurableSet] with x hx hD
    rw [hx]
    change χ x*g x = g x
    rw [subset_of_mem_nhdsSet hone (subset_closure hD), one_mul]
  have htr : (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl z :
      PParabolic.HilbertVec n → ℝ) =ᵐ[PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D]
      (fun ξ => g ξ.toVec) := by
    filter_upwards [PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_globalSmoothClass
      hn p ho hb hl ψ hψ hcψ, PParabolic.FunctionSpaces.Internal.BoundaryTrace.ae_mem_boundary D] with ξ hξ hfront
    rw [hξ]
    obtain ⟨x, hx, hξx⟩ := hfront
    have hcoords : x = ξ.toVec := by simpa using congrArg PParabolic.HilbertVec.toVec hξx
    have hclose : ξ.toVec ∈ closure D := hcoords ▸ frontier_subset_closure hx
    have hχξ : χ ξ.toVec = 1 := subset_of_mem_nhdsSet hone hclose
    simp [ψ, hχξ]
  exact ⟨z, hv, htr⟩

private theorem poisson_affine_trace_eq_smooth_trace {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) g)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (htrace : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b) :
    ∃ z : PParabolic.Sobolev p ho,
      (z.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] b.toFun ∧
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl z : PParabolic.HilbertVec n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D] (fun ξ => g ξ.toVec) := by
  obtain ⟨z, hz⟩ := PParabolic.Elliptic.Internal.Comparison.exists_sobolevClass_value p ho b
  obtain ⟨zg, hzg, htrg⟩ := exists_compact_smooth_class_with_values_and_trace
    hn p D ho hb hl g hg
  obtain ⟨v, hv⟩ := htrace
  have hdiff : ((z-zg).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] v.toFun := by
    filter_upwards [Lp.coeFn_sub z.val.fst zg.val.fst, hz, hzg, hv] with x hsub hb hg hv
    change (z.val.fst-zg.val.fst) x = v.toFun x
    rw [hsub, Pi.sub_apply, hb, hg] at *
    rw [hv]
    ring
  have hzero := PParabolic.Existence.Internal.Replacement.Order.isZeroTracePair_of_w10p_value (z-zg) v hdiff
  have hzeroSub : z-zg ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho := hzero
  have hker : (z-zg) ∈ (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl).ker := by
    rw [PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_ker hn p ho hb hl]
    exact hzeroSub
  have hLp : PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl z -
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl zg = 0 := by
    change PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (z-zg) = 0 at hker
    simpa only [map_sub] using hker
  have htrdiff : ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl z :
      Lp ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)) : PParabolic.HilbertVec n → ℝ) -
      ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl zg :
      Lp ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)) : PParabolic.HilbertVec n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D] 0 := by
    have hcoe := Lp.coeFn_sub
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl z)
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl zg)
    have hzero : ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl z -
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl zg :
          Lp ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)) :
        PParabolic.HilbertVec n → ℝ) =ᵐ[PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D] 0 := by
      rw [hLp]
      simpa using (Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D))
    filter_upwards [hcoe, hzero] with ξ hsub hz
    rw [← hsub, hz]
  have htreq : ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl z :
      Lp ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)) : PParabolic.HilbertVec n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D]
      ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl zg :
      Lp ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)) : PParabolic.HilbertVec n → ℝ) := by
    filter_upwards [htrdiff] with ξ hξ
    exact sub_eq_zero.mp hξ
  have htrz : ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl z :
      Lp ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)) : PParabolic.HilbertVec n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D] (fun ξ => g ξ.toVec) := by
    filter_upwards [htreq, htrg] with ξ hEq hgx
    rw [hEq, hgx]
  exact ⟨z, hz, htrz⟩

private theorem absolute_time_kink_integration_by_parts_reuse (t0 : ℝ)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    Integrable (fun t => |t-t0| * deriv φ t) ∧
    Integrable (fun t => (if t < t0 then (-1 : ℝ) else 1) * φ t) ∧
    (∫ t, |t-t0| * deriv φ t) =
      -(∫ t, (if t < t0 then (-1 : ℝ) else 1) * φ t) := by
  let f := fun t : ℝ => |t-t0| * deriv φ t
  let s := fun t : ℝ => (if t < t0 then (-1 : ℝ) else 1) * φ t
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hder : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hf : Integrable f := by
    have hi : Integrable (fun t : ℝ => |t-t0| * deriv φ t) :=
      (continuous_abs.comp (continuous_id.sub continuous_const)).mul hder
        |>.integrable_of_hasCompactSupport (hc.deriv.mul_left)
    simpa [f] using hi
  have hφint : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hc
  have hs : Integrable s := by
    have hstep : Measurable (fun t : ℝ => (if t < t0 then (-1 : ℝ) else 1)) := by
      exact measurable_const.ite measurableSet_Iio measurable_const
    have hm : AEStronglyMeasurable s volume := by
      exact (hstep.mul hφ.continuous.measurable).aestronglyMeasurable
    have hdom : ∀ᵐ t ∂volume, ‖s t‖ ≤ ‖φ t‖ := by
      filter_upwards [] with t
      by_cases hlt : t < t0 <;> simp [s, hlt]
    have hn := hφint.norm.mono' hm hdom
    exact hn
  have hleft : IntegrableOn (fun t : ℝ => (t0-t) * deriv φ t) (Iic t0) := by
    have hh : Integrable (fun t : ℝ => (t0-t) * deriv φ t) :=
      ((continuous_const.sub continuous_id).mul hder).integrable_of_hasCompactSupport
        hc.deriv.mul_left
    exact hh.integrableOn
  have hright : IntegrableOn (fun t : ℝ => (t-t0) * deriv φ t) (Ioi t0) := by
    have hh : Integrable (fun t : ℝ => (t-t0) * deriv φ t) :=
      ((continuous_id.sub continuous_const).mul hder).integrable_of_hasCompactSupport
        hc.deriv.mul_left
    exact hh.integrableOn
  have hz : Tendsto (fun t : ℝ => (t0-t)*φ t) (𝓝[<] t0) (𝓝 0) := by
    have hprod : Continuous (fun t : ℝ => (t0-t)*φ t) :=
      (continuous_const : Continuous fun _ : ℝ => t0).sub continuous_id |>.mul hφ.continuous
    have hh := hprod.continuousAt (x := t0)
    simpa using hh.tendsto.mono_left nhdsWithin_le_nhds
  have hbot : Tendsto (fun t : ℝ => (t0-t)*φ t) atBot (𝓝 0) := by
    obtain ⟨m, hm⟩ := hc.isCompact.bddBelow
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot m] with t ht
    have hzero : φ t = 0 := image_eq_zero_of_notMem_tsupport (fun hs => (not_le_of_gt ht) (hm hs))
    simp [hzero]
  have hvleft : IntegrableOn ((fun _ : ℝ => (-1 : ℝ)) * φ) (Iic t0) := by
    have h := hφint.integrableOn.neg.mono_set (subset_univ (Iic t0))
    convert h using 1
    ext t
    simp [Pi.mul_apply]
  have hl := integral_Iic_mul_deriv_eq_deriv_mul
    (fun t _ => (hasDerivAt_const t t0).sub (hasDerivAt_id t))
    (fun t _ => (hφ1.differentiable one_ne_zero t).hasDerivAt)
    hleft (by simpa only [zero_sub] using hvleft)
    hz hbot
  have hrightz : Tendsto (fun t : ℝ => (t-t0)*φ t) (𝓝[>] t0) (𝓝 0) := by
    have hprod : Continuous (fun t : ℝ => (t-t0)*φ t) :=
      continuous_id.sub (continuous_const : Continuous fun _ : ℝ => t0) |>.mul hφ.continuous
    have hh := hprod.continuousAt (x := t0)
    simpa using hh.tendsto.mono_left nhdsWithin_le_nhds
  have htop : Tendsto (fun t : ℝ => (t-t0)*φ t) atTop (𝓝 0) := by
    obtain ⟨m, hm⟩ := hc.isCompact.bddAbove
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop m] with t ht
    have hzero : φ t = 0 := image_eq_zero_of_notMem_tsupport (fun hs => (not_le_of_gt ht) (hm hs))
    simp [hzero]
  have hvright : IntegrableOn ((fun _ : ℝ => (1 : ℝ)) * φ) (Ioi t0) := by
    have h := hφint.integrableOn.mono_set (subset_univ (Ioi t0))
    convert h using 1
    ext t
    simp [Pi.mul_apply]
  have hr := integral_Ioi_mul_deriv_eq_deriv_mul
    (fun t _ => (hasDerivAt_id t).sub_const t0)
    (fun t _ => (hφ1.differentiable one_ne_zero t).hasDerivAt)
    hright hvright hrightz htop
  have hfsum := intervalIntegral.integral_Iic_add_Ioi (f := f) (b := t0)
    hf.integrableOn hf.integrableOn
  have hleftf : (∫ t in Iic t0, f t) = ∫ t in Iic t0, (t0-t)*deriv φ t := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    change t ≤ t0 at ht
    simp [f, abs_of_nonpos (sub_nonpos.mpr ht)]
  have hrightf : (∫ t in Ioi t0, f t) = ∫ t in Ioi t0, (t-t0)*deriv φ t := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change t0 < t at ht
    simp [f, abs_of_pos (sub_pos.mpr ht)]
  have hssum := intervalIntegral.integral_Iio_add_Ici (f := s) (b := t0)
    hs.integrableOn hs.integrableOn
  have hsleft : (∫ t in Iio t0, s t) = -(∫ t in Iio t0, φ t) := by
    rw [← integral_neg]
    change (∫ t, s t ∂volume.restrict (Iio t0)) =
      ∫ t, (-φ t) ∂volume.restrict (Iio t0)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
    change t < t0 at ht
    simp [s, ht]
  have hsright : (∫ t in Ici t0, s t) = ∫ t in Ici t0, φ t := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    change t0 ≤ t at ht
    simp [s, not_lt.mpr ht]
  have hl' : (∫ t in Iic t0, (t0-t)*deriv φ t) = ∫ t in Iic t0, φ t := by
    simpa only [Pi.sub_apply, id_eq, zero_sub, Pi.mul_apply, one_mul, neg_one_mul,
      integral_neg, neg_zero, neg_neg] using hl
  have hr' : (∫ t in Ioi t0, (t-t0)*deriv φ t) = -(∫ t in Ioi t0, φ t) := by
    simpa using hr
  rw [← hfsum, hleftf, hrightf, hl', hr']
  rw [hsleft, hsright] at hssum
  rw [← integral_Iic_eq_integral_Iio, integral_Ici_eq_integral_Ioi] at hssum
  refine ⟨hf, hs, ?_⟩
  linarith [hssum]


private theorem lateralTimeBarrier_hasEnergyOn {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (M A L t0 a d : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d
      (fun z => M + A*b.toFun z.1 + L*|z.2-t0|)
      (fun z => A • PParabolic.HilbertVec.ofVec (b.grad z.1)) := by
  let w : PParabolic.Space n → ℝ := fun x => -A*b.toFun x
  let Gw : PParabolic.Space n → PParabolic.Space n := fun x i => -A*b.grad x i
  have hw : MemLp w p.q (volume.restrict D) := by
    simpa [w, mul_comm] using (b.memLp.neg).const_mul A
  have hGw : MemLp (fun x => PParabolic.HilbertVec.ofVec (Gw x)) p.q (volume.restrict D) := by
    apply MemLp.of_eval_piLp
    intro i
    simpa [Gw, mul_comm] using (b.gradMemLp i).neg.const_mul A
  have hgradw : PParabolic.FunctionSpaces.HasWeakGradientOn D w Gw := by
    simpa only [w, Gw, Pi.smul_apply, smul_eq_mul, neg_one_mul, mul_neg, neg_mul] using
      PParabolic.FunctionSpaces.Internal.weakGradient_smul (-A) b.hasWeakGradient
  have hbase := PParabolic.Elliptic.Internal.Comparison.affine_stationary_energy_interval p D ho hb w
    (fun x => PParabolic.HilbertVec.ofVec (Gw x)) hw hGw hgradw 0 0 a d
  let k : ℝ → ℝ := fun t => M + L*(|t-t0|)
  let ν : Measure ℝ := volume.restrict (Ioo a d)
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hkcont : Continuous k := by
    change Continuous (fun t => M + L*abs (t-t0))
    fun_prop
  let C := abs M + abs L * (abs a + abs d + abs t0)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hk : MemLp k p.q ν := by
    apply MemLp.of_bound hkcont.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]
    have htab : abs t ≤ abs a + abs d := by
      by_cases ht0 : 0 ≤ t
      · calc
          abs t = t := abs_of_nonneg ht0
          _ ≤ d := ht.2.le
          _ = abs d := (abs_of_nonneg (ht0.trans ht.2.le)).symm
          _ ≤ abs a + abs d := le_add_of_nonneg_left (abs_nonneg a)
      · have ha0 : a ≤ 0 := ht.1.le.trans (le_of_not_ge ht0)
        calc
          abs t = -t := abs_of_nonpos (le_of_not_ge ht0)
          _ ≤ -a := neg_le_neg ht.1.le
          _ = abs a := (abs_of_nonpos ha0).symm
          _ ≤ abs a + abs d := le_add_of_nonneg_right (abs_nonneg d)
    have htbound : abs (t-t0) ≤ abs a + abs d + abs t0 := by
      have hsum : abs t + abs t0 ≤ abs a + abs d + abs t0 := by
        simpa [add_assoc] using add_le_add_left htab (abs t0)
      calc
        abs (t-t0) ≤ abs t + abs t0 := by simpa [abs_zero, abs_neg] using abs_sub_le t 0 t0
        _ ≤ abs a + abs d + abs t0 := hsum
    calc
      abs (M + L*(abs (t-t0))) ≤ abs M + abs (L*(abs (t-t0))) := abs_add_le _ _
      _ = abs M + abs L*abs (t-t0) := by rw [abs_mul, abs_abs]
      _ ≤ C := by
        change abs M + abs L*abs (t-t0) ≤ abs M + abs L*(abs a + abs d + abs t0)
        exact add_le_add_right (mul_le_mul_of_nonneg_left htbound (abs_nonneg L)) (abs M)
  have hkProd : MemLp (fun z : PParabolic.Space n × ℝ => k z.2) p.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d) := by
    change MemLp (fun z : PParabolic.Space n × ℝ => k z.2) p.q
      ((volume.restrict D).prod ν)
    exact hk.comp_snd (volume.restrict D)
  have hbase' : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d
      (fun z => A*b.toFun z.1) (fun z => A • PParabolic.HilbertVec.ofVec (b.grad z.1)) := by
    have hv : (fun z : PParabolic.Space n × ℝ => 0-w z.1+0*z.2) =
        (fun z => A*b.toFun z.1) := by
      funext z
      simp [w]
    have hg : (fun z : PParabolic.Space n × ℝ => -PParabolic.HilbertVec.ofVec (Gw z.1)) =
        (fun z => A • PParabolic.HilbertVec.ofVec (b.grad z.1)) := by
      funext z
      apply PiLp.ext
      intro i
      simp [Gw, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨hbase.value_memLp.ae_eq (Eventually.of_forall (fun z => congrFun hv z)),
      hbase.gradient_memLp.ae_eq (Eventually.of_forall (fun z => congrFun hg z)),?_⟩
    filter_upwards [hbase.weakGradient] with t ht
    have hv' : ∀ x, 0-w x+0*t = A*b.toFun x := by
      intro x
      simp [w]
    have hg' : ∀ i : Fin n,
        ∀ x, (-PParabolic.HilbertVec.ofVec (Gw x)) i = (A • PParabolic.HilbertVec.ofVec (b.grad x)) i := by
      intro i x
      exact congrArg (fun v : PParabolic.HilbertVec n => v i) (congrFun hg (x,0))
    exact ((PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := ht) (Eventually.of_forall hv')
      (fun i => Eventually.of_forall (hg' i))))
  have hvalue := hbase'.value_memLp.add hkProd
  have hvalueEq : (fun z : PParabolic.Space n × ℝ => A*b.toFun z.1 + k z.2) =
      (fun z => M + A*b.toFun z.1 + L*(abs (z.2-t0))) := by
    funext z
    simp [k]
    ring
  refine ⟨hvalue.ae_eq (Eventually.of_forall (fun z => congrFun hvalueEq z)),
    hbase'.gradient_memLp,?_⟩
  filter_upwards [hbase'.weakGradient] with t ht
  have hsum := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp ho p
    (b.memLp.const_mul A) (memLp_const (k t))
    (fun i => (b.gradMemLp i).const_mul A) (fun _ => MemLp.zero)
    (PParabolic.FunctionSpaces.Internal.weakGradient_smul A b.hasWeakGradient) (PParabolic.Equation.Internal.LocalEnergy.Weak.weakGradient_const D (k t))
  have hfun : (fun x : PParabolic.Space n => A*b.toFun x+k t) =
      (fun x => M+A*b.toFun x+L*|t-t0|) := by
    funext x
    simp [k]
    ring
  rw [hfun] at hsum
  simpa [Pi.smul_apply, smul_eq_mul] using hsum

private theorem lateralTimeBarrier_time_pairing {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (M A L t0 a d : ℝ)
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a d))
    (hφpos : ∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) :
    (∫ z, -(M + A*b.toFun z.1 + L*abs (z.2-t0)) *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z
      ∂(volume.restrict D).prod volume) =
      L * ∫ z, (if z.2 < t0 then (-1 : ℝ) else 1) * (φ : PParabolic.Space n × ℝ → ℝ) z
        ∂(volume.restrict D).prod volume ∧
    -(∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z ∂(volume.restrict D).prod volume) ≤
      ∫ z, (if z.2 < t0 then (-1 : ℝ) else 1) * (φ : PParabolic.Space n × ℝ → ℝ) z
        ∂(volume.restrict D).prod volume := by
  let w : PParabolic.Space n → ℝ := fun x => -A*b.toFun x
  let Gw : PParabolic.Space n → PParabolic.Space n := fun x i => -A*b.grad x i
  let G : PParabolic.Space n → PParabolic.HilbertVec n := fun x => PParabolic.HilbertVec.ofVec (Gw x)
  have hw : MemLp w p.q (volume.restrict D) := by
    simpa [w, mul_comm] using (b.memLp.neg).const_mul A
  have hG : MemLp G p.q (volume.restrict D) := by
    apply MemLp.of_eval_piLp
    intro i
    simpa [G, Gw, mul_comm] using (b.gradMemLp i).neg.const_mul A
  have hgradw : PParabolic.FunctionSpaces.HasWeakGradientOn D w Gw := by
    simpa only [w, Gw, Pi.smul_apply, smul_eq_mul, neg_one_mul, mul_neg, neg_mul] using
      PParabolic.FunctionSpaces.Internal.weakGradient_smul (-A) b.hasWeakGradient
  have hbaseEnergy := PParabolic.Elliptic.Internal.Comparison.affine_stationary_energy_interval p D ho hb w G hw hG hgradw 0 0 a d
  have hbaseTime := PParabolic.Elliptic.Internal.Comparison.affine_stationary_time_pairing p D ho hb w G hw hG hgradw 0 0 a d
    (φ : PParabolic.Space n × ℝ → ℝ) φ.property.1 φ.property.2.1 φ.property.2.2
  have hbaseTime' :
      (∫ z, -(A*b.toFun z.1) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z ∂(volume.restrict D).prod volume) = 0 := by
    simpa [w] using hbaseTime
  have hconstTime :
      (∫ z, (-M) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z ∂(volume.restrict D).prod volume) = 0 := by
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integral_const_mul_timeDerivative_eq_zero
      (φ.property.1.of_le (by simp)) φ.property.2.1 D (-M)
  have hs : tsupport (φ : PParabolic.Space n × ℝ → ℝ) ⊆ D ×ˢ Ioo a d := φ.property.2.2
  have htimeDerivativeInt : Integrable
      (fun z => -(A*b.toFun z.1) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z) ((volume.restrict D).prod volume) := by
    let : ENNReal.HolderConjugate p.q (ENNReal.ofReal p.conjugate) :=
      (Real.HolderConjugate.conjExponent p.one_lt).ennrealOfReal
    let : IsFiniteMeasure (volume.restrict (Ioo a d)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let : IsFiniteMeasure (volume.restrict D) :=
      isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d) := inferInstanceAs
      (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a d))))
    have htd := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1
      (ENNReal.ofReal p.conjugate) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d)
    have hprod := hbaseEnergy.value_memLp.neg.integrable_mul htd
    have hprod' : Integrable (fun z => -(A*b.toFun z.1) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d) := by
      apply hprod.congr
      filter_upwards [] with z
      simp [w]
    apply PParabolic.Elliptic.Internal.Comparison.integrable_full_time_of_slab (volume.restrict D) a d _ hprod'
    intro z hz
    have hd := fderiv_of_notMem_tsupport ℝ (fun hm => hz (hs hm).2)
    change -(A*b.toFun z.1) * fderiv ℝ (φ : PParabolic.Space n × ℝ → ℝ) z (0,1) = 0
    rw [hd, zero_apply, mul_zero]
  have hconstDerivativeInt : Integrable
      (fun z => (-M) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z) ((volume.restrict D).prod volume) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integrable_timeDerivative
      (φ.property.1.of_le (by simp)) φ.property.2.1 D).const_mul (-M)
  have htdContinuous : Continuous
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.continuous_timeDerivative
      (φ.property.1.of_le (by simp))
  have htdSupport : HasCompactSupport
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.hasCompactSupport_timeDerivative φ.property.2.1
  have habsTimeInt : Integrable
      (fun z => abs (z.2-t0) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z) ((volume.restrict D).prod volume) := by
    have hcont : Continuous (fun z : PParabolic.Space n × ℝ => abs (z.2-t0) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z) :=
      (continuous_abs.comp (continuous_snd.sub continuous_const)).mul htdContinuous
    exact hcont.integrable_of_hasCompactSupport (htdSupport.mul_left)
  have hkinkTimeInt : Integrable
      (fun z => (-L) * (abs (z.2-t0) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z)) ((volume.restrict D).prod volume) :=
    habsTimeInt.const_mul (-L)
  let μD : Measure (PParabolic.Space n) := volume.restrict D
  have hphiInt : Integrable (φ : PParabolic.Space n × ℝ → ℝ) (μD.prod volume) := by
    have hwhole : Integrable (φ : PParabolic.Space n × ℝ → ℝ) (volume.prod volume) :=
      φ.property.1.continuous.integrable_of_hasCompactSupport φ.property.2.1
    exact hwhole.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  let step : ℝ → ℝ := fun t => if t < t0 then -1 else 1
  have hstep : Measurable step := by
    exact measurable_const.ite measurableSet_Iio measurable_const
  have hstepPhi : Integrable (fun z : PParabolic.Space n × ℝ => step z.2 *
      (φ : PParabolic.Space n × ℝ → ℝ) z) (μD.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => step z.2 *
        (φ : PParabolic.Space n × ℝ → ℝ) z) (μD.prod volume) :=
      ((hstep.comp measurable_snd).mul φ.property.1.continuous.measurable).aestronglyMeasurable
    have hdom : ∀ᵐ z ∂(μD.prod volume), ‖step z.2 *
        (φ : PParabolic.Space n × ℝ → ℝ) z‖ ≤ ‖(φ : PParabolic.Space n × ℝ → ℝ) z‖ := by
      filter_upwards [] with z
      by_cases ht : z.2 < t0 <;> simp [step, ht]
    exact hphiInt.norm.mono' hmeas hdom
  have hsignLower :
      -(∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume)) ≤
        ∫ z, step z.2 * (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume) := by
    have hpoint : ∀ z, -(φ : PParabolic.Space n × ℝ → ℝ) z ≤ step z.2 *
        (φ : PParabolic.Space n × ℝ → ℝ) z := by
      intro z
      by_cases ht : z.2 < t0
      · simp [step, ht]
      · simp only [step, if_neg ht, one_mul]
        linarith [hφpos z]
    have hi := integral_mono_ae hphiInt.neg hstepPhi (Eventually.of_forall hpoint)
    calc
      -(∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume)) =
          ∫ z, -(φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume) := by rw [integral_neg]
      _ ≤ ∫ z, step z.2 * (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume) := hi
  have htimeKink (x : PParabolic.Space n) := absolute_time_kink_integration_by_parts_reuse t0
    (fun t => (φ : PParabolic.Space n × ℝ → ℝ) (x,t))
    (φ.property.1.comp (contDiff_const.prodMk contDiff_id))
    (PParabolic.Equation.Internal.LocalEnergy.Weak.hasCompactSupport_time_section φ.property.2.1 x)
  have habsPair :
      (∫ z, abs (z.2-t0) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume)) =
      -(∫ z, step z.2 * (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume)) := by
    rw [integral_prod _ habsTimeInt, integral_prod _ hstepPhi]
    calc
      (∫ x, ∫ t, abs (t-t0) *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) (x,t) ∂volume ∂μD) =
        ∫ x, -(∫ t, step t * (φ : PParabolic.Space n × ℝ → ℝ) (x,t) ∂volume) ∂μD := by
          apply integral_congr_ae
          apply Eventually.of_forall
          intro x
          have hsec := htimeKink x
          have hder (t : ℝ) : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
              (φ : PParabolic.Space n × ℝ → ℝ) (x,t) = deriv (fun r => (φ : PParabolic.Space n × ℝ → ℝ) (x,r)) t :=
            PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_eq_deriv_section φ.property.1 x t
          simpa [step, hder] using hsec.2.2
      _ = -(∫ x, ∫ t, step t * (φ : PParabolic.Space n × ℝ → ℝ) (x,t) ∂volume ∂μD) := by
          rw [integral_neg]
  have hkinkTime :
      (∫ z, (-L) * (abs (z.2-t0) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z) ∂(μD.prod volume)) =
        L * ∫ z, step z.2 * (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume) := by
    rw [integral_const_mul, habsPair]
    ring
  let base := fun z : PParabolic.Space n × ℝ => -(A*b.toFun z.1) *
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z
  let constant := fun z : PParabolic.Space n × ℝ => (-M) *
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z
  let kink := fun z : PParabolic.Space n × ℝ => (-L) * (abs (z.2-t0) *
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z)
  have hdecomp : (fun z : PParabolic.Space n × ℝ => -(M + A*b.toFun z.1 +
      L*abs (z.2-t0)) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z) = fun z => base z + constant z + kink z := by
    funext z
    dsimp [base, constant, kink]
    ring
  constructor
  · calc
      _ = ∫ z, (base z + constant z) + kink z ∂(volume.restrict D).prod volume := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun z => congrFun hdecomp z)
      _ = (∫ z, base z + constant z ∂(volume.restrict D).prod volume) +
          ∫ z, kink z ∂(volume.restrict D).prod volume :=
            integral_add (htimeDerivativeInt.add hconstDerivativeInt) hkinkTimeInt
      _ = (∫ z, base z ∂(volume.restrict D).prod volume) +
          ∫ z, constant z ∂(volume.restrict D).prod volume +
          ∫ z, kink z ∂(volume.restrict D).prod volume := by rw [integral_add htimeDerivativeInt hconstDerivativeInt]
      _ = L * ∫ z, step z.2 * (φ : PParabolic.Space n × ℝ → ℝ) z ∂(volume.restrict D).prod volume := by
        have hb0 : (∫ z, base z ∂(volume.restrict D).prod volume) = 0 := by
          simpa [base] using hbaseTime'
        have hc0 : (∫ z, constant z ∂(volume.restrict D).prod volume) = 0 := by
          simpa [constant] using hconstTime
        rw [hb0, hc0, hkinkTime]
        simp [μD]
  · exact hsignLower

private theorem pFlux_smul_nonneg_reuse {n : ℕ} (p : PParabolic.Exponent) {A : ℝ}
    (hA : 0 ≤ A) (v : PParabolic.HilbertVec n) :
    PParabolic.Equation.pFlux p (A • v) = A^(p.val-1) • PParabolic.Equation.pFlux p v := by
  by_cases hA0 : A = 0
  · subst A
    have hp0 : 0 < p.val-1 := by linarith [p.one_lt]
    simp [PParabolic.Equation.Internal.pFlux_zero, Real.zero_rpow hp0.ne']
  · exact PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos p (lt_of_le_of_ne hA (Ne.symm hA0)) v

private theorem poisson_smooth_test_flux_equality {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (heq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D ho hb hl b)
    (A : ℝ) (hA : 0 ≤ A) (ψ : PParabolic.Space n → ℝ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D) :
    (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (A • PParabolic.HilbertVec.ofVec (b.grad x)))
      (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)) = A^(p.val-1) * ∫ x in D, ψ x := by
  let η : ℝ → ℝ := fun _ => 1
  obtain ⟨T,hTv,hTg⟩ := PParabolic.Elliptic.Internal.Comparison.exists_w10p_compact_smooth_comp p ho hb b η
    (by fun_prop) 0 (by intro s; simp [η]) ψ hψ hcψ hsψ
  have hTgrad (x : PParabolic.Space n) :
      PParabolic.HilbertVec.ofVec (T.toW1pFunction.grad x) = PParabolic.FunctionSpaces.smoothSpatialGradient ψ x := by
    apply congrArg PParabolic.HilbertVec.ofVec
    funext i
    have hi := congrFun (congrFun hTg x) i
    simpa [η, PParabolic.FunctionSpaces.smoothSpatialGradient] using hi
  have hbase : (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)))
      (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)) = ∫ x in D, ψ x := by
    calc
      _ = ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)))
          (PParabolic.HilbertVec.ofVec (T.toW1pFunction.grad x)) := by
            apply setIntegral_congr_ae
            · exact ho.measurableSet
            · filter_upwards [] with x _
              rw [hTgrad]
      _ = ∫ x in D, T.toW1pFunction.toFun x := heq T
      _ = ∫ x in D, ψ x := by
            apply setIntegral_congr_ae
            · exact ho.measurableSet
            · filter_upwards [] with x _
              simpa [η] using congrFun hTv x
  have hscale (x : PParabolic.Space n) :
      PParabolic.Equation.pFlux p (A • PParabolic.HilbertVec.ofVec (b.grad x)) =
        A^(p.val-1) • PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)) :=
    pFlux_smul_nonneg_reuse p hA _
  calc
    _ = ∫ x in D, A^(p.val-1) * inner ℝ
        (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x))) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x) := by
          apply setIntegral_congr_ae
          · exact ho.measurableSet
          · filter_upwards [] with x _
            rw [hscale, real_inner_smul_left]
    _ = A^(p.val-1) * ∫ x in D, inner ℝ
        (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x))) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x) := by
          rw [integral_const_mul]
    _ = A^(p.val-1) * ∫ x in D, ψ x := by rw [hbase]

theorem _root_.PParabolic.Elliptic.Internal.Comparison.poisson_absolute_time_kink_weak_signs {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (heq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D ho hb hl b)
    (a d c ε A L t0 : ℝ) (had : a < d)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hAL : L ≤ A^(p.val-1)) :
    let u := PParabolic.Equation.Internal.Comparison.lateralTimeBarrier b.toFun c ε A L t0
    let G := fun z : PParabolic.Space n × ℝ => A • PParabolic.HilbertVec.ofVec (b.grad z.1)
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d u G ∧
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d (fun z => -u z) (fun z => -G z) ∧
    PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a d) u ∧
    PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a d) (fun z => -u z) := by
  have _hmid : (a+d)/2 ∈ Ioo a d := by
    exact ⟨by linarith [had], by linarith [had]⟩
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a d
  let u : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.Comparison.lateralTimeBarrier b.toFun c ε A L t0
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => A • PParabolic.HilbertVec.ofVec (b.grad z.1)
  let μD : Measure (PParabolic.Space n) := volume.restrict D
  have henergy := Wiener.Comparison.lateralTimeBarrier_hasEnergyOn p ho hb b (c+ε) A L t0 a d
  have henergyNeg : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d (fun z => -u z) (fun z => -G z) := by
    have h := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := henergy))
    simpa [u, G, PParabolic.Equation.Internal.Comparison.lateralTimeBarrier] using h
  have hGmem : MemLp (fun x => A • PParabolic.HilbertVec.ofVec (b.grad x)) p.q μD := by
    apply MemLp.of_eval_piLp
    intro i
    simpa [μD, Pi.smul_apply, smul_eq_mul] using (b.gradMemLp i).const_mul A
  have hRawEnergy : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G := by
    refine ⟨?_, ?_, ?_⟩
    ·
      rw [show U = D ×ˢ Ioo a d by rfl, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact henergy.value_memLp.aestronglyMeasurable
    ·
      rw [show U = D ×ˢ Ioo a d by rfl, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact henergy.gradient_memLp.aestronglyMeasurable
    · intro V hV hcV s T hst hsub
      have hVD : V ⊆ D := by
        intro x hx
        have hmid : (x,(s+T)/2) ∈ closure V ×ˢ Icc s T := by
          exact ⟨subset_closure hx, by constructor <;> dsimp <;> linarith⟩
        exact (hsub hmid).1
      let bV : PParabolic.FunctionSpaces.W1pFunction V p.q := {
        toFun := b.toFun
        grad := b.grad
        memLp := b.memLp.mono_measure (Measure.restrict_mono hVD le_rfl)
        gradMemLp := fun i => b.gradMemLp i |>.mono_measure (Measure.restrict_mono hVD le_rfl)
        hasWeakGradient := PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono hVD b.hasWeakGradient }
      have hbV : Bornology.IsBounded V := hcV.isBounded.subset subset_closure
      have hEV := Wiener.Comparison.lateralTimeBarrier_hasEnergyOn p hV hbV bV (c+ε) A L t0 s T
      change PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p V s T
        (fun z => c + ε + A*b.toFun z.1 + L*|z.2-t0|)
        (fun z => A • PParabolic.HilbertVec.ofVec (b.grad z.1))
      exact hEV
  have hRawSuper : PParabolic.IsWeakSupersolutionWith p U u G := by
    refine ⟨hRawEnergy, ?_⟩
    intro φ hφpos
    let step : ℝ → ℝ := fun t => if t < t0 then (-1 : ℝ) else 1
    let ψ : PParabolic.Space n × ℝ → ℝ := φ
    have htime := Wiener.Comparison.lateralTimeBarrier_time_pairing p D ho hb b (c+ε) A L t0 a d φ hφpos
    have hTimeInt : Integrable (fun z => -u z *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z) (μD.prod volume) := by
      let : ENNReal.HolderConjugate p.q (ENNReal.ofReal p.conjugate) :=
        (Real.HolderConjugate.conjExponent p.one_lt).ennrealOfReal
      let : IsFiniteMeasure (volume.restrict (Ioo a d)) :=
        isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
      let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
      let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d) := inferInstanceAs
        (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a d))))
      have htd := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1
        (ENNReal.ofReal p.conjugate) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d)
      have hi := henergy.value_memLp.neg.integrable_mul htd
      have hi' : Integrable (fun z => -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z)
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d) := by
        have heq : (fun z => -(c + ε + A*b.toFun z.1 + L*|z.2-t0|) *
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z) =
            (fun z => -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z) := by
          funext z
          simp only [u, ψ, PParabolic.Equation.Internal.Comparison.lateralTimeBarrier]
        exact hi.congr (Eventually.of_forall (fun z => congrFun heq z))
      apply PParabolic.Elliptic.Internal.Comparison.integrable_full_time_of_slab μD a d _ hi'
      intro z hz
      have hdφ := fderiv_of_notMem_tsupport ℝ (fun hm => hz (φ.property.2.2 hm).2)
      change -u z * fderiv ℝ ψ z (0,1) = 0
      rw [hdφ, zero_apply, mul_zero]
    have hFluxInt := PParabolic.Elliptic.Internal.Comparison.stationary_flux_pairing_integrable p D hb
      (fun x => A • PParabolic.HilbertVec.ofVec (b.grad x)) hGmem a d ψ
      φ.property.1 φ.property.2.1 φ.property.2.2
    have hfluxTest : ∀ χ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        tsupport χ ⊆ D →
        (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (A • PParabolic.HilbertVec.ofVec (b.grad x)))
          (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i)))) =
          A^(p.val-1) * ∫ x in D, χ x := by
      intro χ hχ hcχ hsχ
      have h := Wiener.Comparison.poisson_smooth_test_flux_equality p D ho hb hl b heq A hA χ hχ hcχ hsχ
      have hgrad (x : PParabolic.Space n) :
          PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i)) = PParabolic.FunctionSpaces.smoothSpatialGradient χ x := by
        rfl
      calc
        _ = ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (A • PParabolic.HilbertVec.ofVec (b.grad x)))
            (PParabolic.FunctionSpaces.smoothSpatialGradient χ x) := by
              apply setIntegral_congr_ae
              · exact ho.measurableSet
              · filter_upwards [] with x _
                rw [hgrad]
        _ = A^(p.val-1) * ∫ x in D, χ x := h
    have hPFluxNeg (v : PParabolic.HilbertVec n) : PParabolic.Equation.pFlux p (-v) = -PParabolic.Equation.pFlux p v := by
      simp only [PParabolic.Equation.pFlux, norm_neg, smul_neg]
    have hfluxTestNeg : ∀ χ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ →
        HasCompactSupport χ → tsupport χ ⊆ D → (∀ x, 0 ≤ χ x) →
        (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (-(A • PParabolic.HilbertVec.ofVec (b.grad x))))
          (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i)))) ≤
          -(A^(p.val-1)) * ∫ x in D, χ x := by
      intro χ hχ hcχ hsχ _hχpos
      have heq := hfluxTest χ hχ hcχ hsχ
      calc
        _ = -(∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (A • PParabolic.HilbertVec.ofVec (b.grad x)))
            (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i)))) := by
              rw [← integral_neg]
              apply setIntegral_congr_ae
              · exact ho.measurableSet
              · filter_upwards [] with x _
                simp [hPFluxNeg, inner_neg_left]
        _ = -(A^(p.val-1) * ∫ x in D, χ x) := by rw [heq]
        _ ≤ -(A^(p.val-1)) * ∫ x in D, χ x := by
          rw [show -(A^(p.val-1) * ∫ x in D, χ x) =
            -(A^(p.val-1)) * ∫ x in D, χ x by ring]
    have hGnegMem : MemLp (fun x => -(A • PParabolic.HilbertVec.ofVec (b.grad x))) p.q μD :=
      hGmem.neg
    have hfluxNeg := PParabolic.Elliptic.Internal.Comparison.stationary_joint_flux_bound p D hb
      (fun x => -(A • PParabolic.HilbertVec.ofVec (b.grad x))) hGnegMem (-(A^(p.val-1))) a d
      hfluxTestNeg ψ φ.property.1 φ.property.2.1 φ.property.2.2 hφpos
    have hnegFluxEq : (∫ z, inner ℝ
        (PParabolic.Equation.pFlux p (-(A • PParabolic.HilbertVec.ofVec (b.grad z.1))))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ z) ∂(μD.prod volume)) =
        -(∫ z, inner ℝ (PParabolic.Equation.pFlux p (A • PParabolic.HilbertVec.ofVec (b.grad z.1)))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ z) ∂(μD.prod volume)) := by
      rw [← integral_neg]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      simp [hPFluxNeg, inner_neg_left]
    have hfluxLower : A^(p.val-1) * ∫ z, ψ z ∂(μD.prod volume) ≤
        ∫ z, inner ℝ (PParabolic.Equation.pFlux p (A • PParabolic.HilbertVec.ofVec (b.grad z.1)))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ z) ∂(μD.prod volume) := by
      have hn : -(∫ z, inner ℝ (PParabolic.Equation.pFlux p (A • PParabolic.HilbertVec.ofVec (b.grad z.1)))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ z) ∂(μD.prod volume)) ≤
          -(A^(p.val-1) * ∫ z, ψ z ∂(μD.prod volume)) := by
        calc
          _ = ∫ z, inner ℝ (PParabolic.Equation.pFlux p (-(A • PParabolic.HilbertVec.ofVec (b.grad z.1))))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ z) ∂(μD.prod volume) := hnegFluxEq.symm
          _ ≤ -(A^(p.val-1)) * ∫ z, ψ z ∂(μD.prod volume) := hfluxNeg
          _ = -(A^(p.val-1) * ∫ z, ψ z ∂(μD.prod volume) : ℝ) := by ring
      linarith
    have hmeasure : volume.restrict U = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d := by
      change volume.restrict (D ×ˢ Ioo a d) = _
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    have hrawCylinder : (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z
          ∂(PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d) := by
      rw [hmeasure]
    have hwhole : (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z
        ∂(volume.prod volume)) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z ∂(μD.prod volume) := by
      have hz : ∀ z, z ∉ D ×ˢ (univ : Set ℝ) →
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z = 0 := by
        intro z hz
        apply PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G ψ
        intro hs
        exact hz ⟨(φ.property.2.2 hs).1, mem_univ _⟩
      calc
        _ = ∫ z in D ×ˢ (univ : Set ℝ), PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z := by
          symm
          exact setIntegral_eq_integral_of_forall_compl_eq_zero hz
        _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z
            ∂((volume.prod volume).restrict (D ×ˢ (univ : Set ℝ))) := rfl
        _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z ∂(μD.prod volume) := by
          rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hweakEq : (fun z => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z) =
        (fun z => -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z +
          inner ℝ (PParabolic.Equation.pFlux p (A • PParabolic.HilbertVec.ofVec (b.grad z.1)))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ z)) := by
      funext z
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, u, G]
    have hweakInt : (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z ∂(μD.prod volume)) =
        (∫ z, -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z ∂(μD.prod volume)) +
        ∫ z, inner ℝ (PParabolic.Equation.pFlux p (A • PParabolic.HilbertVec.ofVec (b.grad z.1)))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ z) ∂(μD.prod volume) := by
      rw [hweakEq, integral_add hTimeInt hFluxInt]
    have hphiNonneg : 0 ≤ ∫ z, ψ z ∂(μD.prod volume) :=
      integral_nonneg (fun z => hφpos z)
    have htimeLower : -L * ∫ z, ψ z ∂(μD.prod volume) ≤
        L * ∫ z, step z.2 * ψ z ∂(μD.prod volume) := by
      have h := mul_le_mul_of_nonneg_left htime.2 hL
      calc
        -L * ∫ z, ψ z ∂(μD.prod volume) =
            L * (-(∫ z, ψ z ∂(μD.prod volume))) := by ring
        _ ≤ L * ∫ z, step z.2 * ψ z ∂(μD.prod volume) := h
    have htimeEq : (∫ z, -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z
        ∂(μD.prod volume)) =
        L * ∫ z, step z.2 * ψ z ∂(μD.prod volume) := by
      simpa only [u, ψ, PParabolic.Equation.Internal.Comparison.lateralTimeBarrier, step] using htime.1
    have htotal : 0 ≤ (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z
        ∂(μD.prod volume)) := by
      rw [hweakInt, htimeEq]
      calc
        0 ≤ (A^(p.val-1)-L) * ∫ z, ψ z ∂(μD.prod volume) :=
          mul_nonneg (sub_nonneg.mpr hAL) hphiNonneg
        _ = A^(p.val-1) * ∫ z, ψ z ∂(μD.prod volume) +
            (-L * ∫ z, ψ z ∂(μD.prod volume)) := by ring
        _ ≤ (∫ z, inner ℝ (PParabolic.Equation.pFlux p (A • PParabolic.HilbertVec.ofVec (b.grad z.1)))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ z) ∂(μD.prod volume)) +
            L * ∫ z, step z.2 * ψ z ∂(μD.prod volume) :=
              add_le_add hfluxLower htimeLower
        _ = L * ∫ z, step z.2 * ψ z ∂(μD.prod volume) +
            ∫ z, inner ℝ (PParabolic.Equation.pFlux p (A • PParabolic.HilbertVec.ofVec (b.grad z.1)))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ z) ∂(μD.prod volume) := by ring
    have hcompact := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p u G
      φ.property.2.2
    have hrawToD : (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z) =
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z ∂(μD.prod volume)) := by
      calc
        _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z
            ∂(PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d) := hrawCylinder
        _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z ∂(volume.prod volume) := hcompact
        _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z ∂(μD.prod volume) := hwhole
    have htotalRaw : 0 ≤ (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z) := by
      rw [hrawToD]
      exact htotal
    exact htotalRaw
  have hSuper := PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution hRawSuper
  have hSub := PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p U u |>.mp hSuper
  refine ⟨?_, henergyNeg, hSuper, hSub⟩
  change PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d
    (fun z => c + ε + A*b.toFun z.1 + L*|z.2-t0|)
    (fun z => A • PParabolic.HilbertVec.ofVec (b.grad z.1))
  exact henergy

private theorem contDiff_one_w1p {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (f : PParabolic.Space n → ℝ)
    (hf : ContDiff ℝ 1 f) :
    ∃ u : PParabolic.FunctionSpaces.W1pFunction D p.q, u.toFun = f ∧
      u.grad = (fun x i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
  refine ⟨{
    toFun := f
    grad := fun x i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)
    memLp := PParabolic.Elliptic.Internal.Comparison.continuous_memLp_bounded_domain p ho hb f hf.continuous
    gradMemLp := fun i => PParabolic.Elliptic.Internal.Comparison.continuous_memLp_bounded_domain p ho hb _
      ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    hasWeakGradient := PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono (subset_univ D)
      (fun i => PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.of_contDiff_univ (i := i) hf) }, rfl, rfl⟩

/-- The zero extension of a Dirichlet test gives the coordinate moment identity. -/
private theorem w10p_coordinate_moment {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (T : PParabolic.FunctionSpaces.W10pFunction D p.q) (i : Fin n) :
    (∫ x in D, x i * T.grad x i) = -(∫ x in D, T.toFun x) := by
  obtain ⟨χ, hχ, hcχ, _, _, hone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
    hb.isCompact_closure isOpen_univ (subset_univ (closure D))
  have hχval (x : PParabolic.Space n) (hx : x ∈ D) : χ x = 1 :=
    subset_of_mem_nhdsSet hone (subset_closure hx)
  have hχder (x : PParabolic.Space n) (hx : x ∈ D) : fderiv ℝ χ x = 0 := by
    have he : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
      eventually_nhdsSet_iff_forall.1 hone x (subset_closure hx)
    exact he.fderiv_eq.trans (fderiv_const_apply _)
  let ψ : PParabolic.Space n → ℝ := fun x => χ x * x i
  have hψ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) ψ := by
    dsimp [ψ]
    exact hχ.mul (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)
  have hcψ : HasCompactSupport ψ := by
    dsimp [ψ]
    exact hcχ.mul_right
  have hψval (x : PParabolic.Space n) (hx : x ∈ D) : ψ x = x i := by
    simp [ψ, hχval x hx]
  have hcoordder (x : PParabolic.Space n) :
      (fderiv ℝ (fun y : PParabolic.Space n => y i) x) (PParabolic.FunctionSpaces.Internal.basisVec i) = 1 := by
    change (fderiv ℝ
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x)
        (PParabolic.FunctionSpaces.Internal.basisVec i) = 1
    rw [ContinuousLinearMap.fderiv]
    simp [PParabolic.FunctionSpaces.Internal.basisVec]
  have hψder (x : PParabolic.Space n) (hx : x ∈ D) :
      fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 1 := by
    change fderiv ℝ (χ * (fun y : PParabolic.Space n => y i)) x (PParabolic.FunctionSpaces.Internal.basisVec i) = 1
    have hχD : DifferentiableAt ℝ χ x :=
      (hχ.differentiable (by norm_num)).differentiableAt
    have hcoordD : DifferentiableAt ℝ (fun y : PParabolic.Space n => y i) x := by
      fun_prop
    rw [fderiv_mul hχD hcoordD]
    rw [hχder x hx, hχval x hx]
    simp [hcoordder]
  have hweak := PParabolic.Elliptic.Internal.Comparison.w10p_zero_extension_weakGradient p ho T
  have hpart := hweak i ψ hψ hcψ (subset_univ _)
  simp only [Measure.restrict_univ] at hpart
  have hleft : (fun x => D.indicator T.toFun x * fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      D.indicator (fun x => T.toFun x * fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    funext x
    by_cases hx : x ∈ D <;> simp [hx]
  have hright : (fun x => D.indicator (fun y => T.grad y i) x * ψ x) =
      D.indicator (fun x => T.grad x i * ψ x) := by
    funext x
    by_cases hx : x ∈ D <;> simp [hx]
  rw [hleft, hright, integral_indicator ho.measurableSet,
    integral_indicator ho.measurableSet] at hpart
  have hT : (∫ x in D, T.toFun x) =
      -(∫ x in D, T.grad x i * ψ x) := by
    calc
      (∫ x in D, T.toFun x) =
          ∫ x in D, T.toFun x * fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
            rw [hψder x hx]
            ring
      _ = -(∫ x in D, T.grad x i * ψ x) := hpart
  calc
    (∫ x in D, x i * T.grad x i) = ∫ x in D, T.grad x i * ψ x := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
          rw [hψval x hx]
          ring
    _ = -(∫ x in D, T.toFun x) := by linarith only [hT]

private theorem radial_field_weak_poisson {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (c : ℝ) (hc : c = 1/(n:ℝ)) (T : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    (∫ x in D, inner ℝ (-(c • PParabolic.HilbertVec.ofVec x))
      (PParabolic.HilbertVec.ofVec (T.grad x))) = ∫ x in D, T.toFun x := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hcoordLp (i : Fin n) :
      MemLp (fun x : PParabolic.Space n => x i) p.dual.q (volume.restrict D) :=
    PParabolic.Elliptic.Internal.Comparison.continuous_memLp_bounded_domain p.dual ho hb (fun x => x i)
      (by fun_prop)
  have hcoordInt (i : Fin n) :
      Integrable (fun x : PParabolic.Space n => x i * T.grad x i) (volume.restrict D) :=
    (hcoordLp i).integrable_mul (T.gradMemLp i)
  have hsum : (∫ x in D, ∑ i : Fin n, x i * T.grad x i) =
      ∑ i : Fin n, (∫ x in D, x i * T.grad x i) := by
    rw [integral_finsetSum]
    intro i hi
    exact hcoordInt i
  have hpair (x : PParabolic.Space n) :
      inner ℝ (-(c • PParabolic.HilbertVec.ofVec x))
        (PParabolic.HilbertVec.ofVec (T.grad x)) = -c * ∑ i : Fin n, x i * T.grad x i := by
    rw [inner_neg_left, real_inner_smul_left, ← PParabolic.Analysis.Internal.spatialPairing_eq_inner]
    simp only [PParabolic.Analysis.Internal.spatialPairing]
    ring
  calc
    (∫ x in D, inner ℝ (-(c • PParabolic.HilbertVec.ofVec x))
        (PParabolic.HilbertVec.ofVec (T.grad x))) =
        ∫ x in D, (-c) * ∑ i : Fin n, x i * T.grad x i := by
          apply integral_congr_ae
          exact Eventually.of_forall hpair
    _ = (-c) * ∑ i : Fin n, (∫ x in D, x i * T.grad x i) := by
          rw [integral_const_mul, hsum]
    _ = (-c) * ∑ i : Fin n, (-(∫ x in D, T.toFun x)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          exact w10p_coordinate_moment p ho hb T i
    _ = ∫ x in D, T.toFun x := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hc]
          field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0)]

private theorem bottomPowerBarrier_slice_gradient {n : ℕ} (p : PParabolic.Exponent)
    (a K L : ℝ) (x : PParabolic.Space n) :
    PParabolic.HilbertVec.ofVec
      (fun i => fderiv ℝ (fun y : PParabolic.Space n => PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p 0 a K L (y,0))
        x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p 0 a K L) (x,0) := by
  have he : HasFDerivAt (fun y : PParabolic.Space n => (y,0))
      ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod (0 : PParabolic.Space n →L[ℝ] ℝ)) x := by
    exact (hasFDerivAt_id x).prodMk (hasFDerivAt_const (0 : ℝ) x)
  have hcomp := (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_hasFDerivAt p 0 a K L (x,0)).comp x he
  have hjoint := (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_hasFDerivAt p 0 a K L (x,0)).fderiv
  have hslice :
      fderiv ℝ (fun y : PParabolic.Space n => PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p 0 a K L (y,0)) x =
        (fderiv ℝ (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p 0 a K L) (x,0)).comp
          ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod (0 : PParabolic.Space n →L[ℝ] ℝ)) := by
    have hh := hcomp.fderiv
    rw [← hjoint] at hh
    simpa [Function.comp_def] using hh
  apply PiLp.ext
  intro i
  change fderiv ℝ (fun y : PParabolic.Space n => PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p 0 a K L (y,0)) x
      (PParabolic.FunctionSpaces.Internal.basisVec i) =
    fderiv ℝ (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p 0 a K L) (x,0) (PParabolic.FunctionSpaces.Internal.basisVec i,0)
  have hh := congrArg (fun F : PParabolic.Space n →L[ℝ] ℝ => F (PParabolic.FunctionSpaces.Internal.basisVec i)) hslice
  simpa using hh

private def radialTorsionCoefficient {n : ℕ} (p : PParabolic.Exponent) : ℝ :=
  ((1/(n:ℝ))^(1/(p.val-1))/(p.val/(p.val-1)))

private theorem radialTorsionCoefficient_pos_and_flux {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) :
    0 < radialTorsionCoefficient (n:=n) p ∧
      (radialTorsionCoefficient (n:=n) p*(p.val/(p.val-1)))^(p.val-1) = 1/(n:ℝ) := by
  let q : ℝ := p.val/(p.val-1)
  let K : ℝ := radialTorsionCoefficient (n:=n) p
  have hq : 0 < q := by
    dsimp [q]
    exact div_pos p.pos (sub_pos.mpr p.one_lt)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hbase : 0 < 1/(n:ℝ) := one_div_pos.mpr hn0
  have hKroot : 0 < (1/(n:ℝ))^(1/(p.val-1)) :=
    Real.rpow_pos_of_pos hbase _
  have hK : 0 < K := by
    dsimp [K, radialTorsionCoefficient]
    exact div_pos hKroot hq
  have hmul : K*q = (1/(n:ℝ))^(1/(p.val-1)) := by
    dsimp [K, q, radialTorsionCoefficient]
    exact div_mul_cancel₀ _ (ne_of_gt (div_pos p.pos (sub_pos.mpr p.one_lt)))
  have hexp : (1/(p.val-1))*(p.val-1) = 1 := by
    field_simp [ne_of_gt (sub_pos.mpr p.one_lt)]
  have hpow : ((1/(n:ℝ))^(1/(p.val-1)))^(p.val-1) = 1/(n:ℝ) := by
    calc
      ((1/(n:ℝ))^(1/(p.val-1)))^(p.val-1) =
          (1/(n:ℝ))^((1/(p.val-1))*(p.val-1)) := by
            rw [Real.rpow_mul hbase.le]
      _ = 1/(n:ℝ) := by rw [hexp, Real.rpow_one]
  refine ⟨hK, ?_⟩
  change (K*q)^(p.val-1) = 1/(n:ℝ)
  rw [hmul]
  exact hpow

private theorem exists_radial_torsion_w1p {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (ho : IsOpen D)
    (hb : Bornology.IsBounded D)
    (M R : ℝ) (_hR : 0 < R) :
    ∃ H : PParabolic.FunctionSpaces.W1pFunction D p.q,
      H.toFun = (fun x => M + radialTorsionCoefficient (n:=n) p *
        (R^(p.val/(p.val-1))-PParabolic.spatialLength x^(p.val/(p.val-1)))) ∧
      ∀ x : PParabolic.Space n, PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (H.grad x)) =
        -((1/(n:ℝ)) • PParabolic.HilbertVec.ofVec x) := by
  let q : ℝ := p.val/(p.val-1)
  let K : ℝ := radialTorsionCoefficient (n:=n) p
  let J : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p 0 0 K 0
  let B : PParabolic.Space n → ℝ := fun x => J (x,0)
  let C : ℝ := M + K*R^q
  let f : PParabolic.Space n → ℝ := fun x => C-B x
  have hK : 0 ≤ K := (radialTorsionCoefficient_pos_and_flux hn p).1.le
  have hcoef : (K*q)^(p.val-1) = 1/(n:ℝ) := by
    simpa [K, q] using (radialTorsionCoefficient_pos_and_flux hn p).2
  have hJ : ContDiff ℝ 1 J := by
    dsimp [J]
    exact PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p 0 0 K 0
  have hemb : ContDiff ℝ 1 (fun x : PParabolic.Space n => (x,(0:ℝ))) :=
    contDiff_id.prodMk contDiff_const
  have hB : ContDiff ℝ 1 B := by
    dsimp [B]
    exact hJ.comp hemb
  have hf : ContDiff ℝ 1 f := by
    dsimp [f]
    exact contDiff_const.sub hB
  obtain ⟨H, hHval, hHgrad⟩ := contDiff_one_w1p p ho hb f hf
  have hFd (x : PParabolic.Space n) : fderiv ℝ f x = -fderiv ℝ B x := by
    have hBAt : DifferentiableAt ℝ B x :=
      (hB.differentiable (by norm_num)).differentiableAt
    have hder := (hasFDerivAt_const C x).sub hBAt.hasFDerivAt
    change fderiv ℝ ((fun _ : PParabolic.Space n => C) - B) x = -fderiv ℝ B x
    simpa only [zero_sub] using hder.fderiv
  have hgrad (x : PParabolic.Space n) :
      PParabolic.HilbertVec.ofVec (H.grad x) =
        -PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient J (x,0) := by
    rw [hHgrad]
    have hgf : PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
        -PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ B x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
      apply PiLp.ext
      intro i
      change fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i) = -(fderiv ℝ B x (PParabolic.FunctionSpaces.Internal.basisVec i))
      rw [hFd]
      rfl
    rw [hgf]
    have hs := bottomPowerBarrier_slice_gradient p 0 K 0 x
    simpa using congrArg Neg.neg hs
  have hflux (x : PParabolic.Space n) :
      PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (H.grad x)) =
        -((1/(n:ℝ)) • PParabolic.HilbertVec.ofVec x) := by
    rw [hgrad x]
    have hodd (v : PParabolic.HilbertVec n) : PParabolic.Equation.pFlux p (-v) = -PParabolic.Equation.pFlux p v := by
      simp only [PParabolic.Equation.pFlux, norm_neg, smul_neg]
    rw [hodd,
      PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_flux p 0 0 K 0 hK (x,0), hcoef]
    simp
  refine ⟨H, ?_, hflux⟩
  funext x
  rw [hHval]
  dsimp [f, B, J, PParabolic.Equation.Internal.Comparison.bottomPowerBarrier, q, K, C]
  simp only [sub_zero, zero_mul, add_zero]
  ring

private theorem radial_flux_poisson_equation {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (H : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hflux : ∀ x : PParabolic.Space n, PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (H.grad x)) =
      -((1/(n:ℝ)) • PParabolic.HilbertVec.ofVec x)) :
    PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D ho hb hl H := by
    intro T
    calc
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (H.grad x)))
          (PParabolic.HilbertVec.ofVec (T.grad x))) =
          ∫ x in D, inner ℝ (-((1/(n:ℝ)) • PParabolic.HilbertVec.ofVec x))
            (PParabolic.HilbertVec.ofVec (T.grad x)) := by
              apply integral_congr_ae
              exact Eventually.of_forall (fun x =>
                congrArg (fun v : PParabolic.HilbertVec n => inner ℝ v
                  (PParabolic.HilbertVec.ofVec (T.grad x))) (hflux x))
      _ = ∫ x in D, T.toFun x := by
            exact radial_field_weak_poisson (hn:=hn) (p:=p) (ho:=ho) (hb:=hb)
              (c:=1/(n:ℝ)) rfl T

private theorem exists_radial_poisson_majorant {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (M R : ℝ) (hR : 0 < R) :
    ∃ H : PParabolic.FunctionSpaces.W1pFunction D p.q,
      H.toFun = (fun x => M + radialTorsionCoefficient (n:=n) p *
        (R^(p.val/(p.val-1))-PParabolic.spatialLength x^(p.val/(p.val-1)))) ∧
      PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D ho hb hl H := by
  obtain ⟨H,hval,hflux⟩ := exists_radial_torsion_w1p hn p D ho hb M R hR
  exact ⟨H,hval,radial_flux_poisson_equation hn p D ho hb hl H hflux⟩

private def w1p_neg {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W1pFunction D p.q) : PParabolic.FunctionSpaces.W1pFunction D p.q := {
  toFun := fun x => -u.toFun x
  grad := fun x i => -u.grad x i
  memLp := u.memLp.neg
  gradMemLp := fun i => (u.gradMemLp i).neg
  hasWeakGradient := by
    simpa only [Pi.smul_apply, smul_eq_mul, neg_one_mul] using
      PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) u.hasWeakGradient
}

private def w1p_sub {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent)
    (ho : IsOpen D) (u v : PParabolic.FunctionSpaces.W1pFunction D p.q) : PParabolic.FunctionSpaces.W1pFunction D p.q := {
  toFun := fun x => u.toFun x-v.toFun x
  grad := fun x i => u.grad x i-v.grad x i
  memLp := u.memLp.sub v.memLp
  gradMemLp := fun i => (u.gradMemLp i).sub (v.gradMemLp i)
  hasWeakGradient := by
    let nv := w1p_neg p v
    have hadd := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp ho p u.memLp nv.memLp
      u.gradMemLp nv.gradMemLp u.hasWeakGradient nv.hasWeakGradient
    simpa [nv, w1p_neg, sub_eq_add_neg] using hadd
}

private theorem poisson_upper_comparison_of_nonnegative_shift {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (b H : PParabolic.FunctionSpaces.W1pFunction D p.q) (htrace : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b)
    (heq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D ho hb hl b)
    (hHeq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D ho hb hl H)
    (hHg : ∀ᵐ x ∂volume.restrict D, g x ≤ H.toFun x) :
    ∀ᵐ x ∂volume.restrict D, b.toFun x ≤ H.toFun x := by
  obtain ⟨a,ha⟩ := htrace
  obtain ⟨gW,hgW,_⟩ := PParabolic.Elliptic.Internal.Comparison.exists_smooth_lifting_w1p p ho hb g hg
  let u := w1p_sub p ho H gW
  have hup : ∀ᵐ x ∂volume.restrict D, 0 ≤ u.toFun x := by
    filter_upwards [hHg] with x hx
    change 0 ≤ H.toFun x-gW.toFun x
    rw [hgW]
    exact sub_nonneg.mpr hx
  obtain ⟨v,hv⟩ := PParabolic.Elliptic.Internal.Comparison.exists_w10p_positivePart_below_nonnegative p ho a u hup
  have ha' : b.toFun =ᵐ[volume.restrict D] (fun x => g x+a.toFun x) := by
    filter_upwards [ha] with x hx
    simpa using hx
  have hv' : v.toFun =ᵐ[volume.restrict D]
      (fun x => max (b.toFun x-H.toFun x) 0) := by
    filter_upwards [hv,ha'] with x hx hy
    rw [hx]
    exact congrArg (fun t : ℝ => max t 0) (by
      calc
        a.toFun x-u.toFun x = a.toFun x-(H.toFun x-g x) := by
          simp [u, w1p_sub, hgW]
        _ = (g x+a.toFun x)-H.toFun x := by ring
        _ = b.toFun x-H.toFun x := by rw [← hy])
  have heqs (T : PParabolic.FunctionSpaces.W10pFunction D p.q) :
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)))
        (PParabolic.HilbertVec.ofVec (T.grad x))) =
      ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (H.grad x)))
        (PParabolic.HilbertVec.ofVec (T.grad x)) := (heq T).trans (hHeq T).symm
  exact PParabolic.Elliptic.Internal.Comparison.elliptic_comparison_of_positivePart_zeroTrace hn p ho hb b H heqs v hv'

private theorem poisson_constant_lower_comparison {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (heq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D ho hb hl b)
    (m : ℝ) (v : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (hv : v.toFun =ᵐ[volume.restrict D]
      (fun x => max (m-b.toFun x) 0)) :
    ∀ᵐ x ∂volume.restrict D, m ≤ b.toFun x := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let c : PParabolic.FunctionSpaces.W1pFunction D p.q := {
    toFun := fun _ => m
    grad := fun _ _ => 0
    memLp := memLp_const m
    gradMemLp := fun _ => MemLp.zero
    hasWeakGradient := PParabolic.Equation.Internal.LocalEnergy.Weak.weakGradient_const D m }
  let d := w1p_sub p ho c b
  let dp := PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartW1p p ho d
  have hdval (x : PParabolic.Space n) : d.toFun x = m-b.toFun x := by
    rfl
  have hdgrad (x : PParabolic.Space n) : d.grad x = fun i => -b.grad x i := by
    funext i
    simp [d, w1p_sub, c]
  have hvweak : PParabolic.FunctionSpaces.HasWeakGradientOn D dp.toFun v.grad :=
    (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := v.hasWeakGradient) hv (fun _ => EventuallyEq.rfl))
  have hgrad := PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p ho v.gradMemLp
    dp.gradMemLp hvweak dp.hasWeakGradient
  have hGv : (fun x => PParabolic.HilbertVec.ofVec (v.grad x)) =ᵐ[volume.restrict D]
      (fun x => if b.toFun x < m then -PParabolic.HilbertVec.ofVec (b.grad x) else 0) := by
    filter_upwards [eventually_all.mpr hgrad] with x hx
    apply PiLp.ext
    intro i
    change v.grad x i = _
    rw [hx i]
    change (if 0 < d.toFun x then d.grad x i else 0) = _
    rw [hdval, hdgrad]
    simp only [sub_pos]
    split_ifs <;> rfl
  have hGb : MemLp (fun x => PParabolic.HilbertVec.ofVec (b.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp b.gradMemLp
  have hGvLp : MemLp (fun x => PParabolic.HilbertVec.ofVec (v.grad x))
      p.q (volume.restrict D) := MemLp.of_eval_piLp v.gradMemLp
  let f := fun x => -inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)))
    (PParabolic.HilbertVec.ofVec (v.grad x))
  have hfi : Integrable f (volume.restrict D) := by
    exact (PParabolic.Equation.Internal.integrable_pFlux_inner p hGb hGvLp).neg
  have hzero : (∫ x in D, f x) = -(∫ x in D, v.toFun x) := by
    dsimp [f]
    rw [integral_neg, heq v]
  have hpos : ∀ᵐ x ∂volume.restrict D, 0 ≤ f x := by
    filter_upwards [hGv] with x hx
    dsimp [f]
    rw [hx]
    by_cases hlt : b.toFun x < m
    · rw [if_pos hlt]
      simp only [inner_neg_right, neg_neg]
      have hself (z : PParabolic.HilbertVec n) : 0 ≤ inner ℝ (PParabolic.Equation.pFlux p z) z := by
        rw [PParabolic.Equation.pFlux, real_inner_smul_left]
        have hnormsq : 0 ≤ inner ℝ z z := by
          rw [real_inner_self_eq_norm_sq]
          exact sq_nonneg _
        exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hnormsq
      exact hself (PParabolic.HilbertVec.ofVec (b.grad x))
    · rw [if_neg hlt]
      simp
  have hVpos : ∀ᵐ x ∂volume.restrict D, 0 ≤ v.toFun x := by
    filter_upwards [hv] with x hx
    rw [hx]
    exact le_max_right _ _
  have hVint : Integrable v.toFun (volume.restrict D) :=
    v.memLp.integrable (show 1 ≤ p.q from Fact.out)
  have hFnonneg := integral_nonneg_of_ae hpos
  have hVnonneg := integral_nonneg_of_ae hVpos
  have hVzero : (∫ x in D, v.toFun x) = 0 := by
    linarith only [hzero,hFnonneg,hVnonneg]
  have hvzero := (integral_eq_zero_iff_of_nonneg_ae hVpos hVint).mp hVzero
  filter_upwards [hv,hvzero] with x hx hz
  have hle : m-b.toFun x ≤ 0 := by
    calc
      m-b.toFun x ≤ max (m-b.toFun x) 0 := le_max_left _ _
      _ = 0 := by rw [← hx]; simpa using hz
  exact sub_nonpos.mp hle

private theorem poisson_lower_comparison_of_affine_trace {n : ℕ}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (htrace : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b)
    (heq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D ho hb hl b) (m : ℝ)
    (hmg : ∀ᵐ x ∂volume.restrict D, m ≤ g x) :
    ∀ᵐ x ∂volume.restrict D, m ≤ b.toFun x := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨a,ha⟩ := htrace
  obtain ⟨gW,hgW,_⟩ := PParabolic.Elliptic.Internal.Comparison.exists_smooth_lifting_w1p p ho hb g hg
  let c : PParabolic.FunctionSpaces.W1pFunction D p.q := {
    toFun := fun _ => m
    grad := fun _ _ => 0
    memLp := memLp_const m
    gradMemLp := fun _ => MemLp.zero
    hasWeakGradient := PParabolic.Equation.Internal.LocalEnergy.Weak.weakGradient_const D m }
  let u := w1p_sub p ho gW c
  have hup : ∀ᵐ x ∂volume.restrict D, 0 ≤ u.toFun x := by
    filter_upwards [hmg] with x hx
    change 0 ≤ gW.toFun x-m
    rw [hgW]
    exact sub_nonneg.mpr hx
  obtain ⟨aN,haN,_⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_smul p (-1) a
  have ha' : b.toFun =ᵐ[volume.restrict D] (fun x => g x+a.toFun x) := by
    filter_upwards [ha] with x hx
    simpa using hx
  have haN' : aN.toFun =ᵐ[volume.restrict D] (fun x => -a.toFun x) := by
    filter_upwards [] with x
    rw [haN]
    simp
  obtain ⟨v,hv⟩ := PParabolic.Elliptic.Internal.Comparison.exists_w10p_positivePart_below_nonnegative p ho aN u hup
  have hv' : v.toFun =ᵐ[volume.restrict D]
      (fun x => max (m-b.toFun x) 0) := by
    filter_upwards [hv,haN',ha'] with x hx hn hy
    rw [hx]
    exact congrArg (fun t : ℝ => max t 0) (by
      calc
        aN.toFun x-u.toFun x = -a.toFun x-(g x-m) := by
          simp [u, w1p_sub, c, hgW, hn]
        _ = m-(g x+a.toFun x) := by ring
        _ = m-b.toFun x := by rw [← hy])
  exact poisson_constant_lower_comparison p ho hb hl b heq m v hv'

private theorem exists_centered_ball_and_smooth_bounds {n : ℕ}
    (D : Set (PParabolic.Space n)) (hb : Bornology.IsBounded D)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∃ A R : ℝ, 0 ≤ A ∧ 0 < R ∧
      closure D ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) R ∧
      ∀ x ∈ closure D, -A ≤ g x ∧ g x ≤ A := by
  have hlenC : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hlenC.continuousOn
  obtain ⟨B,hB⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hg.continuous.continuousOn
  let R := max C 0+1
  let A := max B 0
  have hR : 0 < R := by
    dsimp [R]
    linarith [le_max_right C 0]
  have hA : 0 ≤ A := le_max_right B 0
  have hball : closure D ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) R := by
    intro x hx
    change PParabolic.spatialLength (x-(0 : PParabolic.Space n)) < R
    rw [sub_zero]
    have hn : 0 ≤ PParabolic.spatialLength x := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact norm_nonneg _
    have hc := hC x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hn] at hc
    dsimp [R]
    linarith [hc,le_max_left C 0]
  have hgb (x : PParabolic.Space n) (hx : x ∈ closure D) : -A ≤ g x ∧ g x ≤ A := by
    have hnorm := hB x hx
    rw [Real.norm_eq_abs] at hnorm
    have habs : |g x| ≤ A := hnorm.trans (le_max_left B 0)
    exact abs_le.mp habs
  exact ⟨A,R,hA,hR,hball,hgb⟩

/-- Torsion comparison produces actual boundedness before the regularity call. -/
theorem _root_.PParabolic.Elliptic.Internal.Comparison.poisson_bounded_from_original_data {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (g : PParabolic.Space n → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (htrace : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b) (heq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D ho hb hl b) :
    ∃ m M R : ℝ, 0 < R ∧ closure D ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) R ∧
      (∀ x ∈ frontier D, m ≤ g x ∧ g x ≤ M) ∧
      (∀ᵐ x ∂volume.restrict D,
        m ≤ b.toFun x ∧ b.toFun x ≤ M +
          ((1/(n:ℝ))^(1/(p.val-1))/(p.val/(p.val-1))) *
            (R^(p.val/(p.val-1))-PParabolic.spatialLength x^(p.val/(p.val-1)))) ∧
      MemLp b.toFun 2 (volume.restrict D) := by
  obtain ⟨A,R,hA,hR,hball,hgb⟩ := Wiener.Comparison.exists_centered_ball_and_smooth_bounds D hb g hg
  let m : ℝ := -A
  let M : ℝ := A
  obtain ⟨H,hHval,hHeq⟩ := Wiener.Comparison.exists_radial_poisson_majorant hn p D ho hb hl M R hR
  have hMtrace : ∀ x ∈ frontier D, m ≤ g x ∧ g x ≤ M := by
    intro x hx
    have hxcl : x ∈ closure D := frontier_subset_closure hx
    simpa [M] using hgb x hxcl
  have hHg : ∀ᵐ x ∂volume.restrict D, g x ≤ H.toFun x := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    have hgx := hgb x (subset_closure hx)
    have hlen : PParabolic.spatialLength x < R := by
      have h := hball (subset_closure hx)
      change PParabolic.spatialLength (x-(0 : PParabolic.Space n)) < R at h
      simpa only [sub_zero] using h
    have hlen0 : 0 ≤ PParabolic.spatialLength x := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact norm_nonneg _
    let q : ℝ := p.val/(p.val-1)
    let K : ℝ := Wiener.Comparison.radialTorsionCoefficient (n:=n) p
    have hq : 0 < q := by
      dsimp [q]
      exact div_pos p.pos (sub_pos.mpr p.one_lt)
    have hK : 0 ≤ K := (Wiener.Comparison.radialTorsionCoefficient_pos_and_flux hn p).1.le
    have hrad : 0 ≤ K*(R^q-PParabolic.spatialLength x^q) :=
      mul_nonneg hK (sub_nonneg.mpr (Real.rpow_le_rpow hlen0 hlen.le hq.le))
    rw [hHval]
    dsimp [m,M] at hgx ⊢
    exact hgx.2.trans (le_add_of_nonneg_right hrad)
  have hlo := Wiener.Comparison.poisson_lower_comparison_of_affine_trace p D ho hb hl g hg b
    htrace heq m (by
      filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      exact (hgb x (subset_closure hx)).1)
  have hhi := Wiener.Comparison.poisson_upper_comparison_of_nonnegative_shift hn p D ho hb hl g hg
    b H htrace heq hHeq hHg
  let K : ℝ := Wiener.Comparison.radialTorsionCoefficient (n:=n) p
  let q : ℝ := p.val/(p.val-1)
  have hK : 0 ≤ K := (Wiener.Comparison.radialTorsionCoefficient_pos_and_flux hn p).1.le
  have hq : 0 < q := by
    dsimp [q]
    exact div_pos p.pos (sub_pos.mpr p.one_lt)
  have hHtop : ∀ᵐ x ∂volume.restrict D, H.toFun x ≤ M+K*R^q := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    have hxlen : 0 ≤ PParabolic.spatialLength x := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact norm_nonneg _
    rw [hHval]
    dsimp [M,K,q]
    have hpow : 0 ≤ PParabolic.spatialLength x^q := Real.rpow_nonneg hxlen _
    calc
      A + Wiener.Comparison.radialTorsionCoefficient p * (R ^ q-PParabolic.spatialLength x ^ q) ≤
          A + Wiener.Comparison.radialTorsionCoefficient p * R^q := by
            have hc : 0 ≤ Wiener.Comparison.radialTorsionCoefficient p * PParabolic.spatialLength x^q :=
              mul_nonneg (Wiener.Comparison.radialTorsionCoefficient_pos_and_flux hn p).1.le hpow
            rw [mul_sub]
            nlinarith [hc]
      _ = A + K*R^q := rfl
  let C : ℝ := A+K*R^q
  have hC : 0 ≤ C := add_nonneg hA (mul_nonneg hK (Real.rpow_nonneg (le_of_lt hR) _))
  have hbabs : ∀ᵐ x ∂volume.restrict D, |b.toFun x| ≤ C := by
    filter_upwards [hlo,hhi,hHtop] with x hlow hupp htop
    have hupper : b.toFun x ≤ C := hupp.trans htop
    have hlower : -C ≤ b.toFun x := by
      dsimp [C]
      exact (neg_le_neg (le_add_of_nonneg_right
        (mul_nonneg hK (Real.rpow_nonneg (le_of_lt hR) _)))).trans hlow
    exact abs_le.mpr ⟨hlower,hupper⟩
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hbmem : MemLp b.toFun 2 (volume.restrict D) := by
    apply MemLp.of_bound b.memLp.aestronglyMeasurable C
    filter_upwards [hbabs] with x hx
    simpa only [Real.norm_eq_abs] using hx
  refine ⟨m,M,R,hR,hball,hMtrace,?_,hbmem⟩
  filter_upwards [hlo,hhi] with x hxlo hxhi
  refine ⟨hxlo, ?_⟩
  rw [hHval] at hxhi
  simpa [M,Wiener.Comparison.radialTorsionCoefficient] using hxhi

end Wiener.Comparison
