/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Dirichlet.Comparison.ContinuousDirichlet.Poisson
import PParabolic.Elliptic.EllipticBoundaryCaps
import PParabolic.Equation.Weak.WeakTruncation
import PParabolic.Equation.Weak.CarrierAdapters
import PParabolic.Supersolutions.Capacity.WeakToSuperparabolic
import PParabolic.Supersolutions.ConstantFutureExtension
public import PParabolic.GeneralReference.Continuation
import PParabolic.Elliptic.LocalEnergy.Degenerate.BoundaryControl
import PParabolic.Supersolutions.Comparison.TranslationRestriction

/-! Stationary Poisson caps and majorants for elliptic capacity arguments. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace PParabolic.Elliptic.Internal

private theorem pFlux_neg_scale {n : ℕ} (p : Exponent) {A : ℝ}
    (hA : 0 ≤ A) (G : HilbertVec n) :
    Equation.pFlux p (-(A • G)) = -(A ^ (p.val - 1) • Equation.pFlux p G) := by
  calc
    Equation.pFlux p (-(A • G)) = Equation.pFlux p (A • -G) := by congr 1; simp
    _ = A ^ (p.val - 1) • Equation.pFlux p (-G) := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.pFlux_smul_nonneg p hA (-G)
    _ = A ^ (p.val - 1) • (-Equation.pFlux p G) := by
      rw [Equation.Internal.Evolution.pFlux_neg]
    _ = -(A ^ (p.val - 1) • Equation.pFlux p G) := by rw [smul_neg]

private theorem poisson_smooth_test_flux_equality {n : ℕ} (p : Exponent)
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDl : Analysis.HasLipschitzBoundary D)
    (B : FunctionSpaces.W1pFunction D p.q)
    (hB : Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl B)
    (A : ℝ) (hA : 0 ≤ A) (ψ : Space n → ℝ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ D) :
    (∫ x in D, inner ℝ
      (Equation.pFlux p (A • HilbertVec.ofVec (B.grad x)))
      (FunctionSpaces.smoothSpatialGradient ψ x)) =
      A ^ (p.val - 1) * ∫ x in D, ψ x := by
  let η : ℝ → ℝ := fun _ => 1
  obtain ⟨T, hTv, hTg⟩ := Elliptic.Internal.Comparison.exists_w10p_compact_smooth_comp
    p hD hDb B η (by fun_prop) 0 (by intro t; simp [η]) ψ hψ hcψ hsψ
  have hTgrad (x : Space n) :
      HilbertVec.ofVec (T.toW1pFunction.grad x) = FunctionSpaces.smoothSpatialGradient ψ x := by
    apply congrArg HilbertVec.ofVec
    funext i
    have hi := congrFun (congrFun hTg x) i
    simpa [η, FunctionSpaces.smoothSpatialGradient] using hi
  have hbase : (∫ x in D, inner ℝ
      (Equation.pFlux p (HilbertVec.ofVec (B.grad x)))
      (FunctionSpaces.smoothSpatialGradient ψ x)) = ∫ x in D, ψ x := by
    calc
      _ = ∫ x in D, inner ℝ (Equation.pFlux p (HilbertVec.ofVec (B.grad x)))
          (HilbertVec.ofVec (T.toW1pFunction.grad x)) := by
            apply setIntegral_congr_ae
            · exact hD.measurableSet
            · filter_upwards [] with x _
              rw [hTgrad]
      _ = ∫ x in D, T.toW1pFunction.toFun x := hB T
      _ = ∫ x in D, ψ x := by
            apply setIntegral_congr_ae
            · exact hD.measurableSet
            · filter_upwards [] with x _
              simpa [η] using congrFun hTv x
  calc
    _ = ∫ x in D, A ^ (p.val - 1) * inner ℝ
        (Equation.pFlux p (HilbertVec.ofVec (B.grad x)))
        (FunctionSpaces.smoothSpatialGradient ψ x) := by
          apply setIntegral_congr_ae
          · exact hD.measurableSet
          · filter_upwards [] with x _
            rw [PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.pFlux_smul_nonneg p hA]
            exact real_inner_smul_left _ _ _
    _ = A ^ (p.val - 1) * ∫ x in D, inner ℝ
        (Equation.pFlux p (HilbertVec.ofVec (B.grad x)))
        (FunctionSpaces.smoothSpatialGradient ψ x) := by rw [integral_const_mul]
    _ = A ^ (p.val - 1) * ∫ x in D, ψ x := by rw [hbase]

private theorem stationary_local_carriers {n : ℕ} (p : Exponent)
    (D : Set (Space n)) (s : ℝ) (w : Space n → ℝ) (G : Space n → HilbertVec n)
    (hw : MemLp w p.q (volume.restrict D)) (hG : MemLp G p.q (volume.restrict D))
    (hgrad : FunctionSpaces.HasWeakGradientOn D w (fun x i => G x i)) :
    Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (D ×ˢ Ioi s)
      (fun z => -w z.1) ∧
    Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (D ×ˢ Ioi s)
      (fun z => -w z.1) (fun z => -G z.1) := by
  have hVm : AEStronglyMeasurable (fun z : Space n × ℝ => -w z.1)
      (volume.restrict (D ×ˢ Ioi s)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hw.aestronglyMeasurable.neg.comp_fst
  have hGm : AEStronglyMeasurable (fun z : Space n × ℝ => -G z.1)
      (volume.restrict (D ×ˢ Ioi s)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hG.aestronglyMeasurable.neg.comp_fst
  have hlocal (U : Set (Space n)) (hU : IsOpen U) (a b : ℝ) (hab : a < b)
      (hc : IsCompact (closure (spaceTimeCylinder U a b)))
      (hsub : closure (spaceTimeCylinder U a b) ⊆ D ×ˢ Ioi s) :
      Equation.LocalEnergy.Weak.HasEnergyOn p U a b
        (fun z => -w z.1) (fun z => -G z.1) := by
    have hUD : U ⊆ D := by
      intro x hx
      exact (hsub (subset_closure (show (x, (a + b) / 2) ∈ spaceTimeCylinder U a b from
        ⟨hx, by linarith, by linarith⟩))).1
    have hEnergy := Elliptic.Internal.Comparison.affine_stationary_energy_interval p U hU
      (Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder hab hc) w G
      (hw.mono_measure (Measure.restrict_mono hUD le_rfl))
      (hG.mono_measure (Measure.restrict_mono hUD le_rfl))
      (FunctionSpaces.Internal.CompactSobolev.weakGradient_mono hUD hgrad) 0 0 a b
    simpa using hEnergy
  refine ⟨⟨hVm, ?_⟩, hGm, ?_⟩
  · intro U hU a b hab hc hsub
    obtain ⟨z, hz, hzu⟩ :=
      (Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile
        (h := hlocal U hU a b hab hc hsub) hU
        (Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder hab hc))
    exact ⟨z, hz, hzu.mono (fun _ h => h.1)⟩
  · intro U hU a b hab hc hsub
    exact hlocal U hU a b hab hc hsub

private theorem stationary_weak_supersolution {n : ℕ} (p : Exponent)
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (s : ℝ)
    (w : Space n → ℝ) (G : Space n → HilbertVec n)
    (hw : MemLp w p.q (volume.restrict D)) (hG : MemLp G p.q (volume.restrict D))
    (hgrad : FunctionSpaces.HasWeakGradientOn D w (fun x i => G x i))
    (hell : ∀ ψ : Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ D → (∀ x, 0 ≤ ψ x) →
      (∫ x in D, inner ℝ (Equation.pFlux p (G x))
        (HilbertVec.ofVec (fun i => fderiv ℝ ψ x (FunctionSpaces.Internal.basisVec i)))) ≤ 0) :
    IsWeakSupersolution p (D ×ˢ Ioi s) (fun z => -w z.1) := by
  obtain ⟨hprofile, hcoherent⟩ := stationary_local_carriers p D s w G hw hG hgrad
  refine ⟨hprofile, (fun z => -G z.1), hcoherent, ?_⟩
  intro φ hpos
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  obtain ⟨B, hB⟩ := (φ.property.2.1.image continuous_snd).bddAbove
  let T := max B s + 1
  have hsupp : tsupport φ.val ⊆ D ×ˢ Ioo s T := by
    intro z hz
    refine ⟨(φ.property.2.2 hz).1, (φ.property.2.2 hz).2, ?_⟩
    exact (hB (mem_image_of_mem Prod.snd hz)).trans_lt (by
      dsimp [T]
      linarith only [le_max_left B s])
  have hflux := Elliptic.Internal.Comparison.stationary_flux_pairing_integrable p D hDb G hG s T
    φ.val φ.property.1 φ.property.2.1 hsupp
  have hellZero : ∀ ψ : Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ D → (∀ x, 0 ≤ ψ x) →
      (∫ x in D, inner ℝ (Equation.pFlux p (G x))
        (HilbertVec.ofVec (fun i => fderiv ℝ ψ x (FunctionSpaces.Internal.basisVec i)))) ≤
        0 * ∫ x in D, ψ x := by
    intro ψ hψ hcψ hsψ hψpos
    simpa only [zero_mul] using hell ψ hψ hcψ hsψ hψpos
  have hfluxbound := Elliptic.Internal.Comparison.stationary_joint_flux_bound p D hDb G hG 0 s T
    hellZero φ.val φ.property.1 φ.property.2.1 hsupp hpos
  have htime := Elliptic.Internal.Comparison.affine_stationary_time_pairing p D hD hDb w G
    hw hG hgrad 0 0 s T φ.val φ.property.1 φ.property.2.1 hsupp
  let : IsFiniteMeasure (volume.restrict (Ioo s T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (Equation.LocalEnergy.Weak.cylinderMeasure D s T) :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo s T))))
  let : ENNReal.HolderConjugate p.q (ENNReal.ofReal p.conjugate) :=
    (Real.HolderConjugate.conjExponent p.one_lt).ennrealOfReal
  have hEnergy := Elliptic.Internal.Comparison.affine_stationary_energy_interval p D hD hDb
    w G hw hG hgrad 0 0 s T
  have htd := Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1
    φ.property.2.1 (ENNReal.ofReal p.conjugate) (Equation.LocalEnergy.Weak.cylinderMeasure D s T)
  have htimei₀ : Integrable (fun z => -(0 - w z.1 + 0 * z.2) *
      Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
      ((volume.restrict D).prod volume) := by
    apply Elliptic.Internal.Comparison.integrable_full_time_of_slab (volume.restrict D) s T _
      ((hEnergy.value_memLp.neg.integrable_mul htd))
    intro z hz
    have hd := fderiv_of_notMem_tsupport ℝ (fun h => hz (hsupp h).2)
    change -(0 - w z.1 + 0 * z.2) * fderiv ℝ φ.val z (0, 1) = 0
    rw [hd, zero_apply, mul_zero]
  have htimei : Integrable (fun z => -(-w z.1) *
      Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
      ((volume.restrict D).prod volume) := by
    convert htimei₀ using 1
    funext z
    ring
  have heq : Equation.LocalEnergy.Weak.weakIntegrand p (fun z => -w z.1)
      (fun z => -G z.1) φ.val =
      (fun z => -(-w z.1) * Equation.LocalEnergy.Weak.testTimeDerivative φ.val z -
        inner ℝ (Equation.pFlux p (G z.1))
          (Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) := by
    funext z
    simp [Equation.LocalEnergy.Weak.weakIntegrand, Equation.Internal.Evolution.pFlux_neg,
      inner_neg_left, sub_eq_add_neg]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hm : ((volume.restrict D).prod volume).restrict (univ ×ˢ Ioi s) =
      (volume.restrict D).prod (volume.restrict (Ioi s)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hzero : ∀ z : Space n × ℝ, z ∉ univ ×ˢ Ioi s →
      Equation.LocalEnergy.Weak.weakIntegrand p (fun z => -w z.1)
        (fun z => -G z.1) φ.val z = 0 := by
    intro z hz
    apply Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
    intro hz'
    exact hz ⟨mem_univ _, (φ.property.2.2 hz').2⟩
  rw [← hm, setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have htime' : (∫ z, -(-w z.1) * Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
      ∂(volume.restrict D).prod volume) = 0 := by simpa using htime
  rw [heq, integral_sub htimei hflux, htime']
  exact sub_nonneg.mpr (by simpa only [zero_mul] using hfluxbound)

private theorem stationary_cap {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDl : Analysis.HasLipschitzBoundary D)
    (B : FunctionSpaces.W1pFunction D p.q) (v : Space n → ℝ)
    (hB : Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl B)
    (hva : v =ᵐ[volume.restrict D] B.toFun)
    (hcont : ContinuousOn v (closure D))
    (hnonneg : ∀ x ∈ closure D, 0 ≤ v x)
    (c a s : ℝ) (hc : 0 ≤ c) (ha : 0 ≤ a) :
    IsWeakSupersolution p (D ×ˢ Ioi s) (fun z => min a (c * v z.1)) ∧
    ContinuousOn (fun x => min a (c * v x)) (closure D) ∧
    IsSuperparabolic p (D ×ˢ Ioi s)
      (fun z => ((min a (c * v z.1) : ℝ) : EReal)) := by
  let GB : Space n → HilbertVec n := fun x => HilbertVec.ofVec (B.grad x)
  let w : Space n → ℝ := fun x => -(c * B.toFun x)
  let G : Space n → HilbertVec n := fun x => -(c • GB x)
  have hw : MemLp w p.q (volume.restrict D) := by
    simpa [w, mul_comm] using (B.memLp.neg).const_mul c
  have hGB : MemLp GB p.q (volume.restrict D) := MemLp.of_eval_piLp B.gradMemLp
  have hG : MemLp G p.q (volume.restrict D) := by
    apply MemLp.of_eval_piLp
    intro i
    have hGi : MemLp (fun x => -(c * B.grad x i)) p.q (volume.restrict D) :=
      ((B.gradMemLp i).const_mul c).neg
    simpa [G, GB, Pi.smul_apply, smul_eq_mul] using hGi
  have hgrad : FunctionSpaces.HasWeakGradientOn D w (fun x i => G x i) := by
    simpa [w, G, GB, Pi.smul_apply, smul_eq_mul] using
      FunctionSpaces.Internal.weakGradient_smul (-c) B.hasWeakGradient
  have hell : ∀ ψ : Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ D → (∀ x, 0 ≤ ψ x) →
      (∫ x in D, inner ℝ (Equation.pFlux p (G x))
        (HilbertVec.ofVec (fun i => fderiv ℝ ψ x (FunctionSpaces.Internal.basisVec i)))) ≤ 0 := by
    intro ψ hψ hcψ hsψ hψpos
    have hscale (x : Space n) : Equation.pFlux p (G x) =
        -(c ^ (p.val - 1) • Equation.pFlux p (GB x)) := by
      exact pFlux_neg_scale p hc (GB x)
    have hpoisson := poisson_smooth_test_flux_equality p D hD hDb hDl B hB 1
      (by norm_num) ψ hψ hcψ hsψ
    have hInt : 0 ≤ ∫ x in D, ψ x :=
      setIntegral_nonneg hD.measurableSet (fun x _ => hψpos x)
    have hcPow : 0 ≤ c ^ (p.val - 1) := Real.rpow_nonneg hc _
    have hpoisson' : (∫ x in D, inner ℝ (Equation.pFlux p (GB x))
        (HilbertVec.ofVec (fun i => fderiv ℝ ψ x (FunctionSpaces.Internal.basisVec i)))) =
        ∫ x in D, ψ x := by
      simpa [GB, FunctionSpaces.smoothSpatialGradient] using hpoisson
    have hpoint (x : Space n) : inner ℝ (Equation.pFlux p (G x))
        (HilbertVec.ofVec (fun i => fderiv ℝ ψ x (FunctionSpaces.Internal.basisVec i))) =
        -(c ^ (p.val - 1)) * inner ℝ (Equation.pFlux p (GB x))
          (HilbertVec.ofVec (fun i => fderiv ℝ ψ x (FunctionSpaces.Internal.basisVec i))) := by
      rw [hscale, inner_neg_left, real_inner_smul_left]
      ring
    calc
      _ = ∫ x in D, -(c ^ (p.val - 1)) * inner ℝ (Equation.pFlux p (GB x))
          (HilbertVec.ofVec (fun i => fderiv ℝ ψ x (FunctionSpaces.Internal.basisVec i))) := by
            apply setIntegral_congr_ae
            · exact hD.measurableSet
            · filter_upwards [] with x _
              exact hpoint x
      _ = -(c ^ (p.val - 1)) * ∫ x in D, inner ℝ (Equation.pFlux p (GB x))
          (HilbertVec.ofVec (fun i => fderiv ℝ ψ x (FunctionSpaces.Internal.basisVec i))) := by
            rw [integral_const_mul]
      _ = -(c ^ (p.val - 1)) * ∫ x in D, ψ x := by rw [hpoisson']
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcPow) hInt
  have hbase := stationary_weak_supersolution p D hD hDb s w G hw hG hgrad hell
  let U : Set (Space n × ℝ) := D ×ˢ Ioi s
  have hU : IsOpen U := hD.prod isOpen_Ioi
  have hweakBase : IsWeakSupersolution p U (fun z => c * B.toFun z.1) := by
    simpa [U, w] using hbase
  obtain ⟨G₀, hraw₀⟩ :=
    (Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU
      (fun z => c * B.toFun z.1)).mp hweakBase
  have hweakFromB : IsWeakSupersolution p U (fun z => min (c * B.toFun z.1) a) :=
    (Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU
      (fun z => min (c * B.toFun z.1) a)).mpr
        ⟨fun z => if c * B.toFun z.1 < a then G₀ z else 0, hraw₀.min_const hU a⟩
  have hvae : (fun z : Space n × ℝ => c * B.toFun z.1) =ᵐ[volume.restrict U]
      (fun z => c * v z.1) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    filter_upwards [(Measure.quasiMeasurePreserving_fst
      (μ := volume.restrict D) (ν := volume.restrict (Ioi s))).ae hva.symm] with z hz
    exact congrArg (fun x : ℝ => c * x) hz
  have hcapAe : (fun z : Space n × ℝ => min (c * B.toFun z.1) a) =ᵐ[volume.restrict U]
      (fun z => min a (c * v z.1)) := by
    filter_upwards [hvae] with z hz
    rw [hz, min_comm]
  have hweak : IsWeakSupersolution p U (fun z => min a (c * v z.1)) :=
    (IsWeakSupersolution.congr_ae_open p U hU _ _ hweakFromB hcapAe)
  have hcapCont : ContinuousOn (fun x => min a (c * v x)) (closure D) := by
    exact continuous_min.continuousOn.comp
      (continuousOn_const.prodMk (continuousOn_const.mul hcont)) (fun _ _ => Set.mem_univ _)
  have hcapU : ContinuousOn (fun z => min a (c * v z.1)) U :=
    hcapCont.comp continuous_fst.continuousOn (fun z hz => subset_closure hz.1)
  have hcapNonneg : ∀ z ∈ U, 0 ≤ min a (c * v z.1) := by
    intro z hz
    apply le_min
    · exact ha
    exact mul_nonneg hc (hnonneg z.1 (subset_closure hz.1))
  have hLower : ∀ z ∈ U, ∃ V : Set (Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict U).restrict V, m ≤ min a (c * v y.1) := by
    intro z hz
    refine ⟨univ, univ_mem, 0, ?_⟩
    have hAE : ∀ᵐ y ∂(volume.restrict U).restrict (univ : Set (Space n × ℝ)), y ∈ U := by
      simpa only [Measure.restrict_univ] using
        (ae_restrict_mem hU.measurableSet : ∀ᵐ y ∂volume.restrict U, y ∈ U)
    filter_upwards [hAE] with y hy
    exact hcapNonneg y hy
  obtain ⟨vcan, hcan, hcanSuper⟩ :=
    IsWeakSupersolution.isSuperparabolic_essLiminf hn p U hU
      (fun z => min a (c * v z.1)) hweak hLower
  have hcanEq : EqOn vcan (fun z => ((min a (c * v z.1) : ℝ) : EReal)) U := by
    intro z hz
    rw [hcan ⟨z, hz⟩]
    exact Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt U hU
      (fun z => min a (c * v z.1)) ⟨z, hz⟩
      ((hcapU z hz).continuousAt (hU.mem_nhds hz))
  refine ⟨hweak, hcapCont, ?_⟩
  exact PParabolic.IsSuperparabolic.congr_on hcanSuper hcanEq

/-- A single continuous zero-trace Poisson torsion profile yields, for all
nonnegative scales and heights and every starting time, a continuous cap with
the weak supersolution sign and its canonical comparison-superparabolic
representative. -/
theorem exists_stationary_poisson_superparabolic_cap {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : Set (Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (hDl : Analysis.HasLipschitzBoundary D) :
    ∃ (B : FunctionSpaces.W1pFunction D p.q) (v : Space n → ℝ),
      Elliptic.Internal.Comparison.HasAffineTrace p D (fun _ => 0) B ∧
      Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl B ∧
      v =ᵐ[volume.restrict D] B.toFun ∧ ContinuousOn v (closure D) ∧
      (∀ x ∈ frontier D, v x = 0) ∧
      (∀ x ∈ closure D, 0 ≤ v x) ∧ (∀ x ∈ D, 0 < v x) ∧
      ∀ c a s : ℝ, 0 ≤ c → 0 ≤ a →
        IsWeakSupersolution p (D ×ˢ Ioi s) (fun z => min a (c * v z.1)) ∧
        ContinuousOn (fun x => min a (c * v x)) (closure D) ∧
        IsSuperparabolic p (D ×ˢ Ioi s)
          (fun z => ((min a (c * v z.1) : ℝ) : EReal)) := by
  have hpBase : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    rcases hp with hdeg | hnondeg
    · exact hdeg.1
    · have hnR : 0 < (n : ℝ) + 1 := by exact_mod_cast (Nat.succ_pos n)
      have hratio : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 := by
        rw [div_lt_iff₀ hnR]
        nlinarith only [show (n : ℝ) < (n : ℝ) + 1 by linarith]
      exact hratio.trans hnondeg
  have hpNe : p.val ≠ 2 := by
    rcases hp with hdeg | hnondeg
    · exact ne_of_lt hdeg.2
    · exact ne_of_gt hnondeg
  obtain ⟨B, v, htrace, hpoisson, hva, hcont, hboundary, _huniq, hpositive⟩ :=
    Dirichlet.Internal.Comparison.exists_continuous_poisson_solution hn p hpBase hpNe
      D hD hDc hDb hDl (fun _ => 0) (by fun_prop)
  have htrace0 : Elliptic.Internal.Comparison.HasAffineTrace p D (fun _ => 0) B := by
    simpa using htrace
  have hboundary0 : ∀ x ∈ frontier D, v x = 0 := by
    simpa using hboundary
  have hnonneg : ∀ x ∈ closure D, 0 ≤ v x := by
    have hsource : ∀ x ∈ frontier D, 0 ≤ (fun _ : Space n => (0 : ℝ)) x := by
      intro x hx
      simp
    exact (hpositive hsource).1
  have hstrict : ∀ x ∈ D, 0 < v x := (hpositive (by intro x hx; simp)).2
  refine ⟨B, v, htrace0, hpoisson, hva, hcont, hboundary0, hnonneg, hstrict, ?_⟩
  intro c a s hc ha
  exact stationary_cap hn p D hD hDb hDl B v hpoisson hva hcont hnonneg c a s hc ha

private theorem exists_stationary_majorant_scale {n : ℕ}
    (D : Set (Space n)) (K : Set (Space n × ℝ)) (hK : IsCompact K)
    (hKD : Prod.fst '' K ⊆ D) (a : ℝ) (ha : 0 ≤ a)
    (v : Space n → ℝ) (hvcont : ContinuousOn v (closure D))
    (hvpos : ∀ x ∈ D, 0 < v x) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ K, a ≤ c * v z.1 := by
  have hKsp : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  by_cases hKne : K.Nonempty
  · have hKspne : (Prod.fst '' K).Nonempty := by
      rcases hKne with ⟨z, hz⟩
      exact ⟨z.1, ⟨z, hz, rfl⟩⟩
    obtain ⟨x, hx, hmin⟩ := hKsp.exists_isMinOn hKspne
      (hvcont.mono (fun y hy => subset_closure (hKD hy)))
    have hxpos : 0 < v x := hvpos x (hKD hx)
    let c : ℝ := a / v x
    have hc : 0 ≤ c := div_nonneg ha hxpos.le
    have hcancel : c * v x = a := by
      dsimp [c]
      field_simp [ne_of_gt hxpos]
    refine ⟨c, hc, ?_⟩
    intro z hz
    have hzsp : z.1 ∈ Prod.fst '' K := ⟨z, hz, rfl⟩
    calc
      a = c * v x := hcancel.symm
      _ ≤ c * v z.1 :=
        mul_le_mul_of_nonneg_left ((isMinOn_iff.mp hmin) z.1 hzsp) hc
  · refine ⟨0, le_rfl, ?_⟩
    intro z hz
    exact (hKne ⟨z, hz⟩).elim

/-- (manuscript, `subsec:capacity-foundations`),
(manuscript, `lem:local-majorant-comparison`), and
(manuscript, `subsec:homogeneous-lower`). One fixed zero-trace positive Poisson
torsion profile is scaled to dominate the compact source set; its capped
stationary extension is returned as the same continuous comparison-superparabolic
majorant on the full continuation. -/
theorem exists_stationary_poisson_majorant {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (K : Set (Space n × ℝ)) (hK : IsCompact K)
    (hKU : K ⊆ GeneralReference.continuation D b)
    (a : ℝ) (ha : 0 ≤ a) :
    ∃ (B : FunctionSpaces.W1pFunction D.carrier p.q)
      (v : Space n → ℝ) (c : ℝ) (W : Space n × ℝ → EReal),
      Elliptic.Internal.Comparison.HasAffineTrace p D.carrier (fun _ => 0) B ∧
      Elliptic.Internal.Comparison.PoissonEquation p D.carrier D.geometry.1
        D.geometry.2.2.1 D.geometry.2.2.2 B ∧
      v =ᵐ[volume.restrict D.carrier] B.toFun ∧
      ContinuousOn v (closure D.carrier) ∧
      (∀ x ∈ frontier D.carrier, v x = 0) ∧
      (∀ x ∈ closure D.carrier, 0 ≤ v x) ∧
      (∀ x ∈ D.carrier, 0 < v x) ∧
      0 ≤ c ∧
      W = (fun z => ((min a (c * v z.1) : ℝ) : EReal)) ∧
      IsWeakSupersolution p (D.carrier ×ˢ Ioi b)
        (fun z => min a (c * v z.1)) ∧
      ContinuousOn (fun x => min a (c * v x)) (closure D.carrier) ∧
      IsSuperparabolic p (GeneralReference.continuation D b) W ∧
      (∀ z ∈ GeneralReference.continuation D b, (0 : EReal) ≤ W z) ∧
      (∀ z ∈ K, (a : EReal) ≤ W z) ∧
      (∀ x ∈ frontier D.carrier, ∀ t : ℝ, W (x, t) = 0) := by
  obtain ⟨B, v, htrace, hpoisson, hva, hvcont, hvboundary, hvnonneg, hvpos,
      hcaps⟩ :=
    exists_stationary_poisson_superparabolic_cap hn p hp D.carrier D.geometry.1
      D.geometry.2.1 D.geometry.2.2.1 D.geometry.2.2.2
  have hKD : Prod.fst '' K ⊆ D.carrier := by
    rintro x ⟨z, hz, rfl⟩
    exact (hKU hz).1
  obtain ⟨c, hc, hdom⟩ :=
    exists_stationary_majorant_scale D.carrier K hK hKD a ha v hvcont hvpos
  let W : Space n × ℝ → EReal := fun z => ((min a (c * v z.1) : ℝ) : EReal)
  have hcap := hcaps c a b hc ha
  have hsuper : IsSuperparabolic p (GeneralReference.continuation D b) W := by
    simpa [GeneralReference.continuation, W] using hcap.2.2
  refine ⟨B, v, c, W, htrace, hpoisson, hva, hvcont, hvboundary, hvnonneg,
    hvpos, hc, rfl, hcap.1, hcap.2.1, hsuper, ?_, ?_, ?_⟩
  · intro z hz
    have hzU : z ∈ GeneralReference.continuation D b := hz
    have hmin : 0 ≤ min a (c * v z.1) :=
      le_min ha (mul_nonneg hc (hvnonneg z.1 (subset_closure hzU.1)))
    change (0 : EReal) ≤ ((min a (c * v z.1) : ℝ) : EReal)
    exact_mod_cast hmin
  · intro z hz
    change (a : EReal) ≤ ((min a (c * v z.1) : ℝ) : EReal)
    rw [min_eq_left (hdom z hz)]
  · intro x hx t
    change ((min a (c * v x) : ℝ) : EReal) = 0
    have hzero : min a (c * v x) = 0 := by
      rw [hvboundary x hx]
      simp [min_eq_right ha]
    exact_mod_cast hzero

end PParabolic.Elliptic.Internal
