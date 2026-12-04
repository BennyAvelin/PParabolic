/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.Trace.ProductTest
public import PParabolic.Equation.Weak.DifferenceTruncation
public import PParabolic.Equation.Weak.Density.Nonnegative
public import PParabolic.FunctionSpaces.Sobolev.Poincare.BallMeanL1
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandTimeSmoothing
public import PParabolic.Equation.Weak.AveragedResidual.Pairing
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal Topology Convolution
namespace Wiener

def _root_.PParabolic.Equation.Internal.smoothedTimeIndicator (ε : {r : ℝ // 0 < r}) (A : Set ℝ) : ℝ → ℝ :=
  PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (A.indicator (fun _ => 1))

def _root_.PParabolic.Equation.Internal.finiteSpatialTimeSmoothing {ι : Type*} [Fintype ι] {n : ℕ}
    (ε : {r : ℝ // 0 < r}) (A : ι → Set ℝ) (v : ι → PParabolic.Space n → ℝ)
    (z : PParabolic.Space n × ℝ) : ℝ :=
  ∑ i, v i z.1*PParabolic.Equation.Internal.smoothedTimeIndicator ε (A i) z.2

def _root_.PParabolic.Equation.Internal.finiteSpatialTimeProfile {ι : Type*} [Fintype ι] {n : ℕ}
    (A : ι → Set ℝ) (v : ι → PParabolic.Space n → ℝ) (z : PParabolic.Space n × ℝ) : ℝ :=
  ∑ i, v i z.1*(A i).indicator (fun _ => 1) z.2

theorem _root_.PParabolic.Equation.Internal.integrable_timeIndicator_of_subset {A : Set ℝ} (hA : MeasurableSet A)
    {a c : ℝ} (hs : A ⊆ Icc a c) : Integrable (A.indicator (fun _ => (1 : ℝ))) volume := by
  apply (integrable_indicator_iff hA).mpr
  exact integrableOn_const ((measure_mono hs).trans_lt isCompact_Icc.measure_lt_top).ne

private theorem contDiff_smoothedTimeIndicator (ε : {r : ℝ // 0 < r})
    {A : Set ℝ} (hA : MeasurableSet A) {a c : ℝ} (hs : A ⊆ Icc a c) :
    ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Equation.Internal.smoothedTimeIndicator ε A) :=
  PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeSmoothing ε (PParabolic.Equation.Internal.integrable_timeIndicator_of_subset hA hs).locallyIntegrable

private theorem smoothedTimeIndicator_nonneg (ε : {r : ℝ // 0 < r}) (A : Set ℝ) (t : ℝ) :
    0 ≤ PParabolic.Equation.Internal.smoothedTimeIndicator ε A t := by
  apply integral_nonneg
  intro s
  change 0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s*(A.indicator (fun _ => 1) (t-s))
  exact mul_nonneg (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg ε s) (indicator_nonneg (fun _ _ => zero_le_one) _)

private theorem tsupport_smoothedTimeIndicator_subset (ε : {r : ℝ // 0 < r})
    {A : Set ℝ} {a c : ℝ} (hs : A ⊆ Icc a c) :
    tsupport (PParabolic.Equation.Internal.smoothedTimeIndicator ε A) ⊆ Icc (a-ε.val) (c+ε.val) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra htn
  apply ht
  apply integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro s
  change PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s*(A.indicator (fun _ => 1) (t-s)) = 0
  by_cases hk : PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s = 0
  · rw [hk,zero_mul]
  · have hsr : -ε.val < s ∧ s < ε.val := by
      exact congrArg (fun B : Set ℝ => s ∈ B) (PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel ε) |>.mp hk
    have htA : t-s ∉ A := by
      intro hmem
      have hm := hs hmem
      apply htn
      constructor <;> linarith only [hm.1,hm.2,hsr.1,hsr.2]
    rw [indicator_of_notMem htA,mul_zero]

private theorem sum_smoothedTimeIndicator_le_one {ι : Type*} [Fintype ι]
    (ε : {r : ℝ // 0 < r}) (A : ι → Set ℝ)
    (hA : ∀ i, MeasurableSet (A i)) {a c : ℝ} (hs : ∀ i, A i ⊆ Icc a c)
    (hpart : ∀ t, (∑ i, (A i).indicator (fun _ => (1 : ℝ)) t) ≤ 1) (t : ℝ) :
    (∑ i, PParabolic.Equation.Internal.smoothedTimeIndicator ε (A i) t) ≤ 1 := by
  have hI (i : ι) : Integrable (fun s : ℝ =>
      PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s*(A i).indicator (fun _ => 1) (t-s)) volume :=
    (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε).convolutionExists_left (lsmul ℝ ℝ)
      (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε).continuous
      (PParabolic.Equation.Internal.integrable_timeIndicator_of_subset (hA i) (hs i)).locallyIntegrable t
  have he : (∑ i, PParabolic.Equation.Internal.smoothedTimeIndicator ε (A i) t) =
      ∫ s : ℝ, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s*(∑ i, (A i).indicator (fun _ => 1) (t-s)) := by
    simp only [PParabolic.Equation.Internal.smoothedTimeIndicator,PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing_eq_integral,smul_eq_mul]
    rw [← integral_finsetSum _ (fun i _ => hI i)]
    congr 1
    funext s
    exact (Finset.mul_sum _ _ _).symm
  rw [he]
  calc
    _ ≤ ∫ s : ℝ, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s := by
      apply integral_mono (by simpa only [Finset.mul_sum] using integrable_finsetSum _ (fun i _ => hI i))
        (PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeKernel ε)
      intro s
      exact mul_le_of_le_one_right (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg ε s) (hpart (t-s))
    _ = 1 := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel ε

theorem _root_.PParabolic.Equation.Internal.contDiff_finiteSpatialTimeSmoothing {ι : Type*} [Fintype ι] {n : ℕ}
    (ε : {r : ℝ // 0 < r}) (A : ι → Set ℝ) (v : ι → PParabolic.Space n → ℝ)
    (hA : ∀ i, MeasurableSet (A i)) {a c : ℝ} (hs : ∀ i, A i ⊆ Icc a c)
    (hv : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (v i)) :
    ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Equation.Internal.finiteSpatialTimeSmoothing ε A v) :=
  ContDiff.sum fun i _ => PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest
    (hv i) (Wiener.contDiff_smoothedTimeIndicator ε (hA i) (hs i))

theorem _root_.PParabolic.Equation.Internal.tsupport_finiteSpatialTimeSmoothing_subset {ι : Type*} [Fintype ι] {n : ℕ}
    (ε : {r : ℝ // 0 < r}) (A : ι → Set ℝ) (v : ι → PParabolic.Space n → ℝ)
    {a c : ℝ} (hs : ∀ i, A i ⊆ Icc a c) {K : Set (PParabolic.Space n)} (hK : IsClosed K)
    (hv : ∀ i, tsupport (v i) ⊆ K) :
    tsupport (PParabolic.Equation.Internal.finiteSpatialTimeSmoothing ε A v) ⊆ K ×ˢ Icc (a-ε.val) (c+ε.val) := by
  apply closure_minimal _ (hK.prod isClosed_Icc)
  intro z hz
  by_contra hn
  apply hz
  apply Finset.sum_eq_zero
  intro i _hi
  by_cases hx : z.1 ∈ K
  · have ht : z.2 ∉ Icc (a-ε.val) (c+ε.val) := fun ht => hn ⟨hx,ht⟩
    have ht' : z.2 ∉ tsupport (PParabolic.Equation.Internal.smoothedTimeIndicator ε (A i)) :=
      fun hmem => ht (Wiener.tsupport_smoothedTimeIndicator_subset ε (hs i) hmem)
    rw [image_eq_zero_of_notMem_tsupport ht',mul_zero]
  · have hx' : z.1 ∉ tsupport (v i) := fun hmem => hx (hv i hmem)
    rw [image_eq_zero_of_notMem_tsupport hx',zero_mul]

theorem _root_.PParabolic.Equation.Internal.abs_finiteSpatialTimeSmoothing_le {ι : Type*} [Fintype ι] {n : ℕ}
    (ε : {r : ℝ // 0 < r}) (A : ι → Set ℝ) (v : ι → PParabolic.Space n → ℝ)
    (hA : ∀ i, MeasurableSet (A i)) {a c : ℝ} (hs : ∀ i, A i ⊆ Icc a c)
    (hpart : ∀ t, (∑ i, (A i).indicator (fun _ => (1 : ℝ)) t) ≤ 1)
    {M : ℝ} (hM : 0 ≤ M) (hv : ∀ i x, |v i x| ≤ M) (z : PParabolic.Space n × ℝ) :
    |PParabolic.Equation.Internal.finiteSpatialTimeSmoothing ε A v z| ≤ M := by
  change |∑ i, v i z.1*PParabolic.Equation.Internal.smoothedTimeIndicator ε (A i) z.2| ≤ M
  calc
    _ ≤ ∑ i, |v i z.1*PParabolic.Equation.Internal.smoothedTimeIndicator ε (A i) z.2| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |v i z.1| *PParabolic.Equation.Internal.smoothedTimeIndicator ε (A i) z.2 := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [abs_mul,abs_of_nonneg (Wiener.smoothedTimeIndicator_nonneg ε (A i) z.2)]
    _ ≤ ∑ i, M*PParabolic.Equation.Internal.smoothedTimeIndicator ε (A i) z.2 := by
      apply Finset.sum_le_sum
      intro i _hi
      exact mul_le_mul_of_nonneg_right (hv i z.1) (Wiener.smoothedTimeIndicator_nonneg ε (A i) z.2)
    _ = M*(∑ i, PParabolic.Equation.Internal.smoothedTimeIndicator ε (A i) z.2) := (Finset.mul_sum _ _ _).symm
    _ ≤ M*1 := mul_le_mul_of_nonneg_left (Wiener.sum_smoothedTimeIndicator_le_one ε A hA hs hpart z.2) hM
    _ = M := mul_one M

theorem _root_.PParabolic.Equation.Internal.finiteSpatialTimeSmoothing_nonneg {ι : Type*} [Fintype ι] {n : ℕ}
    (ε : {r : ℝ // 0 < r}) (A : ι → Set ℝ) (v : ι → PParabolic.Space n → ℝ)
    (hv : ∀ i x, 0 ≤ v i x) (z : PParabolic.Space n × ℝ) :
    0 ≤ PParabolic.Equation.Internal.finiteSpatialTimeSmoothing ε A v z :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hv i z.1) (Wiener.smoothedTimeIndicator_nonneg ε (A i) z.2)

theorem _root_.PParabolic.Equation.Internal.hasCompactSupport_finiteSpatialTimeSmoothing {ι : Type*} [Fintype ι] {n : ℕ}
    (ε : {r : ℝ // 0 < r}) (A : ι → Set ℝ) (v : ι → PParabolic.Space n → ℝ)
    {a c : ℝ} (hs : ∀ i, A i ⊆ Icc a c) {K : Set (PParabolic.Space n)} (hK : IsCompact K)
    (hv : ∀ i, tsupport (v i) ⊆ K) :
    HasCompactSupport (PParabolic.Equation.Internal.finiteSpatialTimeSmoothing ε A v) :=
  (hK.prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport _)
    (PParabolic.Equation.Internal.tsupport_finiteSpatialTimeSmoothing_subset ε A v hs hK.isClosed hv)

theorem _root_.PParabolic.Equation.Internal.sum_timeIndicators_le_one_of_pairwise_disjoint {ι : Type*} [Fintype ι]
    (A : ι → Set ℝ) (hdisj : Pairwise (fun i j => Disjoint (A i) (A j))) (t : ℝ) :
    (∑ i, (A i).indicator (fun _ => (1 : ℝ)) t) ≤ 1 := by
  classical
  by_cases hex : ∃ i, t ∈ A i
  · obtain ⟨i,hi⟩ := hex
    have he : (∑ j, (A j).indicator (fun _ => (1 : ℝ)) t) = (A i).indicator (fun _ => 1) t := by
      apply Finset.sum_eq_single i
      · intro j _hj hji
        have hn : t ∉ A j := fun hj => Set.disjoint_left.mp (hdisj hji) hj hi
        exact indicator_of_notMem hn _
      · intro hn
        exact (hn (Finset.mem_univ i)).elim
    rw [he,indicator_of_mem hi]
  · have he : (∑ i, (A i).indicator (fun _ => (1 : ℝ)) t) = 0 := by
      apply Finset.sum_eq_zero
      intro i _hi
      exact indicator_of_notMem (fun hi => hex ⟨i,hi⟩) _
    rw [he]
    exact zero_le_one

private theorem time_convolution_finiteSpatialTimeProfile {ι : Type*} [Fintype ι] {n : ℕ}
    (A : ι → Set ℝ) (v : ι → PParabolic.Space n → ℝ)
    (hA : ∀ i, MeasurableSet (A i)) {a c : ℝ} (hs : ∀ i, A i ⊆ Icc a c)
    {κ : ℝ → ℝ} (hc : Continuous κ) (hcc : HasCompactSupport κ) (z : PParabolic.Space n × ℝ) :
    (∫ s : ℝ, κ s*PParabolic.Equation.Internal.finiteSpatialTimeProfile A v (z.1,z.2-s)) =
      ∑ i, v i z.1*(∫ s : ℝ, κ s*(A i).indicator (fun _ => 1) (z.2-s)) := by
  have hI (i : ι) : Integrable (fun s : ℝ => κ s*(A i).indicator (fun _ => 1) (z.2-s)) volume :=
    hcc.convolutionExists_left (lsmul ℝ ℝ) hc
      (PParabolic.Equation.Internal.integrable_timeIndicator_of_subset (hA i) (hs i)).locallyIntegrable z.2
  have hIv (i : ι) : Integrable (fun s : ℝ => κ s*(v i z.1*(A i).indicator (fun _ => 1) (z.2-s))) volume := by
    convert (hI i).const_mul (v i z.1) using 1
    funext s
    ring
  simp only [PParabolic.Equation.Internal.finiteSpatialTimeProfile,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hIv i)]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [← integral_const_mul]
  congr 1
  funext s
  ring

theorem _root_.PParabolic.Equation.Internal.finiteSpatialTimeSmoothing_eq_time_convolution {ι : Type*} [Fintype ι] {n : ℕ}
    (ε : {r : ℝ // 0 < r}) (A : ι → Set ℝ) (v : ι → PParabolic.Space n → ℝ)
    (hA : ∀ i, MeasurableSet (A i)) {a c : ℝ} (hs : ∀ i, A i ⊆ Icc a c)
    (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.Internal.finiteSpatialTimeSmoothing ε A v z =
      ∫ s : ℝ, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s*PParabolic.Equation.Internal.finiteSpatialTimeProfile A v (z.1,z.2-s) := by
  rw [Wiener.time_convolution_finiteSpatialTimeProfile A v hA hs
    (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε).continuous (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε)]
  rfl

theorem _root_.PParabolic.Equation.Internal.finiteSpatialTimeSmoothing_timeDerivative {ι : Type*} [Fintype ι] {n : ℕ}
    (ε : {r : ℝ // 0 < r}) (A : ι → Set ℝ) (v : ι → PParabolic.Space n → ℝ)
    (hA : ∀ i, MeasurableSet (A i)) {a c : ℝ} (hs : ∀ i, A i ⊆ Icc a c)
    (hv : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (v i)) (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.finiteSpatialTimeSmoothing ε A v) z =
      ∫ s : ℝ, deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) s*PParabolic.Equation.Internal.finiteSpatialTimeProfile A v (z.1,z.2-s) := by
  let w : ι → PParabolic.Space n × ℝ → ℝ := fun i =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (v i) (PParabolic.Equation.Internal.smoothedTimeIndicator ε (A i))
  have hw (i : ι) : ContDiff ℝ (⊤ : ℕ∞) (w i) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest (hv i) (Wiener.contDiff_smoothedTimeIndicator ε (hA i) (hs i))
  have hd (i : ι) : deriv (PParabolic.Equation.Internal.smoothedTimeIndicator ε (A i)) z.2 =
      ∫ s : ℝ, deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) s*(A i).indicator (fun _ => 1) (z.2-s) :=
    (PParabolic.FunctionSpaces.Internal.Evolution.hasDerivAt_timeSmoothing ε
      (PParabolic.Equation.Internal.integrable_timeIndicator_of_subset (hA i) (hs i)).locallyIntegrable z.2).deriv
  change fderiv ℝ (fun y => ∑ i, w i y) z (0,1) = _
  rw [fderiv_fun_sum (fun i _ => ((hw i).differentiable (by norm_num)).differentiableAt)]
  change (ContinuousLinearMap.apply ℝ ℝ (0,1)) (∑ i, fderiv ℝ (w i) z) = _
  rw [map_sum,Wiener.time_convolution_finiteSpatialTimeProfile A v hA hs
    ((PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε).continuous_deriv (by norm_num))
    (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε).deriv]
  apply Finset.sum_congr rfl
  intro i _hi
  change PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (w i) z = _
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative (hv i)
    (Wiener.contDiff_smoothedTimeIndicator ε (hA i) (hs i)),hd]

theorem _root_.PParabolic.Equation.Internal.finiteSpatialTimeSmoothing_spatialDerivative {ι : Type*} [Fintype ι] {n : ℕ}
    (ε : {r : ℝ // 0 < r}) (A : ι → Set ℝ) (v : ι → PParabolic.Space n → ℝ)
    (hA : ∀ i, MeasurableSet (A i)) {a c : ℝ} (hs : ∀ i, A i ⊆ Icc a c)
    (hv : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (v i)) (z : PParabolic.Space n × ℝ) (j : Fin n) :
    fderiv ℝ (PParabolic.Equation.Internal.finiteSpatialTimeSmoothing ε A v) z (PParabolic.FunctionSpaces.Internal.basisVec j,0) =
      ∫ s : ℝ, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s *
        PParabolic.Equation.Internal.finiteSpatialTimeProfile A (fun i x => fderiv ℝ (v i) x (PParabolic.FunctionSpaces.Internal.basisVec j)) (z.1,z.2-s) := by
  let w : ι → PParabolic.Space n × ℝ → ℝ := fun i =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (v i) (PParabolic.Equation.Internal.smoothedTimeIndicator ε (A i))
  have hw (i : ι) : ContDiff ℝ (⊤ : ℕ∞) (w i) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest (hv i) (Wiener.contDiff_smoothedTimeIndicator ε (hA i) (hs i))
  change fderiv ℝ (fun y => ∑ i, w i y) z (PParabolic.FunctionSpaces.Internal.basisVec j,0) = _
  rw [fderiv_fun_sum (fun i _ => ((hw i).differentiable (by norm_num)).differentiableAt)]
  change (ContinuousLinearMap.apply ℝ ℝ (PParabolic.FunctionSpaces.Internal.basisVec j,0)) (∑ i, fderiv ℝ (w i) z) = _
  rw [map_sum,Wiener.time_convolution_finiteSpatialTimeProfile A
    (fun i x => fderiv ℝ (v i) x (PParabolic.FunctionSpaces.Internal.basisVec j)) hA hs
    (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε).continuous (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε)]
  apply Finset.sum_congr rfl
  intro i _hi
  have he := congrArg (fun u : PParabolic.HilbertVec n => u j)
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient (hv i)
      (Wiener.contDiff_smoothedTimeIndicator ε (hA i) (hs i)) z)
  change fderiv ℝ (w i) z (PParabolic.FunctionSpaces.Internal.basisVec j,0) =
    (∫ s : ℝ, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s*(A i).indicator (fun _ => 1) (z.2-s))*
      fderiv ℝ (v i) z.1 (PParabolic.FunctionSpaces.Internal.basisVec j) at he
  exact he.trans (mul_comm _ _)

end Wiener
end
