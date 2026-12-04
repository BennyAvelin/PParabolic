/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison
public import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
public import PParabolic.Supersolutions.Majorants
public import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
public import PParabolic.Regularity.Continuity.LocalSourceBounds
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter
open Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Comparison

/-- The triangle inequality for the absolute value on real numbers. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.abs_add_bound (x y : ℝ) : |x+y| ≤ |x|+|y| := by
  apply abs_le.mpr
  constructor <;> linarith [neg_abs_le x, le_abs_self x, neg_abs_le y, le_abs_self y]

/-- A continuous real function is bounded in absolute value on a compact set. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.continuousOn_abs_bound {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) (f : α → ℝ) (hf : ContinuousOn f K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, |f x| ≤ C := by
  have hBdd : BddAbove ((fun x => |f x|) '' K) := hK.bddAbove_image hf.abs
  rcases hBdd with ⟨C, hC⟩
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro x hx
  exact (hC ⟨x, hx, rfl⟩).trans (le_max_right 0 C)

/-- Uniform convergence to a continuous function on a compact set bounds the
whole sequence, including its finite initial segment. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.continuous_uniform_limit_sequence_abs_bound {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) (u : ℕ → α → ℝ) (v : α → ℝ)
    (huC : ∀ j, ContinuousOn (u j) K) (hvC : ContinuousOn v K)
    (hlim : TendstoUniformlyOn u v atTop K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j x, x ∈ K → |u j x| ≤ C := by
  classical
  obtain ⟨Cv, hCv0, hCv⟩ := PParabolic.Dirichlet.Internal.Comparison.continuousOn_abs_bound hK v hvC
  let Bseq : ℕ → ℝ := fun j => Classical.choose (hK.bddAbove_image (huC j).abs)
  have hBseq (j : ℕ) (x : α) (hx : x ∈ K) : |u j x| ≤ Bseq j := by
    have hspec := Classical.choose_spec (hK.bddAbove_image (huC j).abs)
    exact hspec ⟨x, hx, rfl⟩
  have hnear0 : ∀ᶠ j : ℕ in atTop, ∀ x ∈ K, |u j x-v x| < 1 := by
    have hnear := (Metric.tendstoUniformlyOn_iff.mp hlim) 1 zero_lt_one
    filter_upwards [hnear] with j hj
    intro x hx
    simpa only [Real.dist_eq, abs_sub_comm] using hj x hx
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hnear0
  let Nfin : ℕ := N+1
  have hNfin : (Finset.range Nfin).Nonempty := by
    refine ⟨0, ?_⟩
    simp [Nfin]
  let Cfin : ℝ := (Finset.range Nfin).sup' hNfin (fun j => max 0 (Bseq j))
  have hzeroMem : (0:ℕ) ∈ Finset.range Nfin := by simp [Nfin]
  have hCfinNonneg : 0 ≤ Cfin := by
    have h := Finset.le_sup' (fun j => max 0 (Bseq j)) hzeroMem
    exact (le_max_left 0 (Bseq 0)).trans h
  have hCfinBound (j : ℕ) (hj : j < Nfin) : Bseq j ≤ Cfin := by
    have h := Finset.le_sup' (fun k => max 0 (Bseq k))
      (Finset.mem_range.mpr hj)
    exact (le_max_right 0 (Bseq j)).trans h
  refine ⟨max Cfin (Cv+1), le_max_of_le_right (by linarith), ?_⟩
  intro j x hx
  by_cases hj : j < Nfin
  · exact (hBseq j x hx).trans ((hCfinBound j hj).trans (le_max_left _ _))
  · have hNj : N ≤ j := le_trans (Nat.le_succ N) (Nat.le_of_not_lt hj)
    have hclose := hN j hNj x hx
    have hrepr : u j x = (u j x-v x)+v x := by ring
    calc
      |u j x| = |(u j x-v x)+v x| := by rw [← hrepr]
      _ ≤ |u j x-v x|+|v x| := PParabolic.Dirichlet.Internal.Comparison.abs_add_bound _ _
      _ ≤ 1+Cv := add_le_add (le_of_lt hclose) (hCv x hx)
      _ = Cv+1 := by ring
      _ ≤ max Cfin (Cv+1) := le_max_right _ _

/-- The maximum of two bounded real values has the corresponding bound. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.abs_max_of_abs_bounds (x y A B : ℝ)
    (hx : |x| ≤ A) (hy : |y| ≤ B) : |max x y| ≤ max A B := by
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  apply abs_le.mpr
  constructor
  · calc
      -max A B ≤ -A := neg_le_neg (le_max_left A B)
      _ ≤ x := hx'.1
      _ ≤ max x y := le_max_left x y
  · exact max_le
      (le_trans hx'.2 (le_max_left A B))
      (le_trans hy'.2 (le_max_right A B))

/-- The real maximum is 1-Lipschitz in either argument. -/
private theorem abs_max_of_abs_bounds_right (x y z : ℝ) :
    dist (max x y) (max x z) ≤ dist y z := by
  rw [Real.dist_eq, Real.dist_eq]
  have hyz : y ≤ z+|y-z| := by linarith [le_abs_self (y-z)]
  have hzy : z ≤ y+|y-z| := by
    have h := le_abs_self (z-y)
    rw [abs_sub_comm] at h
    linarith
  have h₁ : max x y ≤ max x z+|y-z| := by
    apply max_le
    · linarith [le_max_left x z, abs_nonneg (y-z)]
    · linarith [le_max_right x z, hyz]
  have h₂ : max x z ≤ max x y+|y-z| := by
    apply max_le
    · linarith [le_max_left x y, abs_nonneg (y-z)]
    · linarith [le_max_right x y, hzy]
  apply abs_le.mpr
  constructor <;> linarith

/-- A uniform limit of weak subsolutions that are uniformly bounded on `K` is a
weak subsolution on the cylinder, assuming `hsub`, `hbound`, and `hlim`. -/
private theorem bounded_uniform_subsolution_limit_on_cylinder {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b : ℝ)
    (K : Set (PParabolic.Space n × ℝ)) (hUK : PParabolic.spaceTimeCylinder D a b ⊆ K)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ) (v : PParabolic.Space n × ℝ → ℝ)
    (hsub : ∀ j, PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) (u j))
    (hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ j z, z ∈ K → |u j z| ≤ M)
    (hlim : TendstoUniformlyOn u v atTop K) :
    PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) v := by
  classical
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D a b
  have hU : IsOpen U := by
    dsimp [U, PParabolic.spaceTimeCylinder]
    exact hD.prod isOpen_Ioo
  obtain ⟨M, hM0, hM⟩ := hbound
  let w : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => M-u j z
  let wlim : PParabolic.Space n × ℝ → ℝ := fun z => M-v z
  have hshift (j : ℕ) :
      PParabolic.IsWeakSubsolution p U (fun z => u j z-M) := by
    simpa only [sub_eq_add_neg] using
      PParabolic.Supersolutions.Comparison.subsolution_add_const_on_cylinder (hsub j) (-M)
  have hneg (j : ℕ) :
      PParabolic.IsWeakSubsolution p U (fun z => -w j z) := by
    apply (PParabolic.IsWeakSubsolution.Internal.congr_source (hu := (hshift j)) hU)
    intro z hz
    simp [w]
  have hsuper (j : ℕ) : PParabolic.IsWeakSupersolution p U (w j) := by
    apply (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p U (w j)).mpr
    exact hneg j
  have hb (j : ℕ) : ∀ᵐ z ∂volume.restrict U, 0 ≤ w j z ∧ w j z ≤ 2*M := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    have hzK := hUK hz
    have hval := abs_le.mp (hM j z hzK)
    constructor <;> dsimp [w] <;> linarith
  have hpoint (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      Tendsto (fun j => w j z) atTop (𝓝 (wlim z)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hclose := (Metric.tendstoUniformlyOn_iff.mp hlim) ε hε
    filter_upwards [hclose] with j hj
    have hd := hj z (hUK hz)
    have hdist : dist (w j z) (wlim z) = dist (v z) (u j z) := by
      simp [w, wlim, Real.dist_eq]
      ring_nf
    rw [hdist]
    exact hd
  have hpointAE : ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun j => w j z) atTop (𝓝 (wlim z)) := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact hpoint z hz
  obtain ⟨H, hH, _hrest⟩ := PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source
    hn p U hU (2*M) w (fun j => Classical.choose (PParabolic.Equation.Internal.Comparison.openSupersolution_exists_raw (hsuper j)))
    wlim (fun j => Classical.choose_spec
      (PParabolic.Equation.Internal.Comparison.openSupersolution_exists_raw (hsuper j))) hb hpointAE
  have hweak : PParabolic.IsWeakSupersolution p U wlim := (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hH))
  have hminus : PParabolic.IsWeakSubsolution p U (fun z => -wlim z) :=
    (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p U wlim).mp hweak
  have hback : PParabolic.IsWeakSubsolution p U (fun z => -wlim z+M) :=
    PParabolic.Supersolutions.Comparison.subsolution_add_const_on_cylinder hminus M
  apply (PParabolic.IsWeakSubsolution.Internal.congr_source (hu := hback) hU)
  intro z hz
  simp [wlim]

/-- The source paste, including the specified terminal-slice branch. -/
@[expose] def _root_.PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste {n : ℕ} (lo hi : PParabolic.Space n) (a b : ℝ)
    (v q : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) : ℝ :=
  @ite ℝ (z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧ z.2 ∈ Ioc a b)
    (Classical.propDecidable _) (max (v z) (q z)) (v z)

/-- The original boundary data and Dirichlet family produce the actual pasted
subsolutions. Their bound and uniform limit are derived on the closed cylinder. -/
private theorem poisson_modification_pasted_family {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (_hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (_hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (_hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (_hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b : ℝ) (hab : a < b) (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i)
    (hsub : PParabolic.Analysis.Comparison.spatialBox lo hi ⊆ D) (v : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v)
    (q : PParabolic.Space n × ℝ → ℝ)
    (hqC : ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b))
    (hqbd : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, q z = v z)
    (F : ℕ → PParabolic.Space n × ℝ → ℝ) (qj : ℕ → PParabolic.Space n × ℝ → ℝ)
    (Gqj : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hqjC : ∀ j, ContinuousOn (qj j) (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b))
    (hqj : ∀ j, PParabolic.IsWeakSolution p
      (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) (qj j))
    (hqjE : ∀ j, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Analysis.Comparison.spatialBox lo hi) a b (qj j) (Gqj j))
    (hFle : ∀ j z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b → F j z ≤ v z)
    (hqjF : ∀ j z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b → qj j z = F j z)
    (hqjlim : TendstoUniformlyOn qj q atTop
      (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b)) :
    let U := D ×ˢ Ioo a b
    let K := closure D ×ˢ Icc a b
    (∀ j, ContinuousOn (PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v (qj j)) K ∧
      PParabolic.IsWeakSubsolution p U (PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v (qj j))) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ j z, z ∈ K → |PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v (qj j) z| ≤ M) ∧
    TendstoUniformlyOn (fun j z => PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v (qj j) z)
      (PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v q) atTop K ∧
    ContinuousOn (PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v q) K ∧
    (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
      PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v q z = v z) := by
  classical
  dsimp only
  let E := PParabolic.Analysis.Comparison.spatialBox lo hi
  let U := D ×ˢ Ioo a b
  let K := closure D ×ˢ Icc a b
  let Kq := closure E ×ˢ Icc a b
  let Pj : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v (qj j) z
  let Pv : PParabolic.Space n × ℝ → ℝ := fun z => PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v q z
  have hK : IsCompact K := hDb.isCompact_closure.prod isCompact_Icc
  have hKq : IsCompact Kq := (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).prod isCompact_Icc
  have hKqK : Kq ⊆ K := Set.prod_mono (closure_mono hsub) subset_rfl
  have hvCq : ContinuousOn v Kq := hvC.mono hKqK
  have hEopen : IsOpen E := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hEbound : Bornology.IsBounded E :=
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure
  have hPaste (j : ℕ) :
      ContinuousOn (Pj j) K ∧ PParabolic.IsWeakSubsolution p U (Pj j) ∧
        ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), Pj j z = v z := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Weak.continuous_weak_subsolution_box_paste p D hD a b hab
      lo hi hbox hsub v (qj j) (Gqj j) hvC (hqjC j) hv (hqj j) (hqjE j)
      (fun z hz => by rw [hqjF j z hz]; exact hFle j z hz)
    simpa [E, U, K, Pj, PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste] using h
  have hPvGeom : ContinuousOn Pv K ∧
      (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), Pv z = v z) := by
    have hbd : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, q z ≤ v z :=
      fun z hz => (hqbd z hz).le
    have h := PParabolic.Equation.Internal.LocalEnergy.Weak.continuous_box_max_paste_geometry D hD a b lo hi hsub
      v q hvC hqC hbd
    simpa [E, K, Pv, PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste] using h
  have hqjBound := PParabolic.Dirichlet.Internal.Comparison.continuous_uniform_limit_sequence_abs_bound hKq qj q hqjC hqC hqjlim
  obtain ⟨Mq, hMq0, hMq⟩ := hqjBound
  obtain ⟨Mv, hMv0, hMv⟩ := PParabolic.Dirichlet.Internal.Comparison.continuousOn_abs_bound hK v hvC
  let M := max Mv Mq
  have hM0 : 0 ≤ M := le_max_of_le_left hMv0
  have hPbound (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ K) : |Pj j z| ≤ M := by
    by_cases hactive : z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧ a < z.2 ∧ z.2 ≤ b
    · have hzq : z ∈ Kq :=
        ⟨subset_closure hactive.1, hactive.2.1.le, hactive.2.2⟩
      simp [Pj, PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste, hactive]
      simpa only [M] using PParabolic.Dirichlet.Internal.Comparison.abs_max_of_abs_bounds (v z) (qj j z) Mv Mq
        (hMv z hz) (hMq j z hzq)
    · simp [Pj, PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste, hactive]
      simpa only [M] using (hMv z hz).trans (le_max_left Mv Mq)
  have hUniform : TendstoUniformlyOn Pj Pv atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hclose := (Metric.tendstoUniformlyOn_iff.mp hqjlim) ε hε
    filter_upwards [hclose] with j hj
    intro z hz
    by_cases hactive : z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧ a < z.2 ∧ z.2 ≤ b
    · have hzq : z ∈ Kq :=
        ⟨subset_closure hactive.1, hactive.2.1.le, hactive.2.2⟩
      have hmax :
          dist (max (v z) (q z)) (max (v z) (qj j z)) ≤ dist (q z) (qj j z) :=
        abs_max_of_abs_bounds_right (v z) (q z) (qj j z)
      have hpoint := hj z hzq
      simpa [Pv, Pj, PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste, hactive] using lt_of_le_of_lt hmax hpoint
    · simpa [Pv, Pj, PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste, hactive, dist_self] using (show 0 < ε from hε)
  refine ⟨fun j => ⟨(hPaste j).1, (hPaste j).2.1⟩,
    ⟨M, hM0, hPbound⟩, hUniform, hPvGeom.1, hPvGeom.2⟩

/-- Original-data assembly of the pasted Poisson modification paragraph. The
solution is compared with the original subsolution, the actual pasted family
is bounded and converges uniformly, and its limit is passed through the
bounded subsolution stability theorem. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.poisson_modification_full_original_data {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b : ℝ) (hab : a < b) (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i)
    (hsubbox : PParabolic.Analysis.Comparison.spatialBox lo hi ⊆ D) (v : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v)
    (q : PParabolic.Space n × ℝ → ℝ)
    (hqC : ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b))
    (hq : PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) q)
    (hqbd : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, q z = v z)
    (F : ℕ → PParabolic.Space n × ℝ → ℝ) (qj : ℕ → PParabolic.Space n × ℝ → ℝ)
    (Gqj : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hqjC : ∀ j, ContinuousOn (qj j) (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b))
    (hqj : ∀ j, PParabolic.IsWeakSolution p
      (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) (qj j))
    (hqjE : ∀ j, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Analysis.Comparison.spatialBox lo hi) a b (qj j) (Gqj j))
    (hFle : ∀ j z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b → F j z ≤ v z)
    (hqjF : ∀ j z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b → qj j z = F j z)
    (hqjlim : TendstoUniformlyOn qj q atTop
      (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b)) :
    (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b, v z ≤ q z) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ j z, z ∈ closure D ×ˢ Icc a b →
      |PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v (qj j) z| ≤ M) ∧
    TendstoUniformlyOn (fun j z => PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v (qj j) z)
      (PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v q) atTop (closure D ×ˢ Icc a b) ∧
    (∀ j, ContinuousOn (PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v (qj j))
        (closure D ×ˢ Icc a b) ∧
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b)
        (PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v (qj j))) ∧
    ContinuousOn (PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v q) (closure D ×ˢ Icc a b) ∧
    PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b)
      (PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v q) ∧
    (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
      PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v q z = v z) ∧
    (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioc a b,
      PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v q z = q z) ∧
    (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox lo hi), q (x,b) = v (x,b)) := by
  classical
  let E := PParabolic.Analysis.Comparison.spatialBox lo hi
  let K := closure D ×ˢ Icc a b
  let Pv : PParabolic.Space n × ℝ → ℝ := PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v q
  have hvCq : ContinuousOn v (closure E ×ˢ Icc a b) :=
    hvC.mono (Set.prod_mono (closure_mono hsubbox) subset_rfl)
  have hvE : PParabolic.IsWeakSubsolution p (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) v := by
    apply (PParabolic.IsWeakSubsolution.Internal.mono_source (hu := hv))
    rintro z ⟨hz, ht⟩
    exact ⟨hsubbox hz, ht⟩
  have hqge : ∀ z ∈ closure E ×ˢ Icc a b, v z ≤ q z :=
    PParabolic.Supersolutions.Internal.Comparison.subsolution_le_box_replacement hn p hp hp2 lo hi hbox a b hab
      v q hvCq hqC hvE hq (fun z hz => (hqbd z hz).symm)
  have hFamily := Wiener.Comparison.poisson_modification_pasted_family hn p hp hp2 D hD hDc hDb hDl
    a b hab lo hi hbox hsubbox v hvC hv q hqC hqbd F qj Gqj hqjC hqj hqjE hFle hqjF hqjlim
  have hFamilyFacts :
      (∀ j, ContinuousOn (PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v (qj j)) K ∧
        PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b)
          (PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v (qj j))) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ j z, z ∈ K →
        |PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v (qj j) z| ≤ M) ∧
      TendstoUniformlyOn (fun j z => PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v (qj j) z)
        Pv atTop K ∧
      ContinuousOn Pv K ∧
      (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), Pv z = v z) := by
    simpa [K, Pv] using hFamily
  rcases hFamilyFacts with ⟨hpieces, hbound, hUniform, hPvC, hboundary⟩
  have hUK : PParabolic.spaceTimeCylinder D a b ⊆ K := by
    rintro z ⟨hzD, hzt⟩
    exact ⟨subset_closure hzD, hzt.1.le, hzt.2.le⟩
  have hPsub : ∀ j, PParabolic.IsWeakSubsolution p
      (PParabolic.spaceTimeCylinder D a b)
      (PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v (qj j)) :=
    fun j => (hpieces j).2
  have hlimitSub : PParabolic.IsWeakSubsolution p
      (PParabolic.spaceTimeCylinder D a b) Pv :=
    Wiener.Comparison.bounded_uniform_subsolution_limit_on_cylinder hn p D hD a b K hUK
      (fun j z => PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v (qj j) z) Pv hPsub hbound hUniform
  have hactive : ∀ z ∈ E ×ˢ Ioc a b, Pv z = q z := by
    intro z hz
    have hzorder : v z ≤ q z := hqge z
      ⟨subset_closure hz.1, hz.2.1.le, hz.2.2⟩
    have hmem : z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧ z.2 ∈ Ioc a b := by
      simpa [E] using hz
    simp [Pv, PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste, hmem, max_eq_right hzorder]
  refine ⟨hqge, hbound, ?_, ?_, ?_, ?_, hboundary, ?_, ?_⟩
  · simpa [Pv] using hUniform
  · simpa [K] using hpieces
  · simpa [K, Pv] using hPvC
  · simpa [Pv, PParabolic.spaceTimeCylinder] using hlimitSub
  · simpa [E] using hactive
  · intro x hx
    have hcorner : (x,b) ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b := by
      change (x,b) ∈ (closure E ×ˢ {a}) ∪ (frontier E ×ˢ Icc a b)
      right
      exact ⟨hx, hab.le, le_rfl⟩
    exact hqbd (x,b) hcorner

end Wiener.Comparison
