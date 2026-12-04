/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Euclidean
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergySolution
import PParabolic.Comparison.Energy.BoxUnion.OrderedLiftComparison
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.NodeDifference
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Wiener Wiener.Evolution Wiener.Replacement
open scoped ENNReal Topology

namespace Wiener.Resolutivity.Dirichlet

local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd33GraphDualNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    (inferInstance : SeminormedAddCommGroup ℝ)
    (inferInstance : NontriviallyNormedField ℝ)
    (inferInstance : NontriviallyNormedField ℝ)
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    (inferInstance : NormedSpace ℝ ℝ)
    (RingHom.id ℝ)
    (inferInstance : RingHomIsometric (RingHom.id ℝ))
    ℝ
    (inferInstance : NormedField ℝ)
    (inferInstance : NormedSpace ℝ ℝ)
    (inferInstance : SMulCommClass ℝ ℝ ℝ)

private def dd33ConstantLift {n : ℕ} {D : Set (PParabolic.Space n)} {a H : ℝ} (c : ℝ) :
    PParabolic.Existence.Replacement.SmoothLifting D a (a + H) :=
  ⟨fun _ => c, univ, isOpen_univ, subset_univ _, contDiffOn_const⟩

private noncomputable def dd33ConstantEnergySolution {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H) (c : ℝ) :
    PParabolic.BoxUnionEnergySolution p hD hDb hH (dd33ConstantLift (D := D) (a := a) (H := H) c) := by
  let w : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD := fun _ => 0
  let W : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H) := ⟨fun _ => 0, continuous_const⟩
  let d : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → StrongDual ℝ (PParabolic.MixedGraph p hD) := fun _ => 0
  have hgrad : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p (dd33ConstantLift (D := D) (a := a) (H := H) c)
        w t x = 0 := by
    intro t
    have hgraph : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (w t) x = 0 := by
      have hLp : ((0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
          PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] 0 :=
        Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)
      filter_upwards [hLp] with x hx
      simpa [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient, w] using hx
    have hspatial : ∀ x : PParabolic.Space n,
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient (dd33ConstantLift (D := D) (a := a) (H := H) c)
          x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = 0 := by
      intro x
      apply PiLp.ext
      intro i
      simp [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient, dd33ConstantLift]
    filter_upwards [hgraph] with x hx
    change PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (w t) x +
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient (dd33ConstantLift (D := D) (a := a) (H := H) c)
        x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = 0
    rw [hx, hspatial x]
    simp
  have htime : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), ∀ x : PParabolic.Space n,
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative (dd33ConstantLift (D := D) (a := a) (H := H) c)
        x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = 0 := by
    intro t x
    simp [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative, dd33ConstantLift]
  refine {
    correction := w
    path := W
    derivative := d
    correctionMemLp := by
      change MemLp (0 : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H))
      exact MemLp.zero
    derivativeMemLp := by
      change MemLp (fun _ : PParabolic.FunctionSpaces.Evolution.Time a (a + H) => (0 : StrongDual ℝ (PParabolic.MixedGraph p hD)))
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H))
      exact MemLp.of_bound aestronglyMeasurable_const 0
        (Eventually.of_forall fun _ => by simp)
    pathRep := by
      filter_upwards [] with t
      change PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (0 : PParabolic.MixedGraph p hD) = (0 : PParabolic.FunctionSpaces.ValueLp D)
      simp
    pathDerivative := by
      refine ⟨?_⟩
      intro v φ hφ hcφ hts
      simp [W, d, PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.FunctionSpaces.Evolution.Time.toClosed]
    weakEquation := by
      refine ⟨?_, ?_, ?_⟩
      · change MemLp (0 : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD) p.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H))
        exact MemLp.zero
      · change MemLp (fun _ : PParabolic.FunctionSpaces.Evolution.Time a (a + H) => (0 : StrongDual ℝ (PParabolic.MixedGraph p hD)))
          p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H))
        exact MemLp.of_bound aestronglyMeasurable_const 0
          (Eventually.of_forall fun _ => by simp)
      · intro ψ hψ
        have hflux : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
            PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p (dd33ConstantLift (D := D) (a := a) (H := H) c)
              w t (ψ t) = 0 := by
          intro t
          unfold PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing
          have hzero : (fun x => inner ℝ
              (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p
                (dd33ConstantLift (D := D) (a := a) (H := H) c) w t x))
              (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (ψ t) x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => 0 := by
            filter_upwards [hgrad t] with x hx
            simp [hx, PParabolic.Equation.Internal.pFlux_zero]
          rw [integral_congr_ae hzero]
          simp
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [d]
        · exact (integrable_const (0 : ℝ)).congr
            (Filter.Eventually.of_forall fun t => (hflux t).symm)
        · simp [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing, htime]
        · simp [d, hflux, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing, htime]
    initialZero := by
      simp [W]
  }

private theorem dd33_continuous_abs_bound {α : Type*} [TopologicalSpace α]
    {P : Set α} (hP : IsCompact P) (f : α → ℝ) (hf : ContinuousOn f P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ P, |f z| ≤ C := by
  obtain ⟨C, hC⟩ := hP.exists_bound_of_continuousOn hf.norm
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro z hz
  have hzC : |f z| ≤ C := by
    simpa only [Real.norm_eq_abs, abs_abs] using hC z hz
  calc
    |f z| ≤ C := hzC
    _ ≤ max C 0 := le_max_left _ _

private theorem dd33_lift_bound_on_compact {n : ℕ} {D : Set (PParabolic.Space n)}
    {a H : ℝ} {P : Set (PParabolic.Space n × ℝ)} (hP : IsCompact P)
    (hPsub : P ⊆ closure D ×ˢ Icc a (a + H))
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ P, |F.toFun z| ≤ C := by
  have hcont : ContinuousOn F.toFun P := F.smooth.continuousOn.mono (hPsub.trans F.contains)
  exact dd33_continuous_abs_bound hP F.toFun hcont

private theorem dd33_finite_prefix_bound {n : ℕ} {D : Set (PParabolic.Space n)}
    {a H : ℝ} {P : Set (PParabolic.Space n × ℝ)} (hP : IsCompact P)
    (hPsub : P ⊆ closure D ×ˢ Icc a (a + H))
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a + H)) :
    ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ j, j < N → ∀ z ∈ P, |(F j).toFun z| ≤ C := by
  intro N
  induction N with
  | zero =>
      refine ⟨0, le_rfl, ?_⟩
      intro j hj
      omega
  | succ N ih =>
      obtain ⟨C, hC0, hC⟩ := ih
      obtain ⟨Cnew, hCnew0, hCnew⟩ :=
        dd33_lift_bound_on_compact hP hPsub (F N)
      have hmax0 : 0 ≤ max C Cnew := hC0.trans (le_max_left C Cnew)
      refine ⟨max C Cnew, hmax0, ?_⟩
      intro j hj z hz
      by_cases hjN : j < N
      · exact (hC j hjN z hz).trans (le_max_left _ _)
      · have hjEq : j = N := by omega
        subst j
        exact (hCnew z hz).trans (le_max_right _ _)

private theorem dd33_space_norm_le_spatialLength {n : ℕ} (x : PParabolic.Space n) :
    ‖x‖ ≤ PParabolic.spatialLength x := by
  have hL : 0 ≤ PParabolic.spatialLength x := Real.sqrt_nonneg _
  have hcoord : ∀ i ∈ Finset.univ,
      ‖x i‖₊ ≤ ⟨PParabolic.spatialLength x, hL⟩ := by
    intro i hi
    apply NNReal.coe_le_coe.mp
    have hsq : (x i) ^ 2 ≤ ∑ j : Fin n, (x j) ^ 2 :=
      Finset.single_le_sum (fun j hj => sq_nonneg (x j)) (Finset.mem_univ i)
    have habs : |x i| ≤ PParabolic.spatialLength x := by
      calc
        |x i| = Real.sqrt ((x i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (∑ j : Fin n, (x j) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = PParabolic.spatialLength x := rfl
    change |x i| ≤ PParabolic.spatialLength x
    exact habs
  rw [Pi.norm_def]
  change (↑(Finset.univ.sup fun i => ‖x i‖₊) : ℝ) ≤
    ↑(⟨PParabolic.spatialLength x, hL⟩ : NNReal)
  exact NNReal.coe_le_coe.mpr (Finset.sup_le hcoord)

private theorem dd33_spacetime_dist_le_euclidean {n : ℕ}
    (y ζ : PParabolic.Space n × ℝ) :
    dist y ζ ≤ Real.sqrt
      (PParabolic.spatialLength (y.1 - ζ.1) ^ 2 + (y.2 - ζ.2) ^ 2) := by
  rw [Prod.dist_eq]
  apply max_le
  · have hL : 0 ≤ PParabolic.spatialLength (y.1 - ζ.1) := Real.sqrt_nonneg _
    calc
      dist y.1 ζ.1 = ‖y.1 - ζ.1‖ := dist_eq_norm _ _
      _ ≤ PParabolic.spatialLength (y.1 - ζ.1) := dd33_space_norm_le_spatialLength _
      _ = Real.sqrt (PParabolic.spatialLength (y.1 - ζ.1) ^ 2) := by
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hL]
      _ ≤ Real.sqrt (PParabolic.spatialLength (y.1 - ζ.1) ^ 2 + (y.2 - ζ.2) ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (y.2 - ζ.2)))
  · calc
      dist y.2 ζ.2 = |y.2 - ζ.2| := by rw [dist_eq_norm, Real.norm_eq_abs]
      _ = Real.sqrt ((y.2 - ζ.2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (PParabolic.spatialLength (y.1 - ζ.1) ^ 2 + (y.2 - ζ.2) ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_left
          (sq_nonneg (PParabolic.spatialLength (y.1 - ζ.1))))

/-- Uniform bounds and late-index boundary estimates for the energy paths and
their fixed smooth lifts. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd33_lift_boundary_bounds
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a H : ℝ} (hH : 0 < H)
    (f : PParabolic.Space n × ℝ → ℝ) (hf : ContinuousOn f
      ((closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a + H))))
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a + H))
    (hconv : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ z ∈ (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a + H)),
        |(F j).toFun z - f z| < ε)
    (S : ∀ j : ℕ, PParabolic.BoxUnionEnergySolution p hD hDb hH (F j)) :
    let P : Set (PParabolic.Space n × ℝ) :=
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a + H))
    ∃ M : ℝ, 0 < M ∧
      (∀ j : ℕ, ∀ z ∈ P, |(F j).toFun z| ≤ M) ∧
      (∀ j : ℕ, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          |(S j).path t x + (F j).toFun (x,t.val)| ≤ M) ∧
      (∀ ζ ∈ P, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∃ J : ℕ,
        (∀ y ∈ P,
          Real.sqrt (PParabolic.spatialLength (y.1 - ζ.1) ^ 2 + (y.2 - ζ.2) ^ 2) < r →
            |f y - f ζ| < ε / 2) ∧
        (∀ j : ℕ, J ≤ j → ∀ y ∈ P, |(F j).toFun y - f y| < ε / 2) ∧
        (∀ j : ℕ, J ≤ j → ∀ y ∈ P,
          Real.sqrt (PParabolic.spatialLength (y.1 - ζ.1) ^ 2 + (y.2 - ζ.2) ^ 2) < r →
            |(F j).toFun y - f ζ| < ε)) := by
  dsimp
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a + H))
  have hFront : IsCompact (frontier D) :=
    hDb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hP : IsCompact P := by
    dsimp [P]
    exact (hDb.isCompact_closure.prod isCompact_singleton).union
      (hFront.prod isCompact_Icc)
  have hPsub : P ⊆ closure D ×ˢ Icc a (a + H) := by
    intro z hz
    rcases z with ⟨x,t⟩
    change (x,t) ∈ P at hz
    rcases hz with hz | hz
    · rcases hz with ⟨hx,ht⟩
      have ht' : t = a := Set.mem_singleton_iff.mp ht
      subst t
      exact ⟨hx, ⟨le_rfl, le_add_of_nonneg_right hH.le⟩⟩
    · rcases hz with ⟨hx,ht⟩
      exact ⟨frontier_subset_closure hx, ht⟩
  obtain ⟨Cf,_hCf0,hCf⟩ := Wiener.Resolutivity.Dirichlet.dd33_continuous_abs_bound hP f hf
  have hfBound : ∀ z ∈ P, |f z| ≤ Cf := hCf
  obtain ⟨J₀,hJ₀⟩ := hconv 1 (by norm_num)
  obtain ⟨Cearly,hCearly0,hCearly⟩ := Wiener.Resolutivity.Dirichlet.dd33_finite_prefix_bound hP hPsub F J₀
  let M : ℝ := max Cearly (Cf + 1) + 1
  have hbase0 : 0 ≤ max Cearly (Cf + 1) :=
    hCearly0.trans (le_max_left Cearly (Cf + 1))
  have hMpos : 0 < M := by
    dsimp [M]
    exact add_pos_of_nonneg_of_pos hbase0 zero_lt_one
  have hMlift : ∀ j : ℕ, ∀ z ∈ P, |(F j).toFun z| ≤ M := by
    intro j z hz
    by_cases hj : j < J₀
    · exact (hCearly j hj z hz).trans (by dsimp [M]; linarith [le_max_left Cearly (Cf+1)])
    · have htail : |(F j).toFun z - f z| < 1 := hJ₀ j (by omega) z hz
      have hfz := hfBound z hz
      have htri : |(F j).toFun z| ≤ |(F j).toFun z - f z| + |f z| := by
        calc
          |(F j).toFun z| = |(F j).toFun z - 0| := by simp
          _ ≤ |(F j).toFun z - f z| + |f z - 0| := abs_sub_le _ _ _
          _ = |(F j).toFun z - f z| + |f z| := by simp
      have hlift : |(F j).toFun z| ≤ 1 + Cf := by
        calc
          |(F j).toFun z| ≤ |(F j).toFun z - f z| + |f z| := htri
          _ ≤ 1 + Cf := add_le_add htail.le hfz
      exact hlift.trans (by dsimp [M]; linarith [le_max_right Cearly (Cf+1)])
  have hsol : ∀ j : ℕ, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        |(S j).path t x + (F j).toFun (x,t.val)| ≤ M := by
    intro j t
    let Gplus : PParabolic.Existence.Replacement.SmoothLifting D a (a + H) :=
      Wiener.Resolutivity.Dirichlet.dd33ConstantLift (D := D) (a := a) (H := H) M
    let Gminus : PParabolic.Existence.Replacement.SmoothLifting D a (a + H) :=
      Wiener.Resolutivity.Dirichlet.dd33ConstantLift (D := D) (a := a) (H := H) (-M)
    let Splus : PParabolic.BoxUnionEnergySolution p hD hDb hH Gplus :=
      Wiener.Resolutivity.Dirichlet.dd33ConstantEnergySolution p hD hDb hH M
    let Sminus : PParabolic.BoxUnionEnergySolution p hD hDb hH Gminus :=
      Wiener.Resolutivity.Dirichlet.dd33ConstantEnergySolution p hD hDb hH (-M)
    have hUpB : ∀ t' : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), ∀ x ∈ frontier D,
        (F j).toFun (x,t'.val) ≤ Gplus.toFun (x,t'.val) + 0 := by
      intro t' x hx
      have hz : (x,t'.val) ∈ P := Or.inr ⟨hx,t'.property⟩
      have hb := hMlift j (x,t'.val) hz
      simpa [Gplus, Wiener.Resolutivity.Dirichlet.dd33ConstantLift] using (abs_le.mp hb).2
    have hUpI : ∀ x ∈ D, (F j).toFun (x,a) ≤ Gplus.toFun (x,a) + 0 := by
      intro x hx
      have hz : (x,a) ∈ P := Or.inl ⟨subset_closure hx, by simp⟩
      have hb := hMlift j (x,a) hz
      simpa [Gplus, Wiener.Resolutivity.Dirichlet.dd33ConstantLift] using (abs_le.mp hb).2
    have hLoB : ∀ t' : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), ∀ x ∈ frontier D,
        Gminus.toFun (x,t'.val) ≤ (F j).toFun (x,t'.val) + 0 := by
      intro t' x hx
      have hz : (x,t'.val) ∈ P := Or.inr ⟨hx,t'.property⟩
      have hb := hMlift j (x,t'.val) hz
      simpa [Gminus, Wiener.Resolutivity.Dirichlet.dd33ConstantLift] using (abs_le.mp hb).1
    have hLoI : ∀ x ∈ D, Gminus.toFun (x,a) ≤ (F j).toFun (x,a) + 0 := by
      intro x hx
      have hz : (x,a) ∈ P := Or.inl ⟨subset_closure hx, by simp⟩
      have hb := hMlift j (x,a) hz
      simpa [Gminus, Wiener.Resolutivity.Dirichlet.dd33ConstantLift] using (abs_le.mp hb).1
    obtain ⟨hUpperData, _⟩ := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.dd2EnergyOrderProofStep hn p hD hDb hH
      (S j) Splus 0 hUpB hUpI
    obtain ⟨_L₁,_Ld₁,_q₁,_hL₁,_hLd₁,_hq₁,_hqsm₁,_hqrep₁,_hid₁,_hid₂,_hid₃,_hid₄,_hid₅,hupper⟩ := hUpperData
    obtain ⟨hLowerData, _⟩ := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.dd2EnergyOrderProofStep hn p hD hDb hH
      Sminus (S j) 0 hLoB hLoI
    obtain ⟨_L₂,_Ld₂,_q₂,_hL₂,_hLd₂,_hq₂,_hqsm₂,_hqrep₂,_hid₇,_hid₈,_hid₉,_hid₁₀,_hid₁₁,hlower⟩ := hLowerData
    have hzero : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, (0 : PParabolic.FunctionSpaces.ValueLp D) x = 0 :=
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)
    have hSpluszero : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, (Splus.path t) x = 0 := by
      filter_upwards [hzero] with x hx
      simpa [Splus, Wiener.Resolutivity.Dirichlet.dd33ConstantEnergySolution] using hx
    have hSminuszero : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, (Sminus.path t) x = 0 := by
      filter_upwards [hzero] with x hx
      simpa [Sminus, Wiener.Resolutivity.Dirichlet.dd33ConstantEnergySolution] using hx
    filter_upwards [hupper t, hlower t, hSpluszero, hSminuszero] with x hu hl hp hm
    have hu' : (S j).path t x + (F j).toFun (x,t.val) ≤ M := by
      rw [hp] at hu
      simpa [Gplus, Wiener.Resolutivity.Dirichlet.dd33ConstantLift] using hu
    have hl' : -M ≤ (S j).path t x + (F j).toFun (x,t.val) := by
      rw [hm] at hl
      simpa [Gminus, Wiener.Resolutivity.Dirichlet.dd33ConstantLift] using hl
    exact abs_le.mpr ⟨hl',hu'⟩
  have hlocal : ∀ ζ ∈ P, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∃ J : ℕ,
      (∀ y ∈ P,
        Real.sqrt (PParabolic.spatialLength (y.1 - ζ.1) ^ 2 + (y.2 - ζ.2) ^ 2) < r →
          |f y - f ζ| < ε / 2) ∧
      (∀ j : ℕ, J ≤ j → ∀ y ∈ P, |(F j).toFun y - f y| < ε / 2) ∧
      (∀ j : ℕ, J ≤ j → ∀ y ∈ P,
        Real.sqrt (PParabolic.spatialLength (y.1 - ζ.1) ^ 2 + (y.2 - ζ.2) ^ 2) < r →
          |(F j).toFun y - f ζ| < ε) := by
    intro ζ hζ ε hε
    obtain ⟨r,hr,hnear⟩ := Metric.uniformContinuousOn_iff.mp
      (hP.uniformContinuousOn_of_continuous hf) (ε/2) (half_pos hε)
    obtain ⟨J,hJ⟩ := hconv (ε/2) (half_pos hε)
    refine ⟨r,hr,J,?_,hJ,?_⟩
    · intro y hy hball
      have hdist : dist y ζ < r :=
        lt_of_le_of_lt (Wiener.Resolutivity.Dirichlet.dd33_spacetime_dist_le_euclidean y ζ) hball
      have hclose := hnear y hy ζ hζ hdist
      simpa only [Real.dist_eq] using hclose
    · intro j hj y hy hball
      have h1 := hJ j hj y hy
      have hdist : dist y ζ < r :=
        lt_of_le_of_lt (Wiener.Resolutivity.Dirichlet.dd33_spacetime_dist_le_euclidean y ζ) hball
      have hclose := hnear y hy ζ hζ hdist
      have h2 : |f y - f ζ| < ε/2 := by simpa only [Real.dist_eq] using hclose
      have hle : |(F j).toFun y - f ζ| ≤
          |(F j).toFun y - f y| + |f y - f ζ| := abs_sub_le _ _ _
      exact lt_of_le_of_lt hle (by linarith)
  refine ⟨M,hMpos,hMlift,hsol,hlocal⟩

end Wiener.Resolutivity.Dirichlet
end
