/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.ForcedJoint
public import PParabolic.Analysis.SmoothCompactCutoff
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
open Evolution LocalEnergy
/-- Every signed compact smooth joint test satisfies the original forced
identity; positivity is removed by a genuine smooth decomposition. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.fullEnergy_forced_joint_equation {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbt : b < T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hE : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d)
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (hf : MemLp f ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d)
    (A : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T A G)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => A (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)) :
    (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, -(A (y.1,y.2.val))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (y.1,y.2.val)+
      inner ℝ (PParabolic.Equation.pFlux p (G (y.1,y.2.val))) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (y.1,y.2.val)) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, f y*(φ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  obtain ⟨χ,hχ,hcχ,hsχ,hχ01,hχ1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
    φ.property.2.1 (ho.prod isOpen_Ioo) φ.property.2.2
  obtain ⟨M,hM⟩ := φ.property.2.1.exists_bound_of_continuous φ.property.1.continuous
  let K := max M 0
  let ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T) :=
    ⟨K • χ,hχ.const_smul K,hcχ.smul_left,(tsupport_smul_subset_right (fun _ => K) χ).trans hsχ⟩
  have hψ0 (y : PParabolic.Space n × ℝ) : 0 ≤ (ψ : PParabolic.Space n × ℝ → ℝ) y := mul_nonneg (le_max_right M 0) (hχ01 y).1
  have hsum0 (y : PParabolic.Space n × ℝ) : 0 ≤ ((φ+ψ : PParabolic.Analysis.smoothTestSubmodule _) : PParabolic.Space n × ℝ → ℝ) y := by
    change 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y+K*χ y
    by_cases hy : y ∈ tsupport (φ : PParabolic.Space n × ℝ → ℝ)
    · rw [subset_of_mem_nhdsSet hχ1 hy,mul_one]
      have hbound := hM y
      rw [Real.norm_eq_abs] at hbound
      linarith only [neg_abs_le ((φ : PParabolic.Space n × ℝ → ℝ) y),hbound,le_max_left M 0]
    · rw [image_eq_zero_of_notMem_tsupport hy,zero_add]
      exact hψ0 y
  have Hplus := PParabolic.Regularity.Internal.Necessity.fullEnergy_forced_joint_nonnegative hn p ho hb hp hbt P z d hE f hf heq A G hraw hshare (φ+ψ) hsum0
  have Hminus := PParabolic.Regularity.Internal.Necessity.fullEnergy_forced_joint_nonnegative hn p ho hb hp hbt P z d hE f hf heq A G hraw hshare ψ hψ0
  let I := fun q : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T) =>
    ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p A G q (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  let J := fun q : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T) =>
    ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, f y*(q : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  have hi (q : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)) : Integrable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p A G q (y.1,y.2.val)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    memLp_one_iff_integrable.mp ((PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff (D := D) (b := b) (T := T)
      (f := PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p A G q)).mpr (memLp_one_iff_integrable.mpr
        ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand (h := hraw) hb q.property.1 q.property.2.1))))
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  have hj (q : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)) : Integrable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f y*(q : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    obtain ⟨B,hB⟩ := q.property.2.1.exists_bound_of_continuous q.property.1.continuous
    have hm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => (q : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
      (q.property.1.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).aestronglyMeasurable
    simpa only [mul_comm] using (hf.integrable le_top).bdd_mul hm (ae_of_all _ (fun y => hB (y.1,y.2.val)))
  have hI : I (φ+ψ) = I φ+I ψ := by
    dsimp only [I]
    have he := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.weakIntegrand_add_test p A G (φ.property.1.differentiable (by simp)) (ψ.property.1.differentiable (by simp))
    have hefun : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p A G (φ+ψ : PParabolic.Analysis.smoothTestSubmodule _) (y.1,y.2.val)) =
        (fun y => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p A G φ (y.1,y.2.val)+PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p A G ψ (y.1,y.2.val)) := funext fun y => he (y.1,y.2.val)
    rw [hefun]
    exact integral_add (hi φ) (hi ψ)
  have hJ : J (φ+ψ) = J φ+J ψ := by
    dsimp only [J]
    have he : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f y*((φ+ψ : PParabolic.Analysis.smoothTestSubmodule _) : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val)) =
      (fun y => f y*(φ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val)+f y*(ψ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val)) := by
      funext y
      change f y*((φ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val)+(ψ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val)) = _
      ring
    rw [he]
    exact integral_add (hj φ) (hj ψ)
  change I (φ+ψ) = J (φ+ψ) at Hplus
  change I ψ = J ψ at Hminus
  change I φ = J φ
  rw [hI,hJ,Hminus] at Hplus
  linarith only [Hplus]
end Wiener.Necessity
