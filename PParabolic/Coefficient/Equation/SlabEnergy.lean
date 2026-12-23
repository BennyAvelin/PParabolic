/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Foundations.ShiftedField
public import PParabolic.Equation.Coefficient.Weak
public import PParabolic.Capacity.Coefficient.Reference
public import PParabolic.Capacity.Infrastructure.Necessity.GrowthNormalization
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.EnergyPath

/-!
Defines the slab energy data `IsSlabEnergyPath`, `IsZeroSlabCorrection`, and `IsSlabVolumeLoad`.
It also defines the mass and gradient moments and `runningGrowthNorm` used in the coefficient
growth estimates.
-/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 100000

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution
open PParabolic.FunctionSpaces.Internal (sourceMixedInclusion)
open PParabolic.Capacity.Internal.Necessity (growthNu)

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

/-- The distributional time derivative in a dense Hilbert triple, tested against vectors
in the energy space and scalar time tests. -/
def HasEnergyDerivative {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (j : V →L[ℝ] H) {b c : ℝ}
    (v : Time b c → H) (d : Time b c → StrongDual ℝ V) : Prop :=
  ∀ (w : V) (η : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) η →
    HasCompactSupport η → tsupport η ⊆ Ioo b c →
    (∫ t, inner ℝ (v t) (j w) * deriv η t.val ∂timeMeasure b c) =
      -(∫ t, d t w * η t.val ∂timeMeasure b c)

/-- A full spatial Sobolev profile, on one slab, with the specified values and gradient. -/
def IsSlabSobolevProfile (p : Exponent) {D : Set (Space n)} (hD : IsOpen D) {b c : ℝ}
    (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (Z : Time b c → Sobolev p hD) : Prop :=
  MemLp Z p.q (timeMeasure b c) ∧
  ∀ᵐ t ∂timeMeasure b c,
    ((Z t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] (fun x => v (x, t.val)) ∧
    ((Z t).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D] (fun x => G (x, t.val))

/-- Full reference-slab membership for a bounded-source solution and its given gradient. -/
def HasSlabEnergyMembership (p : Exponent) {D : Set (Space n)} (hD : IsOpen D) (b c : ℝ)
    (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) : Prop :=
  ∃ (U : Time b c → ValueLp D) (Z : Time b c → Sobolev p hD),
    MemLp U ∞ (timeMeasure b c) ∧ IsSlabSobolevProfile p hD v G Z ∧
      ∀ᵐ t ∂timeMeasure b c,
        (U t : Space n → ℝ) =ᵐ[spatialMeasure D] (fun x => v (x, t.val))

/-- The actual closed Hilbert path and dual derivative of a given weak profile. -/
def IsSlabEnergyPath (p : Exponent) {D : Set (Space n)} (hD : IsOpen D) {b c : ℝ}
    (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (U : HPath D b c)
    (Z : Time b c → Sobolev p hD)
    (d : Time b c → StrongDual ℝ (MixedGraph p hD)) : Prop :=
  IsSlabSobolevProfile p hD v G Z ∧ MemLp d p.dual.q (timeMeasure b c) ∧
  HasEnergyDerivative (sourceMixedInclusion p hD) U.interior d ∧
  ∀ᵐ t ∂timeMeasure b c, IsIdentifiedSlice v U (Time.toClosed t)

/-- The zero-data energy correction on the same slab, with its bottom trace and its
specified value, gradient and flux. -/
def IsZeroSlabCorrection (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)
    {b c : ℝ} (hbc : b < c) (A : StructureOperator n)
    (w f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (U : HPath D b c) (Z : Time b c → MixedGraph p hD)
    (d : Time b c → StrongDual ℝ (MixedGraph p hD)) : Prop :=
  @PParabolic.Coefficient.IsWeakSolutionWith n p A (spaceTimeCylinder D b c) w G f ∧
  HasInitialTrace U hbc.le 0 ∧ MemLp Z p.q (timeMeasure b c) ∧
  MemLp d p.dual.q (timeMeasure b c) ∧
  HasEnergyDerivative (sourceMixedInclusion p hD) U.interior d ∧
  (∀ᵐ t ∂timeMeasure b c,
    sourceMixedInclusion p hD (Z t) = U.interior t ∧
    IsIdentifiedSlice w U (Time.toClosed t) ∧
    ((Z t).val.fst.val.snd : Space n → HilbertVec n)
      =ᵐ[spatialMeasure D] (fun x => G (x, t.val))) ∧
  (∀ᵐ t ∂timeMeasure b c, ∀ ψ : MixedGraph p hD,
    d t ψ + (∫ x in D, inner ℝ (A (x, t.val) (G (x, t.val))) (ψ.val.fst.val.snd x)) =
      ∫ x in D, f (x, t.val) * ψ.val.snd x)

/-- A volume density represented as a time profile in the mixed energy dual. -/
def IsSlabVolumeLoad (p : Exponent) {D : Set (Space n)} (hD : IsOpen D) {b c : ℝ}
    (f : Space n × ℝ → ℝ) (d : Time b c → StrongDual ℝ (MixedGraph p hD)) : Prop :=
  MemLp d p.dual.q (timeMeasure b c) ∧
  ∀ᵐ t ∂timeMeasure b c, ∀ ψ : MixedGraph p hD,
    d t ψ = ∫ x in D, f (x, t.val) * ψ.val.snd x

/-- Nonnegative spatial mass, including the possibly infinite case. -/
def sliceMass (D : Set (Space n)) (v : Space n × ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in D, ENNReal.ofReal (v (x, t))

/-- Supremum of the whole-space mass over the specified open time interval. -/
def wholeSpaceMassSup (v : Space n × ℝ → ℝ) (b c : ℝ) : ℝ≥0∞ :=
  ⨆ t : Time b c, sliceMass Set.univ v t.val

/-- Total nonnegative forcing in a measurable portion of space-time. -/
def sourceMass (U : Set (Space n × ℝ)) (f : Space n × ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ z in U, ENNReal.ofReal (f z)

/-- The gradient moment in a space-time region. -/
def gradientMoment (U : Set (Space n × ℝ)) (G : Space n × ℝ → HilbertVec n)
    (q : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in U, ENNReal.ofReal (‖G z‖ ^ q)

/-- The truncated growth norm, including the untruncated case at radius zero. -/
def truncatedGrowthNorm (p : Exponent) (v : Space n × ℝ → ℝ) (ρ t : ℝ) : ℝ≥0∞ :=
  ⨆ R : {R : ℝ // ρ < R}, ENNReal.ofReal (R.val ^ (-growthNu n p.val)) *
    sliceMass (euclideanBall R.val) v t

/-- The normalized source mass of the short-time growth estimate. -/
def sourceGrowthNorm (p : Exponent) (f : Space n × ℝ → ℝ) (b c : ℝ) : ℝ≥0∞ :=
  ⨆ R : {R : ℝ // 0 < R}, ENNReal.ofReal (R.val ^ (-growthNu n p.val)) *
    sourceMass (spaceTimeCylinder (euclideanBall R.val) b c) f

/-- The running supremum of the truncated norm, realized as a maximum in the growth argument. -/
def runningGrowthNorm (p : Exponent) (v : Space n × ℝ → ℝ) (ρ b t : ℝ) : ℝ≥0∞ :=
  ⨆ s : Icc b t, truncatedGrowthNorm p v ρ s.val

/-- The local mass and source budget of the forced-flux estimate. -/
def forcedFluxBudget (D : Set (Space n)) (b c : ℝ) (v f : Space n × ℝ → ℝ) : ℝ≥0∞ :=
  essSup (sliceMass D v) (volume.restrict (Ioo b c)) + sourceMass (spaceTimeCylinder D b c) f

/-- A representative whose sections agree with the continuous local Hilbert paths.
All spatial balls and closed time windows use the same representative. -/
def IsWholeSpaceSliceRepresentative (v v₀ : Space n × ℝ → ℝ) : Prop :=
  v₀ =ᵐ[volume] v ∧
  ∀ (R : ℝ), 0 < R → ∀ (b c : ℝ), b < c →
    ∃ U : HPath (euclideanBall R) b c,
      (∀ᵐ t ∂timeMeasure b c, IsIdentifiedSlice v U (Time.toClosed t)) ∧
        ∀ t : ClosedTime b c, IsIdentifiedSlice v₀ U t

/-- Scalar primitive of the clipped nonnegative truncation. -/
def primitiveClip (k s : ℝ) : ℝ := ∫ x in (0 : ℝ)..s, min x k

/-- Scalar primitive of the regularized positive sign. -/
def primitiveSign (ε s : ℝ) : ℝ := ∫ x in (0 : ℝ)..s, min 1 (max 0 x / ε)

end PParabolic.Coefficient.Internal
