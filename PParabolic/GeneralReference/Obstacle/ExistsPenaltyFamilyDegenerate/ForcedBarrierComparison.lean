/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.Existence.Reaction.HorizonRestriction
public import PParabolic.GeneralReference.ReferenceDomain
import PParabolic.Elliptic.Dirichlet.ContinuousPoissonCap
import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.InitialStrip
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.SobolevZeroViews
import PParabolic.FunctionSpaces.TimeDependent.AffineTimeDerivative
import PParabolic.Obstacle.Penalty.HorizonCoherence

/-!
Proof-specific comparison and barrier construction for the selected degenerate
penalty family.
-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate

private theorem stationary_poisson_barrier {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpE : PParabolic.IsEnergyExponent n p)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b T M : ℝ} (hbt : b < T)
    (cap : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (htrace : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D 0 cap)
    (capRepresentative : PParabolic.Space n → ℝ)
    (hcapRep : capRepresentative =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] cap.toFun)
    (hcapNonneg : ∀ x ∈ closure D, 0 ≤ capRepresentative x)
    (hpoisson : ∀ φ : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (∫ x in D, inner ℝ
        (PParabolic.Equation.pFlux p
          (PParabolic.HilbertVec.ofVec (cap.grad x)))
        (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) =
        M * (∫ x in D, φ.toW1pFunction.toFun x)) :
    ∃ (bar : PParabolic.FunctionSpaces.Evolution.HPath D b T)
      (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p hD)
      (d : PParabolic.FunctionSpaces.Evolution.Time b T →
        PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hDb),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness
        hn p hD hDb hpE bar z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation
        hn p hD hDb hpE (fun _ => M) z d ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ bar t x) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        PParabolic.FunctionSpaces.Evolution.HPath.interior bar t =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D] capRepresentative) := by
  classical
  obtain ⟨cap₀, hcap₀⟩ := htrace
  let capClass := PParabolic.FunctionSpaces.W10pFunction.Internal.toSobolevZero p hD cap₀
  let barV := PParabolic.FunctionSpaces.DirichletSpace.fromClass
    (hn := hn) (hb := hDb) capClass
  let barValue := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE barV
  let bar : PParabolic.FunctionSpaces.Evolution.HPath D b T :=
    ⟨fun _ => barValue, continuous_const⟩
  let capGrad : PParabolic.Space n → PParabolic.HilbertVec n :=
    fun x => PParabolic.HilbertVec.ofVec (cap.grad x)
  have hcapGrad : MemLp capGrad p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    MemLp.of_eval_piLp cap.gradMemLp
  let sobPair : PParabolic.FunctionSpaces.SobolevLpPair p D :=
    WithLp.toLp p.q (cap.memLp.toLp cap.toFun, hcapGrad.toLp capGrad)
  have hsobPair : PParabolic.FunctionSpaces.Internal.IsSobolevPair p D sobPair :=
    (PParabolic.FunctionSpaces.Internal.isSobolevPair_iff_exists_w1p p sobPair).2
      ⟨cap, cap.memLp.coeFn_toLp, hcapGrad.coeFn_toLp⟩
  let capSob : PParabolic.Sobolev p hD := ⟨sobPair, hsobPair⟩
  let z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p hD :=
    fun _ => capSob
  let d : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hDb := fun _ => 0
  have hbarValue : (barValue : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D] cap.toFun := by
    filter_upwards [
      PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hpE barV,
      PParabolic.FunctionSpaces.W10pFunction.Internal.toSobolevZero_fst_ae
        (w := cap₀) p hD,
      hcap₀] with x hx₁ hx₂ hx₃
    rw [hx₁]
    simpa [barV, capClass, PParabolic.FunctionSpaces.DirichletSpace.scalarLp]
      using hx₂.trans (by simpa using hx₃.symm)
  have hbarCap : (barValue : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D] capRepresentative :=
    hbarValue.trans hcapRep.symm
  have hsobValue : (capSob.val.fst : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D] cap.toFun := cap.memLp.coeFn_toLp
  have hsection : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (capSob.val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior bar t :
          PParabolic.Space n → ℝ) := by
    filter_upwards [] with t
    change (capSob.val.fst : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D] (barValue : PParabolic.Space n → ℝ)
    exact hsobValue.trans hbarValue.symm
  have hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
      hn p hD hDb hpE bar d := by
    intro v φ hφ hc hs
    let k : ℝ := inner ℝ barValue
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE v)
    let knots : Fin (1 + 1) → ℝ := fun _ => k
    have hconst (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
        PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt
          (by norm_num : 0 < 1) knots
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = k := by
      simp [PParabolic.FunctionSpaces.Internal.Evolution.affineProfile, knots]
    have htest := PParabolic.FunctionSpaces.Internal.Evolution.integral_affineProfile_mul_deriv
      hbt (by norm_num : 0 < 1) knots φ hφ hs
    have hleft : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
        inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior bar t)
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE v) *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
          PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt
            (by norm_num : 0 < 1) knots
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      apply integral_congr_ae
      filter_upwards [] with t
      simp [PParabolic.FunctionSpaces.Evolution.HPath.interior, bar, k, hconst]
    rw [hleft]
    simpa [d, knots, hconst,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile] using htest
  have hfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness
      hn p hD hDb hpE bar z d := by
    refine ⟨?_, ?_, ?_, hweak⟩
    · simpa [z] using (memLp_const capSob : MemLp (fun _ :
        PParabolic.FunctionSpaces.Evolution.Time b T => capSob) p.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    · exact MemLp.of_bound aestronglyMeasurable_const 0
        (Eventually.of_forall fun _ : PParabolic.FunctionSpaces.Evolution.Time b T => by
          simp [d])
    filter_upwards [hsection] with t ht
    simpa [z] using ht
  have hforced : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation
      hn p hD hDb hpE (fun _ => M) z d := by
    filter_upwards [] with t
    intro φ
    rcases φ.toClass.property with ⟨φ₀, hφv, hφg⟩
    have hgrad : (capSob.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] capGrad := hcapGrad.coeFn_toLp
    have htestg : (φ.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.HilbertVec.ofVec (φ₀.toW1pFunction.grad x)) := hφg
    have htestv : ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        hpE φ : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] φ₀.toW1pFunction.toFun := by
      filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hpE φ, hφv]
        with x hx₁ hx₂
      exact hx₁.trans hx₂
    have hpo := hpoisson φ₀
    have hflux : (∫ x, inner ℝ (PParabolic.Equation.pFlux p
        ((capSob.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x))
        (φ.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        M * (∫ x, φ₀.toW1pFunction.toFun x
          ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
      calc
        _ = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (capGrad x))
            (PParabolic.HilbertVec.ofVec (φ₀.toW1pFunction.grad x))
            ∂PParabolic.FunctionSpaces.spatialMeasure D := by
              apply integral_congr_ae
              filter_upwards [hgrad, htestg] with x hxg hxt
              rw [hxg, hxt]
        _ = M * (∫ x, φ₀.toW1pFunction.toFun x
            ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
              simpa [PParabolic.FunctionSpaces.spatialMeasure] using hpo
    have hrhs : (∫ x, M *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE φ) x
        ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        M * (∫ x, φ₀.toW1pFunction.toFun x
          ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
      rw [integral_const_mul]
      congr 1
      exact integral_congr_ae htestv
    change (0 : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hDb) φ +
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p
        ((capSob.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x))
        (φ.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) = _
    simp only [zero_apply, zero_add]
    exact hflux.trans hrhs.symm
  have hbarNonneg (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ bar t x := by
    filter_upwards [hbarCap, ae_restrict_mem hD.measurableSet] with x hx hDmem
    have hvalue : bar t x = capRepresentative x := by
      change (barValue : PParabolic.Space n → ℝ) x = capRepresentative x
      exact hx
    rw [hvalue]
    exact hcapNonneg x (subset_closure hDmem)
  have hbarSection : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.Evolution.HPath.interior bar t =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] capRepresentative := by
    filter_upwards [] with t
    change (barValue : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D] capRepresentative
    exact hbarCap
  exact ⟨bar, z, d, hfull, hforced, hbarNonneg, hbarSection⟩

private theorem actual_solution_to_clipped {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T) (hp : PParabolic.IsEnergyExponent n p)
    (ψ : PParabolic.Space n × ℝ → ℝ) (j : ℕ)
    (path : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hactual : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      hD hDb hp hbt 0
      (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - s) 0) path)
    (hnonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ path.interior t x) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      hD hDb hp hbt 0
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1) ψ) path := by
  rcases hactual with ⟨hinit, z, d, hw⟩
  rcases hw with ⟨hz, hd, hvalue, hderivative, hequation⟩
  refine ⟨hinit, z, d, hz, hd, hvalue, hderivative, ?_⟩
  filter_upwards [hequation, hnonneg] with t heq hsign
  intro v
  rw [heq v]
  apply integral_congr_ae
  filter_upwards [hsign] with x hx
  simp [PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty,
    max_eq_left hx]

/-- In dimension at least two and the Wiener exponent range, a measurable nonnegative bounded
obstacle supported compactly inside the reference continuation admits coherent penalty paths
with a common initial almost-everywhere zero strip and one stationary Poisson cap per index
bounding the values almost everywhere on every finite horizon. -/
theorem forced_barrier_comparison {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpW : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b a : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψm : Measurable ψ)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (hψcompact : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ⊆ D.carrier ×ˢ Set.Ioi b) :
    ∃ hp : PParabolic.IsEnergyExponent n p,
    ∃ paths : ∀ _j T, b < T →
      PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
    ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      (∀ j T (hT : b < T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
          D.geometry.1 D.geometry.2.2.1 hp hT 0
          (fun x t s => ((j + 1 : ℕ) : ℝ) *
            max (ψ (x, (t : ℝ)) - s) 0) (paths j T hT)) ∧
      (∀ j T (hT : b < T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
          D.geometry.1 D.geometry.2.2.1 hp hT 0
          (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1) ψ)
          (paths j T hT)) ∧
      (∀ j T (hT : b < T) v,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
          D.geometry.1 D.geometry.2.2.1 hp hT 0
          (fun x t s => ((j + 1 : ℕ) : ℝ) *
            max (ψ (x, (t : ℝ)) - s) 0) v → v = paths j T hT) ∧
      (∀ j T₁ (hT₁ : b < T₁) T₂ (hT₂ : b < T₂) (hT : T₁ ≤ T₂),
        paths j T₁ hT₁ = (paths j T₂ hT₂).restrictHorizon hT) ∧
      (∀ j T (hT : b < T),
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => u j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
            (paths j T hT).interior t) ∧
      (∀ j, AEStronglyMeasurable (u j)
        (volume.restrict (D.carrier ×ˢ Set.Ioi b))) ∧
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        (D.carrier ×ˢ Set.Ioi b) (u j) (G j)) ∧
      (∀ j T (_hT : b < T),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b T (u j) (G j)) ∧
      (∀ j z, z ∉ D.carrier ×ˢ Set.Ioi b → u j z = 0) ∧
      (∃ b₀ : ℝ, b < b₀ ∧ ∀ j,
        ∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Set.Ioo b b₀), u j y = 0) ∧
      (∃ cap : ℕ → PParabolic.FunctionSpaces.W1pFunction D.carrier p.q,
       ∃ capRepresentative : ℕ → PParabolic.Space n → ℝ,
        (∀ j,
          PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D.carrier 0 (cap j) ∧
          (∀ φ : PParabolic.FunctionSpaces.W10pFunction D.carrier p.q,
            (∫ x in D.carrier, inner ℝ
              (PParabolic.Equation.pFlux p
                (PParabolic.HilbertVec.ofVec ((cap j).grad x)))
              (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) =
              (((j + 1 : ℕ) : ℝ) * a) *
                (∫ x in D.carrier, φ.toW1pFunction.toFun x)) ∧
          capRepresentative j =ᵐ[volume.restrict D.carrier] (cap j).toFun ∧
          ContinuousOn (capRepresentative j) (closure D.carrier) ∧
          (∀ x ∈ frontier D.carrier, capRepresentative j x = 0) ∧
          (∀ x ∈ closure D.carrier, 0 ≤ capRepresentative j x)) ∧
        (∀ j T, b < T →
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
              0 ≤ u j (x, t.val) ∧ u j (x, t.val) ≤ capRepresentative j x)) := by
  classical
  obtain ⟨hp, paths, u, G, hpath, huniq, hcompat, hsections, humeas,
      hbounds, hgradient, henergy, houtside⟩ :=
    PParabolic.Obstacle.Penalty.exists_coherent_penalty_horizons hn p hpW D b a ha ψ hψm
      hψbounds hψcompact hψsupport
  have hstrip := PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate.initial_strip hn p hpW D b a ha ψ
    hψm hψbounds hψcompact hψsupport hp paths u hpath hsections humeas
  have hpathNonneg (j : ℕ) (T : ℝ) (hT : b < T) :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
          0 ≤ (paths j T hT).interior t x := by
    filter_upwards [hsections j T hT] with t hsection
    filter_upwards [hsection] with x hx
    rw [← hx]
    exact (hbounds j (x, (t : ℝ))).1
  have hpathClipped (j : ℕ) (T : ℝ) (hT : b < T) :=
    actual_solution_to_clipped hn p D.geometry.1 D.geometry.2.2.1 hT hp ψ j
      (paths j T hT) (hpath j T hT) (hpathNonneg j T hT)
  let capHeight : ℕ → ℝ := fun j => ((j + 1 : ℕ) : ℝ) * a
  have hcapHeight (j : ℕ) : 0 ≤ capHeight j := by
    dsimp [capHeight]
    positivity
  let cap : ℕ → PParabolic.FunctionSpaces.W1pFunction D.carrier p.q := fun j =>
    Classical.choose (PParabolic.Elliptic.exists_nonneg_continuous_poisson_cap hn p hpW
      D.carrier D.geometry.1 D.geometry.2.1 D.geometry.2.2.1 D.geometry.2.2.2
      (capHeight j) (hcapHeight j))
  have hcapExists (j : ℕ) : ∃ v : PParabolic.Space n → ℝ,
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D.carrier 0 (cap j) ∧
      (∀ φ : PParabolic.FunctionSpaces.W10pFunction D.carrier p.q,
        (∫ x in D.carrier, inner ℝ
          (PParabolic.Equation.pFlux p
            (PParabolic.HilbertVec.ofVec ((cap j).grad x)))
          (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) =
          capHeight j * (∫ x in D.carrier, φ.toW1pFunction.toFun x)) ∧
      v =ᵐ[volume.restrict D.carrier] (cap j).toFun ∧
      ContinuousOn v (closure D.carrier) ∧
      (∀ x ∈ frontier D.carrier, v x = 0) ∧
      (∀ x ∈ closure D.carrier, 0 ≤ v x) := by
    exact Classical.choose_spec (PParabolic.Elliptic.exists_nonneg_continuous_poisson_cap hn p hpW
      D.carrier D.geometry.1 D.geometry.2.1 D.geometry.2.2.1 D.geometry.2.2.2
      (capHeight j) (hcapHeight j))
  let capRepresentative : ℕ → PParabolic.Space n → ℝ := fun j =>
    Classical.choose (hcapExists j)
  have hcap (j : ℕ) := Classical.choose_spec (hcapExists j)
  refine ⟨hp, paths, u, G, hpath, hpathClipped, huniq, hcompat, hsections,
    humeas, hbounds, hgradient, henergy, houtside, hstrip, cap,
    capRepresentative, ?_, ?_⟩
  · intro j
    exact hcap j
  · intro j T hT
    let N : ℝ := ((j + 1 : ℕ) : ℝ)
    let M : ℝ := N * a
    have hN : 0 ≤ N := by dsimp [N]; positivity
    have hsourceBound (x : PParabolic.Space n)
        (t : PParabolic.FunctionSpaces.Evolution.Time b T) (s : ℝ) :
        0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
            (j + 1) ψ x t s ∧
          PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
            (j + 1) ψ x t s ≤ M := by
      have hψ := hψbounds (x, (t : ℝ))
      have hmax : 0 ≤ max (ψ (x, (t : ℝ)) - max s 0) 0 := le_max_right _ _
      have hupper : max (ψ (x, (t : ℝ)) - max s 0) 0 ≤ a :=
        max_le ((sub_le_self _ (le_max_right s 0)).trans hψ.2) ha
      constructor
      · exact mul_nonneg hN hmax
      · dsimp [PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty, M, N]
        exact mul_le_mul_of_nonneg_left hupper (by positivity)
    rcases hpathClipped j T hT with ⟨hinit, z, d, hwclip⟩
    rcases stationary_poisson_barrier hn p hp D.geometry.1
        D.geometry.2.2.1 hT (cap j) (hcap j).1 (capRepresentative j)
        (hcap j).2.2.1 (hcap j).2.2.2.2.2 (hcap j).2.1 with
      ⟨bar, zbar, dbar, hbarFull, hbarForced, hbarNonneg, hbarSection⟩
    have hbarCap : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        PParabolic.FunctionSpaces.Evolution.HPath.interior bar t =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier] capRepresentative j := by
      filter_upwards [hbarSection] with t hsection
      exact hsection
    have hun : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
          0 ≤ bar.interior t x := by
      filter_upwards [] with t
      exact hbarNonneg (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        (paths j T hT) (PParabolic.FunctionSpaces.Evolution.initialTime hT) x ≤
          bar (PParabolic.FunctionSpaces.Evolution.initialTime hT) x := by
      filter_upwards [hbarNonneg (PParabolic.FunctionSpaces.Evolution.initialTime hT),
        Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D.carrier)] with x hx hzero
      rw [hinit, hzero]
      exact hx
    have hcmp :=
      PParabolic.Obstacle.Internal.Evolution.Penalty.evolution_le_full_constant_forcing
        hp hT hwclip hbarFull hbarForced hsourceBound hun hi
    have hcmpOpen (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
          (paths j T hT).interior t x ≤ bar.interior t x := by
      simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior,
        PParabolic.FunctionSpaces.Evolution.Time.toClosed] using
          hcmp (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    have hcmpAE : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
          (paths j T hT).interior t x ≤ bar.interior t x := by
      filter_upwards [] with t
      exact hcmpOpen t
    filter_upwards [hsections j T hT, hcmpAE, hbarCap] with t hsection horder hcap
    filter_upwards [hsection, horder, hcap] with x hsectionx horderx hcapx
    refine ⟨(hbounds j (x, (t : ℝ))).1, ?_⟩
    calc
      u j (x, (t : ℝ)) = (paths j T hT).interior t x := hsectionx
      _ ≤ bar.interior t x := horderx
      _ = capRepresentative j x := hcapx

end PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate
