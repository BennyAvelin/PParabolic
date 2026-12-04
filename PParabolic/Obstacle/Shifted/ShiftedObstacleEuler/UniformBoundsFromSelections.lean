/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler.EnergyAdapter
import Mathlib.Tactic
@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

private theorem cDataEulerC6_scale_bound {S CE CI tau : ℝ}
    (hS : S ≤ CE) (hCE : 0 ≤ CE) (hCI : 0 ≤ CI) (htau : 0 < tau) :
    (tau / 3) * S ≤ (CE + CI) * tau := by
  have hfac : 0 ≤ tau / 3 := div_nonneg htau.le (by norm_num)
  have hScaled := mul_le_mul_of_nonneg_left hS hfac
  calc
    (tau / 3) * S ≤ (tau / 3) * CE := hScaled
    _ = (CE * tau) / 3 := by ring
    _ ≤ CE * tau := div_le_self (mul_nonneg hCE htau.le) (by norm_num)
    _ ≤ (CE + CI) * tau := by
      have hCIprod : 0 ≤ CI * tau := mul_nonneg hCI htau.le
      nlinarith

private theorem cDataEuler_c6_pack {n : ℕ} {p : PParabolic.Exponent}
    (HInclusion : ∀ (d : PParabolic.ShiftedObstacleData n p), d.V → PParabolic.FunctionSpaces.ValueLp d.D)
    (EulerRelation : ∀ (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (_he : 0 < epsilon)
      (N : ℕ) (_hN : 1 ≤ N) (_u : Fin (N + 1) → d.V), Prop)
    (BarPathID : ∀ (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (_hN : 1 ≤ N)
      (_u : Fin (N + 1) → d.V), d.X → Prop)
    (HatPathID : ∀ (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (_hN : 1 ≤ N)
      (_u : Fin (N + 1) → d.V), d.X → Prop)
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (CE CI : ℝ)
    (u : Fin (N + 1) → d.V) (barX hatX : d.X) (bN dN : d.XStar)
    (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (err : Lp (PParabolic.FunctionSpaces.ValueLp d.D) 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hu : EulerRelation d epsilon he N hN u)
    (hbar : BarPathID d N hN u barX) (hhat : HatPathID d N hN u hatX)
    (hb : (bN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u))
    (hd : (dN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u)
    (hflux : (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerBarFlux d N hN u)
    (herr : (err : ℝ → PParabolic.FunctionSpaces.ValueLp d.D) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t -
        HInclusion d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t)))
    (hCE : 0 ≤ CE) (hCI : 0 ≤ CI)
    (hEnergy : Finset.univ.sup' ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
        (fun k : Fin N => ‖HInclusion d (u k.succ)‖ ^ 2) +
      ∑ k : Fin N, ‖HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 +
      Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val ≤ CE + CI)
    (hSum : ∑ k : Fin N,
      ‖HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 ≤ CE)
    (hInterpolantBound : ‖bN‖ + ‖dN‖ + ‖flux‖ ≤ CI)
    (hErrorEq : ‖err‖ ^ 2 = (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3) *
      ∑ k : Fin N, ‖HInclusion d (u k.succ - u k.castSucc)‖ ^ 2) :
    ∃ (u : Fin (N + 1) → d.V) (barX hatX : d.X) (bN dN : d.XStar)
      (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (err : Lp (PParabolic.FunctionSpaces.ValueLp d.D) 2 (PParabolic.FunctionSpaces.timeMeasure d.T)),
      EulerRelation d epsilon he N hN u ∧
      BarPathID d N hN u barX ∧
      HatPathID d N hN u hatX ∧
      (bN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) ∧
      (dN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u ∧
      (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerBarFlux d N hN u ∧
      (err : ℝ → PParabolic.FunctionSpaces.ValueLp d.D) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t -
          HInclusion d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t)) ∧
      (Finset.univ.sup' ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
          (fun k : Fin N => ‖HInclusion d (u k.succ)‖ ^ 2) +
        ∑ k : Fin N, ‖HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 +
        Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val ≤ CE + CI) ∧
      ‖bN‖ + ‖dN‖ + ‖flux‖ ≤ CE + CI ∧
      ‖err‖ ^ 2 ≤ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3) *
        ∑ k : Fin N, ‖HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 ∧
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3) *
        ∑ k : Fin N, ‖HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 ≤
          (CE + CI) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := by
  have htau : 0 < PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN :=
    div_pos d.T_pos (by exact_mod_cast hN)
  have hLast := cDataEulerC6_scale_bound hSum hCE hCI htau
  refine ⟨u, barX, hatX, bN, dN, flux, err,
    hu, hbar, hhat, hb, hd, hflux, herr, ?_, ?_, ?_, ?_⟩
  · exact hEnergy
  · calc
      ‖bN‖ + ‖dN‖ + ‖flux‖ ≤ CI := hInterpolantBound
      _ ≤ CE + CI := le_add_of_nonneg_left hCE
  · exact hErrorEq.le
  · exact hLast

private structure CDataEulerC6At {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p)
    (HInclusion : d.V → PParabolic.FunctionSpaces.ValueLp d.D)
    (EulerRelation : ∀ (epsilon : ℝ) (_he : 0 < epsilon)
      (N : ℕ) (_hN : 1 ≤ N) (_u : Fin (N + 1) → d.V), Prop)
    (BarPathID : ∀ (N : ℕ) (_hN : 1 ≤ N)
      (_u : Fin (N + 1) → d.V), d.X → Prop)
    (HatPathID : ∀ (N : ℕ) (_hN : 1 ≤ N)
      (_u : Fin (N + 1) → d.V), d.X → Prop)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (C : ℝ) : Prop where
  source_at :
          ∃ (u : Fin (N + 1) → d.V) (barX hatX : d.X)
            (bN dN : d.XStar)
            (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
            (err : Lp (PParabolic.FunctionSpaces.ValueLp d.D) 2 (PParabolic.FunctionSpaces.timeMeasure d.T)),
            EulerRelation epsilon he N hN u ∧
            BarPathID N hN u barX ∧
            HatPathID N hN u hatX ∧
            (bN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) ∧
            (dN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u ∧
            (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
              PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerBarFlux d N hN u ∧
            (err : ℝ → PParabolic.FunctionSpaces.ValueLp d.D) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
              (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t -
                HInclusion (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t)) ∧
            Finset.univ.sup' ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
                (fun k : Fin N => ‖HInclusion (u k.succ)‖ ^ 2) +
              ∑ k : Fin N,
                ‖HInclusion (u k.succ - u k.castSucc)‖ ^ 2 +
              Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val ≤ C ∧
            ‖bN‖ + ‖dN‖ + ‖flux‖ ≤ C ∧
            ‖err‖ ^ 2 ≤ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3) *
                ∑ k : Fin N,
                  ‖HInclusion (u k.succ - u k.castSucc)‖ ^ 2 ∧
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3) *
                ∑ k : Fin N,
                  ‖HInclusion (u k.succ - u k.castSucc)‖ ^ 2 ≤ C * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN


/-- Assemble the estimates for the source data and selected Euler family. -/
private theorem c6BoundFromOneSelection (p : PParabolic.Exponent) {n : ℕ} (d : PParabolic.ShiftedObstacleData n p)
    (CE CI : ℝ) (hCE : 0 ≤ CE) (hCI : 0 ≤ CI)
    (interpolants : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerInterpolantWitness p d CI)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (selected : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C6EnergySelection d epsilon he N hN (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6SourceFluxWitness p) CE) :
    CDataEulerC6At p d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d)
      (fun epsilon he N hN u =>
        u 0 = 0 ∧ ∀ k : Fin N,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k)
      (fun N hN u barX =>
        (↑barX : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u)
      (fun N hN u hatX =>
        (fun t => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d ((↑hatX : ℝ → d.V) t)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u) epsilon he N hN (CE + CI) := by
  refine ⟨?_⟩
  let HInclusion : ∀ (d : PParabolic.ShiftedObstacleData n p), d.V → PParabolic.FunctionSpaces.ValueLp d.D :=
    fun d => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d
  let EulerRelation : ∀ (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (_he : 0 < epsilon)
      (N : ℕ) (_hN : 1 ≤ N) (_u : Fin (N + 1) → d.V), Prop :=
    fun d epsilon he N hN u =>
      u 0 = 0 ∧ ∀ k : Fin N,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k
  let BarPathID : ∀ (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (_hN : 1 ≤ N)
      (_u : Fin (N + 1) → d.V), d.X → Prop :=
    fun d N hN u barX =>
      (↑barX : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u
  let HatPathID : ∀ (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (_hN : 1 ≤ N)
      (_u : Fin (N + 1) → d.V), d.X → Prop :=
    fun d N hN u hatX =>
      (fun t => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d ((↑hatX : ℝ → d.V) t)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u
  let u : Fin (N + 1) → d.V := selected.u
  have hu : EulerRelation d epsilon he N hN u :=
    ⟨selected.relation.initial_eq, selected.relation.cell_eq⟩
  let huForStages : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6EulerRelation d epsilon he N hN u := selected.relation
  have hPathFields := interpolants.pathStage.estimate epsilon he N hN u huForStages
  rcases hPathFields with ⟨barX, hatX, hbarWitness, hhatWitness, hbarhat⟩
  have hbar := hbarWitness.holds
  have hhat := hhatWitness.holds
  let output := interpolants.fluxStage.estimate epsilon he N hN u huForStages
    barX hatX hbarWitness hhatWitness
  let bN : d.XStar := show d.XStar from output.dual.b.value
  let dN : d.XStar := show d.XStar from output.dual.dOutput.value
  let flux := output.flux.flux
  let err := output.error.err
  have hb : (bN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) := by
    simpa [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6DualToFun, bN] using output.dual.b.path
  have hd : (dN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u := by
    simpa [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6DualToFun, dN] using output.dual.dOutput.stepPath
  have hflux := output.flux.path
  have herr := output.error.path
  have hinterpBound : ‖bN‖ + ‖dN‖ + ‖flux‖ ≤ CI := by
    simpa [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6DualNorm, bN, dN] using output.flux.norm_bound
  have hinterpEq := output.error.exact_error
  have hKnot : Finset.univ.sup'
      ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
      (fun k : Fin N => ‖HInclusion d (u k.succ)‖ ^ 2) +
      ∑ k : Fin N, ‖HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 ≤ CE := by
    change PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6KnotMaximum d N hN u + PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6KnotIncrements d N u ≤ CE
    exact selected.bounds.1
  have hsum : ∑ k : Fin N,
      ‖HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 ≤ CE := by
    change PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6KnotIncrements d N u ≤ CE
    exact selected.bounds.2
  have hEnergy : Finset.univ.sup'
      ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
      (fun k : Fin N => ‖HInclusion d (u k.succ)‖ ^ 2) +
      ∑ k : Fin N, ‖HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 +
      Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val ≤ CE + CI := by
    calc
      _ = (Finset.univ.sup'
            ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
            (fun k : Fin N => ‖HInclusion d (u k.succ)‖ ^ 2) +
          ∑ k : Fin N, ‖HInclusion d (u k.succ - u k.castSucc)‖ ^ 2) +
          (Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val) := by ring
      _ ≤ CE + CI := add_le_add hKnot hbarhat
  exact cDataEuler_c6_pack HInclusion EulerRelation BarPathID HatPathID d epsilon he N hN
    CE CI u barX hatX bN dN flux err hu hbar hhat hb hd hflux herr
    hCE hCI hEnergy hsum hinterpBound hinterpEq


private theorem c6BoundFromSelections (p : PParabolic.Exponent) {n : ℕ} (d : PParabolic.ShiftedObstacleData n p)
    (CE CI : ℝ) (hCE : 0 ≤ CE) (hCI : 0 ≤ CI)
    (energy : ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
      Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C6EnergySelection d epsilon he N hN (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6SourceFluxWitness p) CE)) (interpolants : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerInterpolantWitness p d CI) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
          ∃ (u : Fin (N + 1) → d.V) (barX hatX : d.X)
            (bN dN : d.XStar)
            (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
            (err : Lp (PParabolic.FunctionSpaces.ValueLp d.D) 2 (PParabolic.FunctionSpaces.timeMeasure d.T)),
            (u 0 = 0 ∧ ∀ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) ∧
            ((↑barX : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u) ∧
            ((fun t => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d ((↑hatX : ℝ → d.V) t)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u) ∧
            (bN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) ∧
            (dN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u ∧
            (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
              PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerBarFlux d N hN u ∧
            (err : ℝ → PParabolic.FunctionSpaces.ValueLp d.D) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
              (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t -
                PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t)) ∧
            Finset.univ.sup' ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
                (fun k : Fin N => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ)‖ ^ 2) +
              ∑ k : Fin N,
                ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 +
              Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val ≤ C ∧
            ‖bN‖ + ‖dN‖ + ‖flux‖ ≤ C ∧
            ‖err‖ ^ 2 ≤ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3) *
                ∑ k : Fin N,
                  ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 ∧
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3) *
                ∑ k : Fin N,
                  ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 ≤ C * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := by
  refine ⟨CE + CI, add_nonneg hCE hCI, ?_⟩
  intro epsilon he N hN
  let selected : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C6EnergySelection d epsilon he N hN (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6SourceFluxWitness p) CE :=
    Classical.choice (energy epsilon he N hN)
  exact (c6BoundFromOneSelection p d CE CI hCE hCI interpolants epsilon he N hN selected).source_at

end Wiener.Resolutivity.Obstacle

end
