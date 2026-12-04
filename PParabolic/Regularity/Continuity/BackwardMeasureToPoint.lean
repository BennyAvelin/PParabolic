/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Regularity.Degenerate.MeasureToPointBackwardEnergy
public import PParabolic.Regularity.Continuity.PerronLegacy.CutoffPair
import PParabolic.Regularity.Continuity.BackwardTruncationCutoffs
import PParabolic.Regularity.Degenerate.MeasureToPoint.CylinderGeometry
import PParabolic.Regularity.Degenerate.MeasureToPoint.NonlinearIteration
import PParabolic.Regularity.Continuity.ParabolicSobolevAllDimensions
import PParabolic.Regularity.Continuity.LowerLevelIterationRecurrence
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity

/-! The backward measure-to-point estimate in all dimensions for the source data. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff
namespace Wiener.Resolutivity.Regularity

private theorem dr4a_source_closure_to_energy_closure {n : ℕ} (p : PParabolic.Exponent)
    (x₀ : PParabolic.Space n) (t₀ r : ℝ) (hr : 0 < r)
    {U : Set (PParabolic.Space n × ℝ)}
    (hQ : closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p) ⊆ U) :
    closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ r) ×ˢ
      Icc (t₀-Real.rpow r p.val) t₀ ⊆ U := by
  have htime : t₀-Real.rpow r p.val < t₀ := by
    exact sub_lt_self _ (Real.rpow_pos_of_pos hr _)
  have hclosure :
      closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p) =
        closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ r) ×ˢ
          Icc (t₀-Real.rpow r p.val) t₀ := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder,
      closure_prod_eq,
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_closure x₀ hr,
      closure_Ioo htime.ne]
  rw [← hclosure]
  exact hQ

private theorem dr4a_source_floor_to_energy_floor {n : ℕ} (p : PParabolic.Exponent)
    (x₀ : PParabolic.Space n) (t₀ r μ : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hfloor : ∀ᵐ y ∂volume.restrict
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p), μ ≤ u y) :
    ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ r) (t₀-r^p.val) t₀,
      μ ≤ u y := by
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ r) (t₀-r^p.val) t₀ =
      volume.restrict (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,
      ← Measure.volume_eq_prod,
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder]
    rfl
  rw [hmeasure]
  exact hfloor




private theorem dr4a_nested_backward_subset {n : ℕ} (p : PParabolic.Exponent)
    (x₀ : PParabolic.Space n) (t₀ r : ℝ) (hr : 0 < r) (j : ℕ) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j ⊆
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p := by
  let rj := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j
  have hrj : 0 < rj := by
    dsimp [rj, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius]
    exact mul_pos hr (lt_of_lt_of_le (by norm_num)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).1)
  have hrjle : rj ≤ r := by
    dsimp [rj, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius]
    calc
      r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j ≤ r*1 :=
        mul_le_mul_of_nonneg_left
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).2 hr.le
      _ = r := by ring
  have hp : Real.rpow rj p.val ≤ Real.rpow r p.val :=
    Real.rpow_le_rpow hrj.le hrjle p.pos.le
  intro y hy
  constructor
  · intro i
    exact (hy.1 i).trans_le hrjle
  · constructor
    · have htime : t₀-Real.rpow r p.val ≤ t₀-Real.rpow rj p.val := by linarith
      exact htime.trans_lt hy.2.1
    · exact hy.2.2

/-- The first part of the backward measure-to-point estimate for the original
backward-cylinder data, with one fixed raw gradient for every level. -/
private theorem dr4a_source_cutoff_export (n : ℕ) (p : PParabolic.Exponent) (hn : 1 ≤ n) :
    (∃ Cn Cp : ℝ,
  Cn = 64*(n:ℝ) ∧ Cp = 64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8 ∧
  0 < Cn ∧ 0 < Cp ∧
  ∀ (r : ℝ) (hr : 0 < r) (x₀ : PParabolic.Space n) (t₀ : ℝ) (j : ℕ),
    let δx := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j
    let δt := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j
    let η := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j δx δt
    let ζ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff p r x₀ t₀ j δx δt
    (ContDiff ℝ (⊤:ℕ∞) η ∧ HasCompactSupport η ∧
      (∃ Lη : ℝ≥0, LipschitzWith Lη η) ∧
      (∀ z, 0 ≤ η z ∧ η z ≤ 1)) ∧
    (ContDiff ℝ (⊤:ℕ∞) ζ ∧ HasCompactSupport ζ ∧
      (∃ Lζ : ℝ≥0, LipschitzWith Lζ ζ) ∧
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1)) ∧
    (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖ ≤ Cn*(2:ℝ)^j/r) ∧
    (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ Cn*(2:ℝ)^j/r) ∧
    (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η z| ≤ Cp*(2:ℝ)^j/r^p.val) ∧
    (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ Cp*(2:ℝ)^j/r^p.val) ∧
    (∀ x t, dist x x₀ < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1) →
      t₀-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1)^p.val < t → t < t₀ →
      η (x,t) = 1) ∧
    (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
      (∀ z, z ∈ tsupport η → z.2 ≤ t₀ → z ∈ V) ∧
      (∀ z ∈ V, ζ z = 1)) ∧
    (∀ x t, t ≤ t₀-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j^p.val →
      ζ (x,t) = 0) ∧
    (∀ x t, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j ≤ dist x x₀ →
      ζ (x,t) = 0) ∧
    (∀ t, HasCompactSupport (fun x => η (x,t)) ∧
      IsCompact (tsupport (fun x => η (x,t))) ∧
      tsupport (fun x => η (x,t)) ⊆
        Metric.ball x₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j))) := by
  obtain ⟨Cn,Cp,hCnEq,hCpEq,hCnPos,hCpPos,hdata⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_pair p hn
  refine ⟨Cn,Cp,hCnEq,hCpEq,hCnPos,hCpPos,?_⟩
  intro r hr x₀ t₀ j
  let δx := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j
  let δt := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j
  let η := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j δx δt
  let ζ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff p r x₀ t₀ j δx δt
  rcases hdata r hr x₀ t₀ j with
    ⟨_,_,_,_,_,hcutoffs,hEtaOne,hNeigh,hBottom,hLateral,hSlice,
      hGradEta,hGradZeta,hTimeEta,hTimeZeta⟩
  rcases hcutoffs with ⟨hEtaProps,hZetaProps⟩
  rcases hEtaProps with ⟨hEtaSmooth,hEtaCompact,hEtaLip,hEtaRange,_,_⟩
  rcases hZetaProps with ⟨hZetaSmooth,hZetaCompact,hZetaLip,hZetaRange,_,_⟩
  have hEtaL : ∃ Lη : ℝ≥0, LipschitzWith Lη η := by
    exact ⟨_,by simpa [η,δx,δt] using hEtaLip⟩
  have hZetaL : ∃ Lζ : ℝ≥0, LipschitzWith Lζ ζ := by
    exact ⟨_,by simpa [ζ,δx,δt] using hZetaLip⟩
  refine ⟨⟨hEtaSmooth,⟨hEtaCompact,⟨hEtaL,?_⟩⟩⟩,
    ⟨hZetaSmooth,⟨hZetaCompact,⟨hZetaL,?_⟩⟩⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [η,δx,δt] using hEtaRange
  · simpa [ζ,δx,δt] using hZetaRange
  · simpa [η,δx,δt] using hGradEta
  · simpa [ζ,δx,δt] using hGradZeta
  · simpa [η,δx,δt] using hTimeEta
  · simpa [ζ,δx,δt] using hTimeZeta
  · simpa [η,δx,δt] using hEtaOne
  · simpa [η,ζ,δx,δt] using hNeigh
  · simpa [ζ,δx,δt] using hBottom
  · simpa [ζ,δx,δt] using hLateral
  · simpa [η,δx,δt] using hSlice

private theorem dr4a_step1_claim1 (n : ℕ) (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ H0 : ℝ, 0 < H0 ∧
      (∃ Cn Cp : ℝ,
  Cn = 64*(n:ℝ) ∧ Cp = 64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8 ∧
  0 < Cn ∧ 0 < Cp ∧
  ∀ (r : ℝ) (hr : 0 < r) (x₀ : PParabolic.Space n) (t₀ : ℝ) (j : ℕ),
    let δx := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j
    let δt := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j
    let η := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j δx δt
    let ζ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff p r x₀ t₀ j δx δt
    (ContDiff ℝ (⊤:ℕ∞) η ∧ HasCompactSupport η ∧
      (∃ Lη : ℝ≥0, LipschitzWith Lη η) ∧
      (∀ z, 0 ≤ η z ∧ η z ≤ 1)) ∧
    (ContDiff ℝ (⊤:ℕ∞) ζ ∧ HasCompactSupport ζ ∧
      (∃ Lζ : ℝ≥0, LipschitzWith Lζ ζ) ∧
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1)) ∧
    (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖ ≤ Cn*(2:ℝ)^j/r) ∧
    (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ Cn*(2:ℝ)^j/r) ∧
    (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η z| ≤ Cp*(2:ℝ)^j/r^p.val) ∧
    (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ Cp*(2:ℝ)^j/r^p.val) ∧
    (∀ x t, dist x x₀ < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1) →
      t₀-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1)^p.val < t → t < t₀ →
      η (x,t) = 1) ∧
    (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
      (∀ z, z ∈ tsupport η → z.2 ≤ t₀ → z ∈ V) ∧
      (∀ z ∈ V, ζ z = 1)) ∧
    (∀ x t, t ≤ t₀-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j^p.val →
      ζ (x,t) = 0) ∧
    (∀ x t, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j ≤ dist x x₀ →
      ζ (x,t) = 0) ∧
    (∀ t, HasCompactSupport (fun x => η (x,t)) ∧
      IsCompact (tsupport (fun x => η (x,t))) ∧
      tsupport (fun x => η (x,t)) ⊆
        Metric.ball x₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j))) ∧
      ∀ (a M r : ℝ), (ha : 0 < a) → (ha1 : a < 1) → (hM : 0 < M) → (hr : 0 < r) →
        ∀ (x₀ : PParabolic.Space n) (t₀ μ : ℝ) (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p) ⊆ U →
        ∀ (u : PParabolic.Space n × ℝ → ℝ), PParabolic.IsWeakSupersolution p U u →
        (∀ᵐ y ∂volume.restrict
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p), μ ≤ u y) →
        ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.IsWeakSupersolutionWith p U u G ∧
          ∀ j : ℕ,
            let rj := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j
            let D := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ rj
            let s := t₀-rj^p.val
            let k := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a j
            let A := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j
            let w : PParabolic.Space n × ℝ → ℝ := fun y => max (k-u y) 0
            let η := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j
              (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
              (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)
            let v : PParabolic.Space n × ℝ → ℝ := fun y => η y*w y
            let Hv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
              η y • (if u y < k then -G y else 0) +
                w y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
            let scale : ℝ := 2^(p.val*(j:ℝ))*r^(-p.val)*(M^p.val+M^2)
            (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D s t₀ v Hv ∧
              (∀ᵐ t ∂volume.restrict (Ioo s t₀),
                ∃ f : PParabolic.FunctionSpaces.W10pFunction D p.q,
                  (fun x => v (x,t)) =ᵐ[volume.restrict D] f.toFun ∧
                  (fun x => Hv (x,t)) =ᵐ[volume.restrict D]
                    (fun x => PParabolic.HilbertVec.ofVec (f.grad x)))) ∧
            (essSup (fun t => ∫⁻ x in D, ENNReal.ofReal (v (x,t)^2))
                (volume.restrict (Ioo s t₀)) +
              ∫⁻ y, ENNReal.ofReal (‖Hv y‖^p.val)
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t₀ ≤
              ENNReal.ofReal H0 * ENNReal.ofReal scale * volume A) := by
  obtain ⟨_C,H0,_hC,hH0,henergy⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.dr42_step4_energy_transfer p hn
  refine ⟨H0,hH0,dr4a_source_cutoff_export n p hn,?_⟩
  intro a M r ha ha1 hM hr x₀ t₀ μ U hU hQ u hu hfloor
  have hQ' := dr4a_source_closure_to_energy_closure p x₀ t₀ r hr hQ
  have hfloor' := dr4a_source_floor_to_energy_floor p x₀ t₀ r μ u hfloor
  obtain ⟨G,hG,hfor⟩ := henergy a M r ha ha1 hM hr x₀ t₀ μ U hU u hu hQ' hfloor'
  refine ⟨G,hG,?_⟩
  intro j
  dsimp only
  rcases hfor j with ⟨_,_,_,hprod,_,_,_,_,hbound⟩
  exact ⟨hprod,hbound⟩


/-- The second part of the backward measure-to-point estimate: zero-trace slices
give the parabolic Sobolev inequality and the normalized recurrence. -/
private theorem dr4a_step1_claim2 (n : ℕ) (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ Cs H0 H : ℝ, 0 < Cs ∧ 0 < H0 ∧
      H = Cs*H0^(1+p.val/(n:ℝ)) ∧
      0 < H ∧
      1 < p.val*((n:ℝ)+2)/(n:ℝ) ∧
      (∀ (x₀ : PParabolic.Space n) (R : ℝ), 0 < R →
        ∀ (a b : ℝ), a < b →
        let K : Set (PParabolic.Space n) := {x | ∀ i, |x i-x₀ i| < R}
        let μx : Measure (PParabolic.Space n) := volume.restrict K
        let μt : Measure ℝ := volume.restrict (Ioo a b)
        let μ : Measure (PParabolic.Space n × ℝ) := μx.prod μt
        ∀ (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          AEStronglyMeasurable v μ → MemLp g p.q μ →
          (∀ᵐ t ∂μt, ∃ u : PParabolic.FunctionSpaces.W10pFunction K p.q,
            (fun x => v (x,t)) =ᵐ[μx] u.toFun ∧
            (fun x => g (x,t)) =ᵐ[μx] (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) ∧
            MemLp (fun x => v (x,t)) 2 μx) →
          essSup (fun t => ∫⁻ x, ‖v (x,t)‖ₑ^(2:ℝ) ∂μx) μt ≠ ⊤ →
          ∫⁻ z, ‖v z‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂μ ≤
            ENNReal.ofReal Cs *
              (essSup (fun t => ∫⁻ x, ‖v (x,t)‖ₑ^(2:ℝ) ∂μx) μt)^(p.val/(n:ℝ)) *
                ∫⁻ z, ‖g z‖ₑ^p.val ∂μ) ∧
      ∀ (a M : ℝ), (ha : 0 < a) → (ha1 : a < 1) → (hM : 0 < M) →
        ∃ C B : ℝ,
          C = 2*H^(1/(p.val*((n:ℝ)+2)/(n:ℝ))) *
              (M^p.val+M^2)^((1+p.val/(n:ℝ))/(p.val*((n:ℝ)+2)/(n:ℝ))) *
              (2:ℝ)^((n:ℝ)/((n:ℝ)+2))/((1-a)*M) ∧
          B = (2:ℝ)^(1+p.val*((1+p.val/(n:ℝ))/(p.val*((n:ℝ)+2)/(n:ℝ)))) ∧
          0 < C ∧ 1 < B ∧
          ∀ (r : ℝ) (hr : 0 < r),
            ∀ (x₀ : PParabolic.Space n) (t₀ μ : ℝ) (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
            closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p) ⊆ U →
            ∀ (u : PParabolic.Space n × ℝ → ℝ), PParabolic.IsWeakSupersolution p U u →
            (∀ᵐ y ∂volume.restrict
              (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p), μ ≤ u y) →
            volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p) =
              ENNReal.ofReal ((2:ℝ)^n*r^((n:ℝ)+p.val)) ∧
            ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
              PParabolic.IsWeakSupersolutionWith p U u G ∧
              ∀ j : ℕ,
                let rj := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j
                let D := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ rj
                let s := t₀-rj^p.val
                let Qj := D ×ˢ Ioo s t₀
                let k := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a j
                let A := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j
                let η := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j
                  (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
                  (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)
                let w : PParabolic.Space n × ℝ → ℝ := fun y => max (k-u y) 0
                let v : PParabolic.Space n × ℝ → ℝ := fun y => η y*max (k-u y) 0
                let Hv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
                  η y • (if u y < k then -G y else 0) +
                    w y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
                let scale : ℝ := 2^(p.val*(j:ℝ))*r^(-p.val)*(M^p.val+M^2)
                let V : ℝ := (2:ℝ)^n*r^((n:ℝ)+p.val)
                let Y : ℕ → ℝ := fun i =>
                  (volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet
                    x₀ t₀ r p u μ M a i)).toReal/V
                ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D s t₀ v Hv ∧
                  ∀ᵐ t ∂volume.restrict (Ioo s t₀),
                    ∃ f : PParabolic.FunctionSpaces.W10pFunction D p.q,
                      (fun x => v (x,t)) =ᵐ[volume.restrict D] f.toFun ∧
                      (fun x => Hv (x,t)) =ᵐ[volume.restrict D]
                        (fun x => PParabolic.HilbertVec.ofVec (f.grad x))) ∧
                 (essSup (fun t => ∫⁻ x in D, ENNReal.ofReal (v (x,t)^2))
                      (volume.restrict (Ioo s t₀)) +
                    ∫⁻ y, ENNReal.ofReal (‖Hv y‖^p.val)
                      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t₀ ≤
                      ENNReal.ofReal H0 * ENNReal.ofReal scale * volume A) ∧
                 (∫⁻ y, ‖v y‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂volume.restrict Qj ≤
                  ENNReal.ofReal H *
                    (ENNReal.ofReal ((M^p.val+M^2)*(2:ℝ)^(p.val*(j:ℝ))*r^(-p.val)) *
                      volume A)^(1+p.val/(n:ℝ))) ∧
                 (∀ y, y ∈ Qj → y ∉ A → v y = 0) ∧
                 k - PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a (j+1) =
                   (1-a)*M/(2:ℝ)^(j+1) ∧
                 (∀ y, y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet
                    x₀ t₀ r p u μ M a (j+1) →
                    (1-a)*M/(2:ℝ)^(j+1) ≤ v y)) ∧
                Y (j+1) ≤ C*B^j*Y j^(1+1/((n:ℝ)+2)) := by
  obtain ⟨Cs,hCs,hSob⟩ :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.exists_dr2_parabolic_sobolev n hn p
  obtain ⟨H0,hH0,hcutoff,hdata⟩ := dr4a_step1_claim1 n hn p
  let H : ℝ := Cs*H0^(1+p.val/(n:ℝ))
  let α : ℝ := p.val/(n:ℝ)
  have hH : 0 < H := by
    dsimp [H]
    exact mul_pos hCs (Real.rpow_pos_of_pos hH0 _)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hratio : 1 < ((n:ℝ)+2)/(n:ℝ) := by
    have heq : ((n:ℝ)+2)/(n:ℝ) = 1+2/(n:ℝ) := by
      field_simp [ne_of_gt hn0]
    rw [heq]
    have hpos : 0 < 2/(n:ℝ) := div_pos (by norm_num) hn0
    linarith
  have hs : 1 < p.val*((n:ℝ)+2)/(n:ℝ) := by
    have hp := p.one_lt
    have hratioPos : 0 < ((n:ℝ)+2)/(n:ℝ) := by linarith
    calc
      1 < p.val := hp
      _ = p.val*1 := by ring
      _ < p.val*(((n:ℝ)+2)/(n:ℝ)) :=
        mul_lt_mul_of_pos_left hratio p.pos
      _ = p.val*((n:ℝ)+2)/(n:ℝ) := by ring
  have hnNat : 0 < n := by omega
  have hα : 0 ≤ α := by dsimp [α]; exact div_nonneg p.pos.le hn0.le
  classical
  refine ⟨Cs,H0,H,hCs,hH0,rfl,hH,hs,hSob,?_⟩
  intro a M ha ha1 hM
  obtain ⟨C,B,hC,hB,hCeq,hBeq,_,_⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.level_iteration_recurrence
      (μ := (volume : Measure (PParabolic.Space n × ℝ))) n (by omega : 0 < n) p a M H ha1 hM hH
  refine ⟨C,B,hCeq,hBeq,hC,hB,?_⟩
  intro r hr x₀ t₀ μ U hU hQ u hu hfloor
  have hvolumeQ : volume
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p) =
      ENNReal.ofReal ((2:ℝ)^n*r^((n:ℝ)+p.val)) := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder_volume p x₀ t₀ hr.le]
    congr 1
    calc
      (2*r)^n*Real.rpow r p.val = 2^n*r^n*Real.rpow r p.val := by rw [mul_pow]
      _ = (2:ℝ)^n*r^((n:ℝ)+p.val) := by
        have hrNat : Real.rpow r (n:ℝ) = r^n := Real.rpow_natCast r n
        calc
          2^n*r^n*Real.rpow r p.val =
              2^n*(Real.rpow r (n:ℝ)*Real.rpow r p.val) := by
            rw [← hrNat]
            ring
          _ = 2^n*Real.rpow r ((n:ℝ)+p.val) := by
            exact congrArg (fun z : ℝ => (2:ℝ)^n*z)
              (Real.rpow_add hr (n:ℝ) p.val).symm
  refine ⟨hvolumeQ,?_⟩
  have hQ' := dr4a_source_closure_to_energy_closure p x₀ t₀ r hr hQ
  have hfloor' := dr4a_source_floor_to_energy_floor p x₀ t₀ r μ u hfloor
  obtain ⟨G,hG,hfor⟩ := hdata a M r ha ha1 hM hr x₀ t₀ μ U hU hQ u hu hfloor
  let Q := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p
  let μQ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  have hQmeas : MeasurableSet Q := by
    dsimp only [Q]
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_open_compact x₀ hr).1.measurableSet.prod
      isOpen_Ioo.measurableSet
  have hQsubU : Q ⊆ U := fun y hy => hQ (subset_closure hy)
  have hμQle : μQ ≤ volume.restrict U := by
    dsimp only [μQ]
    exact Measure.restrict_mono_set volume hQsubU
  have huQ : AEStronglyMeasurable u μQ := hu.1.1.mono_measure hμQle
  have hArec := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.level_iteration_recurrence
    (μ := μQ) n hnNat p a M H ha1 hM hH
  obtain ⟨C1,B1,hC1,hB1,hCeq1,hBeq1,_,hrec⟩ := hArec
  have hCeq01 : C = C1 := hCeq.trans hCeq1.symm
  have hBeq01 : B = B1 := by rw [hBeq,hBeq1]
  have hAmeas (j : ℕ) :
      NullMeasurableSet
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j) μQ := by
    let Qj := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j
    let k := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a j
    have hQj : MeasurableSet Qj := by
      obtain ⟨hD,_⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_open_compact x₀
        (mul_pos hr (lt_of_lt_of_le (by norm_num)
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).1))
      exact hD.measurableSet.prod isOpen_Ioo.measurableSet
    have hset :
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j =
          Qj ∩ {y | u y < k} := by
      ext y
      simp [Qj,k,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet,
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder]
    rw [hset]
    exact hQj.nullMeasurableSet.inter
      (nullMeasurableSet_lt huQ.aemeasurable aemeasurable_const)
  have hnest (j : ℕ) :
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a (j+1) ⊆
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointLowSet_succ_subset p x₀ t₀ hr hM.le ha1.le u μ j
  have hAsubQ (j : ℕ) :
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j ⊆ Q := by
    intro y hy
    exact dr4a_nested_backward_subset p x₀ t₀ r hr j hy.1
  have hmeasureA (j : ℕ) :
      μQ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j) =
        volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j) := by
    rw [Measure.restrict_apply₀ (hAmeas j)]
    rw [Set.inter_eq_left.mpr (hAsubQ j)]
  have hvol (j : ℕ) :
      μQ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j) ≤
        ENNReal.ofReal ((2:ℝ)^n*r^((n:ℝ)+p.val)) := by
    rw [hmeasureA j]
    exact (measure_mono (hAsubQ j)).trans_eq hvolumeQ
  let μx (j : ℕ) := volume.restrict
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j))
  let μt (j : ℕ) := volume.restrict
    (Ioo (t₀-(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j)^p.val) t₀)
  let Qlevel (j : ℕ) :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j
  let Alevel (j : ℕ) :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j
  let rlevel (j : ℕ) := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j
  let Dlevel (j : ℕ) := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ (rlevel j)
  let slevel (j : ℕ) := t₀-(rlevel j)^p.val
  let klevel (j : ℕ) := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a j
  let etalevel (j : ℕ) := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)
  let vlevel (j : ℕ) : PParabolic.Space n × ℝ → ℝ := fun y =>
    etalevel j y*max (klevel j-u y) 0
  let flevel (j : ℕ) : PParabolic.Space n × ℝ → ℝ := fun y =>
    (Qlevel j).indicator (vlevel j) y
  have hlevelRadius (j : ℕ) : 0 < rlevel j := by
    dsimp [rlevel,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius]
    exact mul_pos hr (lt_of_lt_of_le (by norm_num)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).1)
  have hDopen (j : ℕ) : IsOpen (Dlevel j) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_open_compact x₀ (hlevelRadius j)).1
  have hDbounded (j : ℕ) : Bornology.IsBounded (Dlevel j) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_open_compact x₀
      (hlevelRadius j)).2.isBounded.subset subset_closure
  have hQlevelMeas (j : ℕ) : MeasurableSet (Qlevel j) := by
    dsimp [Qlevel,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder]
    exact hDopen j |>.measurableSet.prod isOpen_Ioo.measurableSet
  have hQlevelSub (j : ℕ) : Qlevel j ⊆ Q := by
    intro y hy
    exact dr4a_nested_backward_subset p x₀ t₀ r hr j hy
  have hAlevelMeas (j : ℕ) : NullMeasurableSet (Alevel j) μQ := hAmeas j
  have hAlevelSub (j : ℕ) : Alevel j ⊆ Q := hAsubQ j
  have hAsubQlevel (j : ℕ) : Alevel j ⊆ Qlevel j := by
    intro y hy
    exact hy.1
  have hsourceMeasure (j : ℕ) : μQ (Alevel j) = volume (Alevel j) := hmeasureA j
  have hsourceVolBound (j : ℕ) : volume (Alevel j) ≤
      ENNReal.ofReal ((2:ℝ)^n*r^((n:ℝ)+p.val)) := by
    rw [← hsourceMeasure j]
    exact hvol j
  obtain ⟨Cn,Cp,hCnEq,hCpEq,hCnPos,hCpPos,hcutoffData⟩ := hcutoff
  have hcutoffLevel (j : ℕ) := hcutoffData r hr x₀ t₀ j
  have hcutoffParts (j : ℕ) :
      (∀ x t, dist x x₀ < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1) →
        t₀-(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1))^p.val < t → t < t₀ →
        etalevel j (x,t)=1) ∧ ContDiff ℝ (⊤:ℕ∞) (etalevel j) := by
    rcases hcutoffLevel j with ⟨hEtaProps,_,_,_,_,_,hEtaOne,_,_,_,_⟩
    rcases hEtaProps with ⟨hEtaSmooth,_,_,_⟩
    exact ⟨by simpa [etalevel] using hEtaOne,hEtaSmooth⟩
  have hVmeas (j : ℕ) : AEStronglyMeasurable (vlevel j) μQ := by
    have heta : AEStronglyMeasurable (etalevel j) μQ :=
      (hcutoffParts j).2.continuous.aestronglyMeasurable
    have hpos : AEStronglyMeasurable (fun y => max (klevel j-u y) 0) μQ :=
      (continuous_id.max continuous_const).comp_aestronglyMeasurable
        (aestronglyMeasurable_const.sub huQ)
    exact (heta.mul hpos)
  have hfmeas (j : ℕ) : AEStronglyMeasurable (flevel j) μQ :=
    (hVmeas j).indicator (hQlevelMeas j)
  have hAlevelNest (j : ℕ) : Alevel (j+1) ⊆ Alevel j := hnest j
  have hlevelGap (j : ℕ) : klevel j-klevel (j+1) = (1-a)*M/(2:ℝ)^(j+1) := by
    simpa [klevel] using
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel_gap μ M a j
  have hgap (j : ℕ) (y : PParabolic.Space n × ℝ) (hy : y ∈ Alevel (j+1)) :
      (1-a)*M/(2:ℝ)^(j+1) ≤ flevel j y := by
    have hyQ : y ∈ Qlevel j := by
      apply hAsubQlevel j
      exact hAlevelNest j hy
    have hradNext : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1) :=
      hlevelRadius (j+1)
    have hspace : dist y.1 x₀ < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1) := by
      rw [dist_eq_norm]
      apply (pi_norm_lt_iff hradNext).2
      intro i
      simpa [Qlevel,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder,
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube,
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius] using hy.1.1 i
    have hetaOne := (hcutoffParts j).1 y.1 y.2 hspace hy.1.2.1 hy.1.2.2
    have hkorder : klevel (j+1) ≤ klevel j := by
      exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel_antitone hM.le ha1.le
        (Nat.le_succ j)
    have hmax : max (klevel j-u y) 0 = klevel j-u y :=
      max_eq_left (sub_nonneg.mpr (le_trans (le_of_lt hy.2) hkorder))
    have hv : vlevel j y = klevel j-u y := by
      dsimp [vlevel]
      rw [hetaOne,hmax]
      ring
    simp [flevel,hyQ,hv]
    rw [← hlevelGap j]
    linarith [hy.2]
  have hmomentSource (j : ℕ) :
      (∫⁻ y, ‖vlevel j y‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ))
        ∂volume.restrict (Qlevel j)) ≤
        ENNReal.ofReal H *
          (ENNReal.ofReal ((M^p.val+M^2)*(2:ℝ)^(p.val*(j:ℝ))*r^(-p.val)) *
            volume (Alevel j))^(1+p.val/(n:ℝ)) := by
    have hStep := hfor j
    rcases hStep with ⟨hEnergyData,henergy⟩
    rcases hEnergyData with ⟨hE,hslices⟩
    let μxj := μx j
    let μtj := μt j
    let μprodj := μxj.prod μtj
    let Fj : ℝ → ℝ≥0∞ := fun t => ∫⁻ x in Dlevel j,
      ENNReal.ofReal (vlevel j (x,t)^2)
    let scalej : ℝ := (2:ℝ)^(p.val*(j:ℝ))*r^(-p.val)*(M^p.val+M^2)
    let Pj : ℝ≥0∞ := ENNReal.ofReal scalej*volume (Alevel j)
    let Ej : ℝ≥0∞ := ENNReal.ofReal H0*Pj
    have henergy' : essSup Fj μtj +
        ∫⁻ y, ENNReal.ofReal (‖(fun z =>
          (etalevel j z • (if u z < klevel j then -G z else 0) +
            max (klevel j-u z) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (etalevel j) z)) y‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Dlevel j) (slevel j) t₀ ≤ Ej := by
      simpa [Fj,Pj,Ej,scalej,vlevel,klevel,etalevel,Dlevel,slevel,
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,← mul_assoc] using henergy
    have hSupBound : essSup Fj μtj ≤ Ej :=
      (le_add_right le_rfl).trans henergy'
    have hPjFinite : Pj ≠ ⊤ := by
      dsimp [Pj]
      apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsourceVolBound j)
    have hEjFinite : Ej ≠ ⊤ := by
      dsimp [Ej]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPjFinite
    have hSupFinite : essSup Fj μtj ≠ ⊤ :=
      ne_top_of_le_ne_top hEjFinite hSupBound
    have hsliceFull : ∀ᵐ t ∂μtj,
        ∃ f : PParabolic.FunctionSpaces.W10pFunction (Dlevel j) p.q,
          (fun x => vlevel j (x,t)) =ᵐ[μxj] f.toFun ∧
          (fun x => (etalevel j (x,t) • (if u (x,t) < klevel j then -G (x,t) else 0) +
              max (klevel j-u (x,t)) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (etalevel j) (x,t))) =ᵐ[μxj]
            (fun x => PParabolic.HilbertVec.ofVec (f.grad x)) ∧
          MemLp (fun x => vlevel j (x,t)) 2 μxj := by
      filter_upwards [hslices,ENNReal.ae_le_essSup (μ:=μtj) Fj] with t hslice hF
      rcases hslice with ⟨f,hvalue,hgrad⟩
      have hvmeas : AEStronglyMeasurable (fun x => vlevel j (x,t)) μxj :=
        f.toW1pFunction.memLp.aestronglyMeasurable.congr hvalue.symm
      have hFfinite : Fj t < ⊤ :=
        lt_of_le_of_lt hF (lt_top_iff_ne_top.mpr hSupFinite)
      have hFnotTop : Fj t ≠ ⊤ := ne_of_lt hFfinite
      have hFmeas : AEMeasurable
          (fun x => ENNReal.ofReal (vlevel j (x,t)^2)) μxj :=
        (hvmeas.aemeasurable.pow_const 2).ennreal_ofReal
      have hInt : Integrable (fun x => vlevel j (x,t)^2) μxj := by
        have hh := integrable_toReal_of_lintegral_ne_top hFmeas (by
          simpa [Fj,μxj] using hFnotTop)
        convert hh using 1
        funext x
        exact (ENNReal.toReal_ofReal (sq_nonneg (vlevel j (x,t)))).symm
      exact ⟨f,hvalue,hgrad,(memLp_two_iff_integrable_sq hvmeas).2 hInt⟩
    have hsupEq (t : ℝ) : Fj t =
        ∫⁻ x in Dlevel j, ‖vlevel j (x,t)‖ₑ^(2:ℝ) ∂volume := by
      apply lintegral_congr_ae
      filter_upwards with x
      exact (by
        rw [Real.enorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (vlevel j (x,t))) (by norm_num),
          Real.rpow_two, sq_abs])
    have hessEq : essSup Fj μtj =
        essSup (fun t => ∫⁻ x in Dlevel j, ‖vlevel j (x,t)‖ₑ^(2:ℝ) ∂volume) μtj :=
      essSup_congr_ae (ae_of_all μtj fun t => hsupEq t)
    have hSupFiniteD : essSup (fun t => ∫⁻ x in Dlevel j,
        ‖vlevel j (x,t)‖ₑ^(2:ℝ) ∂volume) μtj ≠ ⊤ := by
      rw [← hessEq]
      exact hSupFinite
    have hSupFiniteSob : essSup (fun t => ∫⁻ x, ‖vlevel j (x,t)‖ₑ^(2:ℝ)
        ∂volume.restrict (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ (rlevel j)))
        (volume.restrict (Ioo (slevel j) t₀)) ≠ ⊤ := by
      simpa [μtj,Dlevel,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube] using hSupFiniteD
    have hJoint : AEStronglyMeasurable (vlevel j)
        ((volume.restrict (Dlevel j)).prod (volume.restrict (Ioo (slevel j) t₀))) := by
      simpa [vlevel,klevel,etalevel,Dlevel,slevel,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using
        hE.value_memLp.aestronglyMeasurable
    have hGradMem : MemLp
        (fun z => etalevel j z • (if u z < klevel j then -G z else 0) +
          max (klevel j-u z) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (etalevel j) z)
        p.q ((volume.restrict (Dlevel j)).prod (volume.restrict (Ioo (slevel j) t₀))) := by
      simpa [vlevel,klevel,etalevel,Dlevel,slevel,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using
        hE.gradient_memLp
    have hSobIneq := hSob x₀ (rlevel j) (hlevelRadius j) (slevel j) t₀
      (by dsimp [slevel]; exact sub_lt_self _ (Real.rpow_pos_of_pos (hlevelRadius j) _))
      (vlevel j)
      (fun z => etalevel j z • (if u z < klevel j then -G z else 0) +
        max (klevel j-u z) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (etalevel j) z)
      hJoint hGradMem hsliceFull hSupFiniteSob
    have hessEqK : essSup (fun t => ∫⁻ x in
        {x | ∀ i, |x i-x₀ i| < rlevel j}, ‖vlevel j (x,t)‖ₑ^(2:ℝ))
        (volume.restrict (Ioo (slevel j) t₀)) = essSup Fj μtj := by
      simpa [Fj,μtj,Dlevel,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube] using hessEq.symm
    have hmuProd :
        (volume.restrict (Dlevel j)).prod (volume.restrict (Ioo (slevel j) t₀)) =
          volume.restrict (Qlevel j) := by
      dsimp [Qlevel,Dlevel,slevel,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder]
      rw [Measure.prod_restrict,← Measure.volume_eq_prod]
      rfl
    have hSobMoment :
        (∫⁻ y, ‖vlevel j y‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ))
          ∂volume.restrict (Qlevel j)) ≤
        ENNReal.ofReal Cs * (essSup Fj μtj)^α *
          ∫⁻ y, ‖(fun z =>
            (etalevel j z • (if u z < klevel j then -G z else 0) +
              max (klevel j-u z) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (etalevel j) z)) y‖ₑ^p.val
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Dlevel j) (slevel j) t₀ := by
      rw [← hmuProd]
      rw [hessEqK] at hSobIneq
      simpa [μxj,μtj,Dlevel,rlevel,slevel,
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube,
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hSobIneq
    have hGradBound :
        ∫⁻ y, ENNReal.ofReal (‖(fun z =>
          (etalevel j z • (if u z < klevel j then -G z else 0) +
            max (klevel j-u z) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (etalevel j) z)) y‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Dlevel j) (slevel j) t₀ ≤ Ej := by
      exact (le_add_left le_rfl).trans henergy'
    have hgradNormEq :
        (∫⁻ y, ‖(fun z =>
          (etalevel j z • (if u z < klevel j then -G z else 0) +
            max (klevel j-u z) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (etalevel j) z)) y‖ₑ^p.val
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Dlevel j) (slevel j) t₀) =
        ∫⁻ y, ENNReal.ofReal (‖(fun z =>
          (etalevel j z • (if u z < klevel j then -G z else 0) +
            max (klevel j-u z) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (etalevel j) z)) y‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Dlevel j) (slevel j) t₀ := by
      apply lintegral_congr_ae
      filter_upwards with y
      calc
        ‖(fun z => (etalevel j z • (if u z < klevel j then -G z else 0) +
            max (klevel j-u z) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (etalevel j) z)) y‖ₑ^p.val =
          ENNReal.ofReal (‖(fun z => (etalevel j z • (if u z < klevel j then -G z else 0) +
            max (klevel j-u z) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (etalevel j) z)) y‖)^p.val := by
              exact congrArg (fun z : ℝ≥0∞ => z^p.val)
                (ofReal_norm (x := (fun z =>
                  (etalevel j z • (if u z < klevel j then -G z else 0) +
                    max (klevel j-u z) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (etalevel j) z)) y)).symm
        _ = ENNReal.ofReal (‖(fun z => (etalevel j z • (if u z < klevel j then -G z else 0) +
            max (klevel j-u z) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (etalevel j) z)) y‖^p.val) :=
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le
    have hGradNormBound := hgradNormEq.trans_le hGradBound
    have hSupP : (essSup Fj μtj)^α ≤ Ej^α := ENNReal.rpow_le_rpow hSupBound hα
    have hMomentE :
        (∫⁻ y, ‖vlevel j y‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ))
          ∂volume.restrict (Qlevel j)) ≤ ENNReal.ofReal Cs * Ej^α * Ej := by
      calc
        _ ≤ ENNReal.ofReal Cs * (essSup Fj μtj)^α *
            ∫⁻ y, ‖(fun z =>
              (etalevel j z • (if u z < klevel j then -G z else 0) +
                max (klevel j-u z) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (etalevel j) z)) y‖ₑ^p.val
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Dlevel j) (slevel j) t₀ := hSobMoment
        _ ≤ ENNReal.ofReal Cs * Ej^α * Ej := by
          calc
            _ = ENNReal.ofReal Cs*((essSup Fj μtj)^α *
                ∫⁻ y, ‖(fun z => (etalevel j z •
                  (if u z < klevel j then -G z else 0) +
                  max (klevel j-u z) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (etalevel j) z)) y‖ₑ^p.val
                  ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Dlevel j) (slevel j) t₀) := by ring
            _ ≤ ENNReal.ofReal Cs*(Ej^α*Ej) := by gcongr
            _ = ENNReal.ofReal Cs*Ej^α*Ej := by rw [mul_assoc]
    have hPower : Ej^α*Ej = (ENNReal.ofReal H0)^(1+α)*Pj^(1+α) := by
      dsimp [Ej]
      calc
        (ENNReal.ofReal H0*Pj)^α*(ENNReal.ofReal H0*Pj) =
            ((ENNReal.ofReal H0)^α*Pj^α)*(ENNReal.ofReal H0*Pj) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hα]
        _ = ((ENNReal.ofReal H0)^α*ENNReal.ofReal H0)*
              (Pj^α*Pj) := by ac_rfl
        _ = (ENNReal.ofReal H0)^(1+α)*Pj^(1+α) := by
              have hHpow : (ENNReal.ofReal H0)^α*ENNReal.ofReal H0 =
                  (ENNReal.ofReal H0)^(α+1) := by
                calc
                  _ = (ENNReal.ofReal H0)^α*(ENNReal.ofReal H0)^(1:ℝ) :=
                    congrArg (fun z : ℝ≥0∞ => (ENNReal.ofReal H0)^α*z)
                      (ENNReal.rpow_one (ENNReal.ofReal H0)).symm
                  _ = (ENNReal.ofReal H0)^(α+1) :=
                    (ENNReal.rpow_add_of_nonneg (x:=ENNReal.ofReal H0) α 1 hα zero_le_one).symm
              have hPpow : Pj^α*Pj = Pj^(α+1) := by
                calc
                  _ = Pj^α*Pj^(1:ℝ) :=
                    congrArg (fun z : ℝ≥0∞ => Pj^α*z) (ENNReal.rpow_one Pj).symm
                  _ = Pj^(α+1) :=
                    (ENNReal.rpow_add_of_nonneg (x:=Pj) α 1 hα zero_le_one).symm
              rw [hHpow,hPpow]
              congr 1 <;> congr 1 <;> ring
    have hconst : ENNReal.ofReal Cs*(ENNReal.ofReal H0)^(1+α) = ENNReal.ofReal H := by
      dsimp [H,α]
      rw [ENNReal.ofReal_rpow_of_nonneg hH0.le (by positivity),
        ← ENNReal.ofReal_mul hCs.le]
    have hscale : scalej = (M^p.val+M^2)*(2:ℝ)^(p.val*(j:ℝ))*r^(-p.val) := by
      dsimp [scalej]
      ring
    have hmain :
        (∫⁻ y, ‖vlevel j y‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ))
          ∂volume.restrict (Qlevel j)) ≤
        ENNReal.ofReal H *
          (ENNReal.ofReal ((M^p.val+M^2)*(2:ℝ)^(p.val*(j:ℝ))*r^(-p.val))*
            volume (Alevel j))^(1+p.val/(n:ℝ)) := by
      calc
        _ ≤ ENNReal.ofReal Cs*Ej^α*Ej := hMomentE
        _ = ENNReal.ofReal H *
            (ENNReal.ofReal ((M^p.val+M^2)*(2:ℝ)^(p.val*(j:ℝ))*r^(-p.val))*
              volume (Alevel j))^(1+p.val/(n:ℝ)) := by
          calc
            ENNReal.ofReal Cs*Ej^α*Ej = ENNReal.ofReal Cs*(Ej^α*Ej) := by rw [mul_assoc]
            _ = ENNReal.ofReal Cs*((ENNReal.ofReal H0)^(1+α)*Pj^(1+α)) :=
              congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal Cs*z) hPower
            _ = (ENNReal.ofReal Cs*(ENNReal.ofReal H0)^(1+α))*Pj^(1+α) := by rw [mul_assoc]
            _ = ENNReal.ofReal H * Pj^(1+α) := by rw [hconst]
            _ = ENNReal.ofReal H *
                (ENNReal.ofReal ((M^p.val+M^2)*(2:ℝ)^(p.val*(j:ℝ))*r^(-p.val))*
                  volume (Alevel j))^(1+p.val/(n:ℝ)) := by
              simp [Pj,scalej,hscale,α]
    simpa [Pj,scalej,α,hscale,Real.rpow_add] using hmain
  have hQjRestrict (j : ℕ) : μQ.restrict (Qlevel j) = volume.restrict (Qlevel j) := by
    dsimp [μQ]
    exact Measure.restrict_restrict_of_subset (hQlevelSub j)
  have hmomentRec (j : ℕ) :
      (∫⁻ y, ‖flevel j y‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂μQ) ≤
        ENNReal.ofReal H *
          (ENNReal.ofReal ((M^p.val+M^2)*(2:ℝ)^(p.val*(j:ℝ))*r^(-p.val))*
            μQ (Alevel j))^(1+p.val/(n:ℝ)) := by
    calc
      _ = ∫⁻ y, (Qlevel j).indicator
          (fun z => ‖vlevel j z‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ))) y ∂μQ := by
        apply lintegral_congr_ae
        exact Eventually.of_forall fun y => by
          have hexpPos : 0 < p.val*((n:ℝ)+2)/(n:ℝ) := by positivity
          by_cases hy : y ∈ Qlevel j <;> simp [flevel,hy,hexpPos]
      _ = ∫⁻ y, ‖vlevel j y‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ))
          ∂μQ.restrict (Qlevel j) := by rw [lintegral_indicator (hQlevelMeas j)]
      _ = ∫⁻ y, ‖vlevel j y‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ))
          ∂volume.restrict (Qlevel j) := by rw [hQjRestrict j]
      _ ≤ ENNReal.ofReal H *
          (ENNReal.ofReal ((M^p.val+M^2)*(2:ℝ)^(p.val*(j:ℝ))*r^(-p.val))*
            volume (Alevel j))^(1+p.val/(n:ℝ)) := hmomentSource j
      _ = _ := by rw [hsourceMeasure j]
  have hrec' := hrec r hr Alevel flevel hAlevelMeas hAlevelNest hvol hfmeas hgap hmomentRec
  have hzeroSupport (j : ℕ) : ∀ y, y ∈ Qlevel j → y ∉ Alevel j →
      vlevel j y = 0 := by
    intro y hyQ hnot
    have hnotlevel : ¬ u y < klevel j := by
      intro hlt
      apply hnot
      change y ∈ Qlevel j ∧ u y < klevel j
      exact ⟨hyQ,hlt⟩
    have huk : klevel j ≤ u y := le_of_not_gt hnotlevel
    have hmax : max (klevel j-u y) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr huk)
    simp [vlevel,hmax]
  have hgapV (j : ℕ) (y : PParabolic.Space n × ℝ)
      (hy : y ∈ Alevel (j+1)) :
      (1-a)*M/(2:ℝ)^(j+1) ≤ vlevel j y := by
    have hyQ : y ∈ Qlevel j := hAsubQlevel j (hAlevelNest j hy)
    have hfi := hgap j y hy
    simpa [flevel,hyQ] using hfi
  refine ⟨G,hG,?_⟩
  intro j
  have hlast := (hrec' j).2.2.2.2
  rw [hsourceMeasure j,hsourceMeasure (j+1),← hCeq01,← hBeq01] at hlast
  rcases hfor j with ⟨⟨henergyCarrier,hslices⟩,henergyBound⟩
  exact ⟨⟨⟨henergyCarrier,hslices⟩,
      ⟨henergyBound,⟨hmomentSource j,⟨hzeroSupport j,
        ⟨hlevelGap j,hgapV j⟩⟩⟩⟩⟩,hlast⟩

private theorem dr4a_lower_bound_of_fraction_tendsto {n : ℕ} (p : PParabolic.Exponent)
    (x₀ : PParabolic.Space n) (t₀ : ℝ) {r μ M a : ℝ} (hr : 0 < r) (hM : 0 < M)
    (ha : a < 1) (u : PParabolic.Space n × ℝ → ℝ)
    (hY : Tendsto (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardFraction
      x₀ t₀ r p u μ M a) atTop (𝓝 0)) :
    volume {y | y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ (3*r/4) p ∧
      u y < μ+a*M} = 0 ∧
    ∀ᵐ y ∂volume.restrict
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ (3*r/4) p),
      μ+a*M ≤ u y := by
  let E := {y | y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ (3*r/4) p ∧
    u y < μ+a*M}
  let Y := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardFraction x₀ t₀ r p u μ M a
  let T := (2:ℝ)^n*r^((n:ℝ)+p.val)
  have hsub (j : ℕ) : E ⊆
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j := by
    have hrad0 : (3/4:ℝ) < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j := by
      dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius]
      have h := pow_pos (by norm_num : (0:ℝ)<1/2) (j+2)
      linarith only [h]
    have hrad : 3*r/4 < r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j := by
      have h := mul_lt_mul_of_pos_left hrad0 hr
      linarith only [h]
    have hpow : Real.rpow (3*r/4) p.val <
        Real.rpow (r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j) p.val :=
      Real.rpow_lt_rpow (by positivity) hrad p.pos
    have hlev : μ+a*M ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a j := by
      dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel]
      exact le_add_of_nonneg_right
        (div_nonneg (mul_nonneg (sub_nonneg.mpr ha.le) hM.le) (by positivity))
    intro y hy
    exact ⟨⟨fun i => (hy.1.1 i).trans hrad,
      (sub_lt_sub_left hpow t₀).trans hy.1.2.1,hy.1.2.2⟩,hy.2.trans_le hlev⟩
  have hAtop (j : ℕ) :
      volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j) ≠ ⊤ := by
    have hR : 0 < r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j :=
      mul_pos hr (lt_of_lt_of_le (by norm_num)
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).1)
    apply ne_top_of_le_ne_top _ (measure_mono (show
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j ⊆
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j from
          fun _ hy => hy.1))
    change volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀
      (r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j) p) ≠ ⊤
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder_volume p x₀ t₀ hR.le]
    exact ENNReal.ofReal_ne_top
  have hEtop : volume E ≠ ⊤ :=
    ne_top_of_le_ne_top (hAtop 0) (measure_mono (hsub 0))
  have hYpos (j : ℕ) : 0 ≤ Y j :=
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hAY (j : ℕ) :
      (volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j)).toReal ≤
        Y j*T := by
    have hV := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_nested_volume_bounds p x₀ t₀ hr j
    change _ ≤ (_/(volume
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j)).toReal)*T
    calc
      _ = ((volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j)).toReal /
          (volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j)).toReal) *
            (volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j)).toReal :=
        (div_mul_cancel₀ _ hV.1.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hV.2.2 (hYpos j)
  have hbound (j : ℕ) : (volume E).toReal ≤ Y j*T :=
    (ENNReal.toReal_mono (hAtop j) (measure_mono (hsub j))).trans (hAY j)
  have hlim : Tendsto (fun j => Y j*T) atTop (𝓝 0) := by
    simpa only [zero_mul] using hY.mul_const T
  have hzero : (volume E).toReal = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hbound) ENNReal.toReal_nonneg
  have hEzero : volume E = 0 := by
    have h := ENNReal.ofReal_toReal hEtop
    rw [hzero,ENNReal.ofReal_zero] at h
    exact h.symm
  have hmeas : MeasurableSet
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ (3*r/4) p) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_open_compact x₀
      (by positivity : 0 < 3*r/4)).1.measurableSet.prod measurableSet_Ioo
  have heq : {y | ¬ μ+a*M ≤ u y} ∩
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ (3*r/4) p = E := by
    ext y
    simp only [E,mem_inter_iff,mem_ofPred_eq,not_le]
    exact and_comm
  have hAE : ∀ᵐ y ∂volume.restrict
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ (3*r/4) p), μ+a*M ≤ u y := by
    rw [ae_iff,Measure.restrict_apply' hmeas]
    rw [heq]
    exact hEzero
  exact ⟨hEzero,hAE⟩

private theorem dr4a_step1_claim3 (n : ℕ) (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ Cs H0 H : ℝ, 0 < Cs ∧ 0 < H0 ∧
      H = Cs*H0^(1+p.val/(n:ℝ)) ∧ 0 < H ∧
      1 < p.val*((n:ℝ)+2)/(n:ℝ) ∧
      (∀ (x₀ : PParabolic.Space n) (R : ℝ), 0 < R →
        ∀ (a b : ℝ), a < b →
        let K : Set (PParabolic.Space n) := {x | ∀ i, |x i-x₀ i| < R}
        let μx : Measure (PParabolic.Space n) := volume.restrict K
        let μt : Measure ℝ := volume.restrict (Ioo a b)
        let μ : Measure (PParabolic.Space n × ℝ) := μx.prod μt
        ∀ (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          AEStronglyMeasurable v μ → MemLp g p.q μ →
          (∀ᵐ t ∂μt, ∃ u : PParabolic.FunctionSpaces.W10pFunction K p.q,
            (fun x => v (x,t)) =ᵐ[μx] u.toFun ∧
            (fun x => g (x,t)) =ᵐ[μx] (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) ∧
            MemLp (fun x => v (x,t)) 2 μx) →
          essSup (fun t => ∫⁻ x, ‖v (x,t)‖ₑ^(2:ℝ) ∂μx) μt ≠ ⊤ →
          ∫⁻ z, ‖v z‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂μ ≤
            ENNReal.ofReal Cs *
              (essSup (fun t => ∫⁻ x, ‖v (x,t)‖ₑ^(2:ℝ) ∂μx) μt)^(p.val/(n:ℝ)) *
                ∫⁻ z, ‖g z‖ₑ^p.val ∂μ) ∧
      ∀ (a M : ℝ), 0 < a → a < 1 → 0 < M →
        ∃ C B ν : ℝ,
          C = 2*H^(1/(p.val*((n:ℝ)+2)/(n:ℝ))) *
              (M^p.val+M^2)^((1+p.val/(n:ℝ))/(p.val*((n:ℝ)+2)/(n:ℝ))) *
              (2:ℝ)^((n:ℝ)/((n:ℝ)+2))/((1-a)*M) ∧
          B = (2:ℝ)^(1+p.val*((1+p.val/(n:ℝ))/(p.val*((n:ℝ)+2)/(n:ℝ)))) ∧
          0 < C ∧ 1 < B ∧ 0 < ν ∧ ν < 1 ∧
          ν < min 1 (C^(-((n:ℝ)+2))*B^(-((n:ℝ)+2)^2)) ∧
          ∀ (r : ℝ) (hr : 0 < r),
          ∀ (x₀ : PParabolic.Space n) (t₀ μ : ℝ) (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
          closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p) ⊆ U →
          ∀ (u : PParabolic.Space n × ℝ → ℝ), PParabolic.IsWeakSupersolution p U u →
          (∀ᵐ y ∂volume.restrict
            (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p), μ ≤ u y) →
          let V : ℝ := (2:ℝ)^n*r^((n:ℝ)+p.val)
          let Y : ℕ → ℝ := fun j =>
            (volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet
              x₀ t₀ r p u μ M a j)).toReal/V
          let A₀ : Set (PParabolic.Space n × ℝ) :=
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a 0
          volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p) =
            ENNReal.ofReal V ∧
          A₀ ⊆ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p ∩
            {y | u y ≤ μ+M}) ∧
          (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.IsWeakSupersolutionWith p U u G ∧
            ∀ j : ℕ,
              let rj := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j
              let D := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ rj
              let s := t₀-rj^p.val
              let Qj := D ×ˢ Ioo s t₀
              let k := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a j
              let A := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j
              let η := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j
                (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
                (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)
              let w : PParabolic.Space n × ℝ → ℝ := fun y => max (k-u y) 0
              let v : PParabolic.Space n × ℝ → ℝ := fun y => η y*w y
              let Hv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
                η y • (if u y < k then -G y else 0) +
                  w y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
              let scale : ℝ := 2^(p.val*(j:ℝ))*r^(-p.val)*(M^p.val+M^2)
              let Vj : ℝ := (2:ℝ)^n*r^((n:ℝ)+p.val)
              let Yj : ℕ → ℝ := fun i =>
                (volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet
                  x₀ t₀ r p u μ M a i)).toReal/Vj
              (((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D s t₀ v Hv ∧
                ∀ᵐ t ∂volume.restrict (Ioo s t₀),
                  ∃ f : PParabolic.FunctionSpaces.W10pFunction D p.q,
                    (fun x => v (x,t)) =ᵐ[volume.restrict D] f.toFun ∧
                    (fun x => Hv (x,t)) =ᵐ[volume.restrict D]
                      (fun x => PParabolic.HilbertVec.ofVec (f.grad x))) ∧
               (essSup (fun t => ∫⁻ x in D, ENNReal.ofReal (v (x,t)^2))
                    (volume.restrict (Ioo s t₀)) +
                  ∫⁻ y, ENNReal.ofReal (‖Hv y‖^p.val)
                    ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t₀ ≤
                    ENNReal.ofReal H0 * ENNReal.ofReal scale * volume A) ∧
               (∫⁻ y, ‖v y‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂volume.restrict Qj ≤
                 ENNReal.ofReal H *
                   (ENNReal.ofReal ((M^p.val+M^2)*(2:ℝ)^(p.val*(j:ℝ))*r^(-p.val)) *
                     volume A)^(1+p.val/(n:ℝ))) ∧
               (∀ y, y ∈ Qj → y ∉ A → v y = 0) ∧
               k - PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a (j+1) =
                 (1-a)*M/(2:ℝ)^(j+1) ∧
               (∀ y, y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet
                  x₀ t₀ r p u μ M a (j+1) →
                  (1-a)*M/(2:ℝ)^(j+1) ≤ v y)) ∧
              Yj (j+1) ≤ C*B^j*Yj j^(1+1/((n:ℝ)+2)))) ∧
          (volume {y | y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p ∧
            u y ≤ μ+M} ≤ ENNReal.ofReal ν *
              volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p) →
          Y 0 ≤ ν ∧
          Filter.Tendsto Y Filter.atTop (nhds 0) ∧
          (∀ j : ℕ,
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a (j+1) ⊆
              PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j) ∧
          (∀ y, y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ (3*r/4) p →
            u y < μ+a*M →
            ∀ j : ℕ,
              y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j) ∧
          volume {y | y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ (3*r/4) p ∧
            u y < μ+a*M} = 0 ∧
          ∀ᵐ y ∂volume.restrict
            (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ (3*r/4) p),
            μ+a*M ≤ u y) := by
  obtain ⟨Cs,H0,H,hCs,hH0,hHeq,hH,hs,hSob,hdata⟩ :=
    dr4a_step1_claim2 n hn p
  refine ⟨Cs,H0,H,hCs,hH0,hHeq,hH,hs,hSob,?_⟩
  intro a M ha ha1 hM
  obtain ⟨C,B,hCeq,hBeq,hC,hB,hsource⟩ := hdata a M ha ha1 hM
  let Cuse := C+1
  let N : ℝ := (n:ℝ)+2
  let threshold : ℝ := min 1 (Cuse^(-N)*B^(-N^2)) / 2
  have hN : 0 < N := by dsimp [N]; positivity
  have hCuse : 0 < Cuse := by dsimp [Cuse]; linarith
  have hCuseLe : C ≤ Cuse := by dsimp [Cuse]; linarith
  have hthreshold : 0 < threshold := by
    dsimp [threshold]
    apply half_pos
    exact lt_min (by norm_num) (mul_pos
      (Real.rpow_pos_of_pos hCuse _) (Real.rpow_pos_of_pos (zero_lt_one.trans hB) _))
  have hthresholdLtOne : threshold < 1 := by
    dsimp [threshold]
    have hmin : min 1 (Cuse^(-N)*B^(-N^2)) ≤ 1 := min_le_left _ _
    linarith
  have hthresholdSmall : threshold < Cuse^(-N)*B^(-N^2) := by
    dsimp [threshold]
    have hmin : min 1 (Cuse^(-N)*B^(-N^2)) ≤ Cuse^(-N)*B^(-N^2) := min_le_right _ _
    have hminpos : 0 < min 1 (Cuse^(-N)*B^(-N^2)) := by
      have hh := hthreshold
      dsimp [threshold] at hh
      linarith
    linarith
  have hCusePow : Cuse^(-N) ≤ C^(-N) :=
    Real.rpow_le_rpow_of_nonpos hC (by dsimp [Cuse]; linarith)
      (by dsimp [N]; linarith)
  have hcrit : Cuse^(-N)*B^(-N^2) ≤ C^(-N)*B^(-N^2) :=
    mul_le_mul_of_nonneg_right hCusePow
      (Real.rpow_nonneg (le_of_lt (lt_trans (by norm_num) hB)) _)
  have hthresholdLtCrit : threshold < C^(-N)*B^(-N^2) :=
    lt_of_lt_of_le hthresholdSmall hcrit
  have hthresholdMin : threshold < min 1 (C^(-N)*B^(-N^2)) :=
    lt_min hthresholdLtOne hthresholdLtCrit
  refine ⟨C,B,threshold,hCeq,hBeq,hC,hB,hthreshold,hthresholdLtOne,hthresholdMin,?_⟩
  intro r hr x₀ t₀ μ U hU hQ u hu hfloor
  rcases hsource r hr x₀ t₀ μ U hU hQ u hu hfloor with
    ⟨hvolumeSource,⟨G,hG,hfor⟩⟩
  let Q := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p
  let V := (2:ℝ)^n*r^((n:ℝ)+p.val)
  let Y : ℕ → ℝ := fun j =>
    (volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j)).toReal / V
  have hV : 0 < V := by
    dsimp [V]
    exact mul_pos (pow_pos (by norm_num) n) (Real.rpow_pos_of_pos hr _)
  have hvolQ : volume Q = ENNReal.ofReal V := by
    simpa [Q,V] using hvolumeSource
  have hQtop : volume Q ≠ ⊤ := by rw [hvolQ]; exact ENNReal.ofReal_ne_top
  have hA0sub : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a 0 ⊆
      {y | y ∈ Q ∧ u y ≤ μ+M} := by
    intro y hy
    change y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p 0 ∧
      u y < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a 0 at hy
    have hlevel0 : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a 0 = μ+M := by
      dsimp [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel]
      ring
    refine ⟨?_,?_⟩
    · exact dr4a_nested_backward_subset p x₀ t₀ r hr 0 hy.1
    · calc
        u y ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a 0 := le_of_lt hy.2
        _ = μ+M := hlevel0
  have hA0subset :
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a 0 ⊆
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p ∩
          {y | u y ≤ μ+M}) := by
    change PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a 0 ⊆
      {y | y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p ∧
        u y ≤ μ+M}
    exact hA0sub
  refine ⟨hvolumeSource,hA0subset,⟨G,hG,hfor⟩,?_⟩
  intro hsmall
  have hA0le : volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet
      x₀ t₀ r p u μ M a 0) ≤ ENNReal.ofReal threshold*volume Q := by
    exact (measure_mono hA0sub).trans hsmall
  have hY0 : Y 0 ≤ threshold := by
    have hRtop : ENNReal.ofReal threshold*volume Q ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQtop
    have hto := ENNReal.toReal_mono hRtop hA0le
    rw [ENNReal.toReal_mul,hvolQ,
      ENNReal.toReal_ofReal hthreshold.le,ENNReal.toReal_ofReal hV.le] at hto
    change (volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet
      x₀ t₀ r p u μ M a 0)).toReal / V ≤ threshold
    exact (div_le_iff₀ hV).2 hto
  have hYnonneg (j : ℕ) : 0 ≤ Y j := div_nonneg ENNReal.toReal_nonneg hV.le
  have hrecY (j : ℕ) : Y (j+1) ≤ Cuse*B^j*(Y j)^(1+1/N) := by
    rcases hfor j with ⟨_,hrecj⟩
    have hnorm : Y (j+1) ≤ C*B^j*(Y j)^(1+1/N) := by
      simpa [Y,V,N] using hrecj
    have htail : 0 ≤ B^j*(Y j)^(1+1/N) :=
      mul_nonneg (pow_nonneg (le_of_lt (zero_lt_one.trans hB)) j)
        (Real.rpow_nonneg (hYnonneg j) _)
    calc
      Y (j+1) ≤ C*(B^j*(Y j)^(1+1/N)) := by simpa [mul_assoc] using hnorm
      _ ≤ Cuse*(B^j*(Y j)^(1+1/N)) := mul_le_mul_of_nonneg_right hCuseLe htail
      _ = Cuse*B^j*(Y j)^(1+1/N) := by rw [mul_assoc]
  have hlimY := (PParabolic.Regularity.Internal.nonlinear_iteration_threshold
    N Cuse B hN hCuse hB Y hYnonneg hrecY
      (hY0.trans (le_of_lt hthresholdSmall))).2
  have hEta : 0 < (3/4:ℝ)^((n:ℝ)+p.val) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hfracBound (j : ℕ) :
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardFraction x₀ t₀ r p u μ M a j ≤ Y j /
        (3/4:ℝ)^((n:ℝ)+p.val) := by
    let m := (volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j)).toReal
    let Vj := (volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j)).toReal
    have hVj := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_nested_volume_bounds p x₀ t₀ hr j
    have hVjpos : 0 < Vj := by simpa [Vj] using hVj.1
    have hVjlow : (3/4:ℝ)^((n:ℝ)+p.val)*V ≤ Vj := by
      simpa [Vj,V] using hVj.2.1
    have hm : 0 ≤ m := by dsimp [m]; exact ENNReal.toReal_nonneg
    change m/Vj ≤ (m/V)/((3/4:ℝ)^((n:ℝ)+p.val))
    calc
      _ ≤ m/((3/4:ℝ)^((n:ℝ)+p.val)*V) :=
        div_le_div_of_nonneg_left hm (mul_pos hEta hV) hVjlow
      _ = (m/V)/((3/4:ℝ)^((n:ℝ)+p.val)) := by
        field_simp [hEta.ne',hV.ne']
  have hfracNonneg (j : ℕ) :
      0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardFraction x₀ t₀ r p u μ M a j := by
    have hVj := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_nested_volume_bounds p x₀ t₀ hr j).1
    exact div_nonneg ENNReal.toReal_nonneg hVj.le
  have hfracUpper : Tendsto
      (fun j => Y j/((3/4:ℝ)^((n:ℝ)+p.val))) atTop (𝓝 0) := by
    simpa only [zero_div] using hlimY.div_const ((3/4:ℝ)^((n:ℝ)+p.val))
  have hfrac : Tendsto
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardFraction x₀ t₀ r p u μ M a) atTop (𝓝 0) :=
    squeeze_zero hfracNonneg hfracBound hfracUpper
  have hbad := dr4a_lower_bound_of_fraction_tendsto p x₀ t₀ hr hM ha1 u hfrac
  have hNest (j : ℕ) :
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a (j+1) ⊆
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointLowSet_succ_subset p x₀ t₀ hr hM.le ha1.le u μ j
  have hContain (y : PParabolic.Space n × ℝ)
      (hy : y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ (3*r/4) p)
      (hbelow : u y < μ+a*M) (j : ℕ) :
      y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j := by
    have hrad0 : (3/4:ℝ) < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j := by
      dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius]
      have h := pow_pos (by norm_num : (0:ℝ)<1/2) (j+2)
      linarith only [h]
    have hrad : 3*r/4 < r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j := by
      have h := mul_lt_mul_of_pos_left hrad0 hr
      linarith only [h]
    have hpow : Real.rpow (3*r/4) p.val <
        Real.rpow (r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j) p.val :=
      Real.rpow_lt_rpow (by positivity) hrad p.pos
    have hlevel : μ+a*M ≤
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a j := by
      dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel]
      exact le_add_of_nonneg_right
        (div_nonneg (mul_nonneg (sub_nonneg.mpr ha1.le) hM.le) (by positivity))
    change y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j ∧
      u y < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a j
    refine ⟨?_,hbelow.trans_le hlevel⟩
    exact ⟨fun i => (hy.1 i).trans hrad,
      (sub_lt_sub_left hpow t₀).trans hy.2.1,hy.2.2⟩
  exact ⟨by simpa [Y,V] using hY0,
    by simpa [Y,V] using hlimY,
    hNest,hContain,hbad.1,hbad.2⟩

private theorem dr4a_step1 (n : ℕ) (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ Cs H0 H : ℝ, 0 < Cs ∧ 0 < H0 ∧
      H = Cs*H0^(1+p.val/(n:ℝ)) ∧ 0 < H ∧
      1 < p.val*((n:ℝ)+2)/(n:ℝ) ∧
      (∃ Cn Cp : ℝ,
  Cn = 64*(n:ℝ) ∧ Cp = 64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8 ∧
  0 < Cn ∧ 0 < Cp ∧
  ∀ (r : ℝ) (hr : 0 < r) (x₀ : PParabolic.Space n) (t₀ : ℝ) (j : ℕ),
    let δx := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j
    let δt := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j
    let η := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j δx δt
    let ζ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff p r x₀ t₀ j δx δt
    (ContDiff ℝ (⊤:ℕ∞) η ∧ HasCompactSupport η ∧
      (∃ Lη : ℝ≥0, LipschitzWith Lη η) ∧
      (∀ z, 0 ≤ η z ∧ η z ≤ 1)) ∧
    (ContDiff ℝ (⊤:ℕ∞) ζ ∧ HasCompactSupport ζ ∧
      (∃ Lζ : ℝ≥0, LipschitzWith Lζ ζ) ∧
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1)) ∧
    (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖ ≤ Cn*(2:ℝ)^j/r) ∧
    (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ Cn*(2:ℝ)^j/r) ∧
    (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η z| ≤ Cp*(2:ℝ)^j/r^p.val) ∧
    (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ Cp*(2:ℝ)^j/r^p.val) ∧
    (∀ x t, dist x x₀ < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1) →
      t₀-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1)^p.val < t → t < t₀ →
      η (x,t) = 1) ∧
    (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
      (∀ z, z ∈ tsupport η → z.2 ≤ t₀ → z ∈ V) ∧
      (∀ z ∈ V, ζ z = 1)) ∧
    (∀ x t, t ≤ t₀-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j^p.val →
      ζ (x,t) = 0) ∧
    (∀ x t, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j ≤ dist x x₀ →
      ζ (x,t) = 0) ∧
    (∀ t, HasCompactSupport (fun x => η (x,t)) ∧
      IsCompact (tsupport (fun x => η (x,t))) ∧
      tsupport (fun x => η (x,t)) ⊆
        Metric.ball x₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j))) ∧
      (∀ (x₀ : PParabolic.Space n) (R : ℝ), 0 < R →
        ∀ (a b : ℝ), a < b →
        let K : Set (PParabolic.Space n) := {x | ∀ i, |x i-x₀ i| < R}
        let μx : Measure (PParabolic.Space n) := volume.restrict K
        let μt : Measure ℝ := volume.restrict (Ioo a b)
        let μ : Measure (PParabolic.Space n × ℝ) := μx.prod μt
        ∀ (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          AEStronglyMeasurable v μ → MemLp g p.q μ →
          (∀ᵐ t ∂μt, ∃ u : PParabolic.FunctionSpaces.W10pFunction K p.q,
            (fun x => v (x,t)) =ᵐ[μx] u.toFun ∧
            (fun x => g (x,t)) =ᵐ[μx] (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) ∧
            MemLp (fun x => v (x,t)) 2 μx) →
          essSup (fun t => ∫⁻ x, ‖v (x,t)‖ₑ^(2:ℝ) ∂μx) μt ≠ ⊤ →
          ∫⁻ z, ‖v z‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂μ ≤
            ENNReal.ofReal Cs *
              (essSup (fun t => ∫⁻ x, ‖v (x,t)‖ₑ^(2:ℝ) ∂μx) μt)^(p.val/(n:ℝ)) *
                ∫⁻ z, ‖g z‖ₑ^p.val ∂μ) ∧
      ∀ (a M : ℝ), 0 < a → a < 1 → 0 < M →
        ∃ C B ν : ℝ,
          C = 2*H^(1/(p.val*((n:ℝ)+2)/(n:ℝ))) *
              (M^p.val+M^2)^((1+p.val/(n:ℝ))/(p.val*((n:ℝ)+2)/(n:ℝ))) *
              (2:ℝ)^((n:ℝ)/((n:ℝ)+2))/((1-a)*M) ∧
          B = (2:ℝ)^(1+p.val*((1+p.val/(n:ℝ))/(p.val*((n:ℝ)+2)/(n:ℝ)))) ∧
          0 < C ∧ 1 < B ∧ 0 < ν ∧ ν < 1 ∧
          ν < min 1 (C^(-((n:ℝ)+2))*B^(-((n:ℝ)+2)^2)) ∧
          ∀ (r : ℝ) (hr : 0 < r),
          ∀ (x₀ : PParabolic.Space n) (t₀ μ : ℝ) (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
          closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p) ⊆ U →
          ∀ (u : PParabolic.Space n × ℝ → ℝ), PParabolic.IsWeakSupersolution p U u →
          (∀ᵐ y ∂volume.restrict
            (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p), μ ≤ u y) →
          let V : ℝ := (2:ℝ)^n*r^((n:ℝ)+p.val)
          let Y : ℕ → ℝ := fun j =>
            (volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet
              x₀ t₀ r p u μ M a j)).toReal/V
          let A₀ : Set (PParabolic.Space n × ℝ) :=
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a 0
          volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p) =
            ENNReal.ofReal V ∧
          A₀ ⊆ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p ∩
            {y | u y ≤ μ+M}) ∧
          (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.IsWeakSupersolutionWith p U u G ∧
            ∀ j : ℕ,
              let rj := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j
              let D := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ rj
              let s := t₀-rj^p.val
              let Qj := D ×ˢ Ioo s t₀
              let k := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a j
              let A := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j
              let η := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j
                (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
                (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)
              let w : PParabolic.Space n × ℝ → ℝ := fun y => max (k-u y) 0
              let v : PParabolic.Space n × ℝ → ℝ := fun y => η y*w y
              let Hv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
                η y • (if u y < k then -G y else 0) +
                  w y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
              let scale : ℝ := 2^(p.val*(j:ℝ))*r^(-p.val)*(M^p.val+M^2)
              let Vj : ℝ := (2:ℝ)^n*r^((n:ℝ)+p.val)
              let Yj : ℕ → ℝ := fun i =>
                (volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet
                  x₀ t₀ r p u μ M a i)).toReal/Vj
              (((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D s t₀ v Hv ∧
                ∀ᵐ t ∂volume.restrict (Ioo s t₀),
                  ∃ f : PParabolic.FunctionSpaces.W10pFunction D p.q,
                    (fun x => v (x,t)) =ᵐ[volume.restrict D] f.toFun ∧
                    (fun x => Hv (x,t)) =ᵐ[volume.restrict D]
                      (fun x => PParabolic.HilbertVec.ofVec (f.grad x))) ∧
               (essSup (fun t => ∫⁻ x in D, ENNReal.ofReal (v (x,t)^2))
                    (volume.restrict (Ioo s t₀)) +
                  ∫⁻ y, ENNReal.ofReal (‖Hv y‖^p.val)
                    ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t₀ ≤
                    ENNReal.ofReal H0 * ENNReal.ofReal scale * volume A) ∧
               (∫⁻ y, ‖v y‖ₑ^(p.val*((n:ℝ)+2)/(n:ℝ)) ∂volume.restrict Qj ≤
                 ENNReal.ofReal H *
                   (ENNReal.ofReal ((M^p.val+M^2)*(2:ℝ)^(p.val*(j:ℝ))*r^(-p.val)) *
                     volume A)^(1+p.val/(n:ℝ))) ∧
               (∀ y, y ∈ Qj → y ∉ A → v y = 0) ∧
               k - PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a (j+1) =
                 (1-a)*M/(2:ℝ)^(j+1) ∧
               (∀ y, y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet
                  x₀ t₀ r p u μ M a (j+1) →
                  (1-a)*M/(2:ℝ)^(j+1) ≤ v y)) ∧
              Yj (j+1) ≤ C*B^j*Yj j^(1+1/((n:ℝ)+2)))) ∧
          (volume {y | y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p ∧
            u y ≤ μ+M} ≤ ENNReal.ofReal ν *
              volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p) →
          Y 0 ≤ ν ∧
          Filter.Tendsto Y Filter.atTop (nhds 0) ∧
          (∀ j : ℕ,
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a (j+1) ⊆
              PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j) ∧
          (∀ y, y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ (3*r/4) p →
            u y < μ+a*M →
            ∀ j : ℕ,
              y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j) ∧
          volume {y | y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ (3*r/4) p ∧
            u y < μ+a*M} = 0 ∧
          ∀ᵐ y ∂volume.restrict
            (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ (3*r/4) p),
            μ+a*M ≤ u y) := by
  obtain ⟨Cs,H0,H,hCs,hH0,hHeq,hH,hs,hSob,hdata⟩ := dr4a_step1_claim3 n hn p
  exact ⟨Cs,H0,H,hCs,hH0,hHeq,hH,hs,dr4a_source_cutoff_export n p hn,hSob,hdata⟩

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr4a_parent (n : ℕ) (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∀ (a M : ℝ), 0 < a → a < 1 → 0 < M →
      ∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧
        ∀ (r : ℝ), 0 < r →
        ∀ (x₀ : PParabolic.Space n) (t₀ μ : ℝ) (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p) ⊆ U →
        ∀ (u : PParabolic.Space n × ℝ → ℝ), PParabolic.IsWeakSupersolution p U u →
        (∀ᵐ y ∂volume.restrict
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p), μ ≤ u y) →
        volume {y | y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p ∧
          u y ≤ μ+M} ≤ ENNReal.ofReal ν *
            volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p) →
        ∀ᵐ y ∂volume.restrict
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ (3*r/4) p), μ+a*M ≤ u y := by
  obtain ⟨Cs,H0,H,hCs,hH0,hHeq,hH,hs,hcutoff,hSob,hdata⟩ :=
    Wiener.Resolutivity.Regularity.dr4a_step1 n hn p
  intro a M ha ha1 hM
  obtain ⟨C,B,ν,hCeq,hBeq,hC,hB,hν,hν1,hνmin,hsource⟩ := hdata a M ha ha1 hM
  refine ⟨ν,hν,hν1,?_⟩
  intro r hr x₀ t₀ μ U hU hQ u hu hfloor hsmall
  have hsourceData := hsource r hr x₀ t₀ μ U hU hQ u hu hfloor
  have htail := hsourceData.2.2.2 hsmall
  exact htail.2.2.2.2.2

end Wiener.Resolutivity.Regularity
end
