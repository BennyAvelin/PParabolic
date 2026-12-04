/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Source choices, obstacle estimates, and positive correction bounds and
monotonicity. -/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Regularity.Continuity.Argument.ResolutivityCutoffFamily
import PParabolic.Obstacle.Shifted.MovingTruncationSpatial
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Limit.ShiftedMinty
import PParabolic.Comparison.DifferenceEnergy.SourcePairing
import PParabolic.Perron.Resolutivity.Argument.FPositiveBochnerBounds
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletReflexivity
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
import Mathlib.Tactic
import PParabolic.Regularity.Continuity.Argument.DiagonalLocalAe
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

public section
@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Argument
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Set Filter
open scoped ENNReal Topology

private theorem ae_norm_le_eLpNorm_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f : α → ℝ) (hf : MemLp f ∞ μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ∞ μ).toReal := by
  have htop : eLpNorm f ∞ μ ≠ ∞ := hf.eLpNorm_ne_top
  have heq : eLpNormEssSup f μ = ENNReal.ofReal (eLpNorm f ∞ μ).toReal := by
    calc
      eLpNormEssSup f μ = eLpNorm f ∞ μ := (eLpNorm_exponent_top).symm
      _ = ENNReal.ofReal (eLpNorm f ∞ μ).toReal := (ENNReal.ofReal_toReal htop).symm
  filter_upwards [enorm_ae_le_eLpNormEssSup f μ] with x hx
  have hx' : ENNReal.ofReal ‖f x‖ ≤ ENNReal.ofReal (eLpNorm f ∞ μ).toReal := by
    simpa only [Real.enorm_eq_ofReal_abs, Real.norm_eq_abs, heq] using hx
  have hreal := ENNReal.toReal_mono (by simp) hx'
  have hn : 0 ≤ (eLpNorm f ∞ μ).toReal := ENNReal.toReal_nonneg
  rw [ENNReal.toReal_ofReal hn] at hreal
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using hreal

private theorem initial_residual_forces {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
    (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D) :
    ∃ h : ℝ, ∃ q minusH : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d,
      h = 1 + (eLpNorm D.residual ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ∧
      0 < h ∧
      ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        q.val z = -D.residual z - h ∧ q.val z ≤ -1 ∧ minusH.val z = -h := by
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict d.Q
  let : IsFiniteMeasure μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
  have hSmem : MemLp D.residual ∞ μ := by
    change MemLp D.residual ∞ (volume.restrict d.Q)
    rw [PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact hD.2.2.2.2.1
  have hEnorm : eLpNorm D.residual ∞ μ =
      eLpNorm D.residual ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change eLpNorm D.residual ∞ (volume.restrict d.Q) = _
    rw [PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
  let h : ℝ := 1 + (eLpNorm D.residual ∞ μ).toReal
  have hh : h = 1 + (eLpNorm D.residual ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal := by
    dsimp [h]
    rw [hEnorm]
  have hhpos : 0 < h := by
    dsimp [h]
    have hn : 0 ≤ (eLpNorm D.residual ∞ μ).toReal := ENNReal.toReal_nonneg
    linarith
  have hSae : ∀ᵐ z ∂μ, ‖D.residual z‖ ≤ (eLpNorm D.residual ∞ μ).toReal :=
    ae_norm_le_eLpNorm_top D.residual hSmem
  have hconstMem : MemLp (fun _ : PParabolic.Space n × ℝ => -h) ∞ μ := memLp_const (-h)
  let qfun : PParabolic.Space n × ℝ → ℝ := fun z => -D.residual z - h
  have hq' : MemLp (fun z => -D.residual z + -h) ∞ μ := by
    convert hSmem.neg.add hconstMem using 1
    funext z
    simp
  have hqmem : MemLp qfun ∞ μ := by
    have heq : (fun z => -D.residual z + -h) =ᵐ[μ] qfun := by
      filter_upwards with z
      simp [qfun, sub_eq_add_neg]
    exact ⟨hq'.1.congr heq,
      by simpa only [eLpNorm_congr_ae heq] using hq'.2⟩
  let qLp : Lp ℝ ∞ μ := hqmem.toLp qfun
  have hqae : (qLp : PParabolic.Space n × ℝ → ℝ) =ᵐ[μ] qfun := hqmem.coeFn_toLp
  let cLp : Lp ℝ ∞ μ := hconstMem.toLp (fun _ : PParabolic.Space n × ℝ => -h)
  have hcLp : (cLp : PParabolic.Space n × ℝ → ℝ) =ᵐ[μ] fun _ => -h := hconstMem.coeFn_toLp
  have hqle : ∀ᵐ z ∂μ, qfun z ≤ -1 := by
    filter_upwards [hSae] with z hz
    have hbound : |D.residual z| ≤ (eLpNorm D.residual ∞ μ).toReal := by
      simpa only [Real.norm_eq_abs] using hz
    have hlo : -((eLpNorm D.residual ∞ μ).toReal) ≤ D.residual z :=
      neg_le_of_abs_le hbound
    dsimp [qfun, h]
    linarith
  have hq0 : ∀ᵐ z ∂μ, qLp z ≤ 0 := by
    filter_upwards [hqae, hqle] with z hz hle
    rw [hz]
    exact hle.trans (by norm_num)
  have hc0 : ∀ᵐ z ∂μ, cLp z ≤ 0 := by
    filter_upwards [hcLp] with z hz
    rw [hz]
    exact le_of_lt (neg_lt_zero.mpr hhpos)
  let q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d := ⟨qLp, hq0⟩
  let minusH : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d := ⟨cLp, hc0⟩
  have hbody : ∀ᵐ z ∂μ,
      q.val z = -D.residual z - h ∧ q.val z ≤ -1 ∧ minusH.val z = -h := by
    filter_upwards [hqae, hqle, hcLp] with z hq hle hc
    have hqval : q.val z = qfun z := by
      change qLp z = qfun z
      exact hq
    have hcval : minusH.val z = -h := by
      change cLp z = -h
      exact hc
    rw [hqval]
    exact ⟨rfl, hle, hcval⟩
  have hbodyProd : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      q.val z = -D.residual z - h ∧ q.val z ≤ -1 ∧ minusH.val z = -h := by
    simpa only [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d] using hbody
  exact ⟨h,q,minusH,hh,hhpos,hbodyProd⟩

private theorem initial_cutoff_family {n : ℕ} {Θ Q : Set (PParabolic.Space n × ℝ)}
    (hΘ : IsOpen Θ) (hΘQ : Θ ⊆ Q) :
    ∃ K : ℕ → Set (PParabolic.Space n × ℝ), ∃ η ρ : ℕ → PParabolic.Space n × ℝ → ℝ,
      PParabolic.Perron.Internal.Resolutivity.Argument.cutoffFamilyBody Θ Q K η ρ := by
  simpa only [PParabolic.Perron.Internal.Resolutivity.Argument.cutoffFamilyBody] using
    (PParabolic.Regularity.Internal.Resolutivity.exists_resolutivity_cutoff_family hΘ hΘQ)

private theorem scaled_obstacle_smooth {n : ℕ} (f : PParabolic.Space n × ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (M : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => (-M) • f z) := hf.const_smul (-M)

private theorem scaled_obstacle_compact {n : ℕ} (f : PParabolic.Space n × ℝ → ℝ)
    (hf : HasCompactSupport f) (M : ℝ) :
    HasCompactSupport (fun z => (-M) • f z) :=
  HasCompactSupport.smul_left
    (f := fun _ : PParabolic.Space n × ℝ => (-M : ℝ)) (f' := f) hf

private theorem scaled_obstacle_support {n : ℕ} {Q : Set (PParabolic.Space n × ℝ)}
    (f : PParabolic.Space n × ℝ → ℝ) (hf : tsupport f ⊆ Q) (M : ℝ) :
    tsupport (fun z => (-M) • f z) ⊆ Q := by
  exact (tsupport_smul_subset_right (fun _ => -M) f).trans hf

private theorem scaled_cutoff_obstacles {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (M : ℝ) (hMpos : 0 < M)
    (ρ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hρ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (ρ j) ∧ HasCompactSupport (ρ j) ∧
      tsupport (ρ j) ⊆ d.Q ∧ ∀ z, ρ j z ∈ Icc 0 1) :
    ∃ ψ : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d, ∀ j z, (ψ j).val z = -M * ρ j z := by
  let ψ : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d := fun j =>
    ⟨fun z => (-M) • ρ j z,
      scaled_obstacle_smooth (ρ j) (hρ j).1 M,
      scaled_obstacle_compact (ρ j) (hρ j).2.1 M,
      scaled_obstacle_support (ρ j) (hρ j).2.2.1 M,
      fun z hz => by
        have hzρ := (hρ j).2.2.2 z
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hMpos.le) hzρ.1⟩
  refine ⟨ψ, ?_⟩
  intro j z
  change (-M) • ρ j z = -M * ρ j z
  exact smul_eq_mul _ _

private theorem smooth_ae_order_pointwise {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (ψ₁ ψ₂ : PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d)
    (h : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ψ₁.val z ≤ ψ₂.val z) :
    ∀ z ∈ d.Q, ψ₁.val z ≤ ψ₂.val z := by
  let u : PParabolic.Space n × ℝ → ℝ := fun z => max (ψ₁.val z - ψ₂.val z) 0
  have hu : Continuous u := by
    dsimp [u]
    exact (ψ₁.smooth.continuous.sub ψ₂.smooth.continuous).max continuous_const
  have hae : u =ᵐ[volume.restrict d.Q] fun _ => 0 := by
    have hmeas : volume.restrict d.Q = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d :=
      PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d
    rw [hmeas]
    filter_upwards [h] with z hz
    dsimp [u]
    rw [max_eq_right]
    exact sub_nonpos.mpr hz
  have hu0 : EqOn u (fun _ => 0) d.Q :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq hae (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d)
      hu.continuousOn continuousOn_const
  intro z hz
  have hz0 : u z = 0 := hu0 hz
  have hdiff : ψ₁.val z - ψ₂.val z ≤ 0 := by
    calc
      ψ₁.val z - ψ₂.val z ≤ max (ψ₁.val z - ψ₂.val z) 0 := le_max_left _ _
      _ = 0 := hz0
  linarith

private theorem obstacleMonotonicityFromClaims {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n)
    (hclaims : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F) :
    PParabolic.Perron.Internal.Resolutivity.Argument.obstacleMonotonicity d (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) := by
  unfold PParabolic.Perron.Internal.Resolutivity.Argument.obstacleMonotonicity
  intro q ψ₁ ψ₂ a hAE
  let g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n := PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d
  let d₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData (PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d q ψ₁)
  let d₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData (PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d q ψ₂)
  have hpoint : ∀ z ∈ g.Q, d₁.psi z ≤ d₂.psi z := by
    intro z hz
    change z ∈ d.Q at hz
    exact smooth_ae_order_pointwise d ψ₁ ψ₂ hAE z hz
  have hmono := hclaims.2.1 g d₁ d₂ rfl hpoint a
  change ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ₁ a) z ≤
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ₂ a) z
  change ∀ᵐ z ∂g.μ,
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ₁ a) z ≤
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ₂ a) z at hmono
  change ∀ᵐ z ∂g.μ,
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ₁ a) z ≤
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ₂ a) z
  exact hmono

private theorem obstacleBoundsFromClaims {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n)
    (hclaims : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F) :
    PParabolic.Perron.Internal.Resolutivity.Argument.obstacleBounds d (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) Cen := by
  unfold PParabolic.Perron.Internal.Resolutivity.Argument.obstacleBounds
  intro q ψ a
  let g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n := PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d
  let data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData (PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d q ψ)
  have hμ : g.μ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := rfl
  have hQ : g.Q = d.Q := rfl
  let w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceLimit p g := F.limit g data a
  have hs := hclaims.1 g data a
  rcases hs with ⟨hG, hpath, hzero, _happrox, hbar, henergy, henergy2,
    _heq, _hinactive⟩
  have hsections : PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ a) := by
    unfold PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30
    change Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d ⟨F.valueMap g, w.G⟩)
    exact ⟨⟨⟨F.valueSections g⟩, ⟨hG⟩⟩⟩
  have hpathIdentity : PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ a) := by
    unfold PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30
    change Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d w.u w.U) ∧ _
    exact ⟨⟨⟨hpath⟩⟩, hzero⟩
  have hbar' : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      ψ.val z ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ a) z ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ a) z ≤ 0 ∧
      -(z.2 * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm q) ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ a) z := by
    change ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      ψ.val z ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ a) z ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ a) z ≤ 0 ∧
      -(z.2 * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm q) ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ a) z at hbar
    exact hbar
  constructor
  · exact hsections
  constructor
  · exact hpathIdentity
  constructor
  · exact hbar'
  constructor
  · intro t
    have hpoint : ‖w.U t‖ ^ (2 : ℕ) + ‖w.G w.u‖ ^ p.val ≤
        Cen * (‖a‖ ^ p.val + g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal) := by
      calc
        _ ≤ (⨆ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖w.U s‖ ^ (2 : ℕ)) +
            ‖w.G w.u‖ ^ p.val := by
          have htSup : ‖w.U t‖ ^ (2 : ℕ) ≤
              ⨆ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖w.U s‖ ^ (2 : ℕ) := by
            change ‖w.U t‖ ^ (2 : ℕ) ≤
              sSup (Set.range (fun s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T => ‖w.U s‖ ^ (2 : ℕ)))
            exact le_csSup (isCompact_range (w.U.continuous.norm.pow 2)).bddAbove
              ⟨t, rfl⟩
          exact add_le_add_left htSup _
        _ ≤ _ := henergy
    change ‖w.U t‖ ^ (2 : ℕ) + ‖w.G w.u‖ ^ p.val ≤
      Cen * (‖a‖ ^ p.val + g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal)
    exact hpoint
  · intro hp t
    have hpoint : ‖w.U t‖ ^ (2 : ℕ) + ‖w.G w.u‖ ^ p.val ≤
        Cen * (g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal) := by
      calc
        _ ≤ (⨆ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖w.U s‖ ^ (2 : ℕ)) +
            ‖w.G w.u‖ ^ p.val := by
          have htSup : ‖w.U t‖ ^ (2 : ℕ) ≤
              ⨆ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖w.U s‖ ^ (2 : ℕ) := by
            change ‖w.U t‖ ^ (2 : ℕ) ≤
              sSup (Set.range (fun s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T => ‖w.U s‖ ^ (2 : ℕ)))
            exact le_csSup (isCompact_range (w.U.continuous.norm.pow 2)).bddAbove
              ⟨t, rfl⟩
          exact add_le_add_left htSup _
        _ ≤ _ := henergy2 hp
    change ‖w.U t‖ ^ (2 : ℕ) + ‖w.G w.u‖ ^ p.val ≤
      Cen * (g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal)
    exact hpoint

private theorem memLp_continuousCompact_any {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PParabolic.Space n × ℝ → E) (hf : Continuous f) (hc : HasCompactSupport f)
    (r : ℝ≥0∞) : MemLp f r (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  have hK : IsCompact (tsupport f) := hc.isCompact
  obtain ⟨C, hC⟩ := hK.bddAbove_image hf.norm.continuousOn
  have hbound : ∀ z, ‖f z‖ ≤ max C 0 := by
    intro z
    by_cases hz : z ∈ tsupport f
    · exact (hC ⟨z, hz, rfl⟩).trans (le_max_left _ _)
    · have hzero : f z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [hzero]
  have htop : MemLp f ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    memLp_top_of_bound hf.aestronglyMeasurable (max C 0) (ae_of_all _ hbound)
  have hfinite : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    exact PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d ▸ PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
  exact htop.mono_exponent_of_measure_support_ne_top
    (fun z hz => image_eq_zero_of_notMem_tsupport hz)
    (ne_of_lt (@measure_lt_top _ _ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) hfinite (tsupport f))) le_top

private theorem testTime_cont_compact {n : ℕ} (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Continuous (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ) ∧
      HasCompactSupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ) := by
  constructor
  · change Continuous (fun z => fderiv ℝ φ z (0, 1))
    exact (hφ.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)
  · change HasCompactSupport (fun z => fderiv ℝ φ z (0, 1))
    exact HasCompactSupport.fderiv_apply (𝕜 := ℝ) hc (0, 1)

private theorem testSpatial_cont_compact {n : ℕ}
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    Continuous (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ) ∧
      HasCompactSupport (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ) := by
  have hcoords : Continuous (fun z : PParabolic.Space n × ℝ =>
      fun i : Fin n => fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) := by
    apply continuous_pi
    intro i
    exact (hφ.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)
  constructor
  · change Continuous (fun z => (PParabolic.HilbertVec.ofVecL n)
      (fun i : Fin n => fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)))
    exact (PParabolic.HilbertVec.ofVecL n).continuous.comp hcoords
  · change HasCompactSupport (fun z => PParabolic.HilbertVec.ofVec
      (fun i : Fin n => fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)))
    have hfd : HasCompactSupport (fderiv ℝ φ) :=
      HasCompactSupport.fderiv (𝕜 := ℝ) hc
    exact hfd.comp_left
      (g := fun L : (PParabolic.Space n × ℝ) →L[ℝ] ℝ =>
        PParabolic.HilbertVec.ofVec (fun i : Fin n => L (PParabolic.FunctionSpaces.Internal.basisVec i, 0))) (by
          ext i
          simp)

private theorem integrable_sourceEquationIntegrand {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    Integrable (PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a u φ) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  have htime := testTime_cont_compact φ hφ hc
  have hspace := testSpatial_cont_compact φ hφ hc
  have htimeLp : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ) p.dual.q μ :=
    memLp_continuousCompact_any d _ htime.1 htime.2 p.dual.q
  have hspaceLp : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ) p.q μ :=
    memLp_continuousCompact_any d _ hspace.1 hspace.2 p.q
  have hphiLp : MemLp φ 1 μ := memLp_continuousCompact_any d φ hφ.continuous hc 1
  have hvalueLp : MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u) p.q μ := Lp.memLp _
  have htimePair := PParabolic.Comparison.Internal.integrable_inner_of_dual_memLp μ p htimeLp hvalueLp
  have htimeInt : Integrable
      (fun z => -(PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z) μ := by
    convert htimePair.neg using 1
    ext z
    simp [mul_comm]
  have hshiftLp : MemLp (PParabolic.Obstacle.Internal.shiftedFluxLp p a (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u)) p.dual.q μ :=
    Lp.memLp _
  have hfluxPair := PParabolic.Comparison.Internal.integrable_inner_of_dual_memLp μ p hshiftLp hspaceLp
  have hshift : (PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u) :
      PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[μ]
      fun z => PParabolic.Equation.pFlux p (a z + PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z) - PParabolic.Equation.pFlux p (a z) := by
    filter_upwards [PParabolic.Existence.Internal.Replacement.coeFn_shiftedFluxLp p a
      (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u)] with z hz
    simpa only [PParabolic.Equation.Internal.Replacement.shiftedFlux] using hz
  have hfluxInt : Integrable
      (fun z => inner ℝ (PParabolic.Equation.pFlux p (a z + PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z) - PParabolic.Equation.pFlux p (a z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z)) μ :=
    hfluxPair.congr (hshift.mono fun z hz => by
      exact congrArg (fun v : PParabolic.HilbertVec n =>
        inner ℝ v (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z)) hz)
  have hqLp : MemLp (q.val : PParabolic.Space n × ℝ → ℝ) ∞ μ := by
    simpa only [PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d] using (Lp.memLp q.val)
  have hqbound := ae_norm_le_eLpNorm_top q.val hqLp
  have hphiInt : Integrable φ μ := memLp_one_iff_integrable.mp hphiLp
  have hqphiPair := (innerSL ℝ).integrable_of_bilin_of_bdd_left
    (eLpNorm q.val ∞ μ).toReal hqLp.1 hqbound hphiInt
  have hqphiInt : Integrable (fun z => q.val z * φ z) μ := by
    convert hqphiPair using 1
    ext z
    change q.val z * φ z = inner ℝ (q.val z) (φ z)
    rw [Real.inner_apply]
  change Integrable
    (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z +
      inner ℝ (PParabolic.Equation.pFlux p (a z + PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z) - PParabolic.Equation.pFlux p (a z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z) - q.val z * φ z) μ
  exact (htimeInt.add (hfluxInt.sub hqphiInt)).congr
    (ae_of_all _ fun z => by
      simp only [Pi.add_apply, Pi.sub_apply]
      ring)

private theorem sourceShiftedFlux_matches {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (aG : Lp (PParabolic.HilbertVec n) p.q g.μ) (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d)
    (w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceLimit p g)
    (hμ : g.μ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (ha : ∀ z, a z = aG z)
    (hgrad : ∀ z, PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z = w.G w.u z) :
    (PParabolic.Existence.Internal.Replacement.shiftedFluxLp p aG (w.G w.u) :
      PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun z => PParabolic.Equation.pFlux p (a z + PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z) - PParabolic.Equation.pFlux p (a z) := by
  have hshift := PParabolic.Existence.Internal.Replacement.coeFn_shiftedFluxLp p aG (w.G w.u)
  have hshiftMeasure : (PParabolic.Existence.Internal.Replacement.shiftedFluxLp p aG (w.G w.u) :
      PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun z => PParabolic.Equation.pFlux p (aG z + w.G w.u z) - PParabolic.Equation.pFlux p (aG z) := by
    simpa only [PParabolic.Equation.Internal.Replacement.shiftedFlux, hμ] using hshift
  filter_upwards [hshiftMeasure] with z hz
  have hr : PParabolic.Equation.pFlux p (aG z + w.G w.u z) - PParabolic.Equation.pFlux p (aG z) =
      PParabolic.Equation.pFlux p (a z + PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z) - PParabolic.Equation.pFlux p (a z) := by
    exact congrArg₂ (fun (x y : PParabolic.HilbertVec n) => PParabolic.Equation.pFlux p (x + y) - PParabolic.Equation.pFlux p x)
      (ha z).symm (hgrad z).symm
  exact hz.trans hr

private theorem sourceEquation_matches_sourceDistribution {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d)
    (P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceValueMap p g)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (aG : Lp (PParabolic.HilbertVec n) p.q g.μ) (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d)
    (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceLimit p g)
    (hshift : (PParabolic.Existence.Internal.Replacement.shiftedFluxLp p aG (w.G w.u) :
      PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun z => PParabolic.Equation.pFlux p (a z + PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z) - PParabolic.Equation.pFlux p (a z))
    (hvalue : ∀ z, PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z = P w.u z)
    (hforce : ∀ z, q.val z = data.q z) (φ : PParabolic.Space n × ℝ → ℝ) :
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a u φ =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun z => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g P data aG w φ z := by
  filter_upwards [hshift] with z hz
  dsimp only [PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution]
  have hargs : (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z, (PParabolic.Equation.pFlux p
        (a z + PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z) - PParabolic.Equation.pFlux p (a z), q.val z)) =
      (P w.u z, (PParabolic.Existence.Internal.Replacement.shiftedFluxLp p aG (w.G w.u) z,
        data.q z)) := by
    apply Prod.ext
    · exact hvalue z
    · apply Prod.ext
      · exact hz.symm
      · exact hforce z
  exact congrArg
    (fun x : ℝ × (PParabolic.HilbertVec n × ℝ) =>
      -x.1 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z +
        inner ℝ x.2.1 (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z) - x.2.2 * φ z)
    hargs

private theorem sourceEquationIntegrand_zero_outside_test {n : ℕ} {p : PParabolic.Exponent}
    {d : PParabolic.ShiftedObstacleData n p} (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d)
    (φ : PParabolic.Space n × ℝ → ℝ) {z : PParabolic.Space n × ℝ} (hz : z ∉ tsupport φ) :
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a u φ z = 0 := by
  have hderiv := fderiv_of_notMem_tsupport ℝ hz
  have htime : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z = 0 := by
    simp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, hderiv, zero_apply]
  have hspatial : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z = 0 := by
    apply PiLp.ext
    intro i
    simp only [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient, hderiv, zero_apply,
      PParabolic.HilbertVec.ofVec, PiLp.toLp_apply, PiLp.zero_apply]
  have hφ : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
  unfold PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand
  rw [htime, hspatial, hφ]
  simp

private theorem sourceFluxError_ae_shifted {n : ℕ} {p : PParabolic.Exponent}
    {d : PParabolic.ShiftedObstacleData n p} (a b : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) :
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError a b u =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u) -
        PParabolic.Existence.Internal.Replacement.shiftedFluxLp p b (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u)) := by
  have hA := PParabolic.Existence.Internal.Replacement.coeFn_shiftedFluxLp p a (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u)
  have hB := PParabolic.Existence.Internal.Replacement.coeFn_shiftedFluxLp p b (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u)
  have hA' : (PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u) :
      PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun z => PParabolic.Equation.pFlux p (a z + PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z) - PParabolic.Equation.pFlux p (a z) := by
    simpa only [PParabolic.Equation.Internal.Replacement.shiftedFlux] using hA
  have hB' : (PParabolic.Existence.Internal.Replacement.shiftedFluxLp p b (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u) :
      PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun z => PParabolic.Equation.pFlux p (b z + PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z) - PParabolic.Equation.pFlux p (b z) := by
    simpa only [PParabolic.Equation.Internal.Replacement.shiftedFlux] using hB
  filter_upwards [hA', hB'] with z hAz hBz
  dsimp only [PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError]
  simp only [Pi.sub_apply]
  change PParabolic.Equation.pFlux p (a z + PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z) - PParabolic.Equation.pFlux p (a z) -
      PParabolic.Equation.pFlux p (b z + PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z) + PParabolic.Equation.pFlux p (b z) =
    PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u) z -
      PParabolic.Existence.Internal.Replacement.shiftedFluxLp p b (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u) z
  calc
    _ = PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u) z -
        (PParabolic.Equation.pFlux p (b z + PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z) - PParabolic.Equation.pFlux p (b z)) := by
      rw [← hAz]
      abel
    _ = _ := by rw [← hBz]

private theorem sourceFluxError_memLp {n : ℕ} {p : PParabolic.Exponent}
    {d : PParabolic.ShiftedObstacleData n p} (a b : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) :
    MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError a b u) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let shiftDiff : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u) -
      PParabolic.Existence.Internal.Replacement.shiftedFluxLp p b (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u)
  have hshiftLp : MemLp (shiftDiff : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := Lp.memLp shiftDiff
  have hshift : MemLp
      (fun z => PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u) z -
        PParabolic.Existence.Internal.Replacement.shiftedFluxLp p b (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u) z)
      p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    (memLp_congr_ae (Lp.coeFn_sub _ _)).mp hshiftLp
  exact (memLp_congr_ae (sourceFluxError_ae_shifted a b u).symm).mp hshift

private theorem sourceFluxErrorNorm_eq_shifted {n : ℕ} {p : PParabolic.Exponent}
    {d : PParabolic.ShiftedObstacleData n p} (a b : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) (herr : MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError a b u)
      p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm a b u herr =
      ‖PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u) -
        PParabolic.Existence.Internal.Replacement.shiftedFluxLp p b (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u)‖ := by
  unfold PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm
  rw [eLpNorm_congr_ae (sourceFluxError_ae_shifted a b u)]
  rw [Lp.norm_def]
  rw [eLpNorm_congr_ae (Lp.coeFn_sub
    (PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u))
    (PParabolic.Existence.Internal.Replacement.shiftedFluxLp p b (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u))).symm]

private theorem obstacleEquationsFromClaims {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n)
    (hclaims : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F) :
    PParabolic.Perron.Internal.Resolutivity.Argument.obstacleEquations d (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) := by
  unfold PParabolic.Perron.Internal.Resolutivity.Argument.obstacleEquations
  intro q ψ a
  let g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n := PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData (PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d q ψ)
  let data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData (PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d q ψ)
  let u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d := PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ a
  let w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceLimit p g := F.limit g data a
  have hμ : g.μ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := rfl
  have hQ : g.Q = d.Q := rfl
  have hclaims' := hclaims.1 g data a
  rcases hclaims' with ⟨_hG, _hpath, _hzero, _happrox, _hbar, _henergy,
    _henergy2, hineq, hplateau⟩
  have hflux : (PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a (w.G w.u) :
      PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun z => PParabolic.Equation.pFlux p (a z + PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z) - PParabolic.Equation.pFlux p (a z) := by
    exact sourceShiftedFlux_matches d g a a u w hμ (fun _ => rfl) (fun _ => rfl)
  have hmatch (φ : PParabolic.Space n × ℝ → ℝ) :
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a u φ =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        fun z => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a w φ z := by
    exact sourceEquation_matches_sourceDistribution d g q (F.valueMap g) a a u
      data w hflux (fun _ => rfl) (fun _ => rfl) φ
  constructor
  · intro φ hφnonneg
    have hInt := integrable_sourceEquationIntegrand d q a u φ.val
      φ.property.1 φ.property.2.1
    have hsource := hineq φ.val φ.property.1 φ.property.2.1
      φ.property.2.2 hφnonneg
    refine ⟨hInt, ?_⟩
    have hsource' : 0 ≤ ∫ z, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g)
        data a w φ.val z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
      change 0 ≤ ∫ z, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g)
        data a w φ.val z ∂g.μ
      exact hsource
    calc
      0 ≤ ∫ z, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g)
          data a w φ.val z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := hsource'
      _ = ∫ z, PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a u φ.val z
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := integral_congr_ae (hmatch φ.val).symm
  · intro O hO hOQ M hM hconstant φ
    have hOQ' : O ⊆ g.Q := by simpa only [hQ] using hOQ
    have hM' : g.T * ‖data.q‖ < M := by
      rw [show g.T = d.T by rfl,
        show ‖data.q‖ = PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm q by rfl]
      exact hM
    have hconstant' : ∀ z ∈ O, data.psi z = -M := by
      intro z hz
      exact hconstant z hz
    have hplateau' := hplateau O hO hOQ' M hM' hconstant'
      φ.val φ.property.1 φ.property.2.1 φ.property.2.2
    have hzero (z : PParabolic.Space n × ℝ) (hz : z ∉ O) :
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a u φ.val z = 0 :=
      sourceEquationIntegrand_zero_outside_test q a u φ.val
        (fun hm => hz (φ.property.2.2 hm))
    have hind : O.indicator
        (fun z => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a w φ.val z) =ᵐ[g.μ]
        (fun z => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a w φ.val z) := by
      filter_upwards [hmatch φ.val] with z hzmatch
      by_cases hzO : z ∈ O
      · simp only [indicator_of_mem hzO]
      · have hzsource : PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a u φ.val z = 0 := hzero z hzO
        calc
          O.indicator (fun y => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g)
              data a w φ.val y) z = 0 := indicator_of_notMem hzO _
          _ = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a w φ.val z := by
            rw [← hzmatch, hzsource]
    have hrestrict :
        (∫ z, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a w φ.val z
          ∂g.μ.restrict O) =
        ∫ z, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a w φ.val z ∂g.μ := by
      calc
        _ = ∫ z, O.indicator (fun y => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g
            (F.valueMap g) data a w φ.val y) z ∂g.μ :=
          (integral_indicator hO.measurableSet).symm
        _ = _ := integral_congr_ae hind
    have hInt2 := integrable_sourceEquationIntegrand d q a u φ.val
      φ.property.1 φ.property.2.1
    refine ⟨hInt2, ?_⟩
    calc
      (∫ z, PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a u φ.val z
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ z, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a w φ.val z ∂g.μ :=
          integral_congr_ae (hmatch φ.val)
      _ = ∫ z, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a w φ.val z
          ∂g.μ.restrict O := hrestrict.symm
      _ = 0 := hplateau' 

private theorem pathDifference_sq_le_iSup {n : ℕ} {D : Set (PParabolic.Space n)}
    {T : ℝ} (U V : PParabolic.FunctionSpaces.Evolution.HPath D 0 T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) :
    ‖U t - V t‖ ^ (2 : ℕ) ≤ ⨆ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ‖U s - V s‖ ^ (2 : ℕ) := by
  let f : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T → ℝ := fun s => ‖U s - V s‖ ^ (2 : ℕ)
  have hcont : Continuous f := by
    dsimp [f]
    exact (continuous_norm.comp (U.continuous.sub V.continuous)).pow 2
  have hbounded : BddAbove (Set.range f) := (isCompact_range hcont).bddAbove
  change f t ≤ sSup (Set.range f)
  exact le_csSup hbounded ⟨t, rfl⟩

private theorem obstacleStabilityFromClaims {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n)
    (hclaims : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F) :
    PParabolic.Perron.Internal.Resolutivity.Argument.obstacleStability d (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) Cst := by
  unfold PParabolic.Perron.Internal.Resolutivity.Argument.obstacleStability
  constructor
  · intro hp K B hK hB
    let g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n := PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d
    obtain ⟨C, hC, hstab⟩ := hclaims.2.2.1 hp g K B hK hB
    refine ⟨C, hC, ?_⟩
    intro q ψ a b hq hab
    let data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData (PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d q ψ)
    have hq' : ‖data.q‖ ≤ K := by
      rw [show ‖data.q‖ = PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm q by rfl]
      exact hq
    have hsource := hstab data hq' a b hab
    let u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d := PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ b
    have herr : MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError a b u) p.dual.q
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := sourceFluxError_memLp a b u
    have hnorm : PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm a b u herr =
        ‖PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a ((F.limit g data b).G
          (F.limit g data b).u) -
          PParabolic.Existence.Internal.Replacement.shiftedFluxLp p b ((F.limit g data b).G
            (F.limit g data b).u)‖ := by
      have hnorm0 := sourceFluxErrorNorm_eq_shifted a b u herr
      have hgradient : PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u =
          (F.limit g data b).G (F.limit g data b).u := rfl
      rw [hgradient] at hnorm0
      exact hnorm0
    refine ⟨herr, ?_⟩
    intro t
    have hpoint :
        (‖(F.limit g data a).U t - (F.limit g data b).U t‖ ^ (2 : ℕ)) +
          ‖(F.limit g data a).G (F.limit g data a).u -
            (F.limit g data b).G (F.limit g data b).u‖ ^ (2 : ℕ) ≤
          C * ‖PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a ((F.limit g data b).G
            (F.limit g data b).u) -
            PParabolic.Existence.Internal.Replacement.shiftedFluxLp p b ((F.limit g data b).G
              (F.limit g data b).u)‖ ^ (2 : ℕ) := by
      have htime := pathDifference_sq_le_iSup
        (F.limit g data a).U (F.limit g data b).U t
      calc
        _ = ‖(F.limit g data a).U t - (F.limit g data b).U t‖ ^ (2 : ℕ) +
            ‖(F.limit g data a).G (F.limit g data a).u -
              (F.limit g data b).G (F.limit g data b).u‖ ^ (2 : ℕ) := rfl
        _ ≤ (⨆ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
              ‖(F.limit g data a).U s - (F.limit g data b).U s‖ ^ (2 : ℕ)) +
            ‖(F.limit g data a).G (F.limit g data a).u -
              (F.limit g data b).G (F.limit g data b).u‖ ^ (2 : ℕ) :=
                add_le_add_left htime _
        _ ≤ C * ‖PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a ((F.limit g data b).G
              (F.limit g data b).u) -
              PParabolic.Existence.Internal.Replacement.shiftedFluxLp p b ((F.limit g data b).G
                (F.limit g data b).u)‖ ^ (2 : ℕ) := hsource
    calc
      _ = (‖(F.limit g data a).U t - (F.limit g data b).U t‖ ^ (2 : ℕ)) +
          ‖(F.limit g data a).G (F.limit g data a).u -
            (F.limit g data b).G (F.limit g data b).u‖ ^ (2 : ℕ) := by
              rfl
      _ ≤ C * ‖PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a ((F.limit g data b).G
            (F.limit g data b).u) -
            PParabolic.Existence.Internal.Replacement.shiftedFluxLp p b ((F.limit g data b).G
              (F.limit g data b).u)‖ ^ (2 : ℕ) := hpoint
      _ = C * (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm a b u herr) ^ (2 : ℕ) := by rw [← hnorm]
  · intro hp q ψ a b
    let g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n := PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d
    let data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData (PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d q ψ)
    have hsourceFamily := hclaims.2.2.2 hp g data a b
    let u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d := PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ b
    have herr : MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError a b u) p.dual.q
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := sourceFluxError_memLp a b u
    have hnorm : PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm a b u herr =
        ‖PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a ((F.limit g data b).G
          (F.limit g data b).u) -
          PParabolic.Existence.Internal.Replacement.shiftedFluxLp p b ((F.limit g data b).G
            (F.limit g data b).u)‖ := by
      have hnorm0 := sourceFluxErrorNorm_eq_shifted a b u herr
      have hgradient : PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u =
          (F.limit g data b).G (F.limit g data b).u := rfl
      rw [hgradient] at hnorm0
      exact hnorm0
    refine ⟨herr, ?_⟩
    intro t
    have htime := pathDifference_sq_le_iSup
      (F.limit g data a).U (F.limit g data b).U t
    have hpoint :
        (‖(F.limit g data a).U t - (F.limit g data b).U t‖ ^ (2 : ℕ)) +
          Real.rpow (‖(F.limit g data a).G (F.limit g data a).u -
            (F.limit g data b).G (F.limit g data b).u‖) p.val ≤
          Cst * ‖PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a ((F.limit g data b).G
            (F.limit g data b).u) -
            PParabolic.Existence.Internal.Replacement.shiftedFluxLp p b ((F.limit g data b).G
              (F.limit g data b).u)‖ ^ p.dual.val := by
      calc
        _ = ‖(F.limit g data a).U t - (F.limit g data b).U t‖ ^ (2 : ℕ) +
            Real.rpow (‖(F.limit g data a).G (F.limit g data a).u -
              (F.limit g data b).G (F.limit g data b).u‖) p.val := rfl
        _ ≤ (⨆ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
              ‖(F.limit g data a).U s - (F.limit g data b).U s‖ ^ (2 : ℕ)) +
            Real.rpow (‖(F.limit g data a).G (F.limit g data a).u -
              (F.limit g data b).G (F.limit g data b).u‖) p.val :=
                add_le_add_left htime _
        _ ≤ Cst * ‖PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a ((F.limit g data b).G
              (F.limit g data b).u) -
              PParabolic.Existence.Internal.Replacement.shiftedFluxLp p b ((F.limit g data b).G
                (F.limit g data b).u)‖ ^ p.dual.val := hsourceFamily
    calc
      _ = (‖(F.limit g data a).U t - (F.limit g data b).U t‖ ^ (2 : ℕ)) +
          Real.rpow (‖(F.limit g data a).G (F.limit g data a).u -
            (F.limit g data b).G (F.limit g data b).u‖) p.val := by
              rfl
      _ ≤ Cst * ‖PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a ((F.limit g data b).G
            (F.limit g data b).u) -
            PParabolic.Existence.Internal.Replacement.shiftedFluxLp p b ((F.limit g data b).G
              (F.limit g data b).u)‖ ^ p.dual.val := hpoint
      _ = Cst * Real.rpow (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm a b u herr) p.conjugate := by
            rw [← hnorm, PParabolic.Exponent.dual_val]
            rfl

/-- Assuming `_h30` supplies the physical correction and regularization claims,
the obstacle bounds, equations, monotonicity, and stability hold for that family. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.b1_obstacle_source {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) (_h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R) :
    PParabolic.Perron.Internal.Resolutivity.Argument.obstacleBounds d (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) Cen ∧
    PParabolic.Perron.Internal.Resolutivity.Argument.obstacleMonotonicity d (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) ∧
    PParabolic.Perron.Internal.Resolutivity.Argument.obstacleEquations d (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) ∧
    PParabolic.Perron.Internal.Resolutivity.Argument.obstacleStability d (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) Cst := by
  rcases _h30 with ⟨hclaims, _hpin, _hregularized⟩
  exact ⟨Wiener.Resolutivity.Argument.obstacleBoundsFromClaims d Cen Cst F hclaims,
    Wiener.Resolutivity.Argument.obstacleMonotonicityFromClaims d Cen Cst F hclaims,
    Wiener.Resolutivity.Argument.obstacleEquationsFromClaims d Cen Cst F hclaims,
    Wiener.Resolutivity.Argument.obstacleStabilityFromClaims d Cen Cst F hclaims⟩

/-- Assuming `_h30` gives physical and regularized correction data, these data
can be combined with the corresponding obstacle bounds and stability. -/
private theorem b1_obstacle_from_c30 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (_h30 : ∃ Cen Cst : ℝ, 0 < Cen ∧ 0 < Cst ∧
      ∃ (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R) :
    ∃ (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n), 0 < Cen ∧ 0 < Cst ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.obstacleBounds d (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) Cen ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.obstacleMonotonicity d (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.obstacleEquations d (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.obstacleStability d (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) Cst := by
  obtain ⟨Cen, Cst, hCen, hCst, F, R, hclaims, hpin, hregularized⟩ := _h30
  refine ⟨Cen, Cst, F, R, hCen, hCst, hclaims, hpin, hregularized, ?_⟩
  exact PParabolic.Perron.Internal.Resolutivity.Argument.b1_obstacle_source d Cen Cst F R ⟨hclaims, hpin, hregularized⟩

private theorem sourceForceNorm_constant {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (h : ℝ) (hh : 0 < h) (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d)
    (hq : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, q.val z = -h) :
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm q = h := by
  have hq' : ∀ᵐ z ∂(volume.restrict d.Q), q.val z = -h := by
    have hqSet : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d {z | q.val z ≠ -h} = 0 :=
      MeasureTheory.ae_iff.mp hq
    have hmeasure : volume.restrict d.Q {z | q.val z ≠ -h} =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d {z | q.val z ≠ -h} :=
      congrArg (fun μ : Measure (PParabolic.Space n × ℝ) => μ {z | q.val z ≠ -h})
        (PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d)
    exact MeasureTheory.ae_iff.mpr (hmeasure.trans hqSet)
  have hDpos : 0 < PParabolic.FunctionSpaces.spatialMeasure d.D Set.univ := by
    change 0 < (volume.restrict d.D) Set.univ
    rw [Measure.restrict_apply_univ]
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_measure_pos d
  have hTpos : 0 < PParabolic.FunctionSpaces.timeMeasure d.T Set.univ := by
    change 0 < (volume.restrict (Set.Ioo 0 d.T)) Set.univ
    rw [Measure.restrict_apply_univ]
    exact (Measure.measure_Ioo_pos volume).2 d.T_pos
  have hQpos : 0 < volume d.Q := by
    change 0 < volume (d.D ×ˢ Set.Ioo 0 d.T)
    rw [Measure.volume_eq_prod (PParabolic.Space n) ℝ]
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (ne_of_gt (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_measure_pos d))
      (ne_of_gt ((Measure.measure_Ioo_pos volume).2 d.T_pos))
  have hμne : volume.restrict d.Q ≠ 0 := by
    intro hzero
    have hmass : volume d.Q = 0 := by
      have hmass := congrArg (fun μ : Measure (PParabolic.Space n × ℝ) => μ Set.univ) hzero
      simp only [Measure.restrict_apply_univ] at hmass
      change volume d.Q = 0 at hmass
      exact hmass
    exact (ne_of_gt hQpos) hmass
  unfold PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm
  rw [Lp.norm_def, eLpNorm_congr_ae hq']
  rw [eLpNorm_const (p := (∞ : ℝ≥0∞)) (-h) (by simp) hμne]
  simp [abs_of_pos hh]

/-- Assuming `hc` gives the initial correction choices, `h30` gives the physical
correction estimates, and `hW` identifies the obstacle family, each positive
correction agrees with the value and joint gradient of that obstacle solution. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positive_correction_source_identification_from_c30 {n : ℕ} (_hn : 1 ≤ n)
    {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (_hΘ : IsOpen Θ)
    (_hΘb : Bornology.IsBounded Θ) (_hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (_hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (_hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) :
    ∀ j,
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections (W c.minusH (c.ψ j) (-D.gradient)) ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity (W c.minusH (c.ψ j) (-D.gradient)) ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j =
        -PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (W c.minusH (c.ψ j) (-D.gradient)) ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j =
        -PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (W c.minusH (c.ψ j) (-D.gradient)) := by
  subst W
  have hbound := (PParabolic.Perron.Internal.Resolutivity.Argument.b1_obstacle_source d Cen Cst F R h30).1
  intro j
  have hj := hbound c.minusH (c.ψ j) (-D.gradient)
  change PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections
      (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.minusH (c.ψ j) (-D.gradient)) ∧
    PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity
      (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.minusH (c.ψ j) (-D.gradient)) ∧ _ ∧ _ at hj
  exact ⟨hj.1, hj.2.1, rfl, rfl⟩

/-- Assuming `hc`, `h30`, and `hW` give the fixed correction choices, physical
correction estimates, and obstacle-family identity, each positive correction
satisfies the pointwise source bounds. -/
private theorem positive_correction_bounds_from_c30 {n : ℕ} (_hn : 1 ≤ n) {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (_hΘ : IsOpen Θ)
    (_hΘb : Bornology.IsBounded Θ) (_hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (_hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) :
    ∀ j, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      0 ≤ PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z ≤ c.M * c.ρ j z ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z ≤ c.h * z.2 := by
  subst W
  rcases hc with ⟨_, hh, hforces, _, _, hψ⟩
  have hminus : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, c.minusH.val z = -c.h :=
    hforces.mono fun _ hz => hz.2.2
  have hforceNorm := sourceForceNorm_constant d c.h hh c.minusH hminus
  have hobs := PParabolic.Perron.Internal.Resolutivity.Argument.b1_obstacle_source d Cen Cst F R h30
  have hbounds : PParabolic.Perron.Internal.Resolutivity.Argument.obstacleBounds d (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) Cen := hobs.1
  intro j
  let u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d :=
    PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.minusH (c.ψ j) (-D.gradient)
  have hneg :
      (PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) c.minusH c.ψ D.gradient j :
        PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z) := by
    filter_upwards [Lp.coeFn_neg (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u)] with z hz
    simpa only [PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue, u, Pi.neg_apply] using hz
  have hbar := hbounds c.minusH (c.ψ j) (-D.gradient)
  have hvalues : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      (c.ψ j).val z ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z ∧ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z ≤ 0 ∧
        -(z.2 * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.minusH) ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z := by
    simpa only [u] using hbar.2.2.1
  filter_upwards [hvalues, hneg] with z hz hzneg
  rcases hz with ⟨hψle, hu0, htime⟩
  have hψz : (c.ψ j).val z = -c.M * c.ρ j z := hψ j z
  have hlow : 0 ≤ -PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z := neg_nonneg.mpr hu0
  have hupper : -PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z ≤ c.M * c.ρ j z := by
    calc
      -PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z ≤ -(c.ψ j).val z := neg_le_neg hψle
      _ = c.M * c.ρ j z := by rw [hψz]; ring
  have htime' : -PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z ≤ c.h * z.2 := by
    calc
      -PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z ≤ z.2 * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.minusH := by
        simpa only [neg_neg] using neg_le_neg htime
      _ = c.h * z.2 := by rw [hforceNorm]; ring
  rw [hzneg]
  exact ⟨hlow,hupper,htime'⟩

/-- Assuming `hc`, `h30`, and `hW`, the physical obstacle order implies
monotonicity of the fixed positive correction sequence. -/
private theorem positive_correction_monotone_from_c30 {n : ℕ} (_hn : 1 ≤ n) {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (_hΘ : IsOpen Θ)
    (_hΘb : Bornology.IsBounded Θ) (_hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (_hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) :
    ∀ j, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z ≤
        PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient (j + 1) z := by
  subst W
  rcases hc with ⟨_, hh, _, hmargin, hcut, hψ⟩
  have hMpos : 0 < c.M := by
    have hprod : 0 < d.T * max c.h (PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q) :=
      mul_pos d.T_pos (lt_of_lt_of_le hh (le_max_left _ _))
    linarith
  rcases hcut with ⟨_, _, _, _, _, hρmono, _, _⟩
  have hobs := PParabolic.Perron.Internal.Resolutivity.Argument.b1_obstacle_source d Cen Cst F R h30
  have hmon : PParabolic.Perron.Internal.Resolutivity.Argument.obstacleMonotonicity d (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) := hobs.2.1
  intro j
  have hρ : ∀ z, c.ρ j z ≤ c.ρ (j + 1) z := by
    intro z
    exact hρmono (Nat.le_succ j) z
  have hψorder : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      (c.ψ (j + 1)).val z ≤ (c.ψ j).val z := by
    filter_upwards with z
    rw [hψ (j + 1) z, hψ j z]
    exact mul_le_mul_of_nonpos_left (hρ z) (neg_nonpos.mpr (le_of_lt hMpos))
  have horder := hmon c.minusH (c.ψ (j + 1)) (c.ψ j) (-D.gradient) hψorder
  let u₀ : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d :=
    PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.minusH (c.ψ j) (-D.gradient)
  let u₁ : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d :=
    PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.minusH (c.ψ (j + 1)) (-D.gradient)
  have hvalue₀ :
      (PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) c.minusH c.ψ D.gradient j :
        PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u₀ z) := by
    filter_upwards [Lp.coeFn_neg (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u₀)] with z hz
    simpa only [PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue, u₀, Pi.neg_apply] using hz
  have hvalue₁ :
      (PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) c.minusH c.ψ D.gradient (j + 1) :
        PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u₁ z) := by
    filter_upwards [Lp.coeFn_neg (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u₁)] with z hz
    simpa only [PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue, u₁, Pi.neg_apply] using hz
  filter_upwards [horder, hvalue₀, hvalue₁] with z hz hz₀ hz₁
  rw [hz₀, hz₁]
  exact neg_le_neg hz

/-- Assuming `hc`, `h30`, and `hW`, the gradients of the fixed positive
correction sequence have an energy bound independent of the index. -/
private theorem positive_correction_gradient_energy_from_c30 {n : ℕ} (_hn : 1 ≤ n) {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (_hΘ : IsOpen Θ)
    (_hΘb : Bornology.IsBounded Θ) (_hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (_hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) :
    ∀ j, Real.rpow ‖PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j‖ p.val ≤
      Cen * (Real.rpow ‖D.gradient‖ p.val +
        d.T * c.h ^ 2 * (volume d.Q).toReal) := by
  subst W
  rcases hc with ⟨_, hh, hforces, _, _, _⟩
  have hminus : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, c.minusH.val z = -c.h :=
    hforces.mono fun _ hz => hz.2.2
  have hforceNorm := sourceForceNorm_constant d c.h hh c.minusH hminus
  have hobs := PParabolic.Perron.Internal.Resolutivity.Argument.b1_obstacle_source d Cen Cst F R h30
  have hbound := hobs.1
  intro j
  let u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d :=
    PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.minusH (c.ψ j) (-D.gradient)
  have henergy :=
    (hbound c.minusH (c.ψ j) (-D.gradient)).2.2.2.1
      ⟨0, ⟨le_rfl, le_of_lt d.T_pos⟩⟩
  have hnorm : PParabolic.Perron.Internal.Resolutivity.Argument.sourceGradientNorm u = ‖PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient
      (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) c.minusH c.ψ D.gradient j‖ := by
    simp [PParabolic.Perron.Internal.Resolutivity.Argument.sourceGradientNorm, PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient, u]
  have hpath : 0 ≤ ‖u.path ⟨0, ⟨le_rfl, le_of_lt d.T_pos⟩⟩‖ ^ 2 :=
    sq_nonneg _
  have henergy' :
      Real.rpow ‖PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient
          (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) c.minusH c.ψ D.gradient j‖ p.val ≤
        Cen * (Real.rpow ‖-D.gradient‖ p.val +
          d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.minusH ^ 2 * (volume d.Q).toReal) := by
    rw [← hnorm]
    nlinarith [henergy]
  have hrhs :
      Cen * (Real.rpow ‖-D.gradient‖ p.val +
          d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.minusH ^ 2 * (volume d.Q).toReal) =
        Cen * (Real.rpow ‖D.gradient‖ p.val +
          d.T * c.h ^ 2 * (volume d.Q).toReal) := by
    rw [norm_neg, hforceNorm]
  rw [hrhs] at henergy'
  exact henergy'

private theorem positiveConstruction_pFlux_neg {n : ℕ} (p : PParabolic.Exponent)
    (x : PParabolic.HilbertVec n) : PParabolic.Equation.pFlux p (-x) = -PParabolic.Equation.pFlux p x := by
  simp [PParabolic.Equation.pFlux]

private theorem sourceEquationIntegrand_add {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d) (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) (φ ψ : PParabolic.Analysis.smoothTestSubmodule d.Q) :
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a u (φ.val + ψ.val) =
      fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a u φ.val z +
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a u ψ.val z := by
  funext z
  have hφ := φ.property.1.differentiable (by simp)
  have hψ := ψ.property.1.differentiable (by simp)
  have ht : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ.val + ψ.val) z =
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z := by
    change fderiv ℝ (φ.val + ψ.val) z (0, 1) = _
    rw [fderiv_add (hφ z) (hψ z)]
    rfl
  have hg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ.val + ψ.val) z =
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z +
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z := by
    apply PiLp.ext
    intro i
    change fderiv ℝ (φ.val + ψ.val) z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = _
    rw [fderiv_add (hφ z) (hψ z)]
    rfl
  simp only [PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand, ht, hg, inner_add_right, Pi.add_apply]
  ring_nf

private theorem sourceEquationIntegrand_smul {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d) (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) (r : ℝ) (φ : PParabolic.Analysis.smoothTestSubmodule d.Q) :
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a u (r • φ.val) =
      fun z => r • PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a u φ.val z := by
  funext z
  have ht : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (r • φ.val) z =
      r * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
    change fderiv ℝ (r • φ.val) z (0, 1) = _
    rw [fderiv_const_smul (φ.property.1.differentiable (by simp) z)]
    rfl
  have hg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (r • φ.val) z =
      r • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z := by
    apply PiLp.ext
    intro i
    change fderiv ℝ (r • φ.val) z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = _
    rw [fderiv_const_smul (φ.property.1.differentiable (by simp) z)]
    rfl
  simp only [PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand, ht, hg, inner_smul_right,
    Pi.smul_apply, smul_eq_mul]
  ring_nf

private theorem positiveCorrectionIntegrand_eq_residual {n : ℕ} {p : PParabolic.Exponent}
    {d : PParabolic.ShiftedObstacleData n p} (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d)
    (hforce : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, c.minusH.val z = -c.h)
    (j : ℕ) (φ : PParabolic.Analysis.smoothTestSubmodule d.Q) :
    (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
      inner ℝ (PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j z) -
        PParabolic.Equation.pFlux p (D.gradient z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) =ᵐ[
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
    (fun z => c.h * φ.val z - PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.minusH (-D.gradient)
      (W c.minusH (c.ψ j) (-D.gradient)) φ.val z) := by
  let u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d := W c.minusH (c.ψ j) (-D.gradient)
  have hA : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      (-D.gradient : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) z = -D.gradient z :=
    Lp.coeFn_neg D.gradient
  have hv : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z = -PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z := by
    filter_upwards [Lp.coeFn_neg (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u)] with z hz
    simpa only [PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue, u, Pi.neg_apply] using hz
  have hg : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j z = -PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z := by
    filter_upwards [Lp.coeFn_neg (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u)] with z hz
    simpa only [PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient, u, Pi.neg_apply] using hz
  filter_upwards [hforce, hA, hv, hg] with z hforcez hAz hvz hgz
  dsimp only [PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand]
  have hflux : -D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z =
      -(D.gradient z - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z) := by abel
  rw [hvz, hgz, hAz, hforcez, hflux,
    positiveConstruction_pFlux_neg p (D.gradient z - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z),
    positiveConstruction_pFlux_neg p (D.gradient z)]
  have hflux' :
      -PParabolic.Equation.pFlux p (D.gradient z - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z) -
          -PParabolic.Equation.pFlux p (D.gradient z) =
        -(PParabolic.Equation.pFlux p (D.gradient z - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z) -
          PParabolic.Equation.pFlux p (D.gradient z)) := by
    abel
  rw [hflux', inner_neg_left]
  simp only [u]
  simp only [sub_eq_add_neg, neg_neg]
  ring_nf

/-- The fixed positive corrections carry the positive reaction distribution
 obtained from the obstacle equation after oddness of the p-flux. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positive_correction_reaction_from_c30 {n : ℕ} (_hn : 1 ≤ n) {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (_hΘ : IsOpen Θ)
    (_hΘb : Bornology.IsBounded Θ) (_hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (_hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) :
    ∃ ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d,
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveReactionBody d D c W ∧ PParabolic.Perron.Internal.Resolutivity.Argument.positiveReactionFunctionalBody d D c W ν := by
  subst W
  rcases hc with ⟨_, _, hforces, _, _, _⟩
  have hforce : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, c.minusH.val z = -c.h :=
    hforces.mono fun _ hz => hz.2.2
  have hobs := PParabolic.Perron.Internal.Resolutivity.Argument.b1_obstacle_source d Cen Cst F R h30
  have hequations : PParabolic.Perron.Internal.Resolutivity.Argument.obstacleEquations d (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) := hobs.2.2.1
  have hint (j : ℕ) (φ : PParabolic.Analysis.smoothTestSubmodule d.Q) :
      Integrable (PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.minusH (-D.gradient)
        (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.minusH (c.ψ j) (-D.gradient)) φ.val)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    Wiener.Resolutivity.Argument.integrable_sourceEquationIntegrand d c.minusH (-D.gradient)
      (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.minusH (c.ψ j) (-D.gradient)) φ.val
      φ.property.1 φ.property.2.1
  have hadd (j : ℕ) (φ ψ : PParabolic.Analysis.smoothTestSubmodule d.Q) :
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.minusH (-D.gradient)
        (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.minusH (c.ψ j) (-D.gradient))
          (φ.val + ψ.val) =
        fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.minusH (-D.gradient)
          (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.minusH (c.ψ j) (-D.gradient)) φ.val z +
          PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.minusH (-D.gradient)
            (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.minusH (c.ψ j) (-D.gradient)) ψ.val z :=
    Wiener.Resolutivity.Argument.sourceEquationIntegrand_add c.minusH (-D.gradient)
      (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.minusH (c.ψ j) (-D.gradient)) φ ψ
  have hsmul (j : ℕ) (r : ℝ) (φ : PParabolic.Analysis.smoothTestSubmodule d.Q) :
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.minusH (-D.gradient)
        (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.minusH (c.ψ j) (-D.gradient)) (r • φ.val) =
        fun z => r • PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.minusH (-D.gradient)
          (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.minusH (c.ψ j) (-D.gradient)) φ.val z :=
    Wiener.Resolutivity.Argument.sourceEquationIntegrand_smul c.minusH (-D.gradient)
      (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.minusH (c.ψ j) (-D.gradient)) r φ
  let ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d := fun j => {
    toFun := fun φ => ∫ z, PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.minusH (-D.gradient)
      (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.minusH (c.ψ j) (-D.gradient)) φ.val z
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    map_add' := fun φ ψ => by
      change (∫ z, PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.minusH (-D.gradient)
        (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.minusH (c.ψ j) (-D.gradient))
          (φ.val + ψ.val) z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) = _
      rw [hadd j φ ψ]
      exact integral_add (hint j φ) (hint j ψ)
    map_smul' := fun r φ => by
      change (∫ z, PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.minusH (-D.gradient)
        (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.minusH (c.ψ j) (-D.gradient))
          (r • φ.val) z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) = _
      rw [hsmul j r φ]
      exact integral_smul r _ }
  have hpositiveν : ∀ (j : ℕ) (φ : PParabolic.Analysis.smoothTestSubmodule d.Q),
      (∀ z, 0 ≤ φ.val z) → 0 ≤ ν j φ := by
    intro j φ hφ
    change 0 ≤ ∫ z, PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.minusH (-D.gradient)
      (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.minusH (c.ψ j) (-D.gradient)) φ.val z
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    exact (hequations c.minusH (c.ψ j) (-D.gradient)).1 φ hφ |>.2
  have hidentity (j : ℕ) (φ : PParabolic.Analysis.smoothTestSubmodule d.Q) :
      (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) c.minusH c.ψ
        D.gradient j z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient
          (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) c.minusH c.ψ D.gradient j z) - PParabolic.Equation.pFlux p (D.gradient z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun z => c.h * φ.val z - PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.minusH (-D.gradient)
        (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.minusH (c.ψ j) (-D.gradient)) φ.val z) := by
    exact Wiener.Resolutivity.Argument.positiveCorrectionIntegrand_eq_residual D c
      (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) hforce j φ
  have hfunctional : PParabolic.Perron.Internal.Resolutivity.Argument.positiveReactionFunctionalBody d D c
      (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) ν := by
    constructor
    · exact hpositiveν
    · intro j φ
      have hsrc := hint j φ
      have hφLp : MemLp φ.val 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
        Wiener.Resolutivity.Argument.memLp_continuousCompact_any d φ.val φ.property.1.continuous φ.property.2.1 1
      have hφint : Integrable φ.val (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
        memLp_one_iff_integrable.mp hφLp
      have htarget : Integrable
          (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) c.minusH c.ψ
            D.gradient j z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
            inner ℝ (PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient
              (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) c.minusH c.ψ D.gradient j z) -
              PParabolic.Equation.pFlux p (D.gradient z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z))
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
        have hRhs : Integrable (fun z => c.h * φ.val z -
            PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.minusH (-D.gradient)
              (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.minusH (c.ψ j) (-D.gradient)) φ.val z)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
          (hφint.const_mul c.h).sub hsrc
        exact hRhs.congr (hidentity j φ).symm
      refine ⟨htarget, ?_⟩
      calc
        _ = ∫ z, c.h * φ.val z - PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.minusH (-D.gradient)
            (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.minusH (c.ψ j) (-D.gradient)) φ.val z
            ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := integral_congr_ae (hidentity j φ)
        _ = (∫ z, c.h * φ.val z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
            ν j φ := by
          rw [integral_sub (hφint.const_mul c.h) hsrc]
          rfl
  have hreaction : PParabolic.Perron.Internal.Resolutivity.Argument.positiveReactionBody d D c (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) := by
    intro j φ hφ
    have hfun := hfunctional.2 j φ
    refine ⟨hfun.1, ?_⟩
    rw [hfun.2]
    exact sub_le_self _ (hfunctional.1 j φ hφ)
  exact ⟨ν, hreaction, hfunctional⟩

/-- The plateau equation and stability estimates for the same finite positive
corrections. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positive_correction_plateau_from_c30 {n : ℕ} (_hn : 1 ≤ n) {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (_hΘb : Bornology.IsBounded Θ) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (_hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) :
    d.T * c.h < c.M ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Θ →
        ∃ N : ℕ, ∀ j, N ≤ j →
          ∀ᶠ z in 𝓝ˢ K, c.ρ j z = 1 ∧ (c.ψ j).val z = -c.M) ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveFinitePlateauBody d Θ D c W := by
  subst W
  rcases hc with ⟨_, hhpos, hforces, hmargin, hcut, hψ⟩
  have hforce : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, c.minusH.val z = -c.h :=
    hforces.mono fun _ hz => hz.2.2
  have hforceNorm := Wiener.Resolutivity.Argument.sourceForceNorm_constant d c.h hhpos c.minusH hforce
  have hmargin' : d.T * c.h < c.M := by
    have hle : c.h ≤ max c.h (PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q) := le_max_left _ _
    have hleft : d.T * c.h ≤ d.T * max c.h (PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q) :=
      mul_le_mul_of_nonneg_left hle d.T_pos.le
    have hright : d.T * max c.h (PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q) < c.M := by
      linarith
    exact lt_of_le_of_lt hleft hright
  have hmarginSource : d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.minusH < c.M := by
    simpa only [hforceNorm] using hmargin'
  have hthetaQ : Θ ⊆ d.Q := subset_closure.trans hΘQ
  have hobs := PParabolic.Perron.Internal.Resolutivity.Argument.b1_obstacle_source d Cen Cst F R h30
  have hEquations : PParabolic.Perron.Internal.Resolutivity.Argument.obstacleEquations d (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) := hobs.2.2.1
  refine ⟨hmargin', ?_, ?_⟩
  · intro K hK hKΘ
    obtain ⟨N, hN⟩ := hcut.2.2.2.2.2.2.1 K hK hKΘ
    refine ⟨N, fun j hj => ?_⟩
    filter_upwards [hN] with z hz
    refine ⟨hz j hj, ?_⟩
    rw [hψ j z, hz j hj]
    ring
  · unfold PParabolic.Perron.Internal.Resolutivity.Argument.positiveFinitePlateauBody
    intro K hK hKΘ
    obtain ⟨N, hN⟩ := hcut.2.2.2.2.2.2.1 K hK hKΘ
    let S : Set (PParabolic.Space n × ℝ) := {z | ∀ m, N ≤ m → c.ρ m z = 1}
    have hKinterior : K ⊆ interior S := by
      intro x hx
      apply mem_interior_iff_mem_nhds.mpr
      exact (eventually_nhdsSet_iff_forall.mp hN) x hx
    let O : Set (PParabolic.Space n × ℝ) := interior S ∩ Θ
    have hO : IsOpen O := isOpen_interior.inter hΘ
    have hKO : K ⊆ O := by
      intro x hx
      exact ⟨hKinterior hx, hKΘ hx⟩
    have hOΘ : O ⊆ Θ := Set.inter_subset_right
    have hOQ : O ⊆ d.Q := hOΘ.trans hthetaQ
    refine ⟨N, ?_⟩
    intro j hj φ hφK
    let φO : PParabolic.Analysis.smoothTestSubmodule O :=
      ⟨φ.val, φ.property.1, φ.property.2.1, hφK.trans hKO⟩
    let φQ : PParabolic.Analysis.smoothTestSubmodule d.Q :=
      PParabolic.Perron.Internal.Resolutivity.Argument.includeSourceTest hthetaQ φ
    have hρO : ∀ z ∈ O, c.ρ j z = 1 := by
      intro z hz
      have hzS : z ∈ S := interior_subset hz.1
      exact hzS j hj
    have hψO : ∀ z ∈ O, (c.ψ j).val z = -c.M := by
      intro z hz
      rw [hψ j z, hρO z hz]
      ring
    have hC29 := hEquations c.minusH (c.ψ j) (-D.gradient)
    have hplateau := hC29.2 O hO hOQ c.M hmarginSource hψO φO
    let src : PParabolic.Space n × ℝ → ℝ := fun z =>
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand c.minusH (-D.gradient)
        (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.minusH (c.ψ j) (-D.gradient)) φ.val z
    let target : PParabolic.Space n × ℝ → ℝ := fun z =>
      -PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) c.minusH c.ψ D.gradient j z *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient
            (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) c.minusH c.ψ D.gradient j z) -
          PParabolic.Equation.pFlux p (D.gradient z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)
    have hidentityRaw := Wiener.Resolutivity.Argument.positiveCorrectionIntegrand_eq_residual D c
      (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) hforce j φQ
    have hφQval : φQ.val = φ.val := rfl
    have hidentity : target =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        fun z => c.h * φ.val z - src z := by
      filter_upwards [hidentityRaw] with z hz
      simpa only [target, src, hφQval] using hz
    have hφint : Integrable φ.val (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
      memLp_one_iff_integrable.mp
        (Wiener.Resolutivity.Argument.memLp_continuousCompact_any d φ.val φ.property.1.continuous
          φ.property.2.1 1)
    have hsrcInt : Integrable src (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
      simpa only [src] using hplateau.1
    have htargetQ : Integrable target (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
      have hRhs : Integrable (fun z => c.h * φ.val z - src z)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := (hφint.const_mul c.h).sub hsrcInt
      exact hRhs.congr hidentity.symm
    have hmu : volume.restrict Θ ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
      exact (Measure.restrict_mono hthetaQ le_rfl).trans
        (le_of_eq (PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d))
    have htargetΘ : Integrable target (volume.restrict Θ) := htargetQ.mono_measure hmu
    have hφΘ : Integrable (fun z => c.h * φ.val z) (volume.restrict Θ) :=
      (hφint.const_mul c.h).mono_measure hmu
    have hsrcΘ : Integrable src (volume.restrict Θ) := hsrcInt.mono_measure hmu
    have hidentityΘ : target =ᵐ[volume.restrict Θ]
        fun z => c.h * φ.val z - src z := ae_mono hmu hidentity
    have hsrcZeroOff : ∀ z, z ∉ Θ → src z = 0 := by
      intro z hz
      apply Wiener.Resolutivity.Argument.sourceEquationIntegrand_zero_outside_test
      intro hzsupport
      exact hz (hφK.trans hKΘ hzsupport)
    have hsrcIndicator : Θ.indicator src =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] src := by
      filter_upwards with z
      by_cases hz : z ∈ Θ
      · simp only [Set.indicator_of_mem hz]
      · simp only [Set.indicator_of_notMem hz, hsrcZeroOff z hz]
    have hrestrict : (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).restrict Θ = volume.restrict Θ := by
      calc
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).restrict Θ = (volume.restrict d.Q).restrict Θ :=
          congrArg (fun μ : Measure (PParabolic.Space n × ℝ) => μ.restrict Θ)
            (PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d).symm
        _ = volume.restrict Θ := Measure.restrict_restrict_of_subset hthetaQ
    have hsrcZero : (∫ z in Θ, src z) = 0 := by
      calc
        (∫ z in Θ, src z) = ∫ z, src z ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).restrict Θ := by
          rw [hrestrict]
        _ = ∫ z, Θ.indicator src z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d :=
          (integral_indicator hΘ.measurableSet).symm
        _ = ∫ z, src z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := integral_congr_ae hsrcIndicator
        _ = 0 := by simpa only [src] using hplateau.2
    refine ⟨htargetΘ, ?_⟩
    calc
      (∫ z in Θ, target z) = ∫ z in Θ, (c.h * φ.val z - src z) :=
        integral_congr_ae hidentityΘ
      _ = (∫ z in Θ, c.h * φ.val z) - ∫ z in Θ, src z := by
        rw [integral_sub hφΘ hsrcΘ]
      _ = ∫ z in Θ, c.h * φ.val z := by rw [hsrcZero, sub_zero]

theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.initial_correction_choices {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘb : Bornology.IsBounded Θ) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D) :
    ∃ c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d, PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c := by
  have _hn := hn
  have _hΘb := hΘb
  obtain ⟨h,q,minusH,hh,hhpos,hforce⟩ := Wiener.Resolutivity.Argument.initial_residual_forces d D hD
  obtain ⟨K,η,ρ,hcut⟩ := Wiener.Resolutivity.Argument.initial_cutoff_family hΘ
      (subset_closure.trans hΘQ)
  let M : ℝ := 1 + d.T * max h (PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm q) + 1
  have hM : 1 + d.T * max h (PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm q) < M := by
    dsimp [M]
    linarith
  have hMpos : 0 < M := by
    have hmax : 0 < max h (PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm q) := lt_of_lt_of_le hhpos (le_max_left _ _)
    dsimp [M]
    nlinarith [d.T_pos, hmax]
  have hρsmall : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (ρ j) ∧ HasCompactSupport (ρ j) ∧
      tsupport (ρ j) ⊆ d.Q ∧ ∀ z, ρ j z ∈ Icc 0 1 := by
    rcases hcut with ⟨_,_,_,_,hρ,_,_,hρQ⟩
    intro j
    exact ⟨(hρ j).2.1, (hρ j).2.2.1, hρQ j, (hρ j).2.2.2.2⟩
  obtain ⟨ψ,hψ⟩ := Wiener.Resolutivity.Argument.scaled_cutoff_obstacles d M hMpos ρ hρsmall
  let c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d := ⟨h,M,q,minusH,K,η,ρ,ψ⟩
  have hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c := by
    dsimp [PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody,c]
    exact ⟨hh,hhpos,hforce,hM,hcut,hψ⟩
  exact ⟨c,hc⟩

/-- The monotone source limit vanishes outside the fixed open set. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positive_limit_zero_off_theta {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ))
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d)
    (hH : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H) :
    ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z = 0 := by
  have hcut : PParabolic.Perron.Internal.Resolutivity.Argument.cutoffFamilyBody Θ d.Q c.K c.η c.ρ := hc.2.2.2.2.1
  have hρΘ : ∀ j, tsupport (c.ρ j) ⊆ Θ := by
    intro j
    exact (hcut.2.2.2.2.1 j).2.2.2.1
  have hseq := hH.2.1
  filter_upwards [hseq] with z hz
  intro hzΘ
  have hρzero (j : ℕ) : c.ρ j z = 0 := by
    have hznot : z ∉ tsupport (c.ρ j) := fun hzsup => hzΘ (hρΘ j hzsup)
    exact image_eq_zero_of_notMem_tsupport hznot
  have hterm (j : ℕ) : PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z = 0 := by
    rcases hz.1 j with ⟨hlo, hhi, _⟩
    rw [hρzero j, mul_zero] at hhi
    exact le_antisymm hhi hlo
  have hzero : Tendsto
      (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z) atTop (𝓝 0) := by
    simpa only [hterm] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  exact (tendsto_nhds_unique hzero hz.2.2.1).symm

private theorem sourceGradient_zero_off_of_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (u : d.X)
    (hsections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps)
    (hvalue : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∉ Θ → maps.P u z = 0) :
    ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∉ Θ → maps.G u z = 0 := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let hD : IsOpen d.D := by
    change IsOpen (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)
    exact PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hvalueSections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      (x,t) ∉ Θ → maps.P u (x,t) = 0 := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hvalue)
  have hPsec := hsections.value_sections.holds u
  have hGsec := hsections.gradient_sections.holds u
  have hiter : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      (x,t) ∉ Θ → maps.G u (x,t) = 0 := by
    filter_upwards [hvalueSections, hPsec, hGsec] with t hvalueT hP hG
    have hzlevel := PParabolic.Obstacle.Internal.sourceMixedGraph_gradient_zero_on_level p hD (u.1 t) 0
    have hpvalue : (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u.1 t) : PParabolic.Space n → ℝ) =ᵐ[μ]
        (u.1 t).val.fst.val.fst :=
      Lp.ext_iff.mp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue_apply p hD (u.1 t))
    filter_upwards [hvalueT, hP, hG, hzlevel, hpvalue, (u.1 t).property]
      with x hx hpx hgx hzero hpv hcommon
    intro hout
    have hpzero : PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x = 0 := by
      calc
        _ = maps.P u (x,t) := hpx.symm
        _ = 0 := hx hout
    have hcoord : (u.1 t).val.fst.val.fst x = 0 := hpv.symm.trans hpzero
    have hvaluezero : (u.1 t).val.snd x = 0 := hcommon.symm.trans hcoord
    have hgradzero : (u.1 t).val.fst.val.snd x = 0 := hzero hvaluezero
    rw [hgx]
    exact hgradzero
  have hmeas : MeasurableSet {z : PParabolic.Space n × ℝ | z ∉ Θ → maps.G u z = 0} := by
    have hset : {z : PParabolic.Space n × ℝ | z ∉ Θ → maps.G u z = 0} =
        Θ ∪ {z : PParabolic.Space n × ℝ | maps.G u z = 0} := by
      ext z
      by_cases hz : z ∈ Θ <;> simp [hz]
    rw [hset]
    exact hΘ.measurableSet.union
      (measurableSet_eq_fun (Lp.stronglyMeasurable (maps.G u)).measurable
        measurable_const)
  exact (Measure.ae_prod_iff_ae_ae hmeas).mpr
    ((Measure.ae_ae_comm hmeas).mpr hiter)

/-- The gradients of the finite positive corrections and their limit vanish
outside the same open set. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positive_correction_gradients_zero_off_theta {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘb : Bornology.IsBounded Θ) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d)
    (hH : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H) :
    (∀ j, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j z = 0) ∧
    (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z = 0) := by
  have hcut : PParabolic.Perron.Internal.Resolutivity.Argument.cutoffFamilyBody Θ d.Q c.K c.η c.ρ := hc.2.2.2.2.1
  have hρΘ : ∀ j, tsupport (c.ρ j) ⊆ Θ := by
    intro j
    exact (hcut.2.2.2.2.1 j).2.2.2.1
  have hpoint := hH.2.1
  have hfiniteValueZero : ∀ j, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z = 0 := by
    intro j
    filter_upwards [hpoint] with z hz
    intro hzΘ
    have hρzero : c.ρ j z = 0 := by
      have hznot : z ∉ tsupport (c.ρ j) := fun hs => hzΘ (hρΘ j hs)
      exact image_eq_zero_of_notMem_tsupport hznot
    rcases hz.1 j with ⟨hlo, hhi, _⟩
    rw [hρzero, mul_zero] at hhi
    exact le_antisymm hhi hlo
  have hsourceSections := PParabolic.Perron.Internal.Resolutivity.Argument.positive_correction_source_identification_from_c30
    d.dimension_pos d Θ hΘ hΘb hΘQ D hD c hc Cen Cst F R h30 W hW
  constructor
  · intro j
    let u := W c.minusH (c.ψ j) (-D.gradient)
    have huSections : PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections u := (hsourceSections j).1
    rcases huSections with ⟨huSections⟩
    have hval : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        z ∉ Θ → u.maps.P u.value z = 0 := by
      have hneg : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
          PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z =
            -PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z := Lp.coeFn_neg _
      filter_upwards [hfiniteValueZero j, hneg] with z hzpos hnegz
      intro hzΘ
      have hzpos := hzpos hzΘ
      have hzneg : -PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z = 0 := by
        exact hnegz.symm.trans hzpos
      exact neg_eq_zero.mp hzneg
    have hgrad := Wiener.Resolutivity.Argument.sourceGradient_zero_off_of_sections d Θ hΘ u.maps u.value
      huSections hval
    have hneg : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j z =
          -PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z := Lp.coeFn_neg _
    filter_upwards [hgrad, hneg] with z hz hnegz
    intro hzΘ
    have hsource : PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z = 0 := by
      simpa only [PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient] using hz hzΘ
    calc
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j z =
          -PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z := hnegz
      _ = 0 := by rw [hsource]; simp
  · rcases hH.1 with ⟨hHsections⟩
    have hval : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        z ∉ Θ → H.maps.P H.value z = 0 := by
      filter_upwards [PParabolic.Perron.Internal.Resolutivity.Argument.positive_limit_zero_off_theta d Θ D c hc W H hH] with z hz
      intro hzΘ
      exact hz hzΘ
    have hgrad := Wiener.Resolutivity.Argument.sourceGradient_zero_off_of_sections d Θ hΘ H.maps H.value
      hHsections hval
    simpa only [PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient] using hgrad

private theorem positive_background_sequence_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ))
    (base : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (gradSeq : ℕ → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (gradLimit : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (backgroundSeq : ℕ → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (backgroundLim : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hgrad : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∈ Θ →
      Tendsto (fun j => gradSeq j z) atTop (𝓝 (gradLimit z)))
    (hzero : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      (∀ j, z ∉ Θ → gradSeq j z = 0) ∧ (z ∉ Θ → gradLimit z = 0))
    (hAdd : ∀ j, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      backgroundSeq j z = base z + gradSeq j z)
    (hLimitAdd : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      backgroundLim z = base z + gradLimit z) :
    ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      Tendsto (fun j => backgroundSeq j z) atTop (𝓝 (backgroundLim z)) := by
  have hAddAll : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ∀ j,
      backgroundSeq j z = base z + gradSeq j z := ae_all_iff.mpr hAdd
  filter_upwards [hgrad, hzero, hAddAll, hLimitAdd] with z hzgrad hzeroz haddz haddlim
  by_cases hzΘ : z ∈ Θ
  · have hseq : (fun j => backgroundSeq j z) =
        fun j => base z + gradSeq j z := by
      funext j
      exact haddz j
    rw [hseq, haddlim]
    exact tendsto_const_nhds.add (hzgrad hzΘ)
  · have hseq : (fun j => backgroundSeq j z) = fun _ => base z := by
      funext j
      rw [haddz j, hzeroz.1 j hzΘ]
      simp
    have hlim : backgroundLim z = base z := by
      rw [haddlim, hzeroz.2 hzΘ]
      simp
    rw [hseq, hlim]
    exact tendsto_const_nhds

private theorem positive_background_uniform_bound {n : ℕ} {p : PParabolic.Exponent}
    {d : PParabolic.ShiftedObstacleData n p} (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (minusH : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d)
    (ψ : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d)
    (gradF : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (ns : ℕ → ℕ) (B : ℝ)
    (hB : ∀ j, ‖PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W minusH ψ gradF j‖ ≤ B) :
    ∀ j, ‖PParabolic.Perron.Internal.Resolutivity.Argument.backgroundSequence W minusH (fun i => ψ (ns i)) gradF j‖ ≤
      ‖gradF‖ + B := by
  intro j
  change ‖gradF + PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W minusH ψ gradF (ns j)‖ ≤ _
  calc
    ‖gradF + PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W minusH ψ gradF (ns j)‖ ≤
        ‖gradF‖ + ‖PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W minusH ψ gradF (ns j)‖ := norm_add_le _ _
    _ ≤ ‖gradF‖ + B := by
      have hnorm : ‖PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W minusH ψ gradF (ns j)‖ ≤ B := hB (ns j)
      exact add_le_add_right hnorm (‖gradF‖ : ℝ)

end Wiener.Resolutivity.Argument
end

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Argument
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Set Filter
open scoped ENNReal Topology
/- Source-time compactness helpers for the time measures on a finite interval. -/
private def cDataTimeInverse {T : ℝ} (hT : 0 < T) :
    ℝ → PParabolic.FunctionSpaces.Evolution.Time 0 T := by
  let : Nonempty (PParabolic.FunctionSpaces.Evolution.Time 0 T) :=
    ⟨⟨T / 2, by constructor <;> linarith⟩⟩
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).invFun

private theorem cDataTimeValMeasurePreserving {T : ℝ} :
    MeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) (PParabolic.FunctionSpaces.timeMeasure T) := by
  change MeasurePreserving (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ)
    (volume.comap (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ))
    (volume.restrict (Set.Ioo 0 T))
  exact measurePreserving_subtype_coe (μa := volume) measurableSet_Ioo

private theorem cDataTimeInvMeasurePreserving {T : ℝ} (hT : 0 < T) :
    MeasurePreserving (cDataTimeInverse hT) (PParabolic.FunctionSpaces.timeMeasure T)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  let e : MeasurableEmbedding (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ) :=
    MeasurableEmbedding.subtype_coe (α := ℝ) (s := Set.Ioo (0 : ℝ) T)
      measurableSet_Ioo
  let : Nonempty (PParabolic.FunctionSpaces.Evolution.Time 0 T) :=
    ⟨⟨T / 2, by constructor <;> linarith⟩⟩
  have hm : MeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) (PParabolic.FunctionSpaces.timeMeasure T) :=
    cDataTimeValMeasurePreserving
  have hleft : Function.LeftInverse e.invFun (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ) :=
    e.leftInverse_invFun
  refine ⟨e.measurable_invFun, ?_⟩
  calc
    Measure.map e.invFun (PParabolic.FunctionSpaces.timeMeasure T) =
        Measure.map e.invFun (Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
          (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) := by rw [hm.map_eq]
    _ = Measure.map (e.invFun ∘ (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
          rw [Measure.map_map e.measurable_invFun measurable_subtype_coe]
    _ = PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
      have heq : e.invFun ∘ (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ) = id :=
        funext hleft
      rw [heq, Measure.map_id]

local instance _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitSourceTimeFinite (T : ℝ) :
    IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure T) := by
  change IsFiniteMeasure (volume.restrict (Set.Ioo 0 T))
  infer_instance

private theorem cDataTimeValInv_ae {T : ℝ} (hT : 0 < T) :
    (fun t : ℝ => (Subtype.val (cDataTimeInverse hT t))) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
      id := by
  let : Nonempty (PParabolic.FunctionSpaces.Evolution.Time 0 T) :=
    ⟨⟨T / 2, by constructor <;> linarith⟩⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  let s : PParabolic.FunctionSpaces.Evolution.Time 0 T := ⟨t, ht⟩
  have hs : (s : ℝ) = t := rfl
  rw [← hs]
  have hval : cDataTimeInverse hT (s : ℝ) = s := by
    change (MeasurableEmbedding.subtype_coe measurableSet_Ioo).invFun (s : ℝ) = s
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).leftInverse_invFun s
  exact congrArg Subtype.val hval

private def cDataSourceLpToInterval {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℝ≥0∞)
    (u : Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) :
    Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
  Lp.compMeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
    cDataTimeValMeasurePreserving u

private def cDataIntervalLpToSource {T : ℝ} (hT : 0 < T) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℝ≥0∞)
    (u : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    Lp E q (PParabolic.FunctionSpaces.timeMeasure T) :=
  Lp.compMeasurePreserving (cDataTimeInverse hT) (cDataTimeInvMeasurePreserving hT) u

private theorem cDataIntervalSource_identity {T : ℝ} (hT : 0 < T) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℝ≥0∞)
    (u : Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) :
    cDataIntervalLpToSource hT q (cDataSourceLpToInterval q u) = u := by
  change Lp.compMeasurePreserving (cDataTimeInverse hT)
      (cDataTimeInvMeasurePreserving hT)
      (Lp.compMeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
        cDataTimeValMeasurePreserving u) = u
  rw [← Lp.compMeasurePreserving_comp_apply]
  apply Lp.ext
  have hmap := Lp.coeFn_compMeasurePreserving u
    (cDataTimeValMeasurePreserving.comp (cDataTimeInvMeasurePreserving hT))
  filter_upwards [hmap, cDataTimeValInv_ae hT] with t hmap ht
  rw [Function.comp_apply] at hmap
  simpa [Function.comp_apply, ht] using hmap


private theorem exists_time_weak_subsequence_single
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) (p : PParabolic.Exponent)
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (seq : ℕ → Lp E p.q (PParabolic.FunctionSpaces.timeMeasure T))
    (hbound : ∃ C : ℝ, ∀ j, ‖seq j‖ ≤ C) :
    ∃ (v : Lp E p.q (PParabolic.FunctionSpaces.timeMeasure T)) (σ : ℕ → ℕ),
      StrictMono σ ∧
      ∀ L : StrongDual ℝ (Lp E p.q (PParabolic.FunctionSpaces.timeMeasure T)),
        Tendsto (fun j => L (seq (σ j))) atTop (𝓝 (L v)) := by
  let seqI : ℕ → Lp E p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
    fun j => cDataSourceLpToInterval p.q (seq j)
  obtain ⟨C, hC⟩ := hbound
  have hboundI : ∃ C : ℝ, ∀ j, ‖seqI j‖ ≤ C := by
    refine ⟨C, ?_⟩
    intro j
    dsimp [seqI, cDataSourceLpToInterval]
    rw [Lp.norm_compMeasurePreserving]
    exact hC j
  obtain ⟨v, σ, hσ, _, hweak, _⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_time_bochner_weak_subsequence hT p hE seqI hboundI
  refine ⟨cDataIntervalLpToSource hT p.q v, σ, hσ, ?_⟩
  intro L
  let A : Lp E p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) →L[ℝ]
      Lp E p.q (PParabolic.FunctionSpaces.timeMeasure T) :=
    (Lp.compMeasurePreservingₗᵢ ℝ (cDataTimeInverse hT)
      (cDataTimeInvMeasurePreserving hT)).toContinuousLinearMap
  have hweakA := hweak (L.comp A)
  have hleft (j : ℕ) : A (seqI (σ j)) = seq (σ j) := by
    exact cDataIntervalSource_identity hT p.q (seq (σ j))
  have hseq : (fun j => L (A (seqI (σ j)))) =
      (fun j => L (seq (σ j))) := by
    funext j
    rw [hleft]
  change Tendsto (fun j => L (A (seqI (σ j)))) atTop (𝓝 (L (A v))) at hweakA
  rw [hseq] at hweakA
  change Tendsto (fun j => L (seq (σ j))) atTop
    (𝓝 (L (cDataIntervalLpToSource hT p.q v))) at hweakA
  exact hweakA

private theorem source_graph_weak_subsequence {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (T : ℝ) (hT : 0 < T)
    (u : ℕ → PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (hb : ∃ C : ℝ, ∀ j, ‖u j‖ ≤ C) :
    ∃ (v : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (ns : ℕ → ℕ), StrictMono ns ∧
      ∀ L : StrongDual ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T),
        Tendsto (fun j => L (u (ns j))) atTop (𝓝 (L v)) := by
  exact @exists_time_weak_subsequence_single (PParabolic.MixedGraph p hD)
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD)
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD) T hT p
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_reflexive p hD) u hb



private theorem bounded_monotone_value_limit {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (p : PParabolic.Exponent) (u : ℕ → Lp ℝ p.q μ)
    (M : ℝ) (hb : ∀ᵐ z ∂μ, ∀ j, u j z ∈ Icc 0 M)
    (hm : ∀ᵐ z ∂μ, Monotone (fun j => u j z)) :
    ∃ f : α → ℝ,
      (∀ᵐ z ∂μ, f z ∈ Icc 0 M ∧
        Tendsto (fun j => u j z) atTop (𝓝 (f z))) ∧
      (∀ r : ℝ≥0∞, 1 ≤ r → r ≠ ∞ →
        MemLp f r μ ∧ ∀ j, MemLp (u j) r μ) ∧
      (∀ r : ℝ≥0∞, 1 ≤ r → r ≠ ∞ →
        Tendsto (fun j => eLpNorm (fun z => u j z - f z) r μ) atTop (𝓝 0)) := by
  let f : α → ℝ := fun z => ⨆ j : ℕ, u j z
  have hconv : ∀ᵐ z ∂μ, Tendsto (fun j => u j z) atTop (𝓝 (f z)) := by
    filter_upwards [hb, hm] with z hzb hzm
    have hupper : BddAbove (range (fun j => u j z)) := by
      refine ⟨M, ?_⟩
      rintro y ⟨j, rfl⟩
      exact (hzb j).2
    exact tendsto_atTop_ciSup hzm hupper
  have hfb : ∀ᵐ z ∂μ, f z ∈ Icc 0 M := by
    filter_upwards [hb, hconv] with z hzb hzc
    exact isClosed_Icc.mem_of_tendsto hzc (Eventually.of_forall hzb)
  have hfm : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (Lp.memLp (u j)).1) hconv
  have hunorm (j : ℕ) : ∀ᵐ z ∂μ, ‖u j z‖ ≤ M := by
    filter_upwards [hb] with z hzb
    rw [Real.norm_eq_abs, abs_of_nonneg (hzb j).1]
    exact (hzb j).2
  have hfnorm : ∀ᵐ z ∂μ, ‖f z‖ ≤ M := by
    filter_upwards [hfb] with z hzb
    rw [Real.norm_eq_abs, abs_of_nonneg hzb.1]
    exact hzb.2
  have hmem (r : ℝ≥0∞) : MemLp f r μ ∧ ∀ j, MemLp (u j) r μ := by
    exact ⟨MemLp.of_bound hfm M hfnorm,
      fun j => MemLp.of_bound (Lp.memLp (u j)).1 M (hunorm j)⟩
  refine ⟨f, ?_, fun r _ _ => hmem r, ?_⟩
  · filter_upwards [hfb, hconv] with z hz hc
    exact ⟨hz, hc⟩
  · intro r hr hrTop
    apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (ne_of_gt (zero_lt_one.trans_le hr)) hrTop (fun j => (Lp.memLp (u j)).1)
      (hmem r).1 (memLp_const M)
    · intro j
      filter_upwards [hunorm j] with z hz
      exact hz.trans (le_abs_self M)
    · exact hconv


private theorem product_lp_eq_of_slices {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {q : ℝ≥0∞} (f g : Lp E q (μ.prod ν))
    (hfg : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, f (x,t) = g (x,t)) : f = g := by
  apply Lp.ext
  have hm0 : MeasurableSet {y : α × β | ‖f y - g y‖ = 0} :=
    measurableSet_eq_fun
      ((Lp.stronglyMeasurable f).sub (Lp.stronglyMeasurable g)).norm.measurable
      measurable_const
  have hm : MeasurableSet {y : α × β | f y = g y} := by
    simpa only [norm_eq_zero, sub_eq_zero] using hm0
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hfg)

private theorem source_maps_apply_eq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (m₁ m₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (h₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d m₁) (h₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d m₂)
    (v : d.X) : m₁.P v = m₂.P v ∧ m₁.G v = m₂.G v := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  constructor
  · apply product_lp_eq_of_slices (μ := PParabolic.FunctionSpaces.spatialMeasure d.D) (ν := PParabolic.FunctionSpaces.timeMeasure d.T)
    filter_upwards [h₁.value_sections.holds v, h₂.value_sections.holds v] with t ht₁ ht₂
    filter_upwards [ht₁, ht₂] with x hx₁ hx₂
    exact hx₁.trans hx₂.symm
  · apply product_lp_eq_of_slices (μ := PParabolic.FunctionSpaces.spatialMeasure d.D) (ν := PParabolic.FunctionSpaces.timeMeasure d.T)
    filter_upwards [h₁.gradient_sections.holds v, h₂.gradient_sections.holds v] with t ht₁ ht₂
    filter_upwards [ht₁, ht₂] with x hx₁ hx₂
    exact hx₁.trans hx₂.symm

private theorem norm_le_of_weak_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : ℕ → E) (v : E) (B : ℝ)
    (hweak : ∀ L : StrongDual ℝ E,
      Tendsto (fun j => L (u j)) atTop (𝓝 (L v)))
    (hb : ∀ j, ‖u j‖ ≤ B) : ‖v‖ ≤ B := by
  obtain ⟨L, hL, hLv⟩ := exists_dual_vector'' ℝ v
  have hvalue : L v = ‖v‖ := by simpa only [RCLike.ofReal_real_eq_id, id_eq] using hLv
  have hupper (j : ℕ) : L (u j) ≤ B := by
    calc
      L (u j) ≤ ‖L (u j)‖ := le_abs_self _
      _ ≤ ‖L‖ * ‖u j‖ := L.le_opNorm _
      _ ≤ 1 * ‖u j‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
      _ ≤ B := by simpa only [one_mul] using hb j
  rw [← hvalue]
  exact le_of_tendsto (hweak L) (Eventually.of_forall hupper)


private theorem image_eq_of_weak_and_strong {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (u : ℕ → E) (v : E) (g : F)
    (hweak : ∀ L : StrongDual ℝ E,
      Tendsto (fun j => L (u j)) atTop (𝓝 (L v)))
    (hstrong : Tendsto (fun j => A (u j)) atTop (𝓝 g)) : A v = g := by
  apply sub_eq_zero.mp
  obtain ⟨L, _hL, hLv⟩ := exists_dual_vector'' ℝ (A v - g)
  have hvalue : L (A v - g) = ‖A v - g‖ := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hLv
  have hweakL : Tendsto (fun j => L (A (u j))) atTop (𝓝 (L (A v))) :=
    hweak (L.comp A)
  have hstrongL : Tendsto (fun j => L (A (u j))) atTop (𝓝 (L g)) :=
    (L.continuous.tendsto g).comp hstrong
  have heq : L (A v) = L g := tendsto_nhds_unique hweakL hstrongL
  apply norm_eq_zero.mp
  rw [← hvalue, map_sub, heq, sub_self]

private theorem lp_tendsto_of_values {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (p : PParabolic.Exponent) (u : ℕ → Lp ℝ p.q μ)
    (f : α → ℝ) (hf : MemLp f p.q μ)
    (hlim : Tendsto (fun j => eLpNorm (fun z => u j z - f z) p.q μ) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 (hf.toLp f)) := by
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun j => (u j : α → ℝ))
    (fun j => Lp.memLp (u j)) f hf).2 hlim
  simpa only [Lp.toLp_coeFn] using h

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
local instance _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positiveConstructionLimitXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

private theorem source_maps_neg_apply_eq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (m₁ m₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (h₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d m₁) (h₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d m₂)
    (v : d.X) : m₁.P (-v) = -(m₂.P v) ∧ m₁.G (-v) = -(m₂.G v) := by
  have heq := source_maps_apply_eq d m₁ m₂ h₁ h₂ v
  constructor
  · have hn : m₁.P (-v) = -(m₁.P v) := m₁.P.map_neg v
    exact hn.trans (congrArg (fun z : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) => -z) heq.1)
  · have hn : m₁.G (-v) = -(m₁.G v) := m₁.G.map_neg v
    exact hn.trans (congrArg
      (fun z : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) => -z) heq.2)

/-- The source corrections from the same physical family have a positive limit. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positive_correction_limit_from_c30 {n : ℕ} (hn : 1 ≤ n) {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘb : Bornology.IsBounded Θ) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) :
    ∃ H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d,
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := inferInstance
  have hobs : PParabolic.Perron.Internal.Resolutivity.Argument.obstacleBounds d W Cen := by
    rw [hW]
    exact (PParabolic.Perron.Internal.Resolutivity.Argument.b1_obstacle_source d Cen Cst F R h30).1
  let u : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d := fun j => W c.minusH (c.ψ j) (-D.gradient)
  let seq : ℕ → d.X := fun j => -(u j).value
  let m : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d := (u 0).maps
  have hsec (j : ℕ) : PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections (u j) := (hobs c.minusH (c.ψ j) (-D.gradient)).1
  let hm : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d m := Classical.choice (hsec 0)
  have hid (j : ℕ) : m.P (seq j) = PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j ∧
      m.G (seq j) = PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j := by
    let hj : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d (u j).maps := Classical.choice (hsec j)
    change m.P (-(u j).value) = -((u j).maps.P (u j).value) ∧
      m.G (-(u j).value) = -((u j).maps.G (u j).value)
    exact Wiener.Resolutivity.Argument.source_maps_neg_apply_eq d m (u j).maps hm hj (u j).value
  obtain ⟨BX, hBX0, hBX⟩ :=
    PParabolic.Perron.Internal.Resolutivity.Argument.positive_corrections_bochner_bounded_of_obstacleBounds d D c W Cen hobs
  have hseqbound (j : ℕ) : ‖seq j‖ ≤ BX := by
    have hn : ‖seq j‖ = ‖(u j).value‖ :=
      @norm_neg d.X (@SeminormedAddCommGroup.toSeminormedAddGroup d.X
        (@NormedAddCommGroup.toSeminormedAddCommGroup d.X (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d))) (u j).value
    exact hn.le.trans (hBX j)
  obtain ⟨v, ns, hns, hweak⟩ := Wiener.Resolutivity.Argument.source_graph_weak_subsequence p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T d.T_pos seq ⟨BX, hseqbound⟩
  have hvalues : ∀ᵐ z ∂μ, ∀ j,
      0 ≤ PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z ≤ c.M * c.ρ j z ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z ≤ c.h * z.2 :=
    ae_all_iff.2 (Wiener.Resolutivity.Argument.positive_correction_bounds_from_c30 hn d Θ hΘ hΘb hΘQ D hD
      c hc Cen Cst F R h30 W hW)
  have hmono : ∀ᵐ z ∂μ, Monotone
      (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z) := by
    have hs := ae_all_iff.2 (Wiener.Resolutivity.Argument.positive_correction_monotone_from_c30 hn d Θ hΘ hΘb hΘQ
      D hD c hc Cen Cst F R h30 W hW)
    filter_upwards [hs] with z hz
    exact monotone_nat_of_le_succ hz
  have hcut : PParabolic.Perron.Internal.Resolutivity.Argument.cutoffFamilyBody Θ d.Q c.K c.η c.ρ := hc.2.2.2.2.1
  have hM0 : 0 ≤ c.M := by
    have hm0 : 0 ≤ max c.h (PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q) :=
      hc.2.1.le.trans (le_max_left _ _)
    have ht0 := mul_nonneg d.T_pos.le hm0
    have h1 : 1 ≤ 1 + d.T * max c.h (PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q) :=
      le_add_of_nonneg_right ht0
    exact ((zero_lt_one.trans_le h1).trans hc.2.2.2.1).le
  have hb : ∀ᵐ z ∂μ, ∀ j, PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z ∈ Icc 0 c.M := by
    filter_upwards [hvalues] with z hz
    intro j
    refine ⟨(hz j).1, (hz j).2.1.trans ?_⟩
    have hrho : c.ρ j z ≤ 1 := ((hcut.2.2.2.2.1 j).2.2.2.2 z).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hrho hM0
  obtain ⟨f, hfpoint, hfmem, hfconv⟩ := Wiener.Resolutivity.Argument.bounded_monotone_value_limit μ p
    (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j) c.M hb hmono
  have hfP : MemLp f p.q μ := (hfmem p.q p.q_one_lt.le p.q_lt_top.ne).1
  have hstrongValue := Wiener.Resolutivity.Argument.lp_tendsto_of_values p
    (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j) f hfP
    (hfconv p.q p.q_one_lt.le p.q_lt_top.ne)
  have hstrong : Tendsto (fun j => m.P (seq (ns j))) atTop (𝓝 (hfP.toLp f)) :=
    (hstrongValue.comp hns.tendsto_atTop).congr'
      (Eventually.of_forall fun j => (hid (ns j)).1.symm)
  have hP : m.P v = hfP.toLp f := Wiener.Resolutivity.Argument.image_eq_of_weak_and_strong m.P
    (fun j => seq (ns j)) v (hfP.toLp f) hweak hstrong
  let H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d := ⟨m, v⟩
  have hAE : (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H : PParabolic.Space n × ℝ → ℝ) =ᵐ[μ] f := by
    change (m.P v : PParabolic.Space n × ℝ → ℝ) =ᵐ[μ] f
    rw [hP]
    exact hfP.coeFn_toLp
  have hvbound : ‖v‖ ≤ BX := Wiener.Resolutivity.Argument.norm_le_of_weak_bounded
    (fun j => seq (ns j)) v BX hweak (fun j => hseqbound (ns j))
  have hmapBound : ∃ CG : ℝ, 0 < CG ∧ ∀ x : d.X, ‖m.G x‖ ≤ CG * ‖x‖ :=
    m.G.bound
  rcases hmapBound with ⟨CG, hCG, hGB⟩
  refine ⟨H, ⟨hm⟩, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hvalues, hmono, hfpoint, hAE] with z hz hzm hzf hzeq
    refine ⟨hz, hzm, ?_, ?_, ?_⟩
    · rw [hzeq]
      exact hzf.2
    · rw [hzeq]
      exact hzf.1.1
    · rw [hzeq]
      exact le_of_tendsto hzf.2 (Eventually.of_forall fun j => (hz j).2.2)
  · intro r hr hrTop
    exact ⟨(memLp_congr_ae hAE).2 (hfmem r hr hrTop).1, (hfmem r hr hrTop).2⟩
  · intro r hr hrTop
    have heq (j : ℕ) : eLpNorm
        (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z)
        r μ = eLpNorm
        (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z - f z) r μ := by
      apply eLpNorm_congr_ae
      filter_upwards [hAE] with z hz
      rw [hz]
    exact (hfconv r hr hrTop).congr' (Eventually.of_forall fun j => (heq j).symm)
  · refine ⟨CG * BX, mul_nonneg hCG.le hBX0, ?_, ?_⟩
    · change ‖m.G v‖ ≤ CG * BX
      exact (hGB v).trans (mul_le_mul_of_nonneg_left hvbound hCG.le)
    · intro j
      rw [← (hid j).2]
      exact (hGB (seq j)).trans (mul_le_mul_of_nonneg_left (hseqbound j) hCG.le)

end Wiener.Resolutivity.Argument
end

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Argument
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Set Filter
open scoped ENNReal Topology
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positive_background_diagonal_of_local_gradient {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘb : Bornology.IsBounded Θ) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d)
    (hH : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H)
    (hLocal : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLocalGradientBody d Θ W c.minusH c.ψ D.gradient H) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        Tendsto (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j) z)
          atTop (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z))) ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody d W c.minusH (fun j => c.ψ (ns j))
        D.gradient H ∧
      Monotone (fun j => c.ρ (ns j)) ∧
      (∀ E, IsCompact E → E ⊆ Θ → ∃ j, ∀ᶠ z in 𝓝ˢ E,
        ∀ m, j ≤ m → c.ρ (ns m) z = 1) := by
  have hcut : PParabolic.Perron.Internal.Resolutivity.Argument.cutoffFamilyBody Θ d.Q c.K c.η c.ρ := hc.2.2.2.2.1
  obtain ⟨ns, hns, hgradAE⟩ :=
    PParabolic.Regularity.Internal.Resolutivity.exists_increasing_subseq_ae_of_local_eLpNorm_tendsto
      p d.dimension_pos Θ hΘ hΘb
      (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j) (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H)
      (fun j => (Lp.stronglyMeasurable
        (PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j)).aestronglyMeasurable)
      (Lp.stronglyMeasurable (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H)).aestronglyMeasurable
      (fun K hK hKΘ => hLocal K hK hKΘ)
  have hΘsubset : Θ ⊆ d.Q := subset_closure.trans hΘQ
  have hμrestrict : (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).restrict Θ = volume.restrict Θ := by
    calc
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).restrict Θ = (volume.restrict d.Q).restrict Θ :=
        congrArg (fun μ : Measure (PParabolic.Space n × ℝ) => μ.restrict Θ)
          (PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d).symm
      _ = volume.restrict Θ := Measure.restrict_restrict_of_subset hΘsubset
  have hgradRestr : ∀ᵐ z ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).restrict Θ,
      Tendsto (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j) z)
        atTop (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z)) := by
    rw [hμrestrict]
    exact hgradAE
  have hgradΘ : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∈ Θ →
      Tendsto (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j) z)
        atTop (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z)) :=
    (ae_restrict_iff' hΘ.measurableSet).mp hgradRestr
  have hzero := PParabolic.Perron.Internal.Resolutivity.Argument.positive_correction_gradients_zero_off_theta
    d Θ hΘ hΘb hΘQ D hD c hc Cen Cst F R h30 W hW H hH
  have hzeroAll : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      (∀ j, z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j z = 0) ∧
      (z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z = 0) := by
    filter_upwards [ae_all_iff.mpr hzero.1, hzero.2] with z hzj hzH
    exact ⟨hzj, hzH⟩
  have hgradQ : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      Tendsto (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j) z)
        atTop (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z)) := by
    filter_upwards [hgradΘ, hzeroAll] with z hzgrad hzzero
    by_cases hzΘ : z ∈ Θ
    · exact hzgrad hzΘ
    · have hseq :
        (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j) z) =
          fun _ => (0 : PParabolic.HilbertVec n) := by
        funext j
        exact hzzero.1 (ns j) hzΘ
      rw [hseq, hzzero.2 hzΘ]
      exact tendsto_const_nhds
  have hzeroNS : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      (∀ j, z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j) z = 0) ∧
      (z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z = 0) := by
    filter_upwards [hzeroAll] with z hz
    exact ⟨fun j hzΘ => hz.1 (ns j) hzΘ, hz.2⟩
  have hAdd : ∀ j, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      PParabolic.Perron.Internal.Resolutivity.Argument.backgroundSequence W c.minusH (fun i => c.ψ (ns i)) D.gradient j z =
        D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j) z := by
    intro j
    have hsum := Lp.coeFn_add D.gradient
      (PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH (fun i => c.ψ (ns i)) D.gradient j)
    filter_upwards [hsum] with z hz
    change (D.gradient + PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j)) z = _
    exact hz
  have hLimitAdd : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H z = D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z := by
    have hsum := Lp.coeFn_add D.gradient (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H)
    filter_upwards [hsum] with z hz
    change (D.gradient + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H) z = _
    exact hz
  have hbackgroundAE := Wiener.Resolutivity.Argument.positive_background_sequence_ae d Θ D.gradient
    (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j))
    (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H)
    (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.backgroundSequence W c.minusH (fun i => c.ψ (ns i)) D.gradient j)
    (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) hgradΘ hzeroNS hAdd hLimitAdd
  rcases hH.2.2.2.2 with ⟨B, hBnonneg, _hBlimit, hB⟩
  have hρmono : Monotone c.ρ := hcut.2.2.2.2.2.1
  have hρns : Monotone (fun j => c.ρ (ns j)) := hρmono.comp hns.monotone
  have hplateau := hcut.2.2.2.2.2.2.1
  have hnsLower : ∀ k, k ≤ ns k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
        have hlt := hns (Nat.lt_succ_self k)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt)
  have hplateauNS : ∀ E, IsCompact E → E ⊆ Θ →
      ∃ j, ∀ᶠ z in 𝓝ˢ E, ∀ m, j ≤ m → c.ρ (ns m) z = 1 := by
    intro E hE hEΘ
    obtain ⟨k, hk⟩ := hplateau E hE hEΘ
    refine ⟨k, ?_⟩
    filter_upwards [hk] with z hz m hm
    exact hz (ns m) (le_trans (hnsLower k) (hns.monotone hm))
  refine ⟨ns, hns, hgradQ, ?_, hρns, hplateauNS⟩
  refine ⟨hbackgroundAE, ?_⟩
  refine ⟨‖D.gradient‖ + B, add_nonneg (norm_nonneg _) hBnonneg, ?_⟩
  intro j
  exact Wiener.Resolutivity.Argument.positive_background_uniform_bound W c.minusH c.ψ D.gradient ns B hB j

theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positive_background_convergence_from_local_gradient {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘb : Bornology.IsBounded Θ) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d)
    (hH : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H)
    (hLocal : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLocalGradientBody d Θ W c.minusH c.ψ D.gradient H) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody d W c.minusH (fun j => c.ψ (ns j)) D.gradient H := by
  obtain ⟨ns, hns, _hgrad, hbackground, _hmono, _hplateau⟩ :=
    PParabolic.Perron.Internal.Resolutivity.Argument.positive_background_diagonal_of_local_gradient d Θ hΘ hΘb hΘQ D hD c hc
      Cen Cst F R h30 W hW H hH hLocal
  exact ⟨ns, hns, hbackground⟩

end Wiener.Resolutivity.Argument
end
