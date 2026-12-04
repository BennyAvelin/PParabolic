/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.IsRegularBoundaryPoint
public import PParabolic.Elliptic.Dirichlet.AffineLoad
public import PParabolic.Elliptic.Explicit.SquaredRadialDatum

import PParabolic.Analysis.Euclidean
import PParabolic.Analysis.MeasureTheory.ContinuousAEOrder
import PParabolic.Elliptic.Comparison.AffineLoadBounds
import PParabolic.Elliptic.Comparison.AffineTruncation
import PParabolic.Elliptic.Dirichlet.AffineSolutions
import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.ContinuousRepresentative
import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.HarmonicPerron
import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.SquaredDatumBounds
import PParabolic.Regularity.Degenerate.PositiveLevelPersistence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The local affine-load excess estimate and its boundary-limit consequence. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter MeasureTheory
open PParabolic
open scoped ContDiff Topology

namespace PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic

private theorem poisson_excess_ball_volume_power {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (_hpn : p.val < (n : ℝ))
    (R : ℝ) (hR : 0 < R) :
    (volume (FunctionSpaces.quantitativePhysicalBall (0 : Space n) R)).toReal ^
        (p.val / ((n : ℝ) * (p.val - 1))) =
      (volume (FunctionSpaces.quantitativePhysicalBall (0 : Space n) 1)).toReal ^
        (p.val / ((n : ℝ) * (p.val - 1))) *
        R ^ (p.val / (p.val - 1)) := by
  let α : ℝ := p.val / ((n : ℝ) * (p.val - 1))
  have hn0 : 0 < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hn)
  have hpden : 0 < p.val - 1 := by linarith [p.one_lt]
  have hα : 0 < α := by
    dsimp [α]
    exact div_pos p.pos (mul_pos hn0 hpden)
  have hexp : (n : ℝ) * (p.val / ((n : ℝ) * (p.val - 1))) =
      p.val / (p.val - 1) := by
    field_simp
  have hscaled :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.volume_physical_ball_homothety
      (0 : Space n) 1 R hR
  have hscaled' :
      volume (FunctionSpaces.quantitativePhysicalBall (0 : Space n) R) =
        ENNReal.ofReal (R ^ n) *
          volume (FunctionSpaces.quantitativePhysicalBall (0 : Space n) 1) := by
    simpa only [mul_one] using hscaled
  have hvol :
      (volume (FunctionSpaces.quantitativePhysicalBall (0 : Space n) R)).toReal =
        R ^ (n : ℝ) *
          (volume (FunctionSpaces.quantitativePhysicalBall (0 : Space n) 1)).toReal := by
    rw [hscaled', ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hR.le n)]
    rw [Real.rpow_natCast]
  rw [hvol]
  rw [Real.mul_rpow (Real.rpow_nonneg hR.le _) ENNReal.toReal_nonneg]
  rw [← Real.rpow_mul hR.le]
  rw [hexp]
  ring

/-- One constant depending only on `n`
and `p` works uniformly over bounded open domains, squared-datum unit-load
and zero-load solutions, and their matching continuous representatives. For
each radius, a scale makes the excess supported in its radius ball; volume
scaling gives the stated power of `R`. -/
theorem exists_scaled_unit_load_local_excess_bound {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {D : Set (Space n)} (_hD : IsOpen D) (_hDb : Bornology.IsBounded D)
        (b h : FunctionSpaces.W1pFunction D p.q)
        (_hb : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D PParabolic.Elliptic.squaredRadialDatum 1 b)
        (_hh : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D PParabolic.Elliptic.squaredRadialDatum 0 h)
        (u v : Space n → ℝ)
        (_hu : u =ᵐ[volume.restrict D] b.toFun)
        (_hv : v =ᵐ[volume.restrict D] h.toFun)
        (_hucont : ContinuousOn u D) (_hvcont : ContinuousOn v D)
        (R : ℝ) (_hR : 0 < R),
        ∃ lam : ℝ, 1 ≤ lam ∧ ∀ x ∈ D,
          u x ≤ lam * v x + C * R ^ (p.val / (p.val - 1)) := by
  obtain ⟨Cload, hCload, hSupported, _hEqualTrace⟩ :=
    PParabolic.Elliptic.Internal.Comparison.exists_affine_load_difference_le hn p hp hpn
  let V₁ : ℝ :=
    (volume (FunctionSpaces.quantitativePhysicalBall (0 : Space n) 1)).toReal
  let α : ℝ := p.val / ((n : ℝ) * (p.val - 1))
  let C : ℝ := Cload * V₁ ^ α
  have hn0 : 0 < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hn)
  have hpden : 0 < p.val - 1 := by linarith [p.one_lt]
  have hα : 0 < α := by
    dsimp [α]
    exact div_pos p.pos (mul_pos hn0 hpden)
  have hV₁ : 0 < V₁ := by
    dsimp [V₁]
    apply ENNReal.toReal_pos
    · apply ne_of_gt
      exact (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall
        (0 : Space n) (1 : ℝ)).measure_pos volume ⟨0, by
          change spatialLength (0 - 0) < (1 : ℝ)
          rw [sub_self, Analysis.spatialLength_eq_norm]
          simp⟩
    · exact (FunctionSpaces.Internal.isBounded_quantitativePhysicalBall
        (0 : Space n) (1 : ℝ)).measure_lt_top.ne
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos hCload (Real.rpow_pos_of_pos hV₁ _)
  refine ⟨C, hC, ?_⟩
  intro D hD hDb b h hb hh u v hu hv hucont hvcont R hR
  have hgSmooth : ContDiff ℝ ∞ (PParabolic.Elliptic.squaredRadialDatum (n := n)) :=
    (PParabolic.Elliptic.squared_radial_datum_spec (n := n)).2.2.2.1
  have hgCont : ContinuousOn (PParabolic.Elliptic.squaredRadialDatum (n := n)) D :=
    hgSmooth.continuous.continuousOn
  have hgNonneg : ∀ x : Space n, 0 ≤ PParabolic.Elliptic.squaredRadialDatum x :=
    (PParabolic.Elliptic.squared_radial_datum_spec (n := n)).2.1
  obtain ⟨M, hM, hbM⟩ := ae_bounded_of_squared_datum hn p hp hpn hD hDb 1 b hb
  have huM_ae : ∀ᵐ x ∂volume.restrict D, u x ≤ M := by
    filter_upwards [hu, hbM] with x hxu hbx
    rw [hxu]
    exact (abs_le.mp hbx).2
  have huM : ∀ x ∈ D, u x ≤ M :=
    PParabolic.Analysis.continuousOn_le_of_ae_le_space hD u (fun _ => M) hucont continuousOn_const huM_ae
  have hdatum_h_ae : ∀ᵐ x ∂volume.restrict D,
      PParabolic.Elliptic.squaredRadialDatum x ≤ h.toFun x :=
    (squared_datum_solution_ae_bounds hn p hp hD hDb 0 h hh).1 (by norm_num)
  have hdatum_v_ae : ∀ᵐ x ∂volume.restrict D,
      PParabolic.Elliptic.squaredRadialDatum x ≤ v x := by
    filter_upwards [hdatum_h_ae, hv] with x hx hxeq
    rw [hxeq]
    exact hx
  have hdatum_v : ∀ x ∈ D, PParabolic.Elliptic.squaredRadialDatum x ≤ v x :=
    PParabolic.Analysis.continuousOn_le_of_ae_le_space hD PParabolic.Elliptic.squaredRadialDatum v hgCont hvcont hdatum_v_ae
  let lam : ℝ := max 1 (M / R ^ 2)
  have hLamOne : 1 ≤ lam := le_max_left _ _
  have hLamPos : 0 < lam := lt_of_lt_of_le (by norm_num) hLamOne
  have hMscale : M ≤ lam * R ^ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hR)).mp
    exact le_max_right _ _
  have hdatumLower : ∀ x ∈ D,
      x ∉ FunctionSpaces.quantitativePhysicalBall (0 : Space n) R →
      R ^ 2 ≤ PParabolic.Elliptic.squaredRadialDatum x := by
    intro x _hxD hxBall
    have hxlen : R ≤ spatialLength x := by
      change ¬ spatialLength (x - 0) < R at hxBall
      simpa only [sub_zero] using le_of_not_gt hxBall
    change R ^ 2 ≤ spatialLength x ^ 2
    nlinarith [sq_nonneg (spatialLength x - R)]
  have hdomOutside : ∀ x ∈ D,
      x ∉ FunctionSpaces.quantitativePhysicalBall (0 : Space n) R →
      u x ≤ lam * v x := by
    intro x hxD hxBall
    have hScaleDatum : lam * R ^ 2 ≤ lam * PParabolic.Elliptic.squaredRadialDatum x :=
      mul_le_mul_of_nonneg_left (hdatumLower x hxD hxBall) hLamPos.le
    have hScaleV : lam * PParabolic.Elliptic.squaredRadialDatum x ≤ lam * v x :=
      mul_le_mul_of_nonneg_left (hdatum_v x hxD) hLamPos.le
    exact (huM x hxD).trans (hMscale.trans (hScaleDatum.trans hScaleV))
  obtain ⟨hScaledWitness, hScaledPred, hScaledFunEq, _hScaledGrad⟩ :=
    PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad.exists_smul p D PParabolic.Elliptic.squaredRadialDatum 0 h hh lam hLamPos
  have hScaledAt (x : Space n) :
      hScaledWitness.toFun x = lam * h.toFun x := by
    rw [hScaledFunEq, Pi.smul_apply, smul_eq_mul]
  have hScaledPred' : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D
      (fun x => lam * PParabolic.Elliptic.squaredRadialDatum x) 0 hScaledWitness := by
    simpa [smul_eq_mul] using hScaledPred
  have hScaledSmooth : ContDiff ℝ ∞
      (fun x : Space n => lam * PParabolic.Elliptic.squaredRadialDatum (n := n) x) := by
    simpa only [smul_eq_mul] using hgSmooth.const_smul lam
  have horder : ∀ᵐ x ∂volume.restrict D,
      PParabolic.Elliptic.squaredRadialDatum x ≤ lam * PParabolic.Elliptic.squaredRadialDatum x := by
    filter_upwards with x
    calc
      PParabolic.Elliptic.squaredRadialDatum x = 1 * PParabolic.Elliptic.squaredRadialDatum x := by ring
      _ ≤ lam * PParabolic.Elliptic.squaredRadialDatum x :=
        mul_le_mul_of_nonneg_right hLamOne (hgNonneg x)
  let A := PParabolic.Elliptic.Internal.Comparison.affineExcessSet p b hScaledWitness 0
  let B := FunctionSpaces.quantitativePhysicalBall (0 : Space n) R
  have hAway : ∀ᵐ x ∂volume.restrict D, x ∉ A \ B := by
    filter_upwards [ae_restrict_mem hD.measurableSet, hu.symm, hv.symm]
      with x hxD hbx hvx
    intro hx
    have hxA : x ∈ A := hx.1
    have hxNotB : x ∉ B := hx.2
    have hxPos : b.toFun x - hScaledWitness.toFun x > 0 := by
      dsimp [A, PParabolic.Elliptic.Internal.Comparison.affineExcessSet] at hxA
      linarith [hxA.2]
    have hcompare := hdomOutside x hxD hxNotB
    rw [hbx, hScaledAt x] at hxPos
    rw [← hvx] at hcompare
    linarith
  have hAoutμ : (volume.restrict D) (A \ B) = 0 := by
    rw [ae_iff] at hAway
    have hset : {x | ¬ x ∉ A \ B} = A \ B := by
      ext x
      simp
    rw [hset] at hAway
    exact hAway
  have hAout : volume (A \ B) = 0 := by
    rw [Measure.restrict_apply₀' hD.measurableSet.nullMeasurableSet] at hAoutμ
    have hsub : (A \ B) ∩ D = A \ B :=
      Set.inter_eq_left.mpr fun x hx => hx.1.1
    simpa [hsub] using hAoutμ
  have hAvol : volume A ≤ volume B := by
    calc
      volume A ≤ volume (B ∪ (A \ B)) := measure_mono (by
        intro x hxA
        by_cases hxB : x ∈ B
        · exact Set.mem_union_left _ hxB
        · exact Set.mem_union_right _ ⟨hxA, hxB⟩)
      _ ≤ volume B + volume (A \ B) := measure_union_le _ _
      _ = volume B := by rw [hAout, add_zero]
  have hBtop : volume B < ⊤ :=
    (FunctionSpaces.Internal.isBounded_quantitativePhysicalBall (0 : Space n) R).measure_lt_top
  have hAV : (volume A).toReal ≤ (volume B).toReal :=
    ENNReal.toReal_mono (ne_of_lt hBtop) hAvol
  have hVnonneg : 0 ≤ (volume B).toReal := ENNReal.toReal_nonneg
  have hload := hSupported hD hDb PParabolic.Elliptic.squaredRadialDatum
    (fun x => lam * PParabolic.Elliptic.squaredRadialDatum x) hgSmooth hScaledSmooth 1 0 b hScaledWitness
    hb hScaledPred' horder (volume B).toReal hVnonneg hAV
  have hload' : ∀ᵐ x ∂volume.restrict D,
      b.toFun x - hScaledWitness.toFun x ≤ Cload * (volume B).toReal ^ α := by
    simpa using hload
  have hrep : ∀ᵐ x ∂volume.restrict D,
      u x - lam * v x ≤ Cload * (volume B).toReal ^ α := by
    filter_upwards [hu, hv, hload'] with x hux hvx hle
    calc
      u x - lam * v x = b.toFun x - hScaledWitness.toFun x := by
        rw [hux, hvx, hScaledAt x]
      _ ≤ Cload * (volume B).toReal ^ α := hle
  have hcontinuous : ContinuousOn (fun x => u x - lam * v x) D :=
    hucont.sub (continuousOn_const.mul hvcont)
  have hpointwise : ∀ x ∈ D,
      u x - lam * v x ≤ Cload * (volume B).toReal ^ α :=
    PParabolic.Analysis.continuousOn_le_of_ae_le_space hD (fun x => u x - lam * v x) (fun _ => Cload * (volume B).toReal ^ α) hcontinuous continuousOn_const hrep
  have hvolumePower := poisson_excess_ball_volume_power
    hn p hp hpn R hR
  have hscaledBound : Cload * (volume B).toReal ^ α =
      C * R ^ (p.val / (p.val - 1)) := by
    dsimp [C, V₁, α, B]
    rw [hvolumePower]
    ring
  refine ⟨lam, hLamOne, ?_⟩
  intro x hxD
  have hx := hpointwise x hxD
  rw [hscaledBound] at hx
  linarith

/-- A fixed unit-load solution with
the squared spatial datum has boundary limit zero at an elliptically regular
origin. -/
theorem tendsto_unit_load_squared_datum_at_regular_origin {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (h0 : (0 : PParabolic.Space n) ∈ frontier D)
    (hreg : PParabolic.Elliptic.IsRegularBoundaryPoint p D hD hDb ⟨0, h0⟩)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hb : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D PParabolic.Elliptic.squaredRadialDatum 1 b)
    (u : PParabolic.Space n → ℝ)
    (hu : u =ᵐ[volume.restrict D] b.toFun) (hucont : ContinuousOn u D) :
    Tendsto u (𝓝[D] (0 : PParabolic.Space n)) (𝓝 0) := by
  have hgSmooth : ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Elliptic.squaredRadialDatum (n := n)) :=
    (PParabolic.Elliptic.squared_radial_datum_spec (n := n)).2.2.2.1
  have hgCont : ContinuousOn (PParabolic.Elliptic.squaredRadialDatum (n := n)) D :=
    (PParabolic.Analysis.continuous_spatialLength.pow 2).continuousOn
  have hgNonneg : ∀ x, 0 ≤ PParabolic.Elliptic.squaredRadialDatum (n := n) x :=
    (PParabolic.Elliptic.squared_radial_datum_spec (n := n)).2.1

  obtain ⟨h, hh⟩ :=
    PParabolic.Elliptic.Internal.Comparison.exists_has_affine_constant_load hn p hp hpn hD hDb PParabolic.Elliptic.squaredRadialDatum hgSmooth 0
  obtain ⟨v, hv, hvcont, _hvBound⟩ :=
    exists_continuous_squared_datum_representative hn p hp hpn hD hDb 0 h hh
  have hvLimit :=
    tendsto_squared_datum_of_elliptic_regularity hn p hp hpn D hD hDb h0 hreg h hh v hv hvcont

  have hdatumLower :=
    (squared_datum_solution_ae_bounds hn p hp hD hDb 1 b hb).1 (by norm_num)
  have hdatumLowerU :
      (PParabolic.Elliptic.squaredRadialDatum (n := n)) ≤ᵐ[volume.restrict D] u := by
    filter_upwards [hdatumLower, hu] with x hxg hxu
    exact hxg.trans_eq hxu.symm
  have hLower : ∀ x ∈ D, PParabolic.Elliptic.squaredRadialDatum x ≤ u x :=
    PParabolic.Analysis.continuousOn_le_of_ae_le_space hD PParabolic.Elliptic.squaredRadialDatum u hgCont hucont hdatumLowerU

  obtain ⟨C, hC, hComparison⟩ := exists_scaled_unit_load_local_excess_bound hn p hp hpn
  have hUpperNear : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x in 𝓝[D] (0 : PParabolic.Space n), u x < ε := by
    intro ε hε
    let α : ℝ := p.val / (p.val - 1)
    let β : ℝ := (p.val - 1) / p.val
    have hpden : 0 < p.val - 1 := by linarith [p.one_lt]
    have hbase : 0 < ε / (4 * C) :=
      div_pos hε (mul_pos (by norm_num) hC)
    let R : ℝ := (ε / (4 * C)) ^ β
    have hR : 0 < R := by
      dsimp [R]
      exact Real.rpow_pos_of_pos hbase _
    have hExponent : β * α = 1 := by
      dsimp [α, β]
      field_simp
    have hRpow : R ^ α = ε / (4 * C) := by
      dsimp [R, α, β]
      rw [← Real.rpow_mul hbase.le, hExponent, Real.rpow_one]
    have hError : C * R ^ α < ε / 2 := by
      calc
        C * R ^ α = ε / 4 := by rw [hRpow]; field_simp
        _ < ε / 2 := by linarith

    obtain ⟨lam, hLam, hComparePointwise⟩ :=
      hComparison hD hDb b h hb hh u v hu hv hucont hvcont R hR
    have hLamPos : 0 < lam := lt_of_lt_of_le (by norm_num) hLam
    let η : ℝ := ε / (2 * lam)
    have hη : 0 < η := by
      dsimp [η]
      exact div_pos hε (mul_pos (by norm_num) hLamPos)
    have hLamEta : lam * η = ε / 2 := by
      dsimp [η]
      field_simp
    have hvSmall : ∀ᶠ x in 𝓝[D] (0 : PParabolic.Space n), v x < η :=
      (tendsto_order.1 hvLimit).2 η hη
    filter_upwards [eventually_mem_nhdsWithin, hvSmall] with x hxD hxv
    have hLamv : lam * v x < ε / 2 := by
      calc
        lam * v x < lam * η := mul_lt_mul_of_pos_left hxv hLamPos
        _ = ε / 2 := hLamEta
    calc
      u x ≤ lam * v x + C * R ^ α := hComparePointwise x hxD
      _ < ε := by linarith

  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [eventually_mem_nhdsWithin] with x hxD
    exact lt_of_lt_of_le ha (le_trans (hgNonneg x) (hLower x hxD))
  · intro a ha
    exact hUpperNear a ha

end PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic

end
