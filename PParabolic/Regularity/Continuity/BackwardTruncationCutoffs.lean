/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.PerronLegacy.CutoffPair
public import PParabolic.Regularity.Continuity.PerronLegacy.CutoffEnergy
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Regularity.Continuity.LowerTruncationEnergy
public import PParabolic.Regularity.Degenerate.MeasureToPoint.IterationSlices
public import PParabolic.Equation.Weak.Trace.ProductTest
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal ContDiff
namespace Wiener.LocalEnergy.Degenerate

open Wiener.Resolutivity.Perron Wiener.LocalEnergy.Weak

private theorem dr42_indicator_lintegral_eq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (A : Set α) (c : ℝ≥0∞) (hA : NullMeasurableSet A μ) :
    ∫⁻ x, A.indicator (fun _ => c) x ∂μ = c*μ A := by
  rw [lintegral_indicator₀ hA]
  simp only [lintegral_const, Measure.restrict_apply_univ]

private theorem dr42_lintegral_le_indicator_const {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (A : Set α) (f : α → ℝ) (c : ℝ≥0∞)
    (hA : NullMeasurableSet A μ)
    (hf : ∀ᵐ x ∂μ, ENNReal.ofReal (f x) ≤ A.indicator (fun _ => c) x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ c*μ A := by
  calc
    _ ≤ ∫⁻ x, A.indicator (fun _ => c) x ∂μ := lintegral_mono_ae hf
    _ = c*μ A := dr42_indicator_lintegral_eq μ A c hA

/-- The cutoff-energy construction retains the original raw supersolution
gradient for the same witness at every level. -/
private theorem dr42_step3_truncation_energy (p : PParabolic.Exponent) {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a M r : ℝ), (ha0 : 0 < a) → (ha1 : a < 1) →
      (hM : 0 < M) → (hr : 0 < r) →
      ∀ (x₀ : PParabolic.Space n) (t₀ μ : ℝ) (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ),
        PParabolic.IsWeakSupersolution p U u →
        closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ r) ×ˢ
          Icc (t₀-r^p.val) t₀ ⊆ U →
        (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ r)
            (t₀-r^p.val) t₀, μ ≤ u z) →
        ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.IsWeakSupersolutionWith p U u G ∧ ∀ j : ℕ,
        let rj : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j
        let Dj : Set (PParabolic.Space n) := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ rj
        let sj : ℝ := t₀-rj^p.val
        let Qj : Set (PParabolic.Space n × ℝ) := Dj ×ˢ Ioo sj t₀
        let kj : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a j
        let Aj : Set (PParabolic.Space n × ℝ) := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j
        let wj : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-u z) 0
        let ζj : PParabolic.Space n × ℝ → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff p r x₀ t₀ j
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)
        let q : ℝ := max p.val 2
        let rhs : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal
          ((max (kj-u z) 0)^p.val*ζj z^(q-p.val)*
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζj z‖^p.val +
            (max (kj-u z) 0)^2*ζj z^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζj z|)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj sj t₀
        (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj sj t₀,
          z ∈ Aj → 0 < wj z ∧ wj z ≤ M) ∧
        (∀ z ∈ Qj, z ∉ Aj → wj z = 0) ∧
        kj ≤ μ+M ∧ (0 ≤ q-p.val ∧ 0 ≤ q-1) ∧
        (∀ z, 0 ≤ ζj z ∧ ζj z ≤ 1) ∧
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj sj t₀ Set.univ < ⊤ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U wj (fun z => if u z < kj then -G z else 0) ∧
        (essSup (fun t => ∫⁻ x in Dj,
            ENNReal.ofReal (ζj (x,t)^q*(max (kj-u (x,t)) 0)^2))
              (volume.restrict (Ioo sj t₀)) +
          ∫⁻ z, ENNReal.ofReal
            (ζj z^q*‖if u z < kj then -G z else 0‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj sj t₀ ≤
          ENNReal.ofReal C * ENNReal.ofReal
            (2^(p.val*(j:ℝ))*r^(-p.val)*(M^p.val+M^2)) * volume Aj) ∧
        rhs ≤ ENNReal.ofReal
          ((64*(n:ℝ))^p.val + (64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8)) *
            ENNReal.ofReal (2^(p.val*(j:ℝ))*r^(-p.val)*(M^p.val+M^2)) *
              volume Aj ∧
        rhs < ⊤ ∧
        essSup (fun t => ∫⁻ x in Dj,
            ENNReal.ofReal (ζj (x,t)^q*(max (kj-u (x,t)) 0)^2))
              (volume.restrict (Ioo sj t₀)) < ⊤ ∧
        (∫⁻ z, ENNReal.ofReal
            (ζj z^q*‖if u z < kj then -G z else 0‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj sj t₀) < ⊤ := by
  obtain ⟨Cn,Cp,hCnEq,hCpEq,hCnPos,hCpPos,hpair⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_pair p hn
  obtain ⟨E,hEpos,hD61⟩ := PParabolic.Regularity.Internal.Resolutivity.Perron.perron_d61_lower_truncated_energy p
    (max p.val 2) le_rfl
  let C : ℝ := E * (Cn^p.val+Cp)
  have hCpos : 0 < C := by
    dsimp [C]
    exact mul_pos hEpos (add_pos (Real.rpow_pos_of_pos hCnPos _) hCpPos)
  refine ⟨C,hCpos,?_⟩
  intro a M r ha0 ha1 hM hr x₀ t₀ μ U hU u hu hQ hfloor
  obtain ⟨G,huRaw⟩ :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU u).mp hu
  refine ⟨G,huRaw,?_⟩
  intro j
  let rj : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j
  let Dj : Set (PParabolic.Space n) := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ rj
  let sj : ℝ := t₀-rj^p.val
  let Qj : Set (PParabolic.Space n × ℝ) := Dj ×ˢ Ioo sj t₀
  let kj : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a j
  let Aj : Set (PParabolic.Space n × ℝ) := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j
  let wj : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-u z) 0
  let δx := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j
  let δt := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j
  let ζj : PParabolic.Space n × ℝ → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff p r x₀ t₀ j δx δt
  let q : ℝ := max p.val 2
  let μj : Measure (PParabolic.Space n × ℝ) := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj sj t₀
  let rhs : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal
    ((max (kj-u z) 0)^p.val*ζj z^(q-p.val)*
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζj z‖^p.val +
      (max (kj-u z) 0)^2*ζj z^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζj z|)
    ∂μj
  let hAll := hpair r hr x₀ t₀ j
  have hbuf := hAll.1
  have hbottom := hAll.2.2.2.2.2.2.2.2.1
  have hlateral := hAll.2.2.2.2.2.2.2.2.2.1
  have hgradZeta := hAll.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htimeZeta := hAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rcases hbuf with ⟨_hgap, _hgapPos, _hri, _hio, _hiζ, _hζo,
    _hout, hlowRadius, hhighRadius⟩
  have hrjpos : 0 < rj := by
    dsimp [rj, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius]
    exact mul_pos hr (lt_of_lt_of_le (by norm_num) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).1)
  have hrpow : 0 < r^p.val := Real.rpow_pos_of_pos hr _
  have hrjpow : 0 < rj^p.val := Real.rpow_pos_of_pos hrjpos _
  have hpowRadius : rj^p.val ≤ r^p.val :=
    Real.rpow_le_rpow hrjpos.le hhighRadius p.pos.le
  have hab : sj < t₀ := by dsimp [sj]; linarith
  have hDopen : IsOpen Dj := by
    simp only [Dj, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube, Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i : Fin n =>
      isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const)
  have hcubeSub : Dj ⊆ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ r := by
    intro x hx i
    dsimp [Dj, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube] at hx ⊢
    exact (hx i).trans_le hhighRadius
  have htimeSub : Ioo sj t₀ ⊆ Ioo (t₀-r^p.val) t₀ := by
    intro t ht
    constructor
    · have hlo : t₀-r^p.val ≤ sj := by dsimp [sj]; linarith
      exact lt_of_le_of_lt hlo ht.1
    · exact ht.2
  have hQjU : Qj ⊆ U := by
    intro z hz
    have hxbase : z.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ r := hcubeSub hz.1
    have htbase := htimeSub hz.2
    exact hQ ⟨subset_closure hxbase, ⟨htbase.1.le, htbase.2.le⟩⟩
  have hQjmeas : MeasurableSet Qj := hDopen.measurableSet.prod isOpen_Ioo.measurableSet
  have hμeq : μj = volume.restrict Qj := by
    dsimp [μj, Qj, sj]
    exact PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict Dj (t₀-rj^p.val) t₀
  have hμU : μj ≤ volume.restrict U := by
    rw [hμeq]
    exact Measure.restrict_mono hQjU le_rfl
  have huμ : AEStronglyMeasurable u μj := huRaw.1.1.mono_measure hμU
  have hlowMeas : NullMeasurableSet {z | u z < kj} μj :=
    nullMeasurableSet_lt huμ.aemeasurable aemeasurable_const
  have hAeq : Aj = Qj ∩ {z | u z < kj} := by
    ext z
    simp [Aj, Qj, Dj, sj, rj, kj, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet,
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube,
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius]
  have hAmeas : NullMeasurableSet Aj μj := by
    rw [hAeq]
    exact hQjmeas.nullMeasurableSet.inter hlowMeas
  have hAsubQ : Aj ⊆ Qj := by
    rw [hAeq]
    exact Set.inter_subset_left
  have hfloorj : ∀ᵐ z ∂μj, μ ≤ u z := by
    apply ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hcubeSub htimeSub)
    exact hfloor
  have hQae : ∀ᵐ z ∂μj, z ∈ Qj := by
    rw [hμeq]
    exact ae_restrict_mem hQjmeas
  have hfactor := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_factor_facts p r hr x₀ t₀ j
  have hZlip := hfactor.2.2.2.1
  have hZrange := hfactor.2.2.2.2.1
  let Lz : ℝ≥0 :=
    Real.toNNReal (1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j)) +
      (Real.toNNReal (1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j^p.val)) +
        Real.toNNReal (1/(r^p.val-r^p.val/2)))
  have hZlipJ : LipschitzWith Lz ζj := by
    simpa [Lz, ζj, δx, δt] using hZlip
  have hZrangeJ : ∀ z, 0 ≤ ζj z ∧ ζj z ≤ 1 := by
    simpa [ζj, δx, δt] using hZrange
  have hbottomJ : ∀ x, ζj (x,sj) = 0 := by
    intro x
    have hz := hbottom x sj (by dsimp [sj, rj, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius]; exact le_rfl)
    simpa [ζj, δx, δt] using hz
  have hlateralJ : ∀ x t, rj ≤ dist x x₀ → ζj (x,t) = 0 := by
    intro x t hx
    simpa [ζj, δx, δt, rj, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius] using hlateral x t hx
  have htsupport : ∀ t ∈ Icc sj t₀,
      tsupport (fun x => ζj (x,t)) ⊆ closure Dj := by
    intro t ht
    change closure (Function.support (fun x => ζj (x,t))) ⊆ closure Dj
    apply closure_mono
    intro x hx
    change ζj (x,t) ≠ 0 at hx
    by_contra hnot
    have hxnot : ¬ ∀ i, |x i-x₀ i| < rj := by
      simpa [Dj, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube] using hnot
    obtain ⟨i, hi⟩ := not_forall.mp hxnot
    have hcoord : rj ≤ |x i-x₀ i| := le_of_not_gt hi
    have hcoordNorm : |x i-x₀ i| ≤ ‖x-x₀‖ := norm_le_pi_norm (x-x₀) i
    have hdist : rj ≤ dist x x₀ := by
      rw [dist_eq_norm]
      exact hcoord.trans hcoordNorm
    exact hx (hlateralJ x t hdist)
  have hgradZetaJ : ∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζj z‖ ≤ Cn*(2:ℝ)^j/r := by
    intro z
    simpa [ζj, δx, δt] using hgradZeta z
  have htimeZetaJ : ∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζj z| ≤ Cp*(2:ℝ)^j/r^p.val := by
    intro z
    simpa [ζj, δx, δt] using htimeZeta z
  have hD61result := hD61 (n := n) hn U hU u G huRaw x₀ rj sj t₀ kj
    hrjpos hab hQjU ζj Lz hZlipJ hZrangeJ htsupport hbottomJ
  rcases hD61result with ⟨htruncEnergy, hD61bound⟩
  have htruncEnergyJ : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U wj
      (fun z => if u z < kj then -G z else 0) := by
    simpa [wj, kj] using htruncEnergy
  have hD61boundJ :
      essSup (fun t => ∫⁻ x in Dj,
          ENNReal.ofReal (ζj (x,t)^q*(max (kj-u (x,t)) 0)^2))
            (volume.restrict (Ioo sj t₀)) +
        ∫⁻ z, ENNReal.ofReal
          (ζj z^q*‖if u z < kj then -G z else 0‖^p.val) ∂μj ≤
        ENNReal.ofReal E * rhs := by
    simpa [q, rhs, μj, Dj, sj, ζj, wj, kj, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube] using hD61bound
  let Z : ℝ := (2:ℝ)^(p.val*(j:ℝ))*r^(-p.val)
  let scale : ℝ := Z*(M^p.val+M^2)
  let K : ℝ := Cn^p.val+Cp
  let f : PParabolic.Space n × ℝ → ℝ := fun z =>
    wj z^p.val*ζj z^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζj z‖^p.val +
      wj z^2*ζj z^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζj z|
  have hZpos : 0 < Z := by
    dsimp [Z]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _)
      (Real.rpow_pos_of_pos hr _)
  have hMpowPos : 0 < M^p.val := Real.rpow_pos_of_pos hM _
  have hMpowNonneg : 0 ≤ M^p.val := hMpowPos.le
  have hM2Nonneg : 0 ≤ M^2 := sq_nonneg M
  have hscalePos : 0 < scale := by
    dsimp [scale]
    positivity
  have hKpos : 0 < K := by
    dsimp [K]
    exact add_pos (Real.rpow_pos_of_pos hCnPos _) hCpPos
  have hqpm : 0 ≤ q-p.val := sub_nonneg.mpr (le_max_left _ _)
  have hq1 : 0 ≤ q-1 := sub_nonneg.mpr
    (le_trans (by norm_num) (le_max_right p.val 2))
  have h2pow : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have h2j : (2:ℝ)^j ≤ (2:ℝ)^(p.val*(j:ℝ)) := by
    rw [← Real.rpow_natCast (2:ℝ) j]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    calc
      (j:ℝ) = 1*(j:ℝ) := by ring
      _ ≤ p.val*(j:ℝ) :=
        mul_le_mul_of_nonneg_right p.one_lt.le (Nat.cast_nonneg j)
  have hgradPowEq : (Cn*(2:ℝ)^j/r)^p.val =
      Cn^p.val*(2:ℝ)^(p.val*(j:ℝ))*r^(-p.val) := by
    rw [Real.div_rpow (mul_nonneg hCnPos.le (by positivity)) hr.le,
      Real.mul_rpow hCnPos.le (by positivity)]
    rw [← Real.rpow_natCast (2:ℝ) j]
    rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤2) (j:ℝ) p.val]
    rw [mul_comm (j:ℝ) p.val, div_eq_mul_inv, ← Real.rpow_neg hr.le]
  have htimeScale : Cp*(2:ℝ)^j/r^p.val ≤ Cp*Z := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hr.le]
    calc
      Cp*(2:ℝ)^j*r^(-p.val) ≤ Cp*(2:ℝ)^(p.val*(j:ℝ))*r^(-p.val) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2j hCpPos.le) (Real.rpow_nonneg hr.le _)
      _ = Cp*Z := by dsimp [Z]; ring
  have hsumBound : ∀ z, 0 ≤ wj z → wj z ≤ M → f z ≤ K*scale := by
    intro z hw0 hwM
    have hwPow : wj z^p.val ≤ M^p.val :=
      Real.rpow_le_rpow hw0 hwM p.pos.le
    have hζPow : ζj z^(q-p.val) ≤ 1 :=
      Real.rpow_le_one (hZrangeJ z).1 (hZrangeJ z).2 hqpm
    have hgradPow : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζj z‖^p.val ≤
        (Cn*(2:ℝ)^j/r)^p.val :=
      Real.rpow_le_rpow (norm_nonneg _) (hgradZetaJ z) p.pos.le
    have hfirst : wj z^p.val*ζj z^(q-p.val) ≤ M^p.val := by
      calc
        _ ≤ M^p.val*ζj z^(q-p.val) :=
          mul_le_mul_of_nonneg_right hwPow (Real.rpow_nonneg (hZrangeJ z).1 _)
        _ ≤ M^p.val*1 :=
          mul_le_mul_of_nonneg_left hζPow hMpowNonneg
        _ = M^p.val := by ring
    have hterm1 :
        wj z^p.val*ζj z^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζj z‖^p.val ≤
          Cn^p.val*Z*M^p.val := by
      calc
        _ = (wj z^p.val*ζj z^(q-p.val))*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζj z‖^p.val := by ring
        _ ≤ M^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζj z‖^p.val :=
          mul_le_mul_of_nonneg_right hfirst (Real.rpow_nonneg (norm_nonneg _) _)
        _ ≤ M^p.val*(Cn*(2:ℝ)^j/r)^p.val :=
          mul_le_mul_of_nonneg_left hgradPow hMpowNonneg
        _ = Cn^p.val*Z*M^p.val := by rw [hgradPowEq]; dsimp [Z]; ring
    have hwSq : wj z^2 ≤ M^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hwM) (add_nonneg hw0 hM.le)]
    have hζSqPow : ζj z^(q-1) ≤ 1 :=
      Real.rpow_le_one (hZrangeJ z).1 (hZrangeJ z).2 hq1
    have hsecond :
        wj z^2*ζj z^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζj z| ≤ Cp*Z*M^2 := by
      calc
        _ = (wj z^2*ζj z^(q-1))*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζj z| := by ring
        _ ≤ M^2*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζj z| := by
          calc
            _ ≤ M^2*ζj z^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζj z| := by
              apply mul_le_mul_of_nonneg_right
              · exact mul_le_mul_of_nonneg_right hwSq
                  (Real.rpow_nonneg (hZrangeJ z).1 _)
              · exact abs_nonneg _
            _ ≤ M^2*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζj z| := by
              have hmul := mul_le_mul_of_nonneg_left hζSqPow hM2Nonneg
              simpa using mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
        _ ≤ M^2*(Cp*(2:ℝ)^j/r^p.val) :=
          mul_le_mul_of_nonneg_left (htimeZetaJ z) hM2Nonneg
        _ ≤ Cp*Z*M^2 := by
          calc
            M^2*(Cp*(2:ℝ)^j/r^p.val) ≤ M^2*(Cp*Z) :=
              mul_le_mul_of_nonneg_left htimeScale hM2Nonneg
            _ = Cp*Z*M^2 := by ring
    have hsum : f z ≤ Cn^p.val*Z*M^p.val+Cp*Z*M^2 := by
      dsimp [f]
      exact add_le_add hterm1 hsecond
    have hcross₁ : 0 ≤ Cn^p.val*Z*M^2 :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hCnPos.le _) hZpos.le) hM2Nonneg
    have hcross₂ : 0 ≤ Cp*Z*M^p.val :=
      mul_nonneg (mul_nonneg hCpPos.le hZpos.le) hMpowNonneg
    calc
      f z ≤ Cn^p.val*Z*M^p.val+Cp*Z*M^2 := hsum
      _ ≤ Cn^p.val*Z*(M^p.val+M^2)+Cp*Z*(M^p.val+M^2) := by
        apply add_le_add
        · have hMsum : M^p.val ≤ M^p.val+M^2 := le_add_of_nonneg_right hM2Nonneg
          exact mul_le_mul_of_nonneg_left hMsum
            (mul_nonneg (Real.rpow_nonneg hCnPos.le _) hZpos.le)
        · have hMsum : M^2 ≤ M^p.val+M^2 := le_add_of_nonneg_left hMpowNonneg
          exact mul_le_mul_of_nonneg_left hMsum
            (mul_nonneg hCpPos.le hZpos.le)
      _ = K*scale := by dsimp [K, scale]; ring
  have hzeroOnQ : ∀ z ∈ Qj, z ∉ Aj → wj z = 0 := by
    intro z hzQ hzA
    have hnotLevel : ¬ u z < kj := by
      intro hz
      apply hzA
      rw [hAeq]
      exact ⟨hzQ,hz⟩
    dsimp [wj]
    exact max_eq_right (sub_nonpos.mpr (le_of_not_gt hnotLevel))
  have hlevelGeom : kj-μ ≤ M := by
    dsimp [kj, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel]
    have hden : 0 < (2:ℝ)^j := pow_pos (by norm_num) _
    have hfrac : (1-a)*M/(2:ℝ)^j ≤ (1-a)*M := by
      apply (div_le_iff₀ hden).2
      simpa using mul_le_mul_of_nonneg_left h2pow
        (mul_nonneg (sub_nonneg.mpr ha1.le) hM.le)
    nlinarith [hfrac]
  have hlevelLe : kj ≤ μ+M := by linarith
  have hApoint : ∀ᵐ z ∂μj, z ∈ Aj → 0 < wj z ∧ wj z ≤ M := by
    filter_upwards [hfloorj] with z hμ hzA
    rw [hAeq] at hzA
    have hwu : 0 < kj-u z := sub_pos.mpr hzA.2
    have hupper : kj-u z ≤ M :=
      (sub_le_sub_left hμ kj).trans hlevelGeom
    constructor
    · simpa [wj, max_eq_left hwu.le] using hwu
    · simpa [wj, max_eq_left hwu.le] using hupper
  have hmeasureAj : μj Aj = volume Aj := by
    calc
      μj Aj = (volume.restrict Qj) Aj := by rw [hμeq]
      _ = volume (Aj ∩ Qj) := Measure.restrict_apply₀ (by
        rw [← hμeq]
        exact hAmeas)
      _ = volume Aj := by rw [Set.inter_eq_left.mpr hAsubQ]
  have hDbounded : Bornology.IsBounded Dj := by
    apply (isBounded_iff_forall_norm_le).2
    refine ⟨rj+‖x₀‖, fun x hx => (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_⟩
    intro i
    have hcoord : |x i-x₀ i| < rj := by simpa [Dj, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube] using hx i
    calc
      ‖x i‖ = |x i| := by rw [Real.norm_eq_abs]
      _ = |(x i-x₀ i)+x₀ i| := by congr 1; ring
      _ = ‖(x i-x₀ i)+x₀ i‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖x i-x₀ i‖+‖x₀ i‖ := norm_add_le _ _
      _ ≤ rj+‖x₀‖ := add_le_add (by rw [Real.norm_eq_abs]; exact hcoord.le)
        (norm_le_pi_norm x₀ i)
  have hIbounded : Bornology.IsBounded (Ioo sj t₀) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max |sj| |t₀|, ?_⟩
    intro t ht
    rw [Real.norm_eq_abs]
    by_cases ht0 : 0 ≤ t
    · rw [abs_of_nonneg ht0]
      exact (ht.2.le).trans ((le_abs_self t₀).trans (le_max_right _ _))
    · have htneg : t ≤ 0 := le_of_not_ge ht0
      have hsjn : sj ≤ 0 := le_trans ht.1.le htneg
      rw [abs_of_nonpos htneg, abs_of_nonpos hsjn]
      have hneg : -t ≤ -sj := by linarith [ht.1]
      exact hneg.trans (le_max_left _ _)
  have hDvol : volume Dj < ⊤ := hDbounded.measure_lt_top
  have hIvol : volume (Ioo sj t₀) < ⊤ := hIbounded.measure_lt_top
  have hQjbounded : Bornology.IsBounded Qj := hDbounded.prod hIbounded
  have hQjvolume : volume Qj < ⊤ := hQjbounded.measure_lt_top
  have hμjfinite : IsFiniteMeasure μj := by
    rw [hμeq]
    exact isFiniteMeasure_restrict.mpr hQjvolume.ne
  have hvolumeAj : volume Aj < ⊤ := by
    rw [← hmeasureAj]
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ Aj))
      hμjfinite.measure_univ_lt_top
  have hQjmeasureFinite : μj Set.univ < ⊤ := hμjfinite.measure_univ_lt_top
  have hpointENN : ∀ᵐ z ∂μj,
      ENNReal.ofReal (f z) ≤ Aj.indicator (fun _ => ENNReal.ofReal (K*scale)) z := by
    filter_upwards [hfloorj, hQae, hApoint] with z hμ hzQ hA
    by_cases hzA : z ∈ Aj
    · rw [Set.indicator_of_mem hzA]
      have hw0 : 0 ≤ wj z := le_max_right _ _
      exact ENNReal.ofReal_le_ofReal (hsumBound z hw0 (hA hzA).2)
    · have hz0 := hzeroOnQ z hzQ hzA
      have hpow0 : wj z^p.val = 0 := by rw [hz0]; exact Real.zero_rpow p.pos.ne'
      have hsquare0 : wj z^2 = 0 := by rw [hz0]; norm_num
      have hfz : f z = 0 := by simp [f, hpow0, hsquare0]
      simp [hzA, hfz]
  have hRhsMeasure : rhs ≤ ENNReal.ofReal (K*scale) * μj Aj := by
    change (∫⁻ z, ENNReal.ofReal (f z) ∂μj) ≤ _
    exact dr42_lintegral_le_indicator_const μj Aj f (ENNReal.ofReal (K*scale))
      hAmeas hpointENN
  have hRhsBound : rhs ≤ ENNReal.ofReal K * ENNReal.ofReal scale * volume Aj := by
    calc
      rhs ≤ ENNReal.ofReal (K*scale) * μj Aj := hRhsMeasure
      _ = ENNReal.ofReal K * ENNReal.ofReal scale * volume Aj := by
        rw [hmeasureAj, ENNReal.ofReal_mul hKpos.le]
  have hKexplicit : K = (64*(n:ℝ))^p.val+(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8) := by
    dsimp [K]
    rw [hCnEq,hCpEq]
  have hRhsBoundSource : rhs ≤
      ENNReal.ofReal ((64*(n:ℝ))^p.val+(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8)) *
        ENNReal.ofReal (2^(p.val*(j:ℝ))*r^(-p.val)*(M^p.val+M^2)) * volume Aj := by
    simpa [scale, hKexplicit] using hRhsBound
  have henergyBoundSource :
      essSup (fun t => ∫⁻ x in Dj,
          ENNReal.ofReal (ζj (x,t)^q*(max (kj-u (x,t)) 0)^2))
            (volume.restrict (Ioo sj t₀)) +
        ∫⁻ z, ENNReal.ofReal
          (ζj z^q*‖if u z < kj then -G z else 0‖^p.val) ∂μj ≤
        ENNReal.ofReal C * ENNReal.ofReal scale * volume Aj := by
    calc
      _ ≤ ENNReal.ofReal E * rhs := hD61boundJ
      _ ≤ ENNReal.ofReal E *
          (ENNReal.ofReal K * ENNReal.ofReal scale * volume Aj) :=
        mul_le_mul_of_nonneg_left hRhsBound (by positivity)
      _ = (ENNReal.ofReal E * ENNReal.ofReal K) * ENNReal.ofReal scale * volume Aj := by
        ac_rfl
      _ = ENNReal.ofReal (E*K) * ENNReal.ofReal scale * volume Aj := by
        rw [← ENNReal.ofReal_mul hEpos.le]
      _ = ENNReal.ofReal C * ENNReal.ofReal scale * volume Aj := by
        dsimp [C,K]
  have hRhsFinite : rhs < ⊤ :=
    lt_of_le_of_lt hRhsBound
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
        hvolumeAj)
  have henergyFinite :
      essSup (fun t => ∫⁻ x in Dj,
          ENNReal.ofReal (ζj (x,t)^q*(max (kj-u (x,t)) 0)^2))
            (volume.restrict (Ioo sj t₀)) +
        ∫⁻ z, ENNReal.ofReal
          (ζj z^q*‖if u z < kj then -G z else 0‖^p.val) ∂μj < ⊤ :=
    lt_of_le_of_lt henergyBoundSource
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
        hvolumeAj)
  rcases ENNReal.add_lt_top.mp henergyFinite with ⟨hsupFinite,hgradFinite⟩
  exact ⟨hApoint,hzeroOnQ,hlevelLe,⟨hqpm,hq1⟩,hZrangeJ,hQjmeasureFinite,
    htruncEnergyJ,henergyBoundSource,hRhsBoundSource,hRhsFinite,hsupFinite,hgradFinite⟩



/-- Ramp geometry and derivative estimates, including the separated radius
buffers and the source power-gap estimate. -/
private abbrev dr42_step1_ramp_bounds {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n) :=
  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_pair p hn

/-- The two smooth cutoffs, with constants fixed before the source
data. -/
abbrev _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.dr42_step2_cutoff_pair {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n) :=
  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_pair p hn

/-- The cutoff-energy construction gives the source
truncation energy, its low-set measure bound, and finiteness clauses. -/
private theorem dr42_product_carrier_of_raw {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} {f : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U f G)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hcD : IsCompact (closure D))
    {s t : ℝ} (hst : s < t)
    (hclosed : closure D ×ˢ Icc s t ⊆ U)
    (η : PParabolic.Space n × ℝ → ℝ) (hηC1 : ContDiff ℝ (1:ℕ∞) η)
    (hcη : HasCompactSupport η)
    (hsη : ∀ τ ∈ Ioo s t, tsupport (fun x => η (x,τ)) ⊆ D) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D s t (fun y => η y*f y)
      (fun y => η y • G y + f y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) ∧
    ∀ᵐ τ ∂volume.restrict (Ioo s t),
      ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => η (x,τ)*f (x,τ)) =ᵐ[volume.restrict D] v.toFun ∧
        (fun x => η (x,τ) • G (x,τ) + f (x,τ) •
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η (x,τ)) =ᵐ[volume.restrict D]
          (fun x => PParabolic.HilbertVec.ofVec (v.grad x)) := by
  have hbD : Bornology.IsBounded D := hcD.isBounded.subset subset_closure
  have hE := hraw.2.2 D hD hcD s t hst hclosed
  have hprod := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.mul_compact_C1 (hu := hE) hD hbD hηC1 hcη hsη)
  have hzero : ∀ x τ, η (x,τ) = 0 → η (x,τ)*f (x,τ) = 0 := by
    intro x τ hz
    simp [hz]
  exact ⟨hprod,
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.zeroTrace_slices_of_cutoff_support (hE := hprod) hD hbD η hcη hsη hzero)⟩

/-- The actual lower truncation times the source eta cutoff has its product
energy carrier and zero-trace Sobolev slices on each nested source cube. -/
private theorem dr42_step4_product_carrier {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (a M r : ℝ) (_ha0 : 0 < a) (_ha1 : a < 1) (_hM : 0 < M) (hr : 0 < r)
    (x₀ : PParabolic.Space n) (t₀ μ : ℝ) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (hQ : closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ r) ×ˢ
      Icc (t₀-r^p.val) t₀ ⊆ U) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U u G ∧ ∀ j : ℕ,
      let rj := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j
      let D := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ rj
      let s := t₀-rj^p.val
      let k := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a j
      let η := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)
      let w : PParabolic.Space n × ℝ → ℝ := fun y => max (k-u y) 0
      let v : PParabolic.Space n × ℝ → ℝ := fun y => η y*w y
      let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
        η y • (if u y < k then -G y else 0) +
          w y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D s t₀ v H ∧
      ∀ᵐ t ∂volume.restrict (Ioo s t₀),
        ∃ f : PParabolic.FunctionSpaces.W10pFunction D p.q,
          (fun x => v (x,t)) =ᵐ[volume.restrict D] f.toFun ∧
          (fun x => H (x,t)) =ᵐ[volume.restrict D]
            (fun x => PParabolic.HilbertVec.ofVec (f.grad x)) := by
  obtain ⟨G,hG⟩ :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU u).mp hu
  refine ⟨G,hG,?_⟩
  intro j
  dsimp only
  let rj : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j
  let D : Set (PParabolic.Space n) := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ rj
  let s : ℝ := t₀-rj^p.val
  let k : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a j
  let η : PParabolic.Space n × ℝ → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)
  let w : PParabolic.Space n × ℝ → ℝ := fun y => max (k-u y) 0
  let v : PParabolic.Space n × ℝ → ℝ := fun y => η y*w y
  let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    η y • (if u y < k then -G y else 0) +
      w y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
  have hrjpos : 0 < rj := by
    dsimp [rj, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius]
    exact mul_pos hr (lt_of_lt_of_le (by norm_num)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).1)
  have hrjle : rj ≤ r := by
    dsimp [rj, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius]
    calc
      r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j ≤ r*1 :=
        mul_le_mul_of_nonneg_left (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).2 hr.le
      _ = r := by ring
  have hrpow : rj^p.val ≤ r^p.val :=
    Real.rpow_le_rpow hrjpos.le hrjle p.pos.le
  have hst : s < t₀ := by
    dsimp [s]
    exact sub_lt_self _ (Real.rpow_pos_of_pos hrjpos _)
  have hclosureCube : closure D ⊆ closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ r) := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_closure x₀ hrjpos,
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_closure x₀ hr]
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    intro i
    exact (hx i).trans hrjle
  have htime : Icc s t₀ ⊆ Icc (t₀-r^p.val) t₀ := by
    intro t ht
    constructor
    · have hbase : t₀-r^p.val ≤ s := by
        dsimp [s]
        linarith
      exact hbase.trans ht.1
    · exact ht.2
  have hclosed : closure D ×ˢ Icc s t₀ ⊆ U :=
    (Set.prod_mono hclosureCube htime).trans hQ
  obtain ⟨hD,hcD⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_open_compact x₀ hrjpos
  have hbD : Bornology.IsBounded D := hcD.isBounded.subset subset_closure
  have htrunc := (hG.1.lower_positivePart k).2.2 D hD hcD s t₀ hst hclosed
  have hpair := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_pair p hn
  obtain ⟨Cn,Cp,hCnEq,hCpEq,hCnPos,hCpPos,hpair⟩ := hpair
  have hdata := hpair r hr x₀ t₀ j
  rcases hdata with ⟨_,_,_,_,_,hcutoffs,_,_,_,_,hsections,_,_,_,_⟩
  rcases hcutoffs with ⟨hηprops,_hζprops⟩
  rcases hηprops with ⟨hηsmooth,hηcompact,_hηlip,_hηrange,_hηgrad,_hηtime⟩
  have hηC1 : ContDiff ℝ (1:ℕ∞) η := hηsmooth.of_le (by simp)
  have hηsupport : ∀ t ∈ Ioo s t₀,
      tsupport (fun x => η (x,t)) ⊆ D := by
    intro t ht x hx
    have hball := Metric.mem_ball.mp ((hsections t).2.2 hx)
    have hnorm : ‖x-x₀‖ < rj := by simpa only [dist_eq_norm] using hball
    intro i
    have hcoord : |x i-x₀ i| ≤ ‖x-x₀‖ := by
      calc
        |x i-x₀ i| = ‖(x-x₀) i‖ := by simp
        _ ≤ ‖x-x₀‖ := norm_le_pi_norm (x-x₀) i
    exact hcoord.trans_lt hnorm
  have hprod := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.mul_compact_C1 (hu := htrunc) hD hbD hηC1 hηcompact hηsupport)
  have hzero : ∀ x t, η (x,t) = 0 → v (x,t) = 0 := by
    intro x t hz
    simp [v,hz]
  have htrace := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.zeroTrace_slices_of_cutoff_support (hE := hprod) hD hbD η
    hηcompact hηsupport hzero)
  exact ⟨hprod,htrace⟩

private theorem dr42_lintegral_indicator_constant {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (A : Set α) (c : ℝ≥0∞) (hA : NullMeasurableSet A ν) :
    ∫⁻ x, A.indicator (fun _ => c) x ∂ν = c*ν A := by
  rw [lintegral_indicator₀ hA]
  simp only [lintegral_const, Measure.restrict_apply_univ]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.dr42_norm_add_rpow_bound {n : ℕ} (p : PParabolic.Exponent)
    (x y : PParabolic.HilbertVec n) :
    ‖x+y‖^p.val ≤ (2:ℝ)^(p.val-1)*(‖x‖^p.val+‖y‖^p.val) := by
  have h := NNReal.rpow_add_le_mul_rpow_add_rpow ‖x‖₊ ‖y‖₊ p.one_lt.le
  have hreal : (‖x‖+‖y‖)^p.val ≤
      (2:ℝ)^(p.val-1)*(‖x‖^p.val+‖y‖^p.val) := by
    exact_mod_cast h
  exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) p.pos.le).trans hreal

/-- Transfer the first-cutoff energy to the actual product cutoff, with one
constant fixed before the original source data. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.dr42_step4_energy_transfer {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧
      ∀ (a M r : ℝ), 0 < a → a < 1 → 0 < M → (hr : 0 < r) →
      ∀ (x₀ : PParabolic.Space n) (t₀ μ : ℝ) (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ), PParabolic.IsWeakSupersolution p U u →
      closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ r) ×ˢ Icc (t₀-r^p.val) t₀ ⊆ U →
      (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ r) (t₀-r^p.val) t₀, μ ≤ u z) →
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U u G ∧ ∀ j : ℕ,
        let rj := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j
        let D := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ rj
        let s := t₀-rj^p.val
        let k := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a j
        let A := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j
        let w : PParabolic.Space n × ℝ → ℝ := fun z => max (k-u z) 0
        let η := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)
        let ζ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff p r x₀ t₀ j
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)
        let v : PParabolic.Space n × ℝ → ℝ := fun z => η z*w z
        let Hv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
          η z • (if u z < k then -G z else 0) +
            w z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z
        let scale : ℝ := 2^(p.val*(j:ℝ))*r^(-p.val)*(M^p.val+M^2)
        let q : ℝ := max p.val 2
        let b : ℝ := (2:ℝ)^(p.val-1)
        (∀ X Y : PParabolic.HilbertVec n,
            ‖X+Y‖^p.val ≤ (2:ℝ)^(p.val-1)*(‖X‖^p.val+‖Y‖^p.val)) ∧
          PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U w
            (fun z => if u z < k then -G z else 0) ∧
          (essSup (fun t => ∫⁻ x in D,
              ENNReal.ofReal (ζ (x,t)^q*w (x,t)^2)) (volume.restrict (Ioo s t₀)) +
            ∫⁻ z, ENNReal.ofReal
              (ζ z^q*‖if u z < k then -G z else 0‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t₀ ≤
            ENNReal.ofReal C * ENNReal.ofReal scale * volume A) ∧
          (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D s t₀ v Hv ∧
          ∀ᵐ t ∂volume.restrict (Ioo s t₀),
            ∃ f : PParabolic.FunctionSpaces.W10pFunction D p.q,
              (fun x => v (x,t)) =ᵐ[volume.restrict D] f.toFun ∧
              (fun x => Hv (x,t)) =ᵐ[volume.restrict D]
                (fun x => PParabolic.HilbertVec.ofVec (f.grad x))) ∧
          (∀ᵐ t ∂volume.restrict (Ioo s t₀),
            ∫⁻ x in D, ENNReal.ofReal (v (x,t)^2) ≤
              ∫⁻ x in D, ENNReal.ofReal (ζ (x,t)^q*w (x,t)^2)) ∧
          (∫⁻ z, ENNReal.ofReal
              (w z^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t₀ ≤
            ENNReal.ofReal ((64*(n:ℝ))^p.val*scale)*volume A) ∧
          (∫⁻ z, ENNReal.ofReal (‖Hv z‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t₀ ≤
            ENNReal.ofReal b *
              ((∫⁻ z, ENNReal.ofReal
                  (ζ z^q*‖if u z < k then -G z else 0‖^p.val)
                  ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t₀) +
               ∫⁻ z, ENNReal.ofReal
                  (w z^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖^p.val)
                  ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t₀)) ∧
          (∀ z ∈ D ×ˢ Ioo s t₀, η z ≠ 0 → ζ z = 1) ∧
        (essSup (fun t => ∫⁻ x in D, ENNReal.ofReal (v (x,t)^2))
            (volume.restrict (Ioo s t₀)) +
          ∫⁻ z, ENNReal.ofReal (‖Hv z‖^p.val)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t₀ ≤
          ENNReal.ofReal H * ENNReal.ofReal scale * volume A) := by
  obtain ⟨C,hC,hsource⟩ := Wiener.LocalEnergy.Degenerate.dr42_step3_truncation_energy p hn
  obtain ⟨Cn,Cp,hCnEq,hCpEq,hCnPos,hCpPos,hpair⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_pair p hn
  let Cn0 : ℝ := 64*(n:ℝ)
  let H : ℝ := (2:ℝ)^(p.val-1)*(C+Cn0^p.val)
  have hCn0 : 0 < Cn0 := by
    dsimp [Cn0]
    exact mul_pos (by norm_num) (by exact_mod_cast hn)
  have hb : 0 < (2:ℝ)^(p.val-1) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hH : 0 < H := by
    dsimp [H]
    exact mul_pos hb (add_pos hC (Real.rpow_pos_of_pos hCn0 _))
  refine ⟨C,H,hC,hH,?_⟩
  intro a M r ha0 ha1 hM hr x₀ t₀ μ U hU u hu hQ hfloor
  obtain ⟨G,hGraw,hfor⟩ := hsource a M r ha0 ha1 hM hr x₀ t₀ μ U hU u hu hQ hfloor
  refine ⟨G,hGraw,?_⟩
  intro j
  dsimp only
  let rj : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j
  let D : Set (PParabolic.Space n) := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ rj
  let s : ℝ := t₀-rj^p.val
  let k : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a j
  let A : Set (PParabolic.Space n × ℝ) := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j
  let w : PParabolic.Space n × ℝ → ℝ := fun z => max (k-u z) 0
  let δx := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j
  let δt := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j
  let η : PParabolic.Space n × ℝ → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j δx δt
  let ζ : PParabolic.Space n × ℝ → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff p r x₀ t₀ j δx δt
  let v : PParabolic.Space n × ℝ → ℝ := fun z => η z*w z
  let hraw : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    if u z < k then -G z else 0
  let Hv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    η z • hraw z + w z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z
  let q : ℝ := max p.val 2
  let ν : Measure (PParabolic.Space n × ℝ) := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t₀
  let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo s t₀
  let Z : ℝ := 2^(p.val*(j:ℝ))*r^(-p.val)
  let scale : ℝ := Z*(M^p.val+M^2)
  let b : ℝ := (2:ℝ)^(p.val-1)
  let B : ℝ≥0∞ := ENNReal.ofReal scale*volume A
  rcases hfor j with ⟨hApoint,hzeroQ,hlevelLe,hqFacts,hζrange,hνfinite,
    htrunc,henergyBound,hRhsBound,hRhsFinite,hSupFinite,hGradFinite⟩
  have hrad : 0 < rj := by
    dsimp [rj,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius]
    exact mul_pos hr (lt_of_lt_of_le (by norm_num)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).1)
  have hradle : rj ≤ r := by
    dsimp [rj,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius]
    calc
      r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j ≤ r*1 :=
        mul_le_mul_of_nonneg_left (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).2 hr.le
      _ = r := by ring
  have hpowrad : rj^p.val ≤ r^p.val := Real.rpow_le_rpow hrad.le hradle p.pos.le
  have hst : s < t₀ := by
    dsimp [s]
    exact sub_lt_self _ (Real.rpow_pos_of_pos hrad _)
  have hDclosed : closure D ⊆ closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ r) := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_closure x₀ hrad,
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_closure x₀ hr]
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    intro i
    exact (hx i).trans hradle
  have htimeSub : Icc s t₀ ⊆ Icc (t₀-r^p.val) t₀ := by
    intro t ht
    constructor
    · have hbase : t₀-r^p.val ≤ s := by dsimp [s]; linarith
      exact hbase.trans ht.1
    · exact ht.2
  have hclosed : closure D ×ˢ Icc s t₀ ⊆ U :=
    (Set.prod_mono hDclosed htimeSub).trans hQ
  obtain ⟨hD,hcD⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_open_compact x₀ hrad
  have hbD : Bornology.IsBounded D := hcD.isBounded.subset subset_closure
  have hdata := hpair r hr x₀ t₀ j
  rcases hdata with ⟨_,_,_,_,_,hcutoffs,_,hV,_,_,hsections,hgradEta,_,_,_⟩
  rcases hcutoffs with ⟨hηprops,hζprops⟩
  rcases hηprops with ⟨hηsmooth,hηcompact,_hηlip,hηrange,_hηg,_hηt⟩
  rcases hζprops with ⟨hζsmooth,_hζcompact,_hζlip,hζrange,_hζg,_hζt⟩
  rcases hV with ⟨V,_hVopen,hVeta,hVζ⟩
  have hηC1 : ContDiff ℝ (1:ℕ∞) η := by
    exact hηsmooth.of_le (by simp)
  have hηsupport : ∀ t ∈ Ioo s t₀, tsupport (fun x => η (x,t)) ⊆ D := by
    intro t ht x hx
    have hball := Metric.mem_ball.mp ((hsections t).2.2 hx)
    have hnorm : ‖x-x₀‖ < rj := by simpa only [dist_eq_norm] using hball
    intro i
    have hcoord : |x i-x₀ i| ≤ ‖x-x₀‖ := by
      calc
        |x i-x₀ i| = ‖(x-x₀) i‖ := by simp
        _ ≤ ‖x-x₀‖ := norm_le_pi_norm (x-x₀) i
    exact hcoord.trans_lt hnorm
  have hcarrier := Wiener.LocalEnergy.Degenerate.dr42_product_carrier_of_raw p htrunc hD hcD hst hclosed η
    hηC1 hηcompact hηsupport
  rcases hcarrier with ⟨hprod, htrace⟩
  have hηζ : ∀ z ∈ Q, η z ≠ 0 → ζ z = 1 := by
    intro z hz hne
    have hts : z ∈ tsupport η := subset_closure hne
    exact hVζ z (hVeta z hts hz.2.2.le)
  have hνeq : ν = volume.restrict Q := by
    dsimp [ν,Q]
    rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
    rfl
  have hQmeas : MeasurableSet Q := hD.measurableSet.prod isOpen_Ioo.measurableSet
  have hQsub : Q ⊆ U := by
    intro z hz
    exact hclosed ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hνU : ν ≤ volume.restrict U := by
    rw [hνeq]
    exact Measure.restrict_mono hQsub le_rfl
  have hAeq : A = Q ∩ {z | u z < k} := by
    ext z
    simp [A,Q,D,s,rj,k,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet,
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube,
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius]
  have huν : AEStronglyMeasurable u ν := hGraw.1.1.mono_measure hνU
  have hlowmeas : NullMeasurableSet {z | u z < k} ν :=
    nullMeasurableSet_lt huν.aemeasurable aemeasurable_const
  have hAmeas : NullMeasurableSet A ν := by
    rw [hAeq]
    exact hQmeas.nullMeasurableSet.inter hlowmeas
  have hAsubQ : A ⊆ Q := by rw [hAeq]; exact Set.inter_subset_left
  have hmeasureA : ν A = volume A := by
    calc
      ν A = (volume.restrict Q) A := by rw [hνeq]
      _ = volume (A∩Q) := Measure.restrict_apply₀ (by rw [← hνeq]; exact hAmeas)
      _ = volume A := by rw [Set.inter_eq_left.mpr hAsubQ]
  have hfloorPoint : ∀ᵐ z ∂ν, z ∈ Q := by
    rw [hνeq]
    exact ae_restrict_mem hQmeas
  have hAeqSource : A = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j := rfl
  have hpointA : ∀ᵐ z ∂ν, z ∈ A → 0 < w z ∧ w z ≤ M := by
    simpa [A,w,k] using hApoint
  have hzero : ∀ z ∈ Q, z ∉ A → w z = 0 := by
    simpa [A,w,k,Q,D,s,rj] using hzeroQ
  have hqpm : 0 ≤ q-p.val := sub_nonneg.mpr (le_max_left _ _)
  have hq1 : 0 ≤ q-1 := sub_nonneg.mpr
    (le_trans (by norm_num) (le_max_right p.val 2))
  have hscalePos : 0 < scale := by
    dsimp [scale,Z]
    positivity
  have hZpos : 0 < Z := by
    dsimp [Z]
    positivity
  have hCnPos' : 0 < Cn0 := hCn0
  have hgradPowEq : (Cn0*(2:ℝ)^j/r)^p.val = Cn0^p.val*Z := by
    dsimp [Z]
    rw [Real.div_rpow (mul_nonneg hCnPos'.le (by positivity)) hr.le,
      Real.mul_rpow hCnPos'.le (by positivity)]
    rw [← Real.rpow_natCast (2:ℝ) j]
    rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤2) (j:ℝ) p.val]
    rw [mul_comm (j:ℝ) p.val, div_eq_mul_inv, ← Real.rpow_neg hr.le]
    ring
  have hgradEtaJ : ∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖ ≤
      Cn0*(2:ℝ)^j/r := by
    intro z
    simpa [η,δx,δt,Cn0,hCnEq] using hgradEta z
  have hEtaDensity : ∀ᵐ z ∂ν,
      ENNReal.ofReal (w z^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖^p.val) ≤
        A.indicator (fun _ => ENNReal.ofReal (Cn0^p.val*scale)) z := by
    filter_upwards [hpointA,hfloorPoint] with z hA hQz
    by_cases hzA : z ∈ A
    · rw [Set.indicator_of_mem hzA]
      have hw0 : 0 ≤ w z := le_max_right _ _
      have hwM : w z ≤ M := (hA hzA).2
      have hwpow : w z^p.val ≤ M^p.val := Real.rpow_le_rpow hw0 hwM p.pos.le
      have hgrad : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖^p.val ≤
          (Cn0*(2:ℝ)^j/r)^p.val := Real.rpow_le_rpow (norm_nonneg _) (hgradEtaJ z) p.pos.le
      have hprodle : w z^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖^p.val ≤
          M^p.val*(Cn0*(2:ℝ)^j/r)^p.val :=
        mul_le_mul hwpow hgrad (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg hM.le _)
      have hMsum : M^p.val ≤ M^p.val+M^2 := le_add_of_nonneg_right (sq_nonneg M)
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ M^p.val*(Cn0^p.val*Z) := by rw [hgradPowEq] at hprodle; exact hprodle
        _ ≤ (M^p.val+M^2)*(Cn0^p.val*Z) :=
          mul_le_mul_of_nonneg_right hMsum
            (mul_nonneg (Real.rpow_nonneg hCn0.le _) hZpos.le)
        _ = Cn0^p.val*scale := by dsimp [scale]; ring
    · rw [Set.indicator_of_notMem hzA]
      have hw0 := hzero z hQz hzA
      simp [hw0, Real.zero_rpow p.pos.ne']
  have hEtaBound :
      ∫⁻ z, ENNReal.ofReal
        (w z^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖^p.val) ∂ν ≤
      ENNReal.ofReal (Cn0^p.val*scale)*volume A := by
    calc
      _ ≤ ∫⁻ z, A.indicator (fun _ => ENNReal.ofReal (Cn0^p.val*scale)) z ∂ν :=
        lintegral_mono_ae hEtaDensity
      _ = ENNReal.ofReal (Cn0^p.val*scale)*ν A :=
        Wiener.LocalEnergy.Degenerate.dr42_lintegral_indicator_constant ν A _ hAmeas
      _ = _ := by rw [hmeasureA]
  let hrawDensity : PParabolic.Space n × ℝ → ℝ := fun z => ζ z^q*‖hraw z‖^p.val
  let hetaDensity : PParabolic.Space n × ℝ → ℝ := fun z =>
    w z^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖^p.val
  have hRawMeas : AEMeasurable (fun z => ENNReal.ofReal (hrawDensity z)) ν := by
    have hζpow : AEMeasurable (fun z => ζ z^q) ν :=
      hζsmooth.continuous.aemeasurable.pow_const q
    have hgr : AEMeasurable (fun z => ‖hraw z‖^p.val) ν :=
      (htrunc.2.1.mono_measure hνU).norm.aemeasurable.pow_const p.val
    exact (hζpow.mul hgr).ennreal_ofReal
  have hEtaMeas : AEMeasurable (fun z => ENNReal.ofReal (hetaDensity z)) ν := by
    have hw : AEMeasurable (fun z => w z^p.val) ν :=
      (htrunc.1.mono_measure hνU).aemeasurable.pow_const p.val
    have hgradη : Continuous (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1 hηC1
    have hg : AEMeasurable
        (fun z => ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖^p.val) ν :=
      hgradη.norm.aemeasurable.pow_const p.val
    exact (hw.mul hg).ennreal_ofReal
  have hrawNonneg : ∀ z, 0 ≤ hrawDensity z := by
    intro z
    dsimp [hrawDensity]
    exact mul_nonneg (Real.rpow_nonneg (hζrange z).1 _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hetaNonneg : ∀ z, 0 ≤ hetaDensity z := by
    intro z
    dsimp [hetaDensity]
    exact mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hbNonneg : 0 ≤ b := by dsimp [b]; positivity
  have hgradientDensity : ∀ᵐ z ∂ν,
      ‖Hv z‖^p.val ≤ b*(hrawDensity z+hetaDensity z) := by
    filter_upwards [hfloorPoint] with z hzQ
    have hnorm := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.dr42_norm_add_rpow_bound p
      (η z • hraw z) (w z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z)
    have hfirst : ‖η z • hraw z‖^p.val ≤ ζ z^q*‖hraw z‖^p.val := by
      by_cases hη0 : η z = 0
      · simp [hη0, Real.zero_rpow p.pos.ne']
        exact mul_nonneg (Real.rpow_nonneg (hζrange z).1 _)
          (Real.rpow_nonneg (norm_nonneg _) _)
      · have hζ := hηζ z hzQ hη0
        have hηpos := (hηrange z).1
        have hηle := (hηrange z).2
        rw [hζ]
        rw [Real.one_rpow]
        have hnormsmul : ‖η z • hraw z‖ = |η z| * ‖hraw z‖ := norm_smul _ _
        rw [hnormsmul, abs_of_nonneg hηpos]
        calc
          (η z*‖hraw z‖)^p.val ≤ (1*‖hraw z‖)^p.val :=
            Real.rpow_le_rpow (mul_nonneg hηpos (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hηle (norm_nonneg _)) p.pos.le
          _ = 1*‖hraw z‖^p.val := by
            rw [Real.mul_rpow (by positivity) (norm_nonneg _), Real.one_rpow]
    have hsecond : ‖w z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖^p.val = hetaDensity z := by
      have hw0 : 0 ≤ w z := le_max_right _ _
      rw [norm_smul, Real.norm_of_nonneg hw0,
        Real.mul_rpow hw0 (norm_nonneg _)]
    rw [hsecond] at hnorm
    dsimp [Hv,hrawDensity,hetaDensity,b] at hnorm ⊢
    exact hnorm.trans (mul_le_mul_of_nonneg_left
      (add_le_add hfirst le_rfl) (by positivity))
  have hProdGrad :
      ∫⁻ z, ENNReal.ofReal (‖Hv z‖^p.val) ∂ν ≤
        ENNReal.ofReal b *
          ((∫⁻ z, ENNReal.ofReal (hrawDensity z) ∂ν)+
            ∫⁻ z, ENNReal.ofReal (hetaDensity z) ∂ν) := by
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal (b*(hrawDensity z+hetaDensity z)) ∂ν :=
        lintegral_mono_ae (hgradientDensity.mono fun z hz =>
          ENNReal.ofReal_le_ofReal hz)
      _ = _ := by
        simp_rw [ENNReal.ofReal_mul hbNonneg, ENNReal.ofReal_add
          (hrawNonneg _) (hetaNonneg _)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left' hRawMeas]
  have hZrange : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1 := by
    simpa [ζ,δx,δt] using hζrange
  have hSupSection : ∀ᵐ t ∂volume.restrict (Ioo s t₀),
      (∫⁻ x in D, ENNReal.ofReal (v (x,t)^2)) ≤
        ∫⁻ x in D, ENNReal.ofReal (ζ (x,t)^q*w (x,t)^2) := by
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with t ht
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have hzQ : (x,t) ∈ Q := ⟨hx,ht⟩
    by_cases hη0 : η (x,t)=0
    · apply ENNReal.ofReal_le_ofReal
      change (η (x,t)*w (x,t))^2 ≤ ζ (x,t)^q*w (x,t)^2
      rw [hη0]
      simpa using mul_nonneg (Real.rpow_nonneg (hζrange (x,t)).1 _)
        (sq_nonneg (w (x,t)))
    · have hζ := hηζ (x,t) hzQ hη0
      have hηpos := (hηrange (x,t)).1
      have hηle := (hηrange (x,t)).2
      have hζpow : ζ (x,t)^q = 1 := by rw [hζ, Real.one_rpow]
      apply ENNReal.ofReal_le_ofReal
      have hηsq : (η (x,t))^2 ≤ 1 := by nlinarith [hηpos,hηle]
      rw [hζpow]
      dsimp [v]
      nlinarith [mul_le_mul_of_nonneg_right hηsq (sq_nonneg (w (x,t)))]
  let supV : ℝ≥0∞ := essSup (fun t => ∫⁻ x in D,
    ENNReal.ofReal (v (x,t)^2)) (volume.restrict (Ioo s t₀))
  let supZ : ℝ≥0∞ := essSup (fun t => ∫⁻ x in D,
    ENNReal.ofReal (ζ (x,t)^q*w (x,t)^2)) (volume.restrict (Ioo s t₀))
  let rawI : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (ζ z^q*‖hraw z‖^p.val) ∂ν
  let etaI : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (hetaDensity z) ∂ν
  have hSupV : supV ≤ supZ := essSup_mono_ae hSupSection
  have henergyBound' : supZ+rawI ≤ ENNReal.ofReal C*B := by
    simpa [supZ,rawI,B,scale,Z,ζ,w,q,ν,D,s,k,A,hraw,rj,δx,δt,
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube, mul_assoc] using henergyBound
  have hrawEtaBound : etaI ≤ ENNReal.ofReal (Cn0^p.val*scale)*volume A := by
    simpa [etaI,hetaDensity] using hEtaBound
  have hbaseCoeff : 1 ≤ ENNReal.ofReal b := by
    have hone : (1:ENNReal) = ENNReal.ofReal (1:ℝ) := by norm_num
    rw [hone]
    apply ENNReal.ofReal_le_ofReal
    dsimp [b]
    exact Real.one_le_rpow (by norm_num) (sub_nonneg.mpr p.one_lt.le)
  have hSupScale : supZ ≤ ENNReal.ofReal b*supZ := by
    calc
      supZ = 1*supZ := by simp
      _ ≤ ENNReal.ofReal b*supZ :=
        mul_le_mul_of_nonneg_right hbaseCoeff (bot_le : (0:ENNReal) ≤ supZ)
  have htotal : supV+∫⁻ z, ENNReal.ofReal (‖Hv z‖^p.val) ∂ν ≤
      ENNReal.ofReal b*(supZ+rawI)+ENNReal.ofReal b*etaI := by
    calc
      _ ≤ supZ+ENNReal.ofReal b*(rawI+etaI) := add_le_add hSupV hProdGrad
      _ = (supZ+ENNReal.ofReal b*rawI)+ENNReal.ofReal b*etaI := by
        rw [mul_add]
        ac_rfl
      _ ≤ (ENNReal.ofReal b*supZ+ENNReal.ofReal b*rawI)+ENNReal.ofReal b*etaI := by
        exact add_le_add (add_le_add hSupScale le_rfl) le_rfl
      _ = ENNReal.ofReal b*(supZ+rawI)+ENNReal.ofReal b*etaI := by rw [mul_add]
  have hCnPow : 0 ≤ Cn0^p.val := Real.rpow_nonneg hCn0.le _
  have hrawEtaBound' : etaI ≤ ENNReal.ofReal (Cn0^p.val)*B := by
    simpa [B, ENNReal.ofReal_mul hCnPow, mul_assoc] using hrawEtaBound
  have hconstant : ENNReal.ofReal H =
      ENNReal.ofReal b*ENNReal.ofReal C + ENNReal.ofReal b*ENNReal.ofReal (Cn0^p.val) := by
    dsimp [H]
    rw [ENNReal.ofReal_mul hbNonneg,
      ENNReal.ofReal_add hC.le hCnPow, mul_add]
  have hfinal : supV+∫⁻ z, ENNReal.ofReal (‖Hv z‖^p.val) ∂ν ≤
      ENNReal.ofReal H*B := by
    calc
      _ ≤ ENNReal.ofReal b*(supZ+rawI)+ENNReal.ofReal b*etaI := htotal
      _ ≤ ENNReal.ofReal b*(ENNReal.ofReal C*B)+
          ENNReal.ofReal b*(ENNReal.ofReal (Cn0^p.val)*B) :=
        add_le_add
          (mul_le_mul_of_nonneg_left henergyBound' (bot_le : (0:ENNReal) ≤ ENNReal.ofReal b))
          (mul_le_mul_of_nonneg_left hrawEtaBound' (bot_le : (0:ENNReal) ≤ ENNReal.ofReal b))
      _ = (ENNReal.ofReal b*ENNReal.ofReal C +
          ENNReal.ofReal b*ENNReal.ofReal (Cn0^p.val))*B := by
        ring
      _ = ENNReal.ofReal H*B := by rw [← hconstant]
  have hfinalSource : supV+∫⁻ z, ENNReal.ofReal (‖Hv z‖^p.val) ∂ν ≤
      ENNReal.ofReal H*ENNReal.ofReal scale*volume A := by
    simpa [B, mul_assoc] using hfinal
  have henergyBoundSource : supZ+rawI ≤
      ENNReal.ofReal C*ENNReal.ofReal scale*volume A := by
    simpa [B, mul_assoc] using henergyBound'
  exact ⟨PParabolic.Regularity.Internal.LocalEnergy.Degenerate.dr42_norm_add_rpow_bound p, htrunc, henergyBoundSource,
    ⟨hprod,htrace⟩, hSupSection, hEtaBound, hProdGrad, hηζ,
    by simpa only [supV,ν,D,s,k,A,w,η,ζ,v,Hv,hraw,
    scale,Z,rj,δx,δt]
    using hfinalSource⟩

/-- Compose the cutoff construction and product carrier on the source data. -/
private abbrev dr42_step2 :=
  fun {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n) =>
    And.intro (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.dr42_step2_cutoff_pair p hn) (dr42_step4_product_carrier p hn)

/-- The product energy transfer and source cutoff properties. -/
private abbrev dr42_parent :=
  fun {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n) =>
    And.intro (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.dr42_step2_cutoff_pair p hn) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.dr42_step4_energy_transfer p hn)

/-- The zero-trace slices and uniform product-energy constants for the source
cutoff construction. -/
private abbrev dr42_step4_claim1 := @dr42_parent

/-- Compose the assertions of the product-energy estimate. -/
private abbrev dr42_step4_claim2 := @dr42_parent

/-- The complete two-cutoff energy step on the original source data. -/
private abbrev dr42_step4 := @dr42_parent

end Wiener.LocalEnergy.Degenerate
end
