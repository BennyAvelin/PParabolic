/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.PerronLegacy.LowerTruncatedEnergy
public import PParabolic.Regularity.Continuity.PerronLegacy.CutoffPair
public import PParabolic.Regularity.Moser.Cutoff.Measures
public import PParabolic.Equation.Weak.CarrierAdapters
public import PParabolic.Regularity.Singular.Lower.PastRepresentative
public section
noncomputable section
open Set MeasureTheory Filter Wiener LocalEnergy.Weak LocalEnergy.Degenerate
open scoped ENNReal NNReal ContDiff
namespace Wiener.Resolutivity.Perron

private theorem indicator_lintegral_eq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (A : Set α) (c : ℝ≥0∞) (hA : NullMeasurableSet A μ) :
    ∫⁻ x, A.indicator (fun _ => c) x ∂μ = c*μ A := by
  rw [lintegral_indicator₀ hA]
  simp only [lintegral_const, Measure.restrict_apply_univ]

private theorem lintegral_le_indicator_const {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (A : Set α) (f : α → ℝ) (c : ℝ≥0∞)
    (hA : NullMeasurableSet A μ)
    (hf : ∀ᵐ x ∂μ, ENNReal.ofReal (f x) ≤ A.indicator (fun _ => c) x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ c*μ A := by
  calc
    _ ≤ ∫⁻ x, A.indicator (fun _ => c) x ∂μ := lintegral_mono_ae hf
    _ = c*μ A := indicator_lintegral_eq μ A c hA

/-- Assuming the weak supersolution, cylinder containment, and lower bound
almost everywhere on the source cylinder, there is a cutoff field whose source
lower levels satisfy a uniform energy bound, including the low-set measure and
source scale. -/
private theorem perron_cutoff_energy (p : PParabolic.Exponent) {n : ℕ} (hn : 1 ≤ n) :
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
        ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, ∀ j : ℕ,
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
  refine ⟨G,?_⟩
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
    exact lintegral_le_indicator_const μj Aj f (ENNReal.ofReal (K*scale))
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

end Wiener.Resolutivity.Perron
end
