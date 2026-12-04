/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Capacity.CompactReductionRieszRestriction
public import PParabolic.Equation.Scaling.IntrinsicGeometry
public import PParabolic.Analysis.Series.AdmissibleIncrementChoice
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency

public section
noncomputable section
namespace Wiener.Sufficiency
open Set MeasureTheory Wiener
open scoped BigOperators ENNReal

@[expose] def _root_.PParabolic.Capacity.Sufficiency.intrinsicCapacityData {n : ℕ} {p : PParabolic.Exponent}
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) (j : ℕ) (q : ℝ)
    (hq : 0 < q) : PParabolic.CapacityDatum n :=
  {
    radius := 8 * T.scale * PParabolic.intrinsicRadius p j q hq
    bottom := -5 * PParabolic.intrinsicTime j
    top := PParabolic.intrinsicTime j
    height := a
    compactSet := PParabolic.intrinsicTestSet T j q hq
    radius_pos := (PParabolic.Equation.Internal.Sufficiency.intrinsic_compact_geometry T j q hq).1
    bottom_lt_top := (PParabolic.Equation.Internal.Sufficiency.intrinsic_compact_geometry T j q hq).2.1
    height_pos := ha
    isCompact := (PParabolic.Equation.Internal.Sufficiency.intrinsic_compact_geometry T j q hq).2.2.1
    subset := by
      simpa only [PParabolic.Capacity.cylinder, PParabolic.intrinsicTestCylinder] using
        (PParabolic.Equation.Internal.Sufficiency.intrinsic_compact_geometry T j q hq).2.2.2
  }

@[expose] noncomputable def _root_.PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) : Measure (PParabolic.Capacity.cylinder d) :=
  Classical.choose
    ((Classical.choose_spec
      (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p hp d)).2.2)

theorem _root_.PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let H := PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p hp d
    let U := PParabolic.Capacity.continuation d
    let Q := PParabolic.Capacity.cylinder d
    let potential : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let SourceSpec (μ : Measure U) :=
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U potential G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p potential G φ)
              (volume.restrict U) ∧
            (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p potential G φ z) =
              ∫ z : U, φ.val z.val ∂μ) ∧
      μ (Subtype.val ⁻¹' d.compactSet) < ⊤
    let CylinderSpec (ν : Measure Q) :=
      IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q potential G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p potential G φ)
              (volume.restrict Q) ∧
            (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p potential G φ z) =
              ∫ z : Q, φ.val z.val ∂ν)
    let μ : Measure U := Classical.choose H
    let ν : Measure Q :=
      PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d
    SourceSpec μ ∧
      (∀ ρ : Measure U, SourceSpec ρ ↔ ρ = μ) ∧
      CylinderSpec ν ∧
      Measure.map (Subtype.val : Q → PParabolic.Space n × ℝ) ν =
        (Measure.map (Subtype.val : U → PParabolic.Space n × ℝ) μ).restrict Q ∧
      ν (Subtype.val ⁻¹' d.compactSet) < ⊤ ∧
      ν (Subtype.val ⁻¹' d.compactSet) = μ (Subtype.val ⁻¹' d.compactSet) ∧
      ∀ ρ : Measure Q, CylinderSpec ρ → ρ = ν := by
  classical
  dsimp only [PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure]
  obtain ⟨hSource, hSourceUnique, hCylinderExists⟩ :=
    Classical.choose_spec
      (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p hp d)
  obtain ⟨hCylinder, hMap, hFinite, hMass, hCylinderUnique⟩ :=
    Classical.choose_spec hCylinderExists
  exact ⟨hSource, hSourceUnique, hCylinder, hMap, hFinite, hMass, hCylinderUnique⟩

@[expose] noncomputable def _root_.PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) (j : ℕ) (q : ℝ)
    (hq : 0 < q) : ℝ :=
  ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp
      (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq))
    (Subtype.val ⁻¹' (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq).compactSet)).toReal

@[expose] def _root_.PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) (j : ℕ) : Set ℝ :=
  {q : ℝ | 1 ≤ j ∧ ∃ hq : 0 < q,
    q ≤ a ∧
      PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha j q hq >
        T.threshold * q * (PParabolic.intrinsicRadius p j q hq) ^ n}

@[expose] noncomputable def _root_.PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) (j : ℕ) : ℝ :=
  sSup (PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j ∪ {0})

theorem _root_.PParabolic.Capacity.Internal.Sufficiency.capc_a_finite_cylinder_mass {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) (j : ℕ) (q : ℝ)
    (hq : 0 < q) :
    let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
    let μ := PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d
    μ (Subtype.val ⁻¹' d.compactSet) < ⊤ ∧
      PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha j q hq =
        (μ (Subtype.val ⁻¹' d.compactSet)).toReal := by
  exact ⟨
    (PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p hp
      (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq)).2.2.2.2.1,
    rfl⟩

theorem _root_.PParabolic.Capacity.Internal.Sufficiency.wiener_necessity_since_is_open_e_is_closed_each_k_j_q_is_closed
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (j : {j : ℕ // 1 ≤ j}) :
    let E := T.thetaᶜ
    let A := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j.val
    let ω := PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j.val
    IsClosed E ∧
      (∀ q : ℝ, ∀ hq : 0 < q,
        let K := PParabolic.intrinsicTestSet T j.val q hq
        let Q := PParabolic.intrinsicTestCylinder T j.val q hq
        let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j.val q hq
        IsClosed K ∧ Bornology.IsBounded K ∧ IsCompact K ∧ IsOpen Q ∧ K ⊆ Q ∧
        1 < 8 * T.scale ∧
        -5 * PParabolic.intrinsicTime j.val < -4 * PParabolic.intrinsicTime j.val ∧
        -4 * PParabolic.intrinsicTime j.val < -2 * PParabolic.intrinsicTime j.val ∧
        -2 * PParabolic.intrinsicTime j.val < PParabolic.intrinsicTime j.val ∧
        0 < d.radius ∧ d.bottom < d.top ∧ 0 < d.height ∧
        d.compactSet = K ∧ PParabolic.Capacity.cylinder d = Q ∧
        d.radius = 8 * T.scale * PParabolic.intrinsicRadius p j.val q hq ∧
        PParabolic.intrinsicRadius p j.val q hq =
          (q ^ (p.val - 2) * PParabolic.intrinsicTime j.val) ^ (1 / p.val) ∧
        q ^ (2 - p.val) * (PParabolic.intrinsicRadius p j.val q hq) ^ p.val =
          PParabolic.intrinsicTime j.val ∧
        PParabolic.intrinsicTime j.val - (-5 * PParabolic.intrinsicTime j.val) =
          6 * PParabolic.intrinsicTime j.val) ∧
      (∀ q : ℝ, ∀ hqa : q ∈ Set.Ioc 0 a,
        let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j.val q hqa.1
        let μ := PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d
        μ (Subtype.val ⁻¹' d.compactSet) < ⊤ ∧
        PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha j.val q hqa.1 =
          (μ (Subtype.val ⁻¹' d.compactSet)).toReal) ∧
      0 ∈ A ∪ {0} ∧ BddAbove (A ∪ {0}) ∧
      0 ≤ ω ∧ ω ≤ a := by
  classical
  let A : ℕ → Set ℝ := fun k => PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha k
  let ω : ℕ → ℝ := fun k => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha k
  have hA : ∀ k, A k ⊆ Set.Ioc 0 a := by
    intro k q hq
    rcases hq with ⟨_hk, hqpos, hqa, _⟩
    exact ⟨hqpos, hqa⟩
  refine ⟨T.isOpen.isClosed_compl, ?_, ?_, ?_⟩
  · intro q hq
    let K := PParabolic.intrinsicTestSet T j.val q hq
    let Q := PParabolic.intrinsicTestCylinder T j.val q hq
    let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j.val q hq
    change IsClosed K ∧ Bornology.IsBounded K ∧ IsCompact K ∧
      IsOpen Q ∧ K ⊆ Q ∧ 1 < 8 * T.scale ∧
      -5 * PParabolic.intrinsicTime j.val < -4 * PParabolic.intrinsicTime j.val ∧
      -4 * PParabolic.intrinsicTime j.val < -2 * PParabolic.intrinsicTime j.val ∧
      -2 * PParabolic.intrinsicTime j.val < PParabolic.intrinsicTime j.val ∧
      0 < d.radius ∧ d.bottom < d.top ∧ 0 < d.height ∧
      d.compactSet = K ∧ PParabolic.Capacity.cylinder d = Q ∧
      d.radius = 8 * T.scale * PParabolic.intrinsicRadius p j.val q hq ∧
      PParabolic.intrinsicRadius p j.val q hq =
        (q ^ (p.val - 2) * PParabolic.intrinsicTime j.val) ^ (1 / p.val) ∧
      q ^ (2 - p.val) * PParabolic.intrinsicRadius p j.val q hq ^ p.val =
        PParabolic.intrinsicTime j.val ∧
      PParabolic.intrinsicTime j.val - (-5 * PParabolic.intrinsicTime j.val) =
        6 * PParabolic.intrinsicTime j.val
    obtain ⟨hradius, htime, hcompact, hsubset⟩ :=
      PParabolic.Equation.Internal.Sufficiency.intrinsic_compact_geometry T j.val q hq
    have htimepos := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j.val q hq).1
    have hscale : 1 < 8 * T.scale := by nlinarith [T.four_lt_scale]
    have hopen : IsOpen Q := by
      change IsOpen (PParabolic.euclideanBall (8 * T.scale * PParabolic.intrinsicRadius p j.val q hq) ×ˢ
        Set.Ioo (-5 * PParabolic.intrinsicTime j.val) (PParabolic.intrinsicTime j.val))
      exact (PParabolic.Analysis.isOpen_euclideanBall _).prod isOpen_Ioo
    refine ⟨hcompact.isClosed, hcompact.isBounded, hcompact, hopen, hsubset,
      hscale, ?_, ?_, ?_, hradius, htime, ha, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · nlinarith [htimepos]
    · nlinarith [htimepos]
    · nlinarith [htimepos]
    · exact (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j.val q hq).2.2
    · ring
  · intro q hqa
    exact PParabolic.Capacity.Internal.Sufficiency.capc_a_finite_cylinder_mass hn p hp T a ha j.val q hqa.1
  · change 0 ∈ A j.val ∪ {0} ∧ BddAbove (A j.val ∪ {0}) ∧
      0 ≤ ω j.val ∧ ω j.val ≤ a
    have hB : BddAbove (A j.val ∪ {0}) := by
      refine ⟨a, ?_⟩
      rintro x (hx | hx)
      · exact (hA j.val hx).2
      · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
    have hωnonneg : 0 ≤ ω j.val := by
      dsimp [ω, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a, A]
      exact le_csSup hB (Or.inr (Set.mem_singleton 0))
    have hωle : ω j.val ≤ a := by
      dsimp [ω, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a, A]
      apply csSup_le (s := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j.val ∪ {0})
        ⟨0, Or.inr (Set.mem_singleton 0)⟩
      intro x hx
      rcases hx with hx | hx
      · exact (hA j.val hx).2
      · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
    exact ⟨Or.inr (Set.mem_singleton 0), hB, hωnonneg, hωle⟩

private theorem wiener_sufficiency_since_is_open_e_is_closed_each_k_j_q_is_closed
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (j : {j : ℕ // 1 ≤ j}) :
    let E := T.thetaᶜ
    let A := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j.val
    let ω := PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j.val
    IsClosed E ∧
      (∀ q : ℝ, ∀ hq : 0 < q,
        let K := PParabolic.intrinsicTestSet T j.val q hq
        let Q := PParabolic.intrinsicTestCylinder T j.val q hq
        let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j.val q hq
        IsClosed K ∧ Bornology.IsBounded K ∧ IsCompact K ∧ IsOpen Q ∧ K ⊆ Q ∧
        1 < 8 * T.scale ∧
        -5 * PParabolic.intrinsicTime j.val < -4 * PParabolic.intrinsicTime j.val ∧
        -4 * PParabolic.intrinsicTime j.val < -2 * PParabolic.intrinsicTime j.val ∧
        -2 * PParabolic.intrinsicTime j.val < PParabolic.intrinsicTime j.val ∧
        0 < d.radius ∧ d.bottom < d.top ∧ 0 < d.height ∧
        d.compactSet = K ∧ PParabolic.Capacity.cylinder d = Q ∧
        d.radius = 8 * T.scale * PParabolic.intrinsicRadius p j.val q hq ∧
        PParabolic.intrinsicRadius p j.val q hq =
          (q ^ (p.val - 2) * PParabolic.intrinsicTime j.val) ^ (1 / p.val) ∧
        q ^ (2 - p.val) * (PParabolic.intrinsicRadius p j.val q hq) ^ p.val =
          PParabolic.intrinsicTime j.val ∧
        PParabolic.intrinsicTime j.val - (-5 * PParabolic.intrinsicTime j.val) =
          6 * PParabolic.intrinsicTime j.val) ∧
      (∀ q : ℝ, ∀ hqa : q ∈ Set.Ioc 0 a,
        let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j.val q hqa.1
        let μ := PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d
        μ (Subtype.val ⁻¹' d.compactSet) < ⊤ ∧
        PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha j.val q hqa.1 =
          (μ (Subtype.val ⁻¹' d.compactSet)).toReal) ∧
      0 ∈ A ∪ {0} ∧ BddAbove (A ∪ {0}) ∧
      0 ≤ ω ∧ ω ≤ a := by
  classical
  let A : ℕ → Set ℝ := fun k => PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha k
  let ω : ℕ → ℝ := fun k => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha k
  have hA : ∀ k, A k ⊆ Set.Ioc 0 a := by
    intro k q hq
    rcases hq with ⟨_hk, hqpos, hqa, _⟩
    exact ⟨hqpos, hqa⟩
  refine ⟨T.isOpen.isClosed_compl, ?_, ?_, ?_⟩
  · intro q hq
    let K := PParabolic.intrinsicTestSet T j.val q hq
    let Q := PParabolic.intrinsicTestCylinder T j.val q hq
    let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j.val q hq
    change IsClosed K ∧ Bornology.IsBounded K ∧ IsCompact K ∧
      IsOpen Q ∧ K ⊆ Q ∧ 1 < 8 * T.scale ∧
      -5 * PParabolic.intrinsicTime j.val < -4 * PParabolic.intrinsicTime j.val ∧
      -4 * PParabolic.intrinsicTime j.val < -2 * PParabolic.intrinsicTime j.val ∧
      -2 * PParabolic.intrinsicTime j.val < PParabolic.intrinsicTime j.val ∧
      0 < d.radius ∧ d.bottom < d.top ∧ 0 < d.height ∧
      d.compactSet = K ∧ PParabolic.Capacity.cylinder d = Q ∧
      d.radius = 8 * T.scale * PParabolic.intrinsicRadius p j.val q hq ∧
      PParabolic.intrinsicRadius p j.val q hq =
        (q ^ (p.val - 2) * PParabolic.intrinsicTime j.val) ^ (1 / p.val) ∧
      q ^ (2 - p.val) * PParabolic.intrinsicRadius p j.val q hq ^ p.val =
        PParabolic.intrinsicTime j.val ∧
      PParabolic.intrinsicTime j.val - (-5 * PParabolic.intrinsicTime j.val) =
        6 * PParabolic.intrinsicTime j.val
    obtain ⟨hradius, htime, hcompact, hsubset⟩ :=
      PParabolic.Equation.Internal.Sufficiency.intrinsic_compact_geometry T j.val q hq
    have htimepos := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j.val q hq).1
    have hscale : 1 < 8 * T.scale := by nlinarith [T.four_lt_scale]
    have hopen : IsOpen Q := by
      change IsOpen (PParabolic.euclideanBall (8 * T.scale * PParabolic.intrinsicRadius p j.val q hq) ×ˢ
        Set.Ioo (-5 * PParabolic.intrinsicTime j.val) (PParabolic.intrinsicTime j.val))
      exact (PParabolic.Analysis.isOpen_euclideanBall _).prod isOpen_Ioo
    refine ⟨hcompact.isClosed, hcompact.isBounded, hcompact, hopen, hsubset,
      hscale, ?_, ?_, ?_, hradius, htime, ha, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · nlinarith [htimepos]
    · nlinarith [htimepos]
    · nlinarith [htimepos]
    · exact (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j.val q hq).2.2
    · ring
  · intro q hqa
    exact PParabolic.Capacity.Internal.Sufficiency.capc_a_finite_cylinder_mass hn p hp T a ha j.val q hqa.1
  · change 0 ∈ A j.val ∪ {0} ∧ BddAbove (A j.val ∪ {0}) ∧
      0 ≤ ω j.val ∧ ω j.val ≤ a
    have hB : BddAbove (A j.val ∪ {0}) := by
      refine ⟨a, ?_⟩
      rintro x (hx | hx)
      · exact (hA j.val hx).2
      · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
    have hωnonneg : 0 ≤ ω j.val := by
      dsimp [ω, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a, A]
      exact le_csSup hB (Or.inr (Set.mem_singleton 0))
    have hωle : ω j.val ≤ a := by
      dsimp [ω, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a, A]
      apply csSup_le (s := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j.val ∪ {0})
        ⟨0, Or.inr (Set.mem_singleton 0)⟩
      intro x hx
      rcases hx with hx | hx
      · exact (hA j.val hx).2
      · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
    exact ⟨Or.inr (Set.mem_singleton 0), hB, hωnonneg, hωle⟩

theorem _root_.PParabolic.Capacity.Internal.Sufficiency.admissible_choice {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) :
    let A : ℕ → Set ℝ := fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j
    let ω : ℕ → ℝ := fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j
    (∀ j, 0 < ω j →
      ∃ q ∈ A j, ω j / 2 < q ∧ q ≤ ω j ∧ ω j ≤ a) ∧
    ∃ q : ℕ → ℝ,
      (∀ j, 0 < ω j →
        q j ∈ A j ∧ ω j / 2 < q j ∧ q j ≤ ω j ∧ ω j ≤ a) ∧
      (∀ j, ω j ≤ 0 → q j = 0) ∧
      (∀ j, 0 ≤ q j) ∧
      (∀ N : ℕ,
        (∑ j ∈ Finset.Icc 1 N, ω j) ≤
          2 * ∑ j ∈ Finset.Icc 1 N, q j) ∧
      (PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries ω →
        PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries q) := by
  classical
  let A : ℕ → Set ℝ := fun k => PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha k
  have hA : ∀ k, A k ⊆ Set.Ioc 0 a := by
    intro k q hq
    rcases hq with ⟨_hk, hqpos, hqa, _⟩
    exact ⟨hqpos, hqa⟩
  have hselection :=
    PParabolic.Analysis.Internal.Selection.admissible_increment_selection a ha A hA
  simpa only [A, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a, PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet] using hselection

end Wiener.Sufficiency
