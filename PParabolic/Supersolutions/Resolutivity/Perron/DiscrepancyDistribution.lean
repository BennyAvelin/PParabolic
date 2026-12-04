/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.PerronLegacy.DiscrepancyCutoff
public import PParabolic.Supersolutions.Resolutivity.Perron.WeakComparisonInput
public import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison
import PParabolic.Supersolutions.TimeTopology.EarliestPerturbedCover
public import PParabolic.Supersolutions.LocalEnergy.Weak.CanonicalSource
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Perron
end Wiener.Resolutivity.Perron

public section
noncomputable section

namespace Wiener.Resolutivity.Perron
open Set MeasureTheory Filter Wiener LocalEnergy.Weak Comparison
open scoped Topology ENNReal ContDiff

private theorem exists_compact_support_finite_ball_neighborhood {n : ℕ}
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (K : Set (PParabolic.Space n)) (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ z ∈ K, Metric.ball z ε ⊆ D) ∧
      ∃ N : ℕ, ∃ x : Fin N → PParabolic.Space n, ∃ r : Fin N → ℝ,
        IsOpen (Set.iUnion (fun j : Fin N => Metric.ball (x j) (r j))) ∧
        IsCompact (closure (Set.iUnion (fun j : Fin N => Metric.ball (x j) (r j)))) ∧
        closure (Set.iUnion (fun j : Fin N => Metric.ball (x j) (r j))) ⊆ D ∧
        K ⊆ Set.iUnion (fun j : Fin N => Metric.ball (x j) (r j)) ∧
        (∀ j, 0 < r j ∧ closure (Metric.ball (x j) (r j)) ⊆ D) := by
  classical
  by_cases hne : K.Nonempty
  · obtain ⟨W, hW, hKW, hWD, hWcompact⟩ :=
      exists_open_between_and_isCompact_closure hK hD hKD
    obtain ⟨N, x, r₀, hN, hr₀, hcover, hbuffer⟩ :=
      PParabolic.Supersolutions.Internal.Comparison.exists_buffered_finite_ball_cover K W hK hne hW hKW
    let r : Fin N → ℝ := fun j => r₀ j / 2
    let V : Set (PParabolic.Space n) := Set.iUnion (fun j : Fin N => Metric.ball (x j) (r j))
    have hVopen : IsOpen V := by
      dsimp only [V]
      exact isOpen_iUnion fun j => Metric.isOpen_ball
    have hVsubsetW : V ⊆ W := by
      intro y hy
      change y ∈ Set.iUnion (fun j : Fin N => Metric.ball (x j) (r j)) at hy
      obtain ⟨j, hy⟩ := Set.mem_iUnion.mp hy
      apply hbuffer j
      apply Metric.mem_closedBall.mpr
      have hy' := Metric.mem_ball.mp hy
      dsimp only [r] at hy'
      change dist y (x j) ≤ 2*r₀ j
      linarith only [hy', hr₀ j]
    have hVclosureW : closure V ⊆ closure W :=
      closure_minimal (hVsubsetW.trans subset_closure) isClosed_closure
    have hVcompact : IsCompact (closure V) :=
      hWcompact.of_isClosed_subset isClosed_closure hVclosureW
    have hVD : closure V ⊆ D := hVclosureW.trans hWD
    have hKV : K ⊆ V := by
      intro z hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover hz)
      refine mem_iUnion.mpr ⟨j, ?_⟩
      simpa only [r] using hj
    have hUniv : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, hj₀, hmin⟩ :=
      Finset.exists_min_image Finset.univ r₀ hUniv
    let ε : ℝ := r₀ j₀ / 4
    have hε : 0 < ε := by dsimp [ε]; exact div_pos (hr₀ j₀) (by norm_num)
    have hmargin : ∀ z ∈ K, Metric.ball z ε ⊆ D := by
      intro z hz y hy
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover hz)
      have hjball : dist z (x j) < r₀ j / 2 := by
        simpa only [Metric.mem_ball] using hj
      have hεj : ε ≤ r₀ j / 4 := by
        change r₀ j₀ / 4 ≤ r₀ j / 4
        exact div_le_div_of_nonneg_right
          (hmin j (Finset.mem_univ j)) (by norm_num)
      have hyclose : y ∈ Metric.closedBall (x j) (2*r₀ j) := by
        apply Metric.mem_closedBall.mpr
        have hy' : dist y z < ε := by
          simpa only [Metric.mem_ball] using hy
        have hdist : dist y (x j) < 2*r₀ j := calc
          dist y (x j) ≤ dist y z + dist z (x j) := dist_triangle _ _ _
          _ < ε + r₀ j / 2 := add_lt_add hy' hjball
          _ ≤ r₀ j / 4 + r₀ j / 2 := add_le_add hεj le_rfl
          _ < 2 * r₀ j := by nlinarith [hr₀ j]
        exact hdist.le
      exact hWD (subset_closure (hbuffer j hyclose))
    refine ⟨ε, hε, hmargin, N, x, r, hVopen, hVcompact, hVD, hKV, ?_⟩
    intro j
    constructor
    · exact div_pos (hr₀ j) (by norm_num)
    · have hballW : Metric.ball (x j) (r j) ⊆ W := by
        intro y hy
        have hy' := Metric.mem_ball.mp hy
        dsimp only [r] at hy'
        apply hbuffer j
        apply Metric.mem_closedBall.mpr
        nlinarith only [hy', hr₀ j]
      have hcl : closure (Metric.ball (x j) (r j)) ⊆ closure W :=
        closure_minimal (hballW.trans subset_closure) isClosed_closure
      exact hcl.trans hWD

  · refine ⟨1, by norm_num, ?_, 0, Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      exact (hne ⟨z,hz⟩).elim
    · simp
    · simp
    · simp
    · intro z hz
      exact (hne ⟨z,hz⟩).elim
    · intro j
      exact Fin.elim0 j


/-- Assuming `hu` and `hv` are the weak super- and subsolution conditions,
`hAE` identifies `w` with `u` almost everywhere, `_hbd` gives the boundary
comparison, and the stated cutoff hypotheses hold (including `hone` and
`hbottom`), the truncated
discrepancy has an integrable time profile, vanishes on the initial collar, and
satisfies the shifted-cap distribution inequality. -/
theorem _root_.PParabolic.Supersolutions.Internal.Resolutivity.Perron.perron_discrepancy_distribution {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u) (w : PParabolic.Space n × ℝ → EReal)
    (_hw : LowerSemicontinuousOn w U)
    (hAE : ∀ᵐ y ∂volume.restrict U, w y = (u y:EReal))
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (a b : ℝ) (hab : a < b) (hCU : closure D ×ˢ Icc a b ⊆ U)
    (v : PParabolic.Space n × ℝ → ℝ) (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) v)
    (_hbd : ∀ y ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
      (v y:EReal) ≤ w y) (δ : ℝ) (_hδ : 0 < δ)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ D)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hone : ∀ y ∈ closure D ×ˢ Icc a b,
      (δ:EReal) ≤ (v y:EReal)-w y → χ =ᶠ[𝓝 y.1] (fun _ => 1))
    (s : ℝ) (_has : a < s) (_hsb : s < b)
    (hbottom : ∀ y ∈ closure D ×ˢ Icc a s,
      y ∉ ((closure D ×ˢ Icc a b) ∩ {z | (δ:EReal) ≤ (v z:EReal)-w z})) :
    let F : ℝ → ℝ := fun t =>
      ∫ x, χ x*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v (x,t)-u (x,t)-δ) ∂PParabolic.FunctionSpaces.spatialMeasure D
    PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D a b) u ∧
      Integrable u (volume.restrict (PParabolic.spaceTimeCylinder D a b)) ∧
      Integrable v (volume.restrict (PParabolic.spaceTimeCylinder D a b)) ∧
      (∀ r, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 r = (∫ t in (0:ℝ)..r, min 1 (max t 0)) ∧
        0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 r ∧ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 r ≤ |r|) ∧
      Integrable F (volume.restrict (Ioo a b)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), t < s → F t = 0) ∧
      (∃ ε : ℝ, 0 < ε ∧
        ∀ x ∈ tsupport χ, Metric.ball x ε ⊆ D) ∧
      (∀ (ρ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ρ → HasCompactSupport ρ →
        tsupport ρ ⊆ Ioo a b → (∀ t, 0 ≤ ρ t ∧ ρ t ≤ 1) →
        let η : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest χ ρ
        ∃ V : Set (PParabolic.Space n), IsOpen V ∧ IsCompact (closure V) ∧ closure V ⊆ D ∧
          tsupport χ ⊆ V ∧
          ∃ N : ℕ, ∃ centers : Fin N → PParabolic.Space n, ∃ radii : Fin N → ℝ,
            V = Set.iUnion (fun j : Fin N => Metric.ball (centers j) (radii j)) ∧
            (∀ j, 0 < radii j ∧ closure (Metric.ball (centers j) (radii j)) ⊆ D) ∧
          ∃ α c β : ℝ, a < α ∧ α < c ∧ c < β ∧ β < b ∧
            tsupport ρ ⊆ Ioo α c ∧
            closure V ×ˢ Icc α β ⊆ PParabolic.spaceTimeCylinder D a b ∧
            tsupport η ⊆ PParabolic.spaceTimeCylinder V α c ∧
            ∃ Gv Gu : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
              PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a b) (fun y => v y-δ) Gv ∧
              PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a b) u Gu ∧
              Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v y-u y-δ)*
                PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V α β) ∧
              Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart 1 (v y-u y-δ)*
                inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y))
                (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V α β) ∧
              (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V α β, v y-u y-δ ≤ 0 →
                PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart 1 (v y-u y-δ) = 0) ∧
              (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V α β, 0 < v y-u y-δ →
                (y ∈ (closure D ×ˢ Icc a b) ∩
                    {z | (δ:EReal) ≤ (v z:EReal)-w z} ∧
                  PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1 = 0)) ∧
              (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V α β,
                PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart 1 (v y-u y-δ)*
                  inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) = 0) ∧
              (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart 1 (v y-u y-δ)*
                inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V α β) = 0 ∧
              -(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v y-u y-δ)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y
                  ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V α β) +
                (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart 1 (v y-u y-δ)*
                  inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
                  ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V α β) ≤ 0 ∧
              -(∫ t in Ioo a b, F t*deriv ρ t) ≤ 0) := by
  let F : ℝ → ℝ := fun t =>
    ∫ x, χ x*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v (x,t)-u (x,t)-δ) ∂PParabolic.FunctionSpaces.spatialMeasure D
  have hQ : IsOpen (PParabolic.spaceTimeCylinder D a b) := ho.prod isOpen_Ioo
  have hQC : PParabolic.spaceTimeCylinder D a b ⊆ closure D ×ˢ Icc a b := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨subset_closure hx,ht.1.le,ht.2.le⟩
  have hQU : PParabolic.spaceTimeCylinder D a b ⊆ U := hQC.trans hCU
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = volume.restrict (PParabolic.spaceTimeCylinder D a b) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rfl
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  obtain ⟨Gu,hGu,_hsign⟩ := hu.2
  have hRaw := PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy hu.1.1 hGu
  have huI : Integrable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    (hRaw.2.2 D ho hb.isCompact_closure a b hab hCU).value_memLp.integrable p.q_one_lt.le
  have hvI : Integrable v (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    rw [hμ]
    exact (ContinuousOn.integrableOn_compact (hb.isCompact_closure.prod isCompact_Icc) hvC).mono_set hQC
  have hEi : Integrable (fun z => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v z-u z-δ))
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    have hh := PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_cappedPositiveEnergy_of_integrable (huI.sub hvI) (-δ) 1 zero_le_one
    convert hh using 1
    funext z
    congr 1
    change v z-u z-δ = -δ-(u z-v z)
    ring
  let f : PParabolic.Space n × ℝ → ℝ := fun z => χ z.1*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v z-u z-δ)
  have hfi : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := hEi.bdd_mul
    ((hχ.continuous.comp continuous_fst).aestronglyMeasurable)
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hχ01 z.1).1]
      exact (hχ01 z.1).2)
  have hFi : Integrable F (volume.restrict (Ioo a b)) := hfi.integral_prod_right
  have hAEQ : ∀ᵐ y ∂volume.restrict (PParabolic.spaceTimeCylinder D a b), w y = (u y:EReal) :=
    hAE.filter_mono (ae_mono (Measure.restrict_mono hQU le_rfl))
  have hAEμ : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, w y = (u y:EReal) := by
    rw [hμ]
    exact hAEQ
  have huQ := PParabolic.IsWeakSupersolution.restrict_open p U (PParabolic.spaceTimeCylinder D a b)
    hU hQ hQU u hu
  have hF0 : ∀ᵐ t ∂volume.restrict (Ioo a b), t < s → F t = 0 := by
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hAEμ,
      ae_restrict_mem measurableSet_Ioo] with t ht htI
    intro hts
    apply integral_eq_zero_of_ae
    filter_upwards [ht,ae_restrict_mem ho.measurableSet] with x hxEq hx
    have hy : (x,t) ∈ closure D ×ˢ Icc a s :=
      ⟨subset_closure hx,htI.1.le,hts.le⟩
    have hnot := hbottom (x,t) hy
    have hlow : v (x,t)-u (x,t)-δ ≤ 0 := by
      have hnotK : ¬ (δ:EReal) ≤ (v (x,t):EReal)-w (x,t) := by
        intro hh
        exact hnot ⟨⟨subset_closure hx,htI.1.le,htI.2.le⟩,hh⟩
      rw [hxEq,← EReal.coe_sub,EReal.coe_le_coe_iff] at hnotK
      linarith
    change χ x*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v (x,t)-u (x,t)-δ) = 0
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_zero_of_nonpos zero_le_one hlow,mul_zero]
  obtain ⟨εχ,hεχ,hmarginχ,Nχ,xχ,rχ,hVχ,hcVχ,hVDχ,hχVχ,hballχ⟩ :=
    Wiener.Resolutivity.Perron.exists_compact_support_finite_ball_neighborhood D ho (tsupport χ) hcχ.isCompact hsχ
  let Vχ : Set (PParabolic.Space n) := Set.iUnion (fun j : Fin Nχ => Metric.ball (xχ j) (rχ j))
  refine ⟨huQ,?_,?_,?_,hFi,?_,?_,?_⟩
  · rw [← hμ]
    exact huI
  · rw [← hμ]
    exact hvI
  · intro r
    refine ⟨rfl,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg zero_le_one r,?_⟩
    calc
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 r ≤ max r 0 := by
        simpa only [one_mul] using PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_le_linear zero_le_one r
      _ ≤ |r| := max_le (le_abs_self r) (abs_nonneg r)
  · exact hF0
  · exact ⟨εχ,hεχ,hmarginχ⟩
  · intro ρ hρ hcρ hsρ hρ01
    let η : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest χ ρ
    have hη := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hχ hρ
    have hcη := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hcχ hcρ
    have hη01 (y : PParabolic.Space n × ℝ) : 0 ≤ η y ∧ η y ≤ 1 :=
      ⟨mul_nonneg (hχ01 y.1).1 (hρ01 y.2).1,
        (mul_le_of_le_one_right (hχ01 y.1).1 (hρ01 y.2).2).trans (hχ01 y.1).2⟩
    let Kρ : Set (PParabolic.Space n × ℝ) := {0} ×ˢ tsupport ρ
    have hKρcompact : IsCompact Kρ := isCompact_singleton.prod hcρ.isCompact
    have hKρsource : Kρ ⊆ PParabolic.spaceTimeCylinder (univ : Set (PParabolic.Space n)) a b := by
      rintro ⟨x,t⟩ ⟨hx,htr⟩
      exact ⟨Set.mem_univ x, (hsρ htr).1, (hsρ htr).2⟩
    obtain ⟨_Wt,_hWt,_hcWt,_hWtD,α,c,haα,hαc,hcb,hKρtime⟩ :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.exists_enclosing_subcylinder (D := (univ : Set (PParabolic.Space n))) isOpen_univ hab
        hKρcompact hKρsource
    have hρac : tsupport ρ ⊆ Ioo α c := by
      intro t ht
      have hpair := hKρtime (show (0,t) ∈ Kρ from ⟨by simp, ht⟩)
      exact hpair.2
    have hsV : tsupport η ⊆ PParabolic.spaceTimeCylinder Vχ α c := by
      intro y hy
      exact ⟨hχVχ (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest hy).1,
        hρac (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest hy).2⟩
    let β := (c+b)/2
    have hcβ : c < β := by dsimp only [β]; linarith only [hcb]
    have hβb : β < b := by dsimp only [β]; linarith only [hcb]
    have hαβ : α < β := hαc.trans hcβ
    have hQloc : closure Vχ ×ˢ Icc α β ⊆ PParabolic.spaceTimeCylinder D a b := by
      rintro y ⟨hyV,hyt⟩
      exact ⟨hVDχ hyV,haα.trans_le hyt.1,hyt.2.trans_lt hβb⟩
    obtain ⟨Gv,Gu,hGv,hGu,hFiη,hSiη,hres⟩ :=
      PParabolic.Supersolutions.Internal.Comparison.two_source_shifted_positive_cap_distribution p hv huQ Vχ hVχ hcVχ
        α β hαβ hQloc δ 1 zero_lt_one c hcβ η (hη.of_le (by norm_num))
        hcη hsV hη01
    have hμV : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Vχ α β =
        volume.restrict (PParabolic.spaceTimeCylinder Vχ α β) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      rfl
    have hsmall : PParabolic.spaceTimeCylinder Vχ α β ⊆ PParabolic.spaceTimeCylinder D a b := fun y hy =>
      hQloc ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
    have hAEV : ∀ᵐ y ∂volume.restrict (PParabolic.spaceTimeCylinder Vχ α β),
        w y = (u y:EReal) :=
      hAEQ.filter_mono (ae_mono (Measure.restrict_mono hsmall le_rfl))
    have hcaseLow : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Vχ α β,
        v y-u y-δ ≤ 0 → PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart 1 (v y-u y-δ) = 0 := by
      rw [hμV]
      filter_upwards [ae_restrict_mem (hVχ.measurableSet.prod measurableSet_Ioo)] with y hy
      intro hlow
      simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart, max_eq_right (show v y-u y-δ ≤ 0 from hlow),
        min_eq_right zero_le_one]
    have hcaseHigh : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Vχ α β,
        0 < v y-u y-δ →
          (y ∈ (closure D ×ˢ Icc a b) ∩
              {z | (δ:EReal) ≤ (v z:EReal)-w z} ∧
            PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1 = 0) := by
      rw [hμV]
      filter_upwards [ae_restrict_mem (hVχ.measurableSet.prod measurableSet_Ioo),hAEV]
        with y hy hyEq
      intro hhigh
      have hyC : y ∈ closure D ×ˢ Icc a b :=
        ⟨subset_closure (hVDχ (subset_closure hy.1)),
          haα.le.trans hy.2.1.le,hy.2.2.le.trans hβb.le⟩
      have hhighE : (δ:EReal) ≤ (v y:EReal)-w y := by
        rw [hyEq,← EReal.coe_sub]
        exact EReal.coe_le_coe_iff.mpr (by linarith)
      have hgrad : PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1 = 0 := by
        have hnear := hone y hyC hhighE
        apply PiLp.ext
        intro i
        change fderiv ℝ χ y.1 (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
        rw [hnear.fderiv_eq,fderiv_const_apply]
        rfl
      exact ⟨⟨hyC,hhighE⟩,hgrad⟩
    have haeSzero : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Vχ α β,
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart 1 (v y-u y-δ)*
          inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) = 0 := by
      rw [hμV]
      filter_upwards [ae_restrict_mem (hVχ.measurableSet.prod measurableSet_Ioo),hAEV]
        with y hy hyEq
      have hyC : y ∈ closure D ×ˢ Icc a b :=
        ⟨subset_closure (hVDχ (subset_closure hy.1)),
          haα.le.trans hy.2.1.le,hy.2.2.le.trans hβb.le⟩
      have hzero (F : PParabolic.HilbertVec n) :
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart 1 (v y-u y-δ)*
            inner ℝ F (PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1) = 0 := by
        by_cases hhigh : δ ≤ v y-u y
        · have hhighE : (δ:EReal) ≤ (v y:EReal)-w y := by
            rw [hyEq,← EReal.coe_sub]
            exact EReal.coe_le_coe_iff.mpr hhigh
          have hgrad : PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1 = 0 := by
            apply PiLp.ext
            intro i
            change fderiv ℝ χ y.1 (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
            rw [(hone y hyC hhighE).fderiv_eq,fderiv_const_apply]
            rfl
          rw [hgrad,inner_zero_right,mul_zero]
        · rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,max_eq_right (by linarith only [lt_of_not_ge hhigh]),
            min_eq_right zero_le_one,zero_mul]
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient hχ hρ,inner_smul_right]
      calc
        _ = ρ y.2*(PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart 1 (v y-u y-δ)*
          inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y))
            (PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1)) := by ring
        _ = 0 := by rw [hzero,mul_zero]
    have hSzero :
        (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart 1 (v y-u y-δ)*
          inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Vχ α β) = 0 := integral_eq_zero_of_ae haeSzero
    let G : PParabolic.Space n × ℝ → ℝ := fun y =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v y-u y-δ)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y
    have hsG : Function.support G ⊆ PParabolic.spaceTimeCylinder Vχ α β := by
      intro y hy
      have hdt : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ≠ 0 := fun hz => hy (by
        dsimp only [G]
        rw [hz, mul_zero])
      have hys := hsV (tsupport_fderiv_apply_subset (f := η) ℝ (0,1)
        (subset_tsupport _ hdt))
      exact ⟨hys.1,hys.2.1,hys.2.2.trans hcβ⟩
    have hGglobal : Integrable G (volume : Measure (PParabolic.Space n × ℝ)) := by
      apply (integrableOn_iff_integrable_of_support_subset
        (μ := (volume : Measure (PParabolic.Space n × ℝ))) hsG).mp
      simpa only [G,IntegrableOn,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,PParabolic.spaceTimeCylinder,Measure.prod_restrict,
        ← Measure.volume_eq_prod] using hFiη
    have hμD : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b =
        (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      rfl
    have hμV : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Vχ α β =
        (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder Vχ α β) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      rfl
    have hGV : (∫ y, G y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Vχ α β) = ∫ y, G y := by
      rw [hμV]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      by_contra hn
      exact hy (hsG hn)
    have hGD : (∫ y, G y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) = ∫ y, G y := by
      rw [hμD]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      by_contra hn
      have h := hsG hn
      exact hy (hQloc ⟨subset_closure h.1,h.2.1.le,h.2.2.le⟩)
    have hGint : Integrable G (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
      rw [hμD]
      exact hGglobal.mono_measure (Measure.restrict_le_self (s := PParabolic.spaceTimeCylinder D a b))
    have htime : (∫ y, G y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) =
        ∫ t in Ioo a b, F t*deriv ρ t := by
      change (∫ y, G y ∂(volume.restrict D).prod (volume.restrict (Ioo a b))) = _
      rw [integral_prod_symm _ hGint]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        calc
          (∫ x, G (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
              ∫ x, (χ x*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v (x,t)-u (x,t)-δ))*deriv ρ t
                ∂PParabolic.FunctionSpaces.spatialMeasure D := by
            apply integral_congr_ae
            exact Eventually.of_forall fun x => by
              dsimp only [G,F]
              rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative hχ hρ]
              ring
          _ = (∫ x, χ x*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v (x,t)-u (x,t)-δ)
                ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv ρ t := by
            rw [integral_mul_const]
          _ = F t*deriv ρ t := rfl
    have hfinal : -(∫ t in Ioo a b, F t*deriv ρ t) ≤ 0 := by
      change -(∫ y, G y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Vχ α β) +
        (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart 1 (v y-u y-δ)*
          inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Vχ α β) ≤ 0 at hres
      rw [hSzero,add_zero] at hres
      rw [hGV,← hGD,htime] at hres
      exact hres
    refine ⟨Vχ,hVχ,hcVχ,hVDχ,hχVχ,Nχ,xχ,rχ,rfl,hballχ,
      α,c,β,haα,hαc,hcβ,hβb,hρac,hQloc,hsV,
      Gv,Gu,hGv,hGu,hFiη,hSiη,hcaseLow,hcaseHigh,haeSzero,hSzero,?_,?_⟩
    · simpa only [η] using hres
    · exact hfinal
end Wiener.Resolutivity.Perron
end
