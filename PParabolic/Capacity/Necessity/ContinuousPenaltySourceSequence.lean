/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Necessity.ContinuousPenaltySupremumSource
public import PParabolic.Capacity.Limits.ContinuousPotentialConvergence
public import PParabolic.Perron.Capacity.BoundedCanonicalBridge
import PParabolic.Supersolutions.ConstantFutureExtension
public section
noncomputable section
open Set MeasureTheory Filter Wiener
open Wiener.Evolution Wiener.Evolution.Penalty
open scoped Topology ENNReal

namespace Wiener.Necessity

private theorem pen1d_ae_cylinder_le_of_sections {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (v w : PParabolic.Space n × ℝ → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hw : AEStronglyMeasurable w (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v (x,t.val) ≤ w (x,t.val)) :
    ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), v z ≤ w z := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hvm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hv
  have hwm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hw
  have hprod := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => v (y.1,y.2.val)) (fun y => w (y.1,y.2.val)) hvm hwm hs
  rw [← hμ]
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp hprod

private theorem pen1d_ae_cylinder_eq_of_sections {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (v w : PParabolic.Space n × ℝ → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hw : AEStronglyMeasurable w (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => w (x,t.val)) :
    v =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b T)] w := by
  have hle := pen1d_ae_cylinder_le_of_sections D b T v w hv hw (by
    filter_upwards [hs] with t ht
    filter_upwards [ht] with x hx
    exact le_of_eq hx)
  have hge := pen1d_ae_cylinder_le_of_sections D b T w v hw hv (by
    filter_upwards [hs] with t ht
    filter_upwards [ht] with x hx
    exact le_of_eq hx.symm)
  filter_upwards [hle,hge] with z hz hz'
  exact le_antisymm hz hz'

private theorem pen1d_real_coe_sup_range {ι : Type*} [Nonempty ι] (f : ι → ℝ)
    (hb : BddAbove (range f)) :
    ((sSup (range f) : ℝ) : EReal) = ⨆ i, (f i : EReal) := by
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    obtain ⟨c, hc, hc'⟩ := EReal.exists_between_coe_real h
    have hcle : sSup (range f) ≤ c := by
      apply csSup_le (range_nonempty f)
      rintro y ⟨i,rfl⟩
      exact EReal.coe_le_coe_iff.mp ((le_iSup (fun i => (f i : EReal)) i).trans hc.le)
    exact (not_lt_of_ge hcle) (EReal.coe_lt_coe_iff.mp hc')
  · exact iSup_le fun i => EReal.coe_le_coe_iff.mpr (le_csSup hb ⟨i,rfl⟩)

private theorem pen1d_superparabolic_congr_on {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v w : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (he : EqOn v w U) :
    PParabolic.IsSuperparabolic p U w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he hy
  · intro z hz
    rw [← he hz]
    exact hv.2.1 z hz
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz,hfin⟩
    exact ⟨hz,(he hz ▸ hfin)⟩
  · intro a b s t hab hst hcl h hcont hpara hbd z hz
    rw [← he (hcl (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hcl h hcont hpara _ z hz
    intro y hy
    rw [he (hcl (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy))]
    exact hbd y hy

private theorem pen1d_raw_energy_congr_ae {n : ℕ} {p : PParabolic.Exponent}
    {Q : Set (PParabolic.Space n × ℝ)} {v u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q v G)
    (hvu : v =ᵐ[volume.restrict Q] u) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q u G := by
  refine ⟨h.1.congr hvu, h.2.1, ?_⟩
  intro D hD hDc a b hab hDQ
  have hC : PParabolic.spaceTimeCylinder D a b ⊆ Q := by
    intro z hz
    exact hDQ ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume.restrict Q := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_mono hC le_rfl
  have hAE : v =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] u :=
    hvu.filter_mono (ae_mono hmeasure)
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (h.2.2 D hD hDc a b hab hDQ)) hAE EventuallyEq.rfl)

/-- The raw representatives on the finite cylinder are identified almost
everywhere with continuous representatives on the continuation cylinder. For
each finite horizon, these agree almost everywhere with the original
`N = j+1` penalty paths. The obstacle determines the sequence and its weak
Riesz data. -/
private theorem continuous_penalty_source_sequence_raw_representatives
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpRange :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R : ℝ) (hR : 0 < R) (b c a : ℝ) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hKψ : p.val < 2 → ∃ Kψ : NNReal,
      ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t))) :
    let T := c + 1
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
      ∃ (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b)
      (u v : ℕ → PParabolic.Space n × ℝ → ℝ)
      (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (μQ : Measure Q) (νQ : ℕ → Measure Q),
      (∀ j T' (hT' : b < T'),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
          hpE hT' 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j T' hT')) ∧
      (∀ j, ContinuousOn (u j) Q) ∧
      (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
      (∀ j T' (hT' : b < T'),
        ContinuousOn (u j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T') ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T',
          (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T' hT') t : PParabolic.Space n → ℝ))) ∧
      (∀ j, v j =ᵐ[volume.restrict Q] u j) ∧
      (∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T (by dsimp [T]; linarith)) t : PParabolic.Space n → ℝ)) ∧
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b →
        0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b →
        Monotone (fun j => u j z)) ∧
      (∀ j, PParabolic.IsWeakSupersolutionWith p Q (v j) (G j)) ∧
      (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ z ∂volume.restrict Q) =
          ∫ z : Q, φ.val z.val ∂νQ j) ∧
      IsLocallyFiniteMeasure μQ ∧ Measure.Regular μQ ∧
      ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.IsWeakSupersolutionWith p Q
          (fun z => sSup (range (fun j => v j z))) H ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => sSup (range (fun j => v j z))) H φ z ∂volume.restrict Q) =
              ∫ z : Q, φ.val z.val ∂μQ) ∧
      ∃ U : PParabolic.Space n × ℝ → EReal,
        U = (fun z => ⨆ j : ℕ, (u j z : EReal)) ∧
        (∀ᵐ z ∂volume.restrict Q,
          (sSup (range (fun j => v j z)) : EReal) = U z) ∧
        LowerSemicontinuousOn U (PParabolic.Analysis.Comparison.continuationCylinder R b) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
          (0 : EReal) ≤ U z ∧ U z ≤ (a : EReal)) ∧
        PParabolic.IsSuperparabolic p (PParabolic.Analysis.Comparison.continuationCylinder R b) U ∧
        ∃ f : PParabolic.Space n × ℝ → ℝ,
          f = (fun z => sSup (range (fun j => u j z))) ∧
          (∀ z : PParabolic.Analysis.Comparison.continuationCylinder R b,
            PParabolic.essLiminf
              (PParabolic.Analysis.Comparison.continuationCylinder R b) f z = (f z.val : EReal)) ∧
          PParabolic.IsWeakSupersolution p Q f ∧
          IsLocallyFiniteMeasure μQ ∧ Measure.Regular μQ ∧
          (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q f G ∧
            ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f G φ) (volume.restrict Q) ∧
              (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f G φ z) =
                ∫ z : Q, φ.val z.val ∂μQ) ∧
          (∀ μ : Measure Q, IsLocallyFiniteMeasure μ → Measure.Regular μ →
            (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
              PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q f G ∧
              ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
                Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f G φ) (volume.restrict Q) ∧
                (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f G φ z) =
                  ∫ z : Q, φ.val z.val ∂μ) → μ = μQ) := by
  classical
  dsimp only
  let T : ℝ := c + 1
  have hT : b < T := by dsimp [T]; linarith
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  have hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    have hcritical : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 := by
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
      nlinarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
    exact hpRange.elim And.left (fun hp2 => hcritical.trans hp2)
  obtain ⟨hpSup, pathsSup, hsolSup, u, hglobalCont, _hweakSup, hbounds,
      hmono, hrep, U, hUeq, hUlsc, hUrange, hUsuper⟩ :=
    PParabolic.Capacity.Internal.Necessity.continuous_penalty_supremum_from_original_sequence_source hn p hpRange
      R hR b c a hbc ha ψ hψ hcψ hsψ hψbounds hKψ
  obtain ⟨_hpRaw, pathsRaw, _hsolRaw, _hcompatRaw,
      v, G, H, μQ, νQ, _μΩ, _νΩ, hraw, hshare, _hbound, _hmonoRaw,
      _hlimRaw, hlimitRaw, hμQloc, hμQreg, _hνQreg, hμQrep, hνQrep,
      _hνQsupport, _hμQsupport, _hμloc, _hμreg, _hνΩreg, _hμmap, _hνmap,
      _hpairAll, _hsourceΩ, _hlimitsAll, _hweakLimit⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.continuous_penalty_global_measure_convergence
      n hn p hpc R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds
  obtain ⟨hpBase, basePaths, _baseU, _hbaseSol, hbaseUnique, _hbaseCompat,
      _hbaseContinuous, _hbaseBounds, _hbaseZero, _hbaseOff, _hbaseOrder,
      _hbasePenalty⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.exists_necessity_positive_part_continuation
      n hn p hpc R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds
  have hpathEq (j : ℕ) : pathsSup j T hT = pathsRaw (j+1) T hT := by
    have hsolS := hsolSup j T hT
    have hsolR := _hsolRaw (j+1) T hT
    rw [show hpSup = hpBase from Subsingleton.elim _ _] at hsolS
    rw [show _hpRaw = hpBase from Subsingleton.elim _ _] at hsolR
    have hS : pathsSup j T hT = basePaths (j+1) T hT :=
      hbaseUnique (j+1) T hT (pathsSup j T hT) hsolS
    have hR' : pathsRaw (j+1) T hT = basePaths (j+1) T hT :=
      hbaseUnique (j+1) T hT (pathsRaw (j+1) T hT) hsolR
    exact hS.trans hR'.symm
  have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hQclosed : Q ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T := by
    intro z hz
    exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have humeas (j : ℕ) : AEStronglyMeasurable (u j) (volume.restrict Q) := by
    apply ((hrep j T hT).1.mono hQclosed).aestronglyMeasurable
    exact hQopen.measurableSet
  have hvmeas (j : ℕ) : AEStronglyMeasurable (v j) (volume.restrict Q) :=
    (hraw j).1.1
  have hsections (j : ℕ) :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          fun x => u j (x,t.val) := by
    have hrawPath := hshare j
    have hsourcePath := (hrep j T hT).2
    filter_upwards [hrawPath,hsourcePath] with t hV hU
    have hpaths :
        (PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsRaw (j+1) T hT) t : PParabolic.Space n → ℝ) =
        (PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsSup j T hT) t : PParabolic.Space n → ℝ) := by
      exact congrArg (fun P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T =>
        (PParabolic.FunctionSpaces.Evolution.HPath.interior P t : PParabolic.Space n → ℝ)) (hpathEq j).symm
    filter_upwards [hV,hU] with x hxV hxU
    calc
      v j (x,t.val) = PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsRaw (j+1) T hT) t x := hxV
      _ = PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsSup j T hT) t x := congrFun hpaths x
      _ = u j (x,t.val) := hxU.symm
  have hae (j : ℕ) : v j =ᵐ[volume.restrict Q] u j :=
    pen1d_ae_cylinder_eq_of_sections (PParabolic.euclideanBall R) b T (v j) (u j)
      (hvmeas j) (humeas j) (hsections j)
  have hcontQ (j : ℕ) : ContinuousOn (u j) Q :=
    (hrep j T hT).1.mono hQclosed
  have hQΩ : Q ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b := by
    intro z hz
    exact ⟨hz.1,hz.2.1⟩
  have hAEall : ∀ᵐ z ∂volume.restrict Q, ∀ j, v j z = u j z := by
    rw [ae_all_iff]
    exact hae
  have hsupEq : ∀ᵐ z ∂volume.restrict Q,
      (sSup (range (fun j => v j z)) : EReal) = U z := by
    filter_upwards [ae_restrict_mem hQopen.measurableSet,hAEall] with z hzQ hz
    have hterm (j : ℕ) : (v j z : EReal) = (u j z : EReal) :=
      congrArg (fun x : ℝ => (x : EReal)) (hz j)
    apply le_antisymm
    · apply sSup_le
      rintro y ⟨j,rfl⟩
      change (v j z : EReal) ≤ U z
      rw [hterm j,hUeq]
      exact le_iSup (fun i => (u i z : EReal)) j
    · rw [hUeq]
      apply iSup_le
      intro j
      exact le_sSup ⟨j,hterm j⟩
  refine ⟨hpSup, pathsSup, u, v, G, μQ, νQ, ?_, hcontQ, hglobalCont, hrep,
    hae, ?_, hbounds, hmono, hraw, hνQrep, hμQloc, hμQreg, H, hlimitRaw, hμQrep,
    U, hUeq, hsupEq, hUlsc, hUrange, hUsuper, ?_⟩
  · intro j T' hT'
    exact hsolSup j T' hT'
  · intro j
    exact (hrep j T hT).2
  · let f : PParabolic.Space n × ℝ → ℝ := fun z => sSup (range (fun j => u j z))
    have hfBound (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b) :
        BddAbove (range (fun j => u j z)) := by
      refine ⟨a, ?_⟩
      rintro y ⟨j,rfl⟩
      exact (hbounds j z hz).2
    have hfRange (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b) :
        0 ≤ f z ∧ f z ≤ a := by
      constructor
      · exact (hbounds 0 z hz).1 |>.trans (le_csSup (hfBound z hz) ⟨0,rfl⟩)
      · exact csSup_le (range_nonempty _) (by
          rintro y ⟨j,rfl⟩
          exact (hbounds j z hz).2)
    have hUeqf : EqOn U (fun z => (f z : EReal))
        (PParabolic.Analysis.Comparison.continuationCylinder R b) := by
      intro z hz
      rw [hUeq]
      exact (pen1d_real_coe_sup_range (fun j => u j z) (hfBound z hz)).symm
    have hsuperF : PParabolic.IsSuperparabolic p
        (PParabolic.Analysis.Comparison.continuationCylinder R b) (fun z => (f z : EReal)) :=
      pen1d_superparabolic_congr_on hUsuper hUeqf
    have hfbdd : ∃ M : ℝ, ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, |f z| ≤ M := by
      refine ⟨a, ?_⟩
      intro z hz
      rw [abs_of_nonneg (hfRange z hz).1]
      exact (hfRange z hz).2
    have hΩopen : IsOpen (PParabolic.Analysis.Comparison.continuationCylinder R b) :=
      (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioi
    obtain ⟨_hweakΩ, hcanonical⟩ :=
      (PParabolic.Perron.Internal.Comparison.bounded_canonical_bridge_source hn p hpRange
        (PParabolic.Analysis.Comparison.continuationCylinder R b) hΩopen).1 f hsuperF hfbdd
    let W : PParabolic.Space n × ℝ → ℝ := fun z => sSup (range (fun j => v j z))
    have hAll : ∀ᵐ z ∂volume.restrict Q, ∀ j, v j z = u j z := by
      rw [ae_all_iff]
      exact hae
    have hWf : W =ᵐ[volume.restrict Q] f := by
      filter_upwards [hAll] with z hz
      have hrange : range (fun j => v j z) = range (fun j => u j z) := by
        ext y
        constructor
        · rintro ⟨j,rfl⟩
          exact ⟨j,(hz j).symm⟩
        · rintro ⟨j,rfl⟩
          exact ⟨j,hz j⟩
      exact congrArg sSup hrange
    have hweakW : PParabolic.IsWeakSupersolution p Q W :=
      (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hlimitRaw))
    have hweakF : PParabolic.IsWeakSupersolution p Q f :=
      PParabolic.IsWeakSupersolution.congr_ae_open p Q hQopen W f hweakW hWf
    have hEnergyF := pen1d_raw_energy_congr_ae hlimitRaw.1 hWf
    have hμQSpec : IsLocallyFiniteMeasure μQ ∧ Measure.Regular μQ ∧
        ∃ J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q f J ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f J φ) (volume.restrict Q) ∧
            (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f J φ z) =
              ∫ z : Q, φ.val z.val ∂μQ := by
      refine ⟨hμQloc,hμQreg,H,hEnergyF.coherent,?_⟩
      intro φ
      refine ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.integrable_weakIntegrand
        hQopen hEnergyF φ,?_⟩
      have hAE : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f H φ =ᵐ[volume.restrict Q]
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p W H φ := by
        filter_upwards [hWf] with z hz
        simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz.symm]
      calc
        (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f H φ z) =
            ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p W H φ z := integral_congr_ae hAE
        _ = ∫ z : Q, φ.val z.val ∂μQ := hμQrep φ
    obtain ⟨ρ,_hρ,hρunique⟩ :=
      PParabolic.existsUnique_rieszMeasure p Q hQopen f hweakF
    have hμQeq : μQ = ρ := hρunique μQ hμQSpec
    refine ⟨f,rfl,hcanonical,hweakF,hμQloc,hμQreg,
      ⟨H,hEnergyF.coherent,?_⟩,?_⟩
    · intro φ
      refine ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.integrable_weakIntegrand
        hQopen hEnergyF φ,?_⟩
      have hAE : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f H φ =ᵐ[volume.restrict Q]
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p W H φ := by
        filter_upwards [hWf] with z hz
        simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz.symm]
      calc
        (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f H φ z) =
            ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p W H φ z := integral_congr_ae hAE
        _ = ∫ z : Q, φ.val z.val ∂μQ := hμQrep φ
    · intro μ hμloc' hμreg' hμrep'
      have hμeq : μ = ρ := hρunique μ ⟨hμloc',hμreg',hμrep'⟩
      exact hμeq.trans hμQeq.symm

end Wiener.Necessity
end
