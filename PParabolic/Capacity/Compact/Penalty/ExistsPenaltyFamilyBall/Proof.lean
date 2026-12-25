/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Capacity.Necessity.ContinuousPenalization
public import PParabolic.Obstacle.Penalty.NecessityUniformSourceEnergy
public import PParabolic.Capacity.CompactCapacityHeightConsistency
public import PParabolic.Capacity.API.ParabolicCapacity
public import PParabolic.Capacity.API.PenaltyReductionConvergence
public import PParabolic.Equation.API.CauchyDirichletSolution
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Analysis.Measure.Exhaustion
public import PParabolic.Analysis.TestFunctions.CommonCompactMassLimit
public import PParabolic.Analysis.TestFunctions.DensityUniqueness
public import PParabolic.Analysis.TestFunctions.SmoothFunctionalMeasure
public import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
public import PParabolic.Equation.Weak.Trace.HorizonEnergy
public import PParabolic.Capacity.Compact.Penalty.ExistsPenaltyFamilyBall.Admissibility
public import PParabolic.Capacity.Compact.Penalty.ExistsPenaltyFamilyBall.HorizonEnergy
import PParabolic.Capacity.Compact.Penalty.ExistsPenaltyFamilyBall.LimitIdentification
public import PParabolic.Capacity.Compact.Penalty.ExistsPenaltyFamilyBall.SourceMeasures
public import PParabolic.Capacity.Compact.Penalty.ExistsPenaltyFamilyBall.ZeroHeight
import PParabolic.Obstacle.Penalty.ClippedLiteralEquivalence
public import PParabolic.Regularity.Moser.Cutoff.Measures

@[expose] public section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
noncomputable section

namespace PParabolic.Internal.TierA

private theorem provider_ae_cylinder_eq_of_sections {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ)
    (v w : PParabolic.Space n × ℝ → ℝ)
    (hv : AEStronglyMeasurable v
      (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hw : AEStronglyMeasurable w
      (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => w (x,t.val))) :
    v =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b T)] w := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hvm : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        v (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
      (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hv
  have hwm : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        w (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
      (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hw
  have hle := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections
    (PParabolic.FunctionSpaces.spatialMeasure D)
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => v (y.1,y.2.val)) (fun y => w (y.1,y.2.val)) hvm hwm
    (hs.mono fun _ h => h.mono fun _ hx => hx.le)
  have hge := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections
    (PParabolic.FunctionSpaces.spatialMeasure D)
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => w (y.1,y.2.val)) (fun y => v (y.1,y.2.val)) hwm hvm
    (hs.mono fun _ h => h.mono fun _ hx => hx.ge)
  rw [← hμ]
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp (by
    filter_upwards [hle,hge] with y hy hy'
    exact le_antisymm hy hy')

private theorem provider_continuous_eq_of_ae_on_open {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (f g : PParabolic.Space n × ℝ → ℝ)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hfg : f =ᵐ[volume.restrict U] g) : ∀ z ∈ U, f z = g z := by
  intro z hz
  by_contra hne
  have hgap : 0 < |f z-g z| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let A : Set (PParabolic.Space n × ℝ) := U ∩ {y | f y ≠ g y}
  have hAopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hfy := hf.continuousAt (hU.mem_nhds hy.1)
    have hgy := hg.continuousAt (hU.mem_nhds hy.1)
    have hdiffy := hfy.sub hgy
    have hneN : {w | f w - g w ≠ 0} ∈ 𝓝 y :=
      hdiffy.preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr hy.2))
    have hneN' : {w | f w ≠ g w} ∈ 𝓝 y := by
      simpa only [sub_ne_zero] using hneN
    exact Filter.inter_mem (hU.mem_nhds hy.1) hneN'
  have hApos : 0 < volume A := hAopen.measure_pos volume ⟨z, hz, hne⟩
  have hzero : volume.restrict U {y | f y ≠ g y} = 0 := by
    have haeBad : ∀ᵐ y ∂volume.restrict U, y ∉ {y | f y ≠ g y} := by
      filter_upwards [hfg] with y hy hne'
      exact hne' hy
    exact measure_eq_zero_iff_ae_notMem.mpr haeBad
  have hle : A ⊆ {y | f y ≠ g y} := by
    intro y hy
    exact hy.2
  have hAzero : volume.restrict U A = 0 :=
    measure_mono_null hle hzero
  have hAeq : volume.restrict U A = volume A := by
    change volume.restrict U (U ∩ {y | f y ≠ g y}) = volume (U ∩ {y | f y ≠ g y})
    exact Measure.restrict_eq_self (μ := (volume : Measure (PParabolic.Space n × ℝ)))
      inter_subset_left
  rw [hAeq] at hAzero
  exact (ne_of_gt hApos) hAzero

private theorem provider_zero_strip {n : ℕ} (R b c : ℝ)
    (ψ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hcont : ∀ j, ContinuousOn (u j)
      (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (paths : ℕ → (T : ℝ) → (hT : b < T) →
      PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hpathValue : ∀ j T (hT : b < T),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u j (x,t.val)) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t :
            PParabolic.Space n → ℝ))
    (hzero : ∀ j T (hT : b < T)
      (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
      (∀ x s, s ∈ Icc b t.val → ψ (x,s) = 0) → paths j T hT t = 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ j (z : PParabolic.Analysis.Comparison.continuationCylinder R b),
        z.val.2 < b + δ → u j z.val = 0 := by
  classical
  let S : Set ℝ := Prod.snd '' tsupport ψ
  have hScompact : IsCompact S := hcψ.isCompact.image continuous_snd
  have hψbefore : ∃ t₀ : ℝ, b < t₀ ∧ ∀ z, z.2 < t₀ → ψ z = 0 := by
    by_cases hSne : S.Nonempty
    · obtain ⟨t₀,ht₀,hmin⟩ := hScompact.exists_isMinOn hSne continuous_id.continuousOn
      have hbt₀ : b < t₀ := by
        obtain ⟨z,hz,rfl⟩ := ht₀
        exact (hsψ hz).2.1
      refine ⟨t₀,hbt₀,?_⟩
      intro z hzt
      by_contra hne
      have hzsupport : z ∈ Function.support ψ := by
        change ψ z ≠ 0
        exact hne
      have hztSupport : z ∈ tsupport ψ := subset_tsupport ψ hzsupport
      have hzS : z.2 ∈ S := ⟨z,hztSupport,rfl⟩
      have hle := hmin hzS
      change t₀ ≤ z.2 at hle
      linarith
    · refine ⟨b+1, by linarith, ?_⟩
      intro z _
      by_contra hne
      have hzsupport : z ∈ Function.support ψ := by
        change ψ z ≠ 0
        exact hne
      exact hSne ⟨z.2,z,subset_tsupport ψ hzsupport,rfl⟩
  obtain ⟨t₀,hbt₀,hψbefore⟩ := hψbefore
  let δ := t₀ - b
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let Q : Set (PParabolic.Space n × ℝ) :=
    PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t₀
  have hQopen : IsOpen Q :=
    (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hbt₀' : b < t₀ := hbt₀
  have hsections (j : ℕ) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t₀,
      (fun x => u j (x,t.val)) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (fun _ => 0) := by
    filter_upwards [hpathValue j t₀ hbt₀'] with t hu
    have hpath0 := hzero j t₀ hbt₀'
      (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) (by
      intro x s hs
      have hst : s < t₀ := by
        simpa using (hs.2.trans_lt t.property.2)
      exact hψbefore (x,s) hst)
    have hpathAE :
        (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j t₀ hbt₀') t :
          PParabolic.Space n → ℝ) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          (fun _ => 0) := by
      have hval : PParabolic.FunctionSpaces.Evolution.HPath.interior
          (paths j t₀ hbt₀') t = 0 := by
        simpa [PParabolic.FunctionSpaces.Evolution.HPath.interior] using hpath0
      rw [hval]
      exact (Lp.coeFn_zero ℝ 2
        (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)))
    exact hu.trans hpathAE
  have humeas (j : ℕ) : AEStronglyMeasurable (u j) (volume.restrict Q) := by
    exact ((hcont j).mono (by
      intro z hz
      exact ⟨hz.1,hz.2.1⟩)).aestronglyMeasurable hQopen.measurableSet
  have hae0 (j : ℕ) : u j =ᵐ[volume.restrict Q] (fun _ => 0) :=
    provider_ae_cylinder_eq_of_sections (PParabolic.euclideanBall R) b t₀ (u j)
      (fun _ => 0) (humeas j) aestronglyMeasurable_const (hsections j)
  have hpoint (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) : u j z = 0 :=
    provider_continuous_eq_of_ae_on_open Q hQopen (u j) (fun _ => 0)
      ((hcont j).mono (by
        intro y hy
        exact ⟨hy.1,hy.2.1⟩)) continuousOn_const (hae0 j) z hz
  refine ⟨δ,hδ,?_⟩
  intro j z hz
  apply hpoint j z.val
  change z.val.1 ∈ PParabolic.euclideanBall R ∧ b < z.val.2 ∧ z.val.2 < t₀
  exact ⟨z.property.1,z.property.2,by dsimp [δ] at hz; linarith⟩

private theorem provider_weakIntegral_restrict_eq_ambient {n : ℕ}
    (p : PParabolic.Exponent) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    {U : Set (PParabolic.Space n × ℝ)} {φ : PParabolic.Space n × ℝ → ℝ}
    (hφ : tsupport φ ⊆ U) :
    (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y
      ∂volume.restrict U) =
    ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y ∂volume := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
    p u G φ (fun h => hy (hφ h))

private theorem provider_gradient_eq_on {n : ℕ} (p : PParabolic.Exponent)
    {Ω Q : Set (PParabolic.Space n × ℝ)} (hQ : IsOpen Q) (hsub : Q ⊆ Ω)
    (u : PParabolic.Space n × ℝ → ℝ)
    (G J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : AEStronglyMeasurable u (volume.restrict Q))
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω u G)
    (hJ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q u J) :
    G =ᵐ[volume.restrict Q] J := by
  have hGQ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q u G :=
    ⟨hG.1.mono_measure (Measure.restrict_mono hsub le_rfl),
      fun E hE s t hst hc hs => hG.2 E hE s t hst hc (hs.trans hsub)⟩
  have hraw := PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy hu hGQ
  obtain ⟨K, _hKm, _hKE, _hKi, huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient
      p hQ u hraw.localBochnerSobolev
  exact (huniq G hGQ.1 hGQ.2).1.symm.trans (huniq J hJ.1 hJ.2).1

private theorem provider_value_memLp {n : ℕ} [NeZero n] (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioi b)))
    (hG : MemLp G p.q (volume.restrict (D ×ˢ Ioi b)))
    (hfinite : ∀ T, b < T → PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u G)
    (htrace : ∀ T, b < T → ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD,
      MemLp w p.q (volume.restrict (Ioo b T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x,t)) :
    MemLp u p.q (volume.restrict (D ×ˢ Ioi b)) := by
  obtain ⟨C,hC,hP⟩ := PParabolic.FunctionSpaces.ZeroTraceClass.exists_value_poincare_constant
    p hD hDb
  have hμ (T : ℝ) : (volume.restrict D).prod (volume.restrict (Ioo b T)) =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hslab (T : ℝ) (hT : b < T) :
      eLpNorm u p.q (volume.restrict (PParabolic.spaceTimeCylinder D b T)) ≤
        ENNReal.ofReal C * eLpNorm G p.q (volume.restrict (D ×ˢ Ioi b)) := by
    obtain ⟨w,hw,hwrep⟩ := htrace T hT
    obtain ⟨z,_hz,hzrep⟩ :=
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile hD hDb (hfinite T hT)
    have hgradrep : ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
          fun x => G (x,t) := by
      filter_upwards [hwrep,hzrep] with t hw hz
      let v : PParabolic.Sobolev p hD :=
        ⟨(w t).val,PParabolic.FunctionSpaces.Internal.zeroTraceGraph_le_sobolevGraph p hD (w t).property⟩
      have hzw : z t = v := by
        apply PParabolic.Sobolev.value_injective p hD
        exact Lp.ext (hz.1.trans hw.symm)
      rw [hzw] at hz
      exact hz.2
    have huNorm := PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections
      p.q_lt_top.ne (hfinite T hT).value_memLp.aestronglyMeasurable (fun t => (w t).val.fst) hwrep
    have hGNorm := PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections
      p.q_lt_top.ne (hfinite T hT).gradient_memLp.aestronglyMeasurable (fun t => (w t).val.snd) hgradrep
    have hbound : eLpNorm (fun t => (w t).val.fst) p.q (volume.restrict (Ioo b T)) ≤
        ENNReal.ofReal C * eLpNorm (fun t => (w t).val.snd) p.q (volume.restrict (Ioo b T)) := by
      have hm : AEStronglyMeasurable (fun t => (w t).val.fst) (volume.restrict (Ioo b T)) :=
        ((WithLp.continuous_fst p.q _ _).comp continuous_subtypeVal).comp_aestronglyMeasurable
          hw.aestronglyMeasurable
      exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm (Eventually.of_forall fun t => hP (w t)) p.q
    have hnorm : eLpNorm u p.q (volume.restrict (PParabolic.spaceTimeCylinder D b T)) ≤
        ENNReal.ofReal C * eLpNorm G p.q (volume.restrict (PParabolic.spaceTimeCylinder D b T)) := by
      rw [← hμ T]
      exact huNorm.trans_le (hbound.trans_eq (congrArg (ENNReal.ofReal C * ·) hGNorm.symm))
    have hsub : PParabolic.spaceTimeCylinder D b T ⊆ D ×ˢ Ioi b :=
      fun y hy => ⟨hy.1,hy.2.1⟩
    exact hnorm.trans (mul_le_mul_right
      (eLpNorm_mono_measure G (Measure.restrict_mono hsub le_rfl)) _)
  let Q (k : ℕ) := PParabolic.spaceTimeCylinder D b (b+(k:ℝ)+1)
  have hcover : (⋃ k, Q k) = D ×ˢ Ioi b := by
    ext y
    constructor
    · intro hy
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hy
      exact ⟨hk.1,hk.2.1⟩
    · intro hy
      obtain ⟨k,hk⟩ := exists_nat_gt (y.2-b)
      exact Set.mem_iUnion.mpr ⟨k,hy.1,hy.2,by linarith⟩
  have hmono : Monotone Q := by
    intro i j hij y hy
    have hyt : y.2 < b+(i:ℝ)+1 := hy.2.2
    exact ⟨hy.1,hy.2.1,by linarith [Nat.cast_le (α := ℝ).mpr hij]⟩
  let A := ENNReal.ofReal C * eLpNorm G p.q (volume.restrict (D ×ˢ Ioi b))
  have hA : A < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG.eLpNorm_lt_top
  have hpower : ∫⁻ y in D ×ˢ Ioi b, ‖u y‖ₑ ^ p.val ≤ A ^ p.val := by
    rw [← hcover,setLIntegral_iUnion_of_directed _ hmono.directed_le]
    apply iSup_le
    intro k
    rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos]
    have hbk : b < b+(k:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h := hslab (b+(k:ℝ)+1) hbk
    have hm : AEStronglyMeasurable u (volume.restrict (Q k)) := by
      change AEStronglyMeasurable u (volume.restrict (PParabolic.spaceTimeCylinder D b (b + (k : ℝ) + 1)))
      rw [← hμ]
      exact (hfinite _ hbk).value_memLp.aestronglyMeasurable
    rw [eLpNorm_eq_eLpNorm' p.q_ne_zero p.q_lt_top.ne hm, p.q_toReal] at h
    exact ENNReal.rpow_le_rpow h p.pos.le
  apply (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2
  apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top p.q_ne_zero p.q_lt_top.ne hu).2
  rw [p.q_toReal]
  exact hpower.trans_lt (ENNReal.rpow_lt_top_of_nonneg p.pos.le hA.ne)

set_option linter.unusedVariables false in
/-- (manuscript, `lem:penalty`, `subsec:penalization`). The construction covers both exponent ranges with one coherent family satisfying all ball penalty clauses.
The index `j` represents the positive integer `N = j+1`. -/
theorem exists_penalty_family_ball
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (R : ℝ) (hR : 0 < R) (b c a : ℝ) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hLip : p.val < 2 → ∃ L : NNReal, ∀ t : ℝ, LipschitzWith L (fun x => ψ (x,t))) :
    let D := PParabolic.euclideanBall (n := n) R
    let Ω := D ×ˢ Ioi b
    ∃ hpE : PParabolic.IsEnergyExponent n p,
    ∃ paths : ℕ → (T : ℝ) → (hT : b < T) → PParabolic.FunctionSpaces.Evolution.HPath D b T,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
    ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    ∃ U : PParabolic.Space n × ℝ → ℝ,
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    ∃ ν : ℕ → Measure Ω, ∃ μ : Measure Ω, ∃ B : ℝ,
      let f := fun (j : ℕ) (z : PParabolic.Space n × ℝ) =>
        ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0
      let M := fun j => ∫ z, f j z ∂volume.restrict Ω
      (∀ j T (hT : b < T),
        PParabolic.IsCauchyDirichletSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0
          (fun x t s => ((j+1:ℕ):ℝ) * max (ψ (x,t.val)-s) 0) (paths j T hT)) ∧
      (∀ j T (hT : b < T) (w : PParabolic.FunctionSpaces.Evolution.HPath D b T),
        PParabolic.IsCauchyDirichletSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0
          (fun x t s => ((j+1:ℕ):ℝ) * max (ψ (x,t.val)-s) 0) w → w = paths j T hT) ∧
      (∀ j T (hT : b < T),
        ContinuousOn (u j) (closure D ×ˢ Icc b T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ))) ∧
      (∀ j, ∀ z ∈ closure D ×ˢ Ici b,
        (z.2 = b ∨ z.1 ∈ frontier D) → u j z = 0) ∧
      (∀ j, ∀ z ∈ Ω, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ z ∈ Ω, Monotone (fun j => u j z)) ∧
      ContinuousOn U (closure D ×ˢ Ici b) ∧
      (∀ z ∈ Ω, (U z : EReal) = PParabolic.balayage p R b ψ z) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (u j) (G j) ∧
        MemLp (u j) p.q (volume.restrict Ω) ∧ MemLp (G j) p.q (volume.restrict Ω)) ∧
      (∀ j T (hT : b < T),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (u j) (G j)) ∧
      PParabolic.IsWeakSupersolutionWith p Ω U H ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val) (volume.restrict Ω) ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val z) =
          ∫ z : Ω, φ.val z.val ∂μ) ∧
      (∀ j, IsFiniteMeasure (ν j) ∧ Measure.Regular (ν j) ∧
        ν j = Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
          (volume.withDensity (fun z => ENNReal.ofReal (f j z))) ∧
        (ν j).support ⊆ {z : Ω | z.val ∈ tsupport ψ}) ∧
      IsFiniteMeasure μ ∧ Measure.Regular μ ∧
      μ.support ⊆ {z : Ω | z.val ∈ tsupport ψ} ∧
      (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val) (volume.restrict Ω) ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val z) =
          ∫ z : Ω, φ.val z.val ∂ν j) ∧
      (∀ φ : Ω → ℝ, Continuous φ → HasCompactSupport φ →
        Tendsto (fun j => ∫ z : Ω, φ z ∂ν j) atTop (𝓝 (∫ z : Ω, φ z ∂μ))) ∧
      Tendsto (fun j => (ν j) Set.univ) atTop (𝓝 (μ Set.univ)) ∧
      (∀ j, Integrable (f j) (volume.restrict Ω) ∧
        ENNReal.ofReal (M j) = (ν j) Set.univ ∧
        (∫⁻ z, ‖G j z‖ₑ^p.val ∂volume.restrict Ω) ≤ ENNReal.ofReal (a*M j)) ∧
      0 ≤ B ∧ (∀ j, M j ≤ B ∧
        (∫⁻ z, ‖G j z‖ₑ^p.val ∂volume.restrict Ω) ≤ ENNReal.ofReal (a*B)) ∧
      (∀ ha' : 0 < a,
        let d : PParabolic.CapacityDatum n :=
          ⟨R,b,c,a,tsupport ψ,hR,hbc,ha',hcψ.isCompact,hsψ⟩
        ∀ j, M j ≤ (PParabolic.parabolicCapacity hn p hp d).toReal ∧
          (∫⁻ z, ‖G j z‖ₑ^p.val ∂volume.restrict Ω) ≤
            ENNReal.ofReal (a*(PParabolic.parabolicCapacity hn p hp d).toReal)) :=
  by
  classical
  dsimp only
  by_cases ha0 : a = 0
  · obtain ⟨hψ0, hpE, paths, u, G, ν, μ, hsol, huniq, hpath0,
      hu0, hG0, hν0, hμ0, hνdensity, hmass, hCtest, hmem, henergy,
      hbalayage0, hcapacityFalse⟩ :=
      PParabolic.Internal.TierA.ExistsPenaltyFamilyBall.exists_zero_height_penalty_family hn p hp R hR b c a hbc ha ha0
        ψ hψ hcψ hsψ hψbounds hLip
    refine ⟨hpE, paths, u, G, (fun _ => 0), (fun _ => 0), ν, μ, 0, ?_⟩
    have hpathRep (j : ℕ) (T : ℝ) (hT : b < T) :
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => u j (x,t.val)) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t :
              PParabolic.Space n → ℝ) := by
      filter_upwards with t
      have hval : PParabolic.FunctionSpaces.Evolution.HPath.interior
          (paths j T hT) t = 0 := by
        simpa [PParabolic.FunctionSpaces.Evolution.HPath.interior] using
          hpath0 j T hT (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
      rw [hval]
      filter_upwards [Lp.coeFn_zero ℝ 2
        (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R))]
        with x hx
      simp only [hu0]
      exact hx.symm
    have huEq (j : ℕ) : u j = fun _ => 0 := funext (hu0 j)
    have hGEq (j : ℕ) : G j = fun _ => 0 := funext (hG0 j)
    have hweakIntZero (φ : PParabolic.Space n × ℝ → ℝ) :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (fun _ => 0) (fun _ => 0) φ = fun _ => 0 := by
      funext z
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
    have hpRange := (PParabolic.isWienerExponent_iff n p).1 hp
    have hppos : 0 < p.val := by
      rcases hpRange with ⟨h, _⟩ | h
      · exact lt_trans (by positivity) h
      · exact lt_trans (by norm_num) h
    have hzeroWeak : PParabolic.IsWeakSupersolutionWith (n := n) p
        (PParabolic.euclideanBall (n := n) R ×ˢ Ioi b) (fun _ => 0) (fun _ => 0) := by
      change PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
          (PParabolic.euclideanBall (n := n) R ×ˢ Ioi b) (fun _ => 0) (fun _ => 0) ∧ _
      refine ⟨?_, ?_⟩
      · refine ⟨aestronglyMeasurable_const, aestronglyMeasurable_const, ?_⟩
        intro E hE hEc s t hst hsub
        have hclosed :
            closure (PParabolic.spaceTimeCylinder E s t) = closure E ×ˢ Icc s t := by
          rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hst.ne]
        have hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder E s t)) := by
          rw [hclosed]
          exact hEc.prod isCompact_Icc
        have hsub' : closure (PParabolic.spaceTimeCylinder E s t) ⊆
            PParabolic.Analysis.Comparison.continuationCylinder R b := by
          rw [hclosed]
          simpa [PParabolic.Analysis.Comparison.continuationCylinder] using hsub
        simpa only [huEq, hGEq] using (hmem 0).1.2 E hE s t hst hcompact hsub'
      · intro φ hφ
        simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
    refine ⟨hsol, huniq, ?_⟩
    simp_all [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,
      MeasureTheory.integral_zero_measure]
    have hzeroSubIntegralProd
        (φ : {z : PParabolic.Space n × ℝ //
          z ∈ PParabolic.euclideanBall (n := n) R ×ˢ Ioi b} → ℝ) :
        (∫ z, φ z ∂(0 : Measure
          {z : PParabolic.Space n × ℝ //
            z ∈ PParabolic.euclideanBall (n := n) R ×ˢ Ioi b})) = 0 :=
      MeasureTheory.integral_zero_measure φ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro T hT
      exact continuousOn_const
    · intro x t hx ht
      exact (monotone_const : Monotone (fun _ : ℕ => (0 : ℝ)))
    · exact continuousOn_const
    · intro x t hx ht
      have hz : (x,t) ∈ PParabolic.Analysis.Comparison.continuationCylinder R b := by
        change x ∈ PParabolic.euclideanBall R ∧ b < t
        exact ⟨hx, ht⟩
      exact (hbalayage0 x t hz).symm
    · intro K hK hKΩ
      have hc : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ)) := tendsto_const_nhds
      have huseq : u = fun _ _ => (0 : ℝ) := funext fun j => huEq j
      simpa [huseq] using hc.tendstoUniformlyOn_const K
    · simpa [PParabolic.Analysis.Comparison.continuationCylinder] using hmem
    · intro φ hφ
      exact (hzeroSubIntegralProd (fun z => φ z.val)).symm
    ·
      constructor
      · exact (MeasureTheory.isFiniteMeasureZero : MeasureTheory.IsFiniteMeasure
          (0 : Measure {z : PParabolic.Space n × ℝ //
            z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b}))
      · constructor
        · exact MeasureTheory.Measure.Regular.zero
        · constructor
          · rfl
          · exact MeasureTheory.Measure.support_zero
    · exact (MeasureTheory.isFiniteMeasureZero : MeasureTheory.IsFiniteMeasure
        (0 : Measure {z : PParabolic.Space n × ℝ //
          z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b}))
    · exact MeasureTheory.Measure.Regular.zero
    · exact MeasureTheory.Measure.support_zero
    · intro φ hφ
      exact (hzeroSubIntegralProd (fun z => φ z.val)).symm
    ·
      change (0 : ℝ≥0∞) =
        (0 : Measure {z : PParabolic.Space n × ℝ //
          z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b}) Set.univ
      rfl
  · have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hpack :=
      PParabolic.Capacity.Internal.Necessity.nproof_continuous_penalization_source_complete
        hn p hp R hR b c a hbc ha ψ hψ hcψ hsψ hψbounds hLip
    rcases hpack with ⟨hpE, paths, u, f, U, G0, H0, μQ, νQ, B0, C,
      hsolClip, huniqClip, hcont, hrep, hbounds, hmono, hfeq, hDini,
      hUcont, hUF, hLower, hzero, hOff, hB0, hSourceBound, hweakQ,
      hSeqGradQ, hNuSupportQ, hMuSupportQ, hWeakConvQ, hNuMassQ,
      hSourceEqQ, hSourceENNConvQ, hSourceRealConvQ, hC, hForN,
      hpackage, hrepresentatives⟩
    let pathValue : ∀ j T (hT : b < T),
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => u j (x,t.val)) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior
              (paths j T hT) t : PParabolic.Space n → ℝ) := fun j T hT => (hrep j T hT).2
    obtain ⟨G, B, hB, hEnergy⟩ :=
      PParabolic.Internal.TierA.ExistsPenaltyFamilyBall.energy_and_source_bounds_of_selected_horizons hn p hp R b c a hR hbc ha
        ψ hψ hcψ hsψ hψbounds paths huniqClip u hcont pathValue
    rcases hpackage with ⟨pathsG, μΩ, νΩ, hPathG, hνΩfacts, hμΩloc,
      hμΩreg, hsourceΩ, hpairAll, hlimitsAll, hglobalLim⟩
    let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
    let Ω : Set (PParabolic.Space n × ℝ) :=
      PParabolic.Analysis.Comparison.continuationCylinder R b
    have hDopen : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall R
    have hΩopen : IsOpen Ω := hDopen.prod isOpen_Ioi
    have horizonData : ∀ T (_hct : c < T),
        ∃ w : ℕ → PParabolic.Space n × ℝ → ℝ,
        ∃ Ht : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        ∃ μt : Measure (PParabolic.spaceTimeCylinder D b T),
          PParabolic.IsWeakSupersolutionWith p
            (PParabolic.spaceTimeCylinder D b T)
            (fun z => sSup (range (fun j => w j z))) Ht ∧
          (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T),
            sSup (range (fun j => w j z)) = U z) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule
              (PParabolic.spaceTimeCylinder D b T),
            (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                (fun z => sSup (range (fun j => w j z))) Ht φ.val z
                ∂volume.restrict (PParabolic.spaceTimeCylinder D b T)) =
              ∫ z : PParabolic.spaceTimeCylinder D b T, φ.val z.val ∂μt) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule
              (PParabolic.spaceTimeCylinder D b T),
            (∫ z : PParabolic.spaceTimeCylinder D b T, φ.val z.val ∂μt) =
              ∫ z : Ω, φ.val z.val ∂μΩ) := by
      intro T hct
      obtain ⟨w,J,Ht,μt,νt,_hweakT,_hsectionsT,hrawLimitT,hSupU,
        hμtRep,hμtGlobal,_hνtGlobal⟩ :=
        hlimitsAll T hct
      exact ⟨w,Ht,μt,hrawLimitT,hSupU,hμtRep,hμtGlobal⟩
    have hlocalAndHorizons :=
      PParabolic.Internal.TierA.ExistsPenaltyFamilyBall.local_bochner_sobolev_and_horizon_weak_formulation_of_selected_suprema
        p R b c hbc U μΩ hUcont horizonData
    obtain ⟨hlocalU, hlocalHorizons⟩ := hlocalAndHorizons
    obtain ⟨H,hHcoherent,hUweak,hUtests⟩ :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.exists_global_weak_supersolution_with_measure_of_horizons
        p R b c hbc U μΩ hlocalU hlocalHorizons
    obtain ⟨pathsB,uB,_hsolB,_hrepB,_hboundaryB,_hpathsB,_hvalueAE,
      hboundary⟩ := hrepresentatives
    have hsolution : ∀ j T (hT : b < T),
        PParabolic.IsCauchyDirichletSolution hn p hDopen
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0
          (fun x t s => ((j+1:ℕ):ℝ) * max (ψ (x,t.val)-s) 0)
          (paths j T hT) := by
      intro j T hT
      have hactual := PParabolic.Obstacle.Internal.Evolution.Penalty.literal_solution_of_clipped_solution
        hn p hDopen (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT
        a ha (j+1) ψ hψ hψbounds (paths j T hT) (hsolClip j T hT)
      simpa only [Nat.cast_add, Nat.cast_one] using hactual.2
    have huniqActual : ∀ j T (hT : b < T)
        (w : PParabolic.FunctionSpaces.Evolution.HPath D b T),
        PParabolic.IsCauchyDirichletSolution hn p hDopen
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0
          (fun x t s => ((j+1:ℕ):ℝ) * max (ψ (x,t.val)-s) 0) w →
          w = paths j T hT := by
      intro j T hT w hw
      exact (PParabolic.Obstacle.Internal.Evolution.Penalty.clipped_solution_and_eq_of_literal
        hn p hDopen (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT
        (j+1) ψ (paths j T hT) (huniqClip j T hT) w hw).2.2
    have hboundaryActual : ∀ j (z : PParabolic.Space n × ℝ),
        z ∈ closure D ×ˢ Ici b →
        (z.2 = b ∨ z.1 ∈ frontier D) → u j z = 0 := by
      intro j z hz hside
      let T : ℝ := z.2 + 1
      have hzb : b ≤ z.2 := hz.2
      have hT : b < T := by dsimp [T]; linarith
      have hclosure :
          closure (PParabolic.spaceTimeCylinder D b T) = closure D ×ˢ Icc b T := by
        rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hT.ne]
      have hzclosure : z ∈ closure (PParabolic.spaceTimeCylinder D b T) := by
        rw [hclosure]
        exact ⟨hz.1, hz.2, by dsimp [T]; linarith⟩
      have hside' : z.2 = b ∨ z.1 ∉ D := by
        rcases hside with hbottom | hfront
        · exact Or.inl hbottom
        · right
          have hfront' : z.1 ∈ closure D \ D := by
            simpa [hDopen.frontier_eq] using hfront
          exact hfront'.2
      exact hboundary j T hT z hzclosure hside'
    have hbalayage : ∀ z ∈ Ω,
        (U z : EReal) = PParabolic.balayage p R b ψ z := by
      intro z hz
      simpa only [PParabolic.balayage] using (hUF z hz).2.2.2.2.symm
    let KΩ : Set Ω := Subtype.val ⁻¹' tsupport ψ
    have hKΩ : IsCompact KΩ := by
      let emb : tsupport ψ → Ω := fun z =>
        ⟨z.val, ⟨(hsψ z.property).1, (hsψ z.property).2.1⟩⟩
      have hemb : Continuous emb := continuous_subtype_val.subtype_mk _
      have hImage : emb '' Set.univ = KΩ := by
        ext z
        constructor
        · rintro ⟨y, -, rfl⟩
          exact y.property
        · intro hz
          exact ⟨⟨z.val,hz⟩,Set.mem_univ _,Subtype.ext rfl⟩
      rw [← hImage]
      have : CompactSpace (tsupport ψ) := isCompact_iff_compactSpace.mp hcψ.isCompact
      exact isCompact_univ.image hemb
    have hψzero : ∀ z : Ω, z ∉ KΩ → ψ z.val = 0 := by
      intro z hz
      apply image_eq_zero_of_notMem_tsupport
      intro h
      exact hz h
    have hνΩloc : ∀ j, IsLocallyFiniteMeasure (νΩ j) :=
      fun j => (hνΩfacts j).1
    have hνΩreg : ∀ j, Measure.Regular (νΩ j) :=
      fun j => (hνΩfacts j).2
    have : ∀ j, IsLocallyFiniteMeasure (νΩ j) := hνΩloc
    have : IsLocallyFiniteMeasure μΩ := hμΩloc
    have : ∀ j, Measure.Regular (νΩ j) := hνΩreg
    have : Measure.Regular μΩ := hμΩreg
    have hbase : IsLocallyFiniteMeasure
        (Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ) volume) := by
      refine ⟨fun z => ?_⟩
      obtain ⟨V,hzV,hVopen,hVfinite⟩ :=
        Measure.exists_isOpen_measure_lt_top (volume : Measure (PParabolic.Space n × ℝ)) z.val
      let W : Set Ω := Subtype.val ⁻¹' V
      have hWopen : IsOpen W := hVopen.preimage continuous_subtype_val
      have hzW : z ∈ W := hzV
      refine ⟨W,hWopen.mem_nhds hzW,?_⟩
      have hImage : Subtype.val '' W = Ω ∩ V := by
        ext y
        constructor
        · rintro ⟨x,hx,rfl⟩
          exact ⟨x.property,hx⟩
        · rintro ⟨hyΩ,hyV⟩
          exact ⟨⟨y,hyΩ⟩,hyV,rfl⟩
      rw [comap_subtype_coe_apply hΩopen.measurableSet volume W,
        hImage]
      exact (measure_mono inter_subset_right).trans_lt hVfinite
    have hcarriers : ∀ T (_hct : c < T),
        ∃ m : Measure (PParabolic.spaceTimeCylinder D b T) ×
            (ℕ → Measure (PParabolic.spaceTimeCylinder D b T)),
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule
              (PParabolic.spaceTimeCylinder D b T),
            (∫ z : PParabolic.spaceTimeCylinder D b T, φ.val z.val ∂m.1) =
              ∫ z : Ω, φ.val z.val ∂μΩ) ∧
          (∀ j : ℕ, ∀ φ : PParabolic.Analysis.smoothTestSubmodule
              (PParabolic.spaceTimeCylinder D b T),
            (∫ z : PParabolic.spaceTimeCylinder D b T, φ.val z.val ∂m.2 j) =
              ∫ z : Ω, φ.val z.val ∂νΩ j) := by
      intro T hct
      obtain ⟨w,J,Ht,μt,νt,_hweakT,_hsectionsT,_hrawLimitT,_hSupU,
        _hμtRep,hμtGlobal,hνtGlobal⟩ := hlimitsAll T hct
      exact ⟨(μt,νt),hμtGlobal,hνtGlobal⟩
    let carrier (T : ℝ) (hct : c < T) := Classical.choose (hcarriers T hct)
    let μT : ∀ T (_hct : c < T), Measure (PParabolic.spaceTimeCylinder D b T) :=
      fun T hct => (carrier T hct).1
    let νT : ∀ T (_hct : c < T), ℕ → Measure (PParabolic.spaceTimeCylinder D b T) :=
      fun T hct => (carrier T hct).2
    have hμcarrier := fun T hct => (Classical.choose_spec (hcarriers T hct)).1
    have hνcarrier := fun T hct => (Classical.choose_spec (hcarriers T hct)).2
    have hsourceDensity : ∀ j (φ : PParabolic.Analysis.smoothTestSubmodule Ω),
        (∫ z : Ω,
          (((j+1:ℕ):ℝ) * max (ψ z.val-u j z.val) 0) * φ.val z.val
            ∂Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ) volume) =
          ∫ z : Ω, φ.val z.val ∂νΩ j := by
      intro j φ
      calc
        _ = ∫ z in Ω,
            ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 * φ.val z :=
              integral_subtype_comap hΩopen.measurableSet _
        _ = ∫ z : Ω, φ.val z.val ∂νΩ j := hsourceΩ j φ
    have hGunique : ∀ j,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient
          p Ω (u j) (G j) ∧
        ∀ H' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          AEStronglyMeasurable H' (volume.restrict Ω) →
          (∀ E, IsOpen E → ∀ s t, s < t →
            IsCompact (closure (PParabolic.spaceTimeCylinder E s t)) →
            closure (PParabolic.spaceTimeCylinder E s t) ⊆ Ω →
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E s t (u j) H') →
          G j =ᵐ[volume.restrict Ω] H' := by
      intro j
      have huMeas : AEStronglyMeasurable (u j) (volume.restrict Ω) :=
        (hcont j).aestronglyMeasurable hΩopen.measurableSet
      have hraw := PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy
        huMeas (hEnergy j).1
      have hlocal := hraw.localBochnerSobolev
      obtain ⟨Gcan,_hGcanMeas,_hGcanEnergy,_hGcanPair,huniq⟩ :=
        PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient
          p hΩopen (u j) hlocal
      refine ⟨(hEnergy j).1, ?_⟩
      intro H' hH'meas hH'energy
      obtain ⟨hGcanG,_⟩ := huniq (G j) (hEnergy j).1.1
        (fun E hE s t hst hc hsub => (hEnergy j).1.2 E hE s t hst hc hsub)
      obtain ⟨hGcanH,_⟩ := huniq H' hH'meas hH'energy
      exact hGcanG.symm.trans hGcanH
    have hDens := PParabolic.Internal.TierA.ExistsPenaltyFamilyBall.source_measures_eq_penalty_densities
      p hΩopen KΩ hKΩ ψ hψ u
      (fun j => (hcont j).domRestrict)
      (fun j z => (hbounds j z.val z.property).1) hψzero G D b c paths pathValue
      hGunique νΩ hνΩloc hνΩreg hbase hsourceDensity μΩ hμΩloc hμΩreg
      hglobalLim μT νT hμcarrier hνcarrier
    rcases hDens with ⟨⟨_hpathDens,_hcarrierDens⟩,hμDens,hνDens⟩
    have htests := PParabolic.Analysis.Internal.PotentialTheory.tendsto_mass_and_integral_of_common_compact_support Ω hΩopen νΩ μΩ
      KΩ hKΩ (fun j => (hνDens j).2.2.2.1) hglobalLim
    have hfinite : ∀ j T (hT : b < T),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (u j) (G j) ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
          (∫ z in PParabolic.spaceTimeCylinder D b T,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val z) =
              ∫ z : Ω, φ.val z.val ∂νΩ j := by
      intro j T hT
      let Q := PParabolic.spaceTimeCylinder D b T
      have hQ : IsOpen Q := hDopen.prod isOpen_Ioo
      have hsub : Q ⊆ Ω := fun z hz => ⟨hz.1, hz.2.1⟩
      have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
          volume.restrict Q := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
          Measure.prod_restrict, ← Measure.volume_eq_prod]
        rfl
      obtain ⟨w,J,hwE,hwWeak,hwPath,hwTests⟩ := hpairAll j T hT
      have huMeas : AEStronglyMeasurable (u j) (volume.restrict Q) :=
        ((hcont j).mono hsub).aestronglyMeasurable hQ.measurableSet
      have hwEq : w =ᵐ[volume.restrict Q] u j := by
        apply provider_ae_cylinder_eq_of_sections D b T w (u j) hwWeak.1.1 huMeas
        filter_upwards [hwPath,pathValue j T hT] with t hw hu
        have hpath := congrArg
          (fun q : PParabolic.FunctionSpaces.Evolution.HPath D b T =>
            (q.interior t : PParabolic.Space n → ℝ)) (hPathG j T hT)
        filter_upwards [hw,hu] with x hx hy
        exact hx.trans ((congrFun hpath x).trans hy.symm)
      have hJu : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q (u j) J := by
        refine ⟨hwWeak.1.2.1, ?_⟩
        intro E hE s t hst hc hs
        have hEsub : PParabolic.spaceTimeCylinder E s t ⊆ Q := subset_closure.trans hs
        have hEq : w =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E s t] u j := by
          have hrestrict := hwEq.filter_mono (ae_mono (Measure.restrict_mono hEsub le_rfl))
          have hμE : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E s t =
              volume.restrict (PParabolic.spaceTimeCylinder E s t) := by
            rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
              Measure.prod_restrict, ← Measure.volume_eq_prod]
            rfl
          rw [hμE]
          exact hrestrict
        exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
          (hwWeak.1.coherent.2 E hE s t hst hc hs) hEq EventuallyEq.rfl
      have hGJ := provider_gradient_eq_on p hQ hsub (u j) (G j) J huMeas
        (hEnergy j).1 hJu
      have hfull : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (u j) (G j) := by
        apply PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae hwE
        · rw [hμ]
          exact hwEq
        · rw [hμ]
          exact hGJ.symm
      refine ⟨hfull, ?_⟩
      intro φ
      calc
        _ = ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w J φ.val z := by
          apply integral_congr_ae
          filter_upwards [hwEq,hGJ] with z hz hgz
          simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz, hgz]
        _ = ∫ z : Ω, φ.val z.val ∂νΩ j := hwTests φ
    have hsourceGlobal : ∀ j (φ : PParabolic.Analysis.smoothTestSubmodule Ω),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val)
          (volume.restrict Ω) ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val z) =
          ∫ z : Ω, φ.val z.val ∂νΩ j := by
      intro j φ
      have huMeas : AEStronglyMeasurable (u j) (volume.restrict Ω) :=
        (hcont j).aestronglyMeasurable hΩopen.measurableSet
      have hraw := PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy
        huMeas (hEnergy j).1
      refine ⟨hraw.integrable_weakIntegrand hΩopen φ, ?_⟩
      obtain ⟨L,hL⟩ := (φ.property.2.1.image continuous_snd).bddAbove
      let T := max c L + 1
      have hT : b < T := by dsimp [T]; linarith [le_max_left c L]
      have hs : tsupport φ.val ⊆ PParabolic.spaceTimeCylinder D b T := by
        intro z hz
        have hzΩ := φ.property.2.2 hz
        have hzL := hL ⟨z,hz,rfl⟩
        exact ⟨hzΩ.1,hzΩ.2,by dsimp [T]; linarith [le_max_right c L]⟩
      let φT : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T) :=
        ⟨φ.val,φ.property.1,φ.property.2.1,hs⟩
      calc
        _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val z :=
          provider_weakIntegral_restrict_eq_ambient p (u j) (G j) φ.property.2.2
        _ = ∫ z in PParabolic.spaceTimeCylinder D b T,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val z :=
          (provider_weakIntegral_restrict_eq_ambient p (u j) (G j) hs).symm
        _ = ∫ z : Ω, φ.val z.val ∂νΩ j := (hfinite j T hT).2 φT
    have htrace : ∀ j T (_hT : b < T),
        ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hDopen,
          MemLp w p.q (volume.restrict (Ioo b T)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo b T),
            ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
              PParabolic.FunctionSpaces.spatialMeasure D] fun x => u j (x,t) := by
      intro j T hT
      obtain ⟨z,d,hz⟩ := (hsolClip j T hT).2
      let E := PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
        (hn := hn) (p := p) (ho := hDopen)
        (hb := PParabolic.Analysis.isBounded_euclideanBall R)
      let wT := fun t => E (z t)
      let w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hDopen :=
        Function.extend Subtype.val wT (fun _ => 0)
      have hwe (t : PParabolic.FunctionSpaces.Evolution.Time b T) : w t.val = wT t :=
        Subtype.val_injective.extend_apply _ _ t
      have hwT : MemLp wT p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
        E.toContinuousLinearMap.comp_memLp' hz.1
      refine ⟨w, ?_, ?_⟩
      · apply PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mp
        exact hwT.ae_eq (Filter.Eventually.of_forall fun t => (hwe t).symm)
      · apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
        filter_upwards [hz.2.2.1,pathValue j T hT] with t ht hu
        rw [hwe t]
        change ((z t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[_] _
        have hval := PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hpE (z t)
        have hvalPath := congrArg
          (fun q : PParabolic.FunctionSpaces.ValueLp D => (q : PParabolic.Space n → ℝ)) ht
        filter_upwards [hval,hu] with x hx hy
        exact hx.symm.trans ((congrFun hvalPath x).trans hy.symm)
    have hzeroStrip := provider_zero_strip R b c ψ hψ hcψ hsψ u hcont paths pathValue hzero
    have hmass : ∀ j,
        Integrable (fun z => ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0) (volume.restrict Ω) ∧
        ENNReal.ofReal (∫ z in Ω, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0) = νΩ j univ := by
      intro j
      let r : PParabolic.Space n × ℝ → ℝ := fun z => ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0
      have hKsub : tsupport ψ ⊆ Ω := fun z hz => ⟨(hsψ hz).1,(hsψ hz).2.1⟩
      have hrCont : ContinuousOn r Ω := continuousOn_const.mul
        ((hψ.continuousOn.sub (hcont j)).sup continuousOn_const)
      have hrIntK : IntegrableOn r (tsupport ψ) volume :=
        (hrCont.mono hKsub).integrableOn_compact hcψ.isCompact
      have hrInt : Integrable r (volume.restrict Ω) :=
        hrIntK.of_forall_sdiff_eq_zero hΩopen.measurableSet (fun z hz => hOff j z hz.1 hz.2)
      refine ⟨hrInt, ?_⟩
      rw [(hνDens j).1,comap_subtype_coe_apply hΩopen.measurableSet]
      have himage : (Subtype.val : Ω → PParabolic.Space n × ℝ) '' (univ : Set Ω) = Ω := by
        ext z
        exact ⟨fun ⟨y,_,hy⟩ => hy ▸ y.property,fun hz => ⟨⟨z,hz⟩,mem_univ _,rfl⟩⟩
      rw [himage,withDensity_apply _ hΩopen.measurableSet]
      exact ofReal_integral_eq_lintegral_ofReal hrInt
        (Filter.Eventually.of_forall fun z => mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
    have hAdmissible := fun ha' => PParabolic.Internal.TierA.ExistsPenaltyFamilyBall.penalty_measures_mem_capacity_class
      p R b c a hR hbc ha' ψ hcψ hsψ u hcont
      (fun j z => hbounds j z.val z.property) hzeroStrip htrace G B hEnergy νΩ
      (fun j => ⟨(hνDens j).2.1,(hνDens j).2.2.1,(hνDens j).2.2.2.1⟩)
      (fun j φ => ⟨(hsourceGlobal j φ).1,
        (PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest φ).integrable,
        (hsourceGlobal j φ).2⟩)
    have hcapacity := PParabolic.Internal.TierA.ExistsPenaltyFamilyBall.capacity_and_gradient_bounds_of_penalty_measures hn p hp
      R b c a hR hbc ha ψ hψ hcψ hsψ u hcont
      (fun j z => hbounds j z.val z.property) G νΩ hAdmissible
      (fun j => (hνDens j).1)
      (fun j => ⟨(hEnergy j).2.1,(hEnergy j).2.2.2.2.1⟩)
    have huLp : ∀ j, MemLp (u j) p.q (volume.restrict Ω) := by
      have : NeZero n := ⟨by omega⟩
      intro j
      exact provider_value_memLp p hDopen (PParabolic.Analysis.isBounded_euclideanBall R)
        b (u j) (G j) ((hcont j).aestronglyMeasurable hΩopen.measurableSet)
        (hEnergy j).2.2.2.1 (fun T hT => (hfinite j T hT).1) (htrace j)
    refine ⟨hpE, paths, u, G, U, H, νΩ, μΩ, B, ?_⟩
    refine ⟨hsolution, ?_⟩
    refine ⟨huniqActual, ?_⟩
    refine ⟨hrep, ?_⟩
    refine ⟨hboundaryActual, ?_⟩
    refine ⟨hbounds, ?_⟩
    refine ⟨hmono, ?_⟩
    refine ⟨hUcont, ?_⟩
    refine ⟨hbalayage, ?_⟩
    constructor
    · intro K hK hKΩ
      exact (hDini K hK hKΩ).congr_right (fun z hz => (hUF z (hKΩ hz)).1)
    · constructor
      · intro j
        constructor
        · exact (hEnergy j).1
        · constructor
          · exact huLp j
          · exact (hEnergy j).2.2.2.1
      · refine ⟨(fun j T hT => (hfinite j T hT).1), hUweak, hUtests, ?_⟩
        refine ⟨?_,hμDens.1,hμDens.2.1,hμDens.2.2,hsourceGlobal,?_,htests.1,?_,hB,?_,hcapacity⟩
        · intro j
          exact ⟨(hνDens j).2.1,(hνDens j).2.2.1,(hνDens j).1,(hνDens j).2.2.2.1⟩
        · intro φ hφ hcφ
          exact htests.2 ⟨⟨φ,hφ⟩,hcφ⟩
        · intro j
          exact ⟨(hmass j).1,(hmass j).2,(hEnergy j).2.2.2.2.1⟩
        · intro j
          exact ⟨(hEnergy j).2.2.1,(hEnergy j).2.2.2.2.2⟩

end PParabolic.Internal.TierA
