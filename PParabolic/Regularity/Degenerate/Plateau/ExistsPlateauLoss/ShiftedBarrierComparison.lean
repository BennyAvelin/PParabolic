/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Supersolutions.Classes
public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Equation.Weak.TraceFilter
public import PParabolic.Analysis.EssentialLowerLimit
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
public import PParabolic.Supersolutions.API.HasComparisonInitialTraceAtLeast

import PParabolic.Regularity.Singular.PlateauShiftedBarrier
import PParabolic.Supersolutions.LocalEnergy.Plateau.BarrierComplement
import PParabolic.Supersolutions.LocalEnergy.Plateau.DeficitTrace
import PParabolic.Supersolutions.LocalEnergy.Plateau.CappedComparison

/-! Proof glue combining the shifted singular barrier with the capped comparison
for the plateau loss canonical representative. -/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic.Internal.TierB.ExistsPlateauLoss

/-- (manuscript, `subsec:preservation-lower`). A single singular-barrier coefficient gives all
shifted pointwise canonical lower bounds for bounded weak source data. -/
theorem exists_shifted_barrier_le_canonical_representative {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : p.val < 2) :
    ∃ Cbar : ℝ, 0 < Cbar ∧
      ∀ (x0 : PParabolic.Space n) (R b s S : ℝ), 0 < R → 0 < b → s < S →
      ∀ v : PParabolic.Space n × ℝ → ℝ,
      PParabolic.IsWeakSupersolution p
        (PParabolic.spaceTimeCylinder
          (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) s S) v →
      (∃ M : ℝ, ∀ᵐ y ∂volume.restrict
        (PParabolic.spaceTimeCylinder
          (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) s S),
        0 ≤ v y ∧ v y ≤ M) →
      PParabolic.HasInitialTraceAtLeast x0 R b s S v →
      ∀ ε : ℝ, 0 < ε →
      ∀ z : PParabolic.spaceTimeCylinder
          (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) s S,
        PParabolic.spatialLength (z.val.1 - x0) ≤ R/2 →
        ((b - Cbar*(z.val.2-s+ε)^(1/(2-p.val))*R^(-p.val/(2-p.val))*
          (1-(PParabolic.spatialLength (z.val.1-x0)/R)^(p.val/(p.val-1)))^
            (-p.val/(2-p.val)) : ℝ) : EReal) ≤
          PParabolic.essLiminf
            (PParabolic.spaceTimeCylinder
              (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) s S) v z := by
  obtain ⟨Cbar, hCbar, hshifted⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_shifted_singularLayer_weak_supersolution hn p hp
  refine ⟨Cbar, hCbar, ?_⟩
  intro x0 R b s S hR hb hsS v hv hbounded htrace ε hε z hz
  let A : Set (PParabolic.Space n) :=
    PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R
  let Q : Set (PParabolic.Space n × ℝ) :=
    PParabolic.spaceTimeCylinder A s S
  obtain ⟨M, hM⟩ := hbounded
  have hnonneg : ∀ᵐ y ∂volume.restrict Q, 0 ≤ v y := by
    filter_upwards [hM] with y hy
    exact hy.1
  have hztime : s < z.val.2 ∧ z.val.2 < S := z.property.2
  obtain ⟨c, hzc, hcS⟩ := exists_between hztime.2
  obtain ⟨S1, hcS1, hS1S⟩ := exists_between hcS
  have hsS1 : s < S1 := lt_trans hztime.1 (lt_trans hzc hcS1)

  let B : PParabolic.Space n × ℝ → ℝ := fun y =>
    Cbar*(y.2-s+ε)^(1/(2-p.val))*R^(-p.val/(2-p.val))*
      (1-(PParabolic.spatialLength y.1/R)^(p.val/(p.val-1)))^
        (-p.val/(2-p.val))
  have hBdata := hshifted R b s S1 ε hR hb hsS1 hε
  have hBdata' :
      PParabolic.IsWeakSupersolution p
        (PParabolic.spaceTimeCylinder
          (PParabolic.euclideanBall (n := n) R) s S1) B ∧
      ContinuousOn B (PParabolic.euclideanBall R ×ˢ Icc s S1) ∧
      (∀ y ∈ PParabolic.euclideanBall R ×ˢ Icc s S1, 0 ≤ B y) := by
    simpa only [B, neg_div] using hBdata
  rcases hBdata' with ⟨hBweak, hBcont, hBnonneg⟩
  obtain ⟨r0, hrhalf, hr0R, hcollar⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_shifted_singularLayer_collar_le p hp Cbar R b ε s S1
      hCbar hR hb hsS1 hε

  let h : PParabolic.Space n × ℝ → ℝ :=
    fun y => b - B (y.1-x0, y.2)
  let ell : ℝ → ℝ := fun _ => 2*R
  have hcore : ∀ t ∈ Icc s S1, ∀ x : PParabolic.Space n,
      PParabolic.spatialLength x ≤ R-ell t → B (x,t) = 0 := by
    intro t ht x hx
    have hx0 : 0 ≤ PParabolic.spatialLength x := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact norm_nonneg _
    dsimp [ell] at hx
    have : False := by linarith
    exact this.elim
  have hphysical := PParabolic.Supersolutions.Internal.LocalEnergy.isWeakSubsolution_translated_compl_and_bounds
    (p := p) x0 R s S1 b r0 hR hsS1 B hBweak hBcont hBnonneg
    (fun x hx0 hxR t ht => hcollar x hx0 hxR t ht) ell hcore
  have hphysical' :
      PParabolic.IsWeakSubsolution p
        (PParabolic.spaceTimeCylinder A s S1) h ∧
      ContinuousOn h (A ×ˢ Icc s S1) ∧
      (∀ y ∈ A ×ˢ Icc s S1, 0 ≤ B (y.1-x0,y.2)) ∧
      (∀ y ∈ A ×ˢ Icc s S1, h y ≤ b) ∧
      (∀ x : PParabolic.Space n,
        r0 < PParabolic.spatialLength (x-x0) →
        PParabolic.spatialLength (x-x0) < R →
        ∀ t ∈ Icc s S1, b ≤ B (x-x0,t)) ∧
      (∀ t ∈ Icc s S1, ∀ x : PParabolic.Space n,
        PParabolic.spatialLength (x-x0) ≤ R-ell t →
        B (x-x0,t) = 0) := by
    simpa only [A, h] using hphysical
  rcases hphysical' with ⟨hh, hhcont, _hBphysical, hhle, hcollarPhysical, _hcore⟩

  let r : ℝ := (r0+R)/2
  have hr0r : r0 < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hAopen : IsOpen A := by
    dsimp [A]
    exact PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 R
  let D : Set (PParabolic.Space n) :=
    PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r
  have hDopen : IsOpen D := by
    dsimp [D]
    exact PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 r
  have hDb : Bornology.IsBounded D :=
    PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall x0 r
  have hDA : closure D ⊆ A := by
    have hclosed : IsClosed {x : PParabolic.Space n |
        PParabolic.spatialLength (x-x0) ≤ r} := by
      have hcont : Continuous (fun x : PParabolic.Space n =>
          PParabolic.spatialLength (x-x0)) := by
        have hmap : Continuous (fun x : PParabolic.Space n =>
            PParabolic.HilbertVec.ofVecL n (x-x0)) :=
          (PParabolic.HilbertVec.ofVecL n).continuous.comp
            (continuous_id.sub continuous_const)
        have heq : (fun x : PParabolic.Space n =>
            PParabolic.spatialLength (x-x0)) =
            fun x => ‖PParabolic.HilbertVec.ofVecL n (x-x0)‖ := by
          funext x
          rw [PParabolic.Analysis.spatialLength_eq_norm,
            PParabolic.HilbertVec.ofVecL_apply]
        rw [heq]
        exact hmap.norm
      exact isClosed_Iic.preimage hcont
    have hDle : D ⊆ {x : PParabolic.Space n |
        PParabolic.spatialLength (x-x0) ≤ r} := by
      intro x hx
      change PParabolic.spatialLength (x-x0) < r at hx
      exact hx.le
    have hclosure : closure D ⊆
        {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) ≤ r} :=
      closure_minimal hDle hclosed
    intro x hx
    dsimp [A, D]
    change PParabolic.spatialLength (x-x0) < R
    exact lt_of_le_of_lt (hclosure hx) hrR

  have hQ1subset :
      PParabolic.spaceTimeCylinder A s S1 ⊆ Q := by
    intro y hy
    exact ⟨hy.1, hy.2.1, hy.2.2.trans hS1S⟩
  have hQopen : IsOpen Q := hAopen.prod isOpen_Ioo
  have hQ1open : IsOpen (PParabolic.spaceTimeCylinder A s S1) :=
    hAopen.prod isOpen_Ioo
  have hv1 := PParabolic.IsWeakSupersolution.restrict_open p Q
    (PParabolic.spaceTimeCylinder A s S1) hQopen hQ1open hQ1subset v hv
  have hμQ1 : volume.restrict (PParabolic.spaceTimeCylinder A s S1) ≤
      volume.restrict Q := Measure.restrict_mono_set volume hQ1subset
  have hv01 : ∀ᵐ y ∂volume.restrict
      (PParabolic.spaceTimeCylinder A s S1), 0 ≤ v y := ae_mono hμQ1 hnonneg

  have htraceD := PParabolic.Regularity.Internal.LocalEnergy.tendsto_plateau_deficit_on_physicalBall_of_initialTraceAtLeast p x0 R b s S
    hR hb hsS v hv hnonneg htrace S1 hsS1 hS1S.le r
    (lt_trans (half_pos hR) (lt_trans hrhalf hr0r)) hrR

  have hcutDomain :
      {x : PParabolic.Space n |
        PParabolic.spatialLength (x-x0) < R} ×ˢ Ioo s c ⊆ Q := by
    intro y hy
    exact ⟨by simpa only [A, PParabolic.FunctionSpaces.quantitativePhysicalBall] using hy.1,
      hy.2.1, hy.2.2.trans (lt_trans hcS1 hS1S)⟩
  have hμcut : volume.restrict
      ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < R} ×ˢ Ioo s c) ≤
      volume.restrict Q := Measure.restrict_mono_set volume hcutDomain
  have hvcut : ∀ᵐ y ∂volume.restrict
      ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < R} ×ˢ Ioo s c),
      0 ≤ v y := ae_mono hμcut hnonneg
  have hposr0 : 0 < r0 := (half_pos hR).trans hrhalf
  obtain ⟨χ, hχ, hcχ, hsχ, hχ01, _hχnear, hχone, _hχgrad, hcut⟩ :=
    PParabolic.Supersolutions.Internal.LocalEnergy.exists_annular_cutoff_inactive_for_capped_diff x0
      (r0 := r0) (r := r) (rho := R) (s := s) (c := c)
      hposr0 hr0r hrR (lt_trans hztime.1 hzc) h v hvcut
      (by
        intro x t houter houterR hst htc
        have hB := hcollarPhysical x houter houterR t
          ⟨hst.le, le_of_lt (htc.trans hcS1)⟩
        dsimp only [h]
        exact sub_nonpos.mpr hB)

  have hhb : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c,
      h y ≤ b := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    filter_upwards [ae_restrict_mem (hDopen.measurableSet.prod measurableSet_Ioo)]
      with y hy
    have hyA : y.1 ∈ A := hDA (subset_closure (show y.1 ∈ D from hy.1))
    have hyt : y.2 ∈ Icc s S1 := by
      exact ⟨hy.2.1.le, le_of_lt (hy.2.2.trans hcS1)⟩
    exact hhle y ⟨hyA,hyt⟩

  have horder := PParabolic.Supersolutions.Internal.LocalEnergy.ae_le_on_unit_cutoff_of_deficit_trace p A D hAopen hDopen
    hDb hDA b s c S1 hb (lt_trans hztime.1 hzc) hcS1 v h hv1 hh hv01 hhb
    (by
      simpa only [D] using htraceD)
    χ hχ hcχ hsχ hχ01 hcut

  let O : Set (PParabolic.Space n × ℝ) :=
    PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r0 ×ˢ Ioo s c
  have hOopen : IsOpen O := by
    dsimp [O]
    exact PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 r0 |>.prod
      isOpen_Ioo
  have hzO : z.val ∈ O := by
    exact ⟨lt_of_le_of_lt hz hrhalf, hztime.1, hzc⟩
  have hOmem : O ∈ 𝓝 z.val := hOopen.mem_nhds hzO
  have hOD : O ⊆ D ×ˢ Ioo s c := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨lt_trans hx hr0r,ht⟩
  have horder' : ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo s c),
      χ y.1 = 1 → h y ≤ v y := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod] using horder
  have hμOD : volume.restrict O ≤ volume.restrict (D ×ˢ Ioo s c) :=
    Measure.restrict_mono_set volume hOD
  have horderO' : ∀ᵐ y ∂volume.restrict O, χ y.1 = 1 → h y ≤ v y :=
    ae_mono hμOD horder'
  have horderO : h ≤ᵐ[volume.restrict O] v := by
    filter_upwards [horderO', ae_restrict_mem hOopen.measurableSet] with y hy hyo
    rcases hyo with ⟨hyoX, _hyoT⟩
    change PParabolic.spatialLength (y.1-x0) < r0 at hyoX
    exact hy (hχone y.1 hyoX.le)
  have hOQ : O ⊆ Q := by
    intro y hy
    exact ⟨hDA (subset_closure (show y.1 ∈ D from lt_trans hy.1 hr0r)),
      hy.2.1, hy.2.2.trans hcS⟩
  have hmeasureO : (volume.restrict Q).restrict O = volume.restrict O := by
    rw [Measure.restrict_restrict hOopen.measurableSet]
    congr 1
    exact inter_eq_left.mpr hOQ
  have horderQO : h ≤ᵐ[(volume.restrict Q).restrict O] v := by
    rw [hmeasureO]
    exact horderO
  have hhOnO : ContinuousOn h O := hhcont.mono (by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨hDA (subset_closure (show x ∈ D from lt_trans hx hr0r)),
      ⟨ht.1.le, le_of_lt (ht.2.trans hcS1)⟩⟩)
  have hhAt : ContinuousAt h z.val :=
    hhOnO.continuousAt (hOopen.mem_nhds hzO)
  have hcanonical :=
    PParabolic.Analysis.LocalEnergy.Singular.Lower.continuous_lower_le_essLiminf
      Q v h z O hOmem hhAt horderQO
  simpa only [h, B] using hcanonical

end PParabolic.Internal.TierB.ExistsPlateauLoss
