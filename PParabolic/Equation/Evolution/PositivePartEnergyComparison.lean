/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.PositivePartSourceData
public import PParabolic.FunctionSpaces.TimeDependent.PositivePartChainRuleSource
public import PParabolic.Equation.Evolution.PositiveDifferenceTestDensity
public import PParabolic.Equation.Evolution.PositivePartEndpointPassage
public import PParabolic.Equation.Evolution.MonotonicityPairings
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Source positive-part energy and comparison. The sole open imported proof
dependency is `positivePart_chain_rule_source`; it is never a theorem premise.
All other arguments are compiled independently in the accompanying modules. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- The source chain rule supplies the actual affine-cutoff identity and its
endpoint-energy limit. The chain rule is an imported theorem, not a premise. -/
private theorem positivePart_affine_cutoff_chain_source
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (hbt : b < T) (J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb)
    (z : PParabolic.FunctionSpaces.Evolution.HPath D b T) (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasSourceTimeDerivative J z d)
    (hshared : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, J.toValue (w τ) = Lp.posPart (PParabolic.FunctionSpaces.Evolution.HPath.interior z τ))
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hbs : b < s.val) (hst : s.val < t.val) (htT : t.val < T) :
    (∀ δ : ℝ, 0 < δ →
      (∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, d τ (w τ)*PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s.val t.val δ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, deriv (PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s.val t.val δ) τ.val *
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy (PParabolic.FunctionSpaces.Evolution.HPath.interior z τ) 0 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
    ∀ ε : ℕ → ℝ, (∀ j, 0 < ε j) → Tendsto ε atTop (𝓝 0) →
      Tendsto (fun j => -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T,
        deriv (PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s.val t.val (ε j)) τ.val *
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy (PParabolic.FunctionSpaces.Evolution.HPath.interior z τ) 0 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
        atTop (𝓝 (PParabolic.Analysis.Internal.Analysis.positivePartEnergy (z t) 0-PParabolic.Analysis.Internal.Analysis.positivePartEnergy (z s) 0)) := by
  obtain ⟨hi,Φ,hAC,hΦ,hder,hend⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.positivePart_chain_rule_source hn p ho hb hl hbt J z d w hd hw hweak hshared
  have hid (δ : ℝ) (hδ : 0 < δ) :
      (∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, d τ (w τ)*PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s.val t.val δ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, deriv (PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s.val t.val δ) τ.val *
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy (PParabolic.FunctionSpaces.Evolution.HPath.interior z τ) 0 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    calc
      _ = ∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, deriv Φ τ.val * PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s.val t.val δ τ.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
        apply integral_congr_ae
        filter_upwards [hder] with τ ht
        rw [ht.deriv]
      _ = -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, Φ τ.val * deriv (PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s.val t.val δ) τ.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
        PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff_integral_mul_deriv hbt s.val t.val δ hδ hbs.le htT.le Φ hAC
      _ = _ := by
        congr 1
        apply integral_congr_ae
        exact Eventually.of_forall fun τ => by
          have he : Φ τ.val = PParabolic.Analysis.Internal.Analysis.positivePartEnergy (PParabolic.FunctionSpaces.Evolution.HPath.interior z τ) 0 :=
            hΦ (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)
          change Φ τ.val * deriv (PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s.val t.val δ) τ.val =
            deriv (PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s.val t.val δ) τ.val *
              PParabolic.Analysis.Internal.Analysis.positivePartEnergy (PParabolic.FunctionSpaces.Evolution.HPath.interior z τ) 0
          rw [he,mul_comm]
  refine ⟨hid,fun ε hε hlim => ?_⟩
  have hc := PParabolic.FunctionSpaces.Internal.Evolution.tendsto_integral_affineTimeCutoff hi hε hlim s t
  rw [← hend s t hst.le] at hc
  exact hc.congr fun j => hid (ε j) (hε j)

section OriginalData
variable (hl : PParabolic.Analysis.HasLipschitzBoundary D) (hbt : b < T)
  (J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb)
  (U V : PParabolic.FunctionSpaces.Evolution.HPath D b T) (u v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
  (ut vt F : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
  (w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
  (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
  (hut : MemLp ut p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
  (hvt : MemLp vt p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
  (hF : MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
  (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
  (hU : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
    (u τ).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ : PParabolic.Space n → ℝ))
  (hV : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
    (v τ).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.FunctionSpaces.Evolution.HPath.interior V τ : PParabolic.Space n → ℝ))
  (hweakU : PParabolic.FunctionSpaces.Internal.Evolution.HasSourceTimeDerivative J U ut)
  (hweakV : PParabolic.FunctionSpaces.Internal.Evolution.HasSourceTimeDerivative J V vt)
  (hvalue : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (w τ).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
    fun x => max ((u τ).val.fst x-(v τ).val.fst x) 0)
  (hineq : PParabolic.Equation.Internal.Evolution.HasCompactSmoothDifferenceInequality u v ut vt F)

include hl hbt J hu hv hut hvt hF hw hU hV hweakU hweakV hvalue hineq

/-- The source physical dissipation inequality at every closed endpoint pair,
including equal times. Only the positive part belongs to the Dirichlet space. -/
private theorem external_positive_part_energy_all_endpoints
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val ≤ t.val) :
    PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U-V) t) 0 +
      (∫ τ, ∫ x, PParabolic.Equation.Internal.Evolution.positivePartDissipation (u τ) (v τ) x ∂PParabolic.FunctionSpaces.spatialMeasure D
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ≤ PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U-V) s) 0 +
      ∫ τ, F τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hshared := PParabolic.FunctionSpaces.Internal.Evolution.source_positive_part_shared J U V u v w hU hV hvalue
  have hweak := hweakU.sub J hweakV hut hvt
  obtain ⟨_,Φ,_hAC,_hΦ,_hder,hend⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.positivePart_chain_rule_source hn p ho hb hl hbt J (U-V) (ut-vt) w
      (hut.sub hvt) hw hweak hshared
  obtain ⟨_,_,_,hinterval⟩ := hineq.physical_interval hl hbt hu hv hut hvt hF hw hvalue
  have h := hinterval s t hst
  have he := hend s t hst
  change PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U-V) t) 0-PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U-V) s) 0 =
    (∫ τ, (ut τ-vt τ) (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) at he
  rw [← he] at h
  linarith only [h]

/-- The interior cutoff-energy conclusion with the literal flux paired with
the gradient of the admissible positive part, before using the indicator. -/
private theorem external_positive_part_cutoff_energy
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (_hbs : b < s.val) (hst : s.val < t.val) (_htT : t.val < T) :
    PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U-V) t) 0-PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U-V) s) 0 +
      (∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((u τ).val.snd x)-PParabolic.Equation.pFlux p ((v τ).val.snd x))
        ((w τ).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ≤
      ∫ τ, F τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have h := external_positive_part_energy_all_endpoints hl hbt J U V u v ut vt F w
    hu hv hut hvt hF hw hU hV hweakU hweakV hvalue hineq s t hst.le
  have heq : (fun τ => ∫ x, inner ℝ
      (PParabolic.Equation.pFlux p ((u τ).val.snd x)-PParabolic.Equation.pFlux p ((v τ).val.snd x)) ((w τ).gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t]
      (fun τ => ∫ x, PParabolic.Equation.Internal.Evolution.positivePartDissipation (u τ) (v τ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    apply (hvalue.mono fun τ ht =>
      (PParabolic.Equation.Internal.Evolution.flux_difference_apply_gradient (u τ) (v τ) (w τ)).symm.trans
        (PParabolic.Equation.Internal.Evolution.flux_difference_apply_positive_part (u τ) (v τ) (w τ) ht)).filter_mono
      (ae_mono Measure.restrict_le_self)
  rw [integral_congr_ae heq]
  linarith only [h]

/-- The entire cutoff proof step: admissible positive-part testing, its actual
temporal identity, the endpoint-energy limit, and the physical flux and
arbitrary dual-forcing limits on the same original interval. -/
private theorem external_positive_part_cutoff_step
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hbs : b < s.val) (hst : s.val < t.val) (htT : t.val < T) :
    (PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U-V) t) 0-PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U-V) s) 0 +
      (∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((u τ).val.snd x)-PParabolic.Equation.pFlux p ((v τ).val.snd x))
        ((w τ).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ≤
        ∫ τ, F τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
    (∀ δ : ℝ, 0 < δ →
      (∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (ut τ-vt τ) (w τ)*PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s.val t.val δ τ.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, deriv (PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s.val t.val δ) τ.val *
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy (PParabolic.FunctionSpaces.Evolution.HPath.interior (U-V) τ) 0 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
    ∀ ε : ℕ → ℝ, (∀ j, 0 < ε j) → Tendsto ε atTop (𝓝 0) →
      Tendsto (fun j => -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, deriv (PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s.val t.val (ε j)) τ.val *
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (PParabolic.FunctionSpaces.Evolution.HPath.interior (U-V) τ) 0 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop
          (𝓝 (PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U-V) t) 0-PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U-V) s) 0)) ∧
      Tendsto (fun j => ∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T,
        (∫ x, PParabolic.Equation.Internal.Evolution.positivePartDissipation (u τ) (v τ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) *
          PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s.val t.val (ε j) τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop
        (𝓝 (∫ τ, ∫ x, PParabolic.Equation.Internal.Evolution.positivePartDissipation (u τ) (v τ) x ∂PParabolic.FunctionSpaces.spatialMeasure D
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)) ∧
      Tendsto (fun j => ∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, F τ (w τ)*PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s.val t.val (ε j) τ.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 (∫ τ, F τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)) := by
  have hc := positivePart_affine_cutoff_chain_source hl hbt J (U-V) (ut-vt) w
    (hut.sub hvt) hw (hweakU.sub J hweakV hut hvt)
    (PParabolic.FunctionSpaces.Internal.Evolution.source_positive_part_shared J U V u v w hU hV hvalue) s t hbs hst htT
  obtain ⟨_,hD,hforce,_⟩ := hineq.physical_interval hl hbt hu hv hut hvt hF hw hvalue
  refine ⟨external_positive_part_cutoff_energy hl hbt J U V u v ut vt F w
    hu hv hut hvt hF hw hU hV hweakU hweakV hvalue hineq s t hbs hst htT,hc.1,?_⟩
  intro ε hε hlim
  exact ⟨hc.2 ε hε hlim,PParabolic.FunctionSpaces.Internal.Evolution.tendsto_integral_affineTimeCutoff hD hε hlim s t,
    PParabolic.FunctionSpaces.Internal.Evolution.tendsto_integral_affineTimeCutoff hforce hε hlim s t⟩

/-- Arbitrary nonpositive dual forcing and ordered original initial H data
give zero positive norm and order at every closed time. -/
theorem _root_.PParabolic.Equation.Internal.Evolution.external_positive_part_order
    (hFnonpos : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ z.scalarLp x) → F τ z ≤ 0)
    (hinit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ V (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ‖Lp.posPart ((U-V) t)‖ = 0 ∧
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, U t x ≤ V t x := by
  have hzero : PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U-V) (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) 0 = 0 :=
    PParabolic.FunctionSpaces.Internal.Evolution.source_initial_positive_energy_zero_of_order _ _ hinit
  have hpos : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (w τ).scalarLp x :=
    hvalue.mono fun τ ht => ht.mono fun x hx => hx.symm ▸ le_max_right _ _
  have hforce := PParabolic.FunctionSpaces.Internal.Evolution.source_nonpositive_dual_forcing F w hF hw hpos hFnonpos
  intro t
  have hE := Wiener.Evolution.external_positive_part_energy_all_endpoints hl hbt J U V u v ut vt F w
    hu hv hut hvt hF hw hU hV hweakU hweakV hvalue hineq (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1
  rw [hzero,zero_add] at hE
  have hD : 0 ≤ ∫ τ, ∫ x, PParabolic.Equation.Internal.Evolution.positivePartDissipation (u τ) (v τ) x ∂PParabolic.FunctionSpaces.spatialMeasure D
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t :=
    integral_nonneg fun τ => integral_nonneg fun x => PParabolic.Equation.Internal.Evolution.positivePartDissipation_nonneg _ _ x
  have hFP : (∫ τ, F τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) ≤ 0 :=
    hforce.2.2 (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t
  have he0 : PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U-V) t) 0 = 0 :=
    le_antisymm (by linarith only [hE,hD,hFP]) (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg _ _)
  have hn : ‖Lp.posPart ((U-V) t)‖ = 0 := by
    have he := he0
    rw [PParabolic.Analysis.Internal.Analysis.positivePartEnergy,sub_zero] at he
    exact (sq_eq_zero_iff).mp ((mul_eq_zero.mp he).resolve_left (by norm_num))
  refine ⟨hn,?_⟩
  have ho := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp he0
  filter_upwards [ho,Lp.coeFn_sub (U t) (V t),Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)]
    with x hx hs hz
  change (U t-V t) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x at hx
  rw [hs,Pi.sub_apply,hz] at hx
  exact sub_nonpos.mp hx

/-- The same order conclusion under the source vanishing positive-norm limit
as the initial time is approached through the actual open interval. -/
private theorem external_positive_part_order_of_initial_limit
    (hFnonpos : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ z.scalarLp x) → F τ z ≤ 0)
    (hlim : Tendsto (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => ‖Lp.posPart (PParabolic.FunctionSpaces.Evolution.HPath.interior (U-V) τ)‖)
      (Filter.comap (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (𝓝 b)) (𝓝 0)) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ‖Lp.posPart ((U-V) t)‖ = 0 ∧
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, U t x ≤ V t x := by
  have hz := PParabolic.FunctionSpaces.Internal.Evolution.positivePart_initial_energy_zero_of_limit hbt U V hlim
  have ho := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp hz
  have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ V (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x := by
    filter_upwards [ho,Lp.coeFn_sub (U (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (V (PParabolic.FunctionSpaces.Evolution.initialTime hbt)),
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hs hz
    change (U (PParabolic.FunctionSpaces.Evolution.initialTime hbt)-V (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x at hx
    rw [hs,Pi.sub_apply,hz] at hx
    exact sub_nonpos.mp hx
  exact PParabolic.Equation.Internal.Evolution.external_positive_part_order hl hbt J U V u v ut vt F w
    hu hv hut hvt hF hw hU hV hweakU hweakV hvalue hineq hFnonpos hi

/-- The complete source positive-part energy inequality and both comparison
alternatives, with genuine integrability and order of the original profiles. -/
theorem _root_.PParabolic.Equation.Internal.Evolution.external_positive_part_energy :
    Integrable (fun τ => ∫ x, PParabolic.Equation.Internal.Evolution.positivePartDissipation (u τ) (v τ) x ∂PParabolic.FunctionSpaces.spatialMeasure D)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable (fun τ => F τ (w τ)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U-V) t) 0 +
        (∫ τ, ∫ x, PParabolic.Equation.Internal.Evolution.positivePartDissipation (u τ) (v τ) x ∂PParabolic.FunctionSpaces.spatialMeasure D
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ≤ PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U-V) s) 0 +
        ∫ τ, F τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
    (∀ _hFnonpos : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ z.scalarLp x) → F τ z ≤ 0,
      ((Lp.posPart ((U-V) (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) = 0) ∨
        Tendsto (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => ‖Lp.posPart (PParabolic.FunctionSpaces.Evolution.HPath.interior (U-V) τ)‖)
          (Filter.comap (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (𝓝 b)) (𝓝 0)) →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ‖Lp.posPart ((U-V) t)‖ = 0 ∧
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, U t x ≤ V t x) ∧
      ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (u τ).val.fst x ≤ (v τ).val.fst x) := by
  obtain ⟨_,hD,hforce,_⟩ := hineq.physical_interval hl hbt hu hv hut hvt hF hw hvalue
  refine ⟨hD,hforce,Wiener.Evolution.external_positive_part_energy_all_endpoints hl hbt J U V u v ut vt F w
    hu hv hut hvt hF hw hU hV hweakU hweakV hvalue hineq,?_⟩
  intro hFnonpos hinitial
  have hord : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ‖Lp.posPart ((U-V) t)‖ = 0 ∧
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, U t x ≤ V t x := by
    rcases hinitial with hi | hlim
    · exact PParabolic.Equation.Internal.Evolution.external_positive_part_order hl hbt J U V u v ut vt F w
        hu hv hut hvt hF hw hU hV hweakU hweakV hvalue hineq hFnonpos
          (PParabolic.FunctionSpaces.Internal.Evolution.source_initial_order_of_positivePart_zero _ _ hi)
    · exact Wiener.Evolution.external_positive_part_order_of_initial_limit hl hbt J U V u v ut vt F w
        hu hv hut hvt hF hw hU hV hweakU hweakV hvalue hineq hFnonpos hlim
  refine ⟨hord,?_⟩
  filter_upwards [hU,hV] with τ huτ hvτ
  filter_upwards [huτ,hvτ,(hord (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)).2] with x hux hvx hx
  rw [hux,hvx]
  exact hx

/-- Product-measure form of comparison for the original jointly measurable
representatives. The representation equalities identify the same original
Bochner data; no pointwise values are chosen by the theorem. -/
theorem _root_.PParabolic.Equation.Internal.Evolution.external_positive_part_order_product
    (hFnonpos : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ z.scalarLp x) → F τ z ≤ 0)
    (hinitial : Lp.posPart ((U-V) (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) = 0 ∨
      Tendsto (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => ‖Lp.posPart (PParabolic.FunctionSpaces.Evolution.HPath.interior (U-V) τ)‖)
        (Filter.comap (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (𝓝 b)) (𝓝 0))
    (Ur Vr : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (hUr : StronglyMeasurable Ur) (hVr : StronglyMeasurable Vr)
    (hur : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (u τ).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => Ur (x,τ))
    (hvr : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (v τ).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => Vr (x,τ)) :
    ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, Ur y ≤ Vr y := by
  have h := PParabolic.Equation.Internal.Evolution.external_positive_part_energy hl hbt J U V u v ut vt F w
    hu hv hut hvt hF hw hU hV hweakU hweakV hvalue hineq
  exact PParabolic.FunctionSpaces.Internal.Evolution.source_profile_order_product u v ((h.2.2.2 hFnonpos hinitial).2)
    Ur Vr hUr hVr hur hvr

end OriginalData
end Wiener.Evolution
end
