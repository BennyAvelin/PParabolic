/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Lower.Exponent
public import PParabolic.Analysis.EssentialLowerLimit
import PParabolic.Regularity.Singular.Lower.AnnularFlux
import PParabolic.Regularity.Singular.Lower.FluxConclusion
import PParabolic.Regularity.Singular.Lower.Extension
import PParabolic.Regularity.Singular.Lower.RealInfimum
import PParabolic.Regularity.Singular.Lower.WeightedMass
import PParabolic.Regularity.Singular.Mass
import PParabolic.Regularity.Singular.Reflection
import PParabolic.Regularity.Singular.TimeComparison
import PParabolic.Existence.Reaction.IntervalPreservation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Lower
end Wiener.LocalEnergy.Singular.Lower


/-! The complete singular energy lower estimate from original source data.
-/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff
namespace Wiener.LocalEnergy.Singular.Lower
open Evolution

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_energy_lower_constants :
  ∀ (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (_hpHigh : p.val < 2),
    ∃ cStar c : ℝ, 0 < cStar ∧ 0 < c ∧
    ∀ (R T M : ℝ) (_hR : 0 < R) (hT : 0 < T)
      (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (6 * R)))
      (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (6 * R)) 0 T),
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6 * R)),
        0 ≤ u0 x ∧ u0 x ≤ M) →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6 * R)),
        x ∉ PParabolic.euclideanBall R → u0 x = 0) →
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (6 * R))
        (PParabolic.Analysis.isBounded_euclideanBall (6 * R)) (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
        hT u0 (fun _ _ _ => 0) u →
      0 < (∫ x in PParabolic.euclideanBall R, u0 x) →
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, 0 < t.val →
        t.val ≤ cStar * R ^ (p.val - (n : ℝ) * (2 - p.val)) *
          (∫ x in PParabolic.euclideanBall R, u0 x) ^ (2 - p.val) →
        ((c * (t.val / R ^ p.val) ^ (1 / (2 - p.val)) : ℝ) : EReal) ≤
          essInf (fun x => (u t x : EReal)) (volume.restrict (PParabolic.euclideanBall R)) := by
  intro n hn p hpLow hpHigh
  let hp := PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow
  have hmass := PParabolic.Regularity.Internal.Legacy.LocalEnergy.Singular.exists_mass_extinction_constants n hn p hpLow hpHigh
  dsimp only at hmass
  obtain ⟨cStar,C,hcStar,hC,hmass⟩ := hmass
  obtain ⟨K,hK,hflux⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_annular_lower_flux_constant n hn p hp C hC
  obtain ⟨c,hc,hscalar⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_lower_constant_of_flux_bound n p.val K C
    p.one_lt hpHigh hK hC
  refine ⟨cStar,c,hcStar,hc,?_⟩
  intro R T M hR hT u0 u hi hs hsol hm t ht hcritical
  let m := ∫ x in PParabolic.euclideanBall R, u0 x
  let scale := R^(p.val-(n:ℝ)*(2-p.val))*m^(2-p.val)
  let Te := C*scale
  have hm0 : 0 < m := hm
  have hscale : 0 < scale := mul_pos (Real.rpow_pos_of_pos hR _)
    (Real.rpow_pos_of_pos hm0 _)
  have hTe : 0 < Te := mul_pos hC hscale
  let Tbig := T+Te+1
  have hTbig : 0 < Tbig := by dsimp only [Tbig]; linarith only [hT,hTe]
  have hTTbig : T ≤ Tbig := by dsimp only [Tbig]; linarith only [hTe]
  have hTeTbig : Te ≤ Tbig := by dsimp only [Tbig]; linarith only [hT]
  obtain ⟨v,hv,hvu⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_ball_evolution_extension n hn p hp (6*R) T Tbig
    (mul_pos (by norm_num) hR) hT hTTbig u0 u hsol
  let s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 Tbig := PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hTTbig t
  let e : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 Tbig := ⟨Te,hTe.le,hTeTbig⟩
  have hsval : s.val = t.val := rfl
  have hs0 : 0 < s.val := ht
  have hvs : v s = u t := congrArg (fun w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (6*R)) 0 T => w t) hvu
  obtain ⟨χ,hχ,hcχ,hsχ,hχ01,hχ1,hχK,hχmass⟩ := hmass R hR
  obtain ⟨hpersist,hextinct⟩ := hχmass Tbig hTbig M u0 v hi hs hv hm
  have hpers : m/2 ≤ ∫ x, v s x*χ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)) :=
    hpersist s hs0 (by rw [hsval]; simpa only [mul_assoc] using hcritical)
  have hve : v e = 0 := hextinct e le_rfl
  have hse : s.val < e.val := by
    by_contra hnot
    have hzero : v s = 0 := hextinct s (le_of_not_gt hnot)
    have hzMass := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.weighted_mass_eq_zero_of_eq_zero (v s) χ hzero
    rw [hzMass] at hpers
    linarith only [hpers,hm0]
  have hzeroReaction : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction (PParabolic.euclideanBall (n := n) (6*R))
      0 Tbig 0 (fun _ _ _ => 0) := by
    exact ⟨⟨fun _ => measurable_const.nullMeasurable,
      Eventually.of_forall fun _ => continuous_const⟩,
      Eventually.of_forall fun _ =>
        ⟨fun _ => by simp only [abs_zero,le_refl],antitone_const⟩⟩
  have hclosed := hv.interval_invariant hp hTbig hzeroReaction hi
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => le_rfl)
  have hsmall : PParabolic.euclideanBall (n := n) R ⊆ PParabolic.euclideanBall (6*R) := by
    intro x hx
    change PParabolic.spatialLength x < 6*R
    linarith only [show PParabolic.spatialLength x < R from hx,hR]
  have hbBounds : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), 0 ≤ v s x ∧ v s x ≤ M :=
    ae_restrict_of_ae_restrict_of_subset hsmall (hclosed s)
  let b := essInf (fun x : PParabolic.Space n => v s x) (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R))
  have hb0 : 0 ≤ b := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.real_essInf_nonneg_of_ae_bounds _ (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.spatialMeasure_ball_ne_zero hR)
    (fun x => v s x) M hbBounds
  have hbE : (b : EReal) = essInf (fun x => (v s x : EReal))
      (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.coe_essInf_eq_essInf_coe_of_ae_bounds _ (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.spatialMeasure_ball_ne_zero hR)
      (fun x => v s x) M hbBounds
  have hreflect := PParabolic.Regularity.Internal.LocalEnergy.Singular.energy_reflection_essSup_le_essInf
    n hn p hpLow hpHigh R Tbig hR hTbig u0 M hi hs v hv s
  let A : Set (PParabolic.Space n) := {x | 3*R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 6*R}
  have hAD : A ⊆ PParabolic.euclideanBall (6*R) := fun _ hx => hx.2
  have hAM : ∀ᵐ x ∂volume.restrict A, v s x ≤ M :=
    ae_restrict_of_ae_restrict_of_subset hAD ((hclosed s).mono fun _ hx => hx.2)
  have hAb : ∀ᵐ x ∂volume.restrict A, v s x ≤ b :=
    (ae_le_essSup (isBoundedUnder_of_eventually_le hAM)).mono fun _ hx => hx.trans hreflect
  have hAmeas : MeasurableSet A :=
    ((isOpen_Ioo.preimage (PParabolic.Regularity.LocalEnergy.Annular.continuous_spatialLength n))).measurableSet
  have hAglobal : ∀ᵐ x ∂volume, x ∈ A → v s x ≤ b := (ae_restrict_iff' hAmeas).mp hAb
  have hAplus : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)),
      (3*R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 9*R/2) → v s x ≤ b := by
    filter_upwards [ae_restrict_of_ae hAglobal] with x hx hxin
    apply hx
    exact ⟨hxin.1,by linarith only [hxin.2,hR]⟩
  let H := (Te/s.val)^(1/(2-p.val))*b
  have hH : 0 ≤ H := mul_nonneg
    (Real.rpow_nonneg (div_nonneg hTe.le hs0.le) _) hb0
  have hδ : 0 ≤ 1/(2-p.val) := (one_div_pos.mpr (sub_pos.mpr hpHigh)).le
  have hheight : ∀ τ : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 Tbig, s.val ≤ τ.val → τ.val ≤ e.val →
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)),
        (3*R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 9*R/2) → v τ x ≤ H := by
    intro τ hsτ hτe
    have htime := PParabolic.Regularity.Internal.LocalEnergy.Singular.energy_time_order n hn p hpLow hpHigh
      R Tbig hR hTbig u0 M hi hs v hv s τ hs0 hsτ
    have hτnonneg : 0 ≤ (τ.val/s.val)^(1/(2-p.val)) :=
      Real.rpow_nonneg (div_nonneg τ.property.1 hs0.le) _
    have hτTe : (τ.val/s.val)^(1/(2-p.val)) ≤ (Te/s.val)^(1/(2-p.val)) :=
      Real.rpow_le_rpow (div_nonneg τ.property.1 hs0.le)
        ((div_le_div_iff_of_pos_right hs0).mpr hτe) hδ
    filter_upwards [htime,hAplus] with x hx hxb hxin
    exact hx.trans ((mul_le_mul_of_nonneg_left (hxb hxin) hτnonneg).trans
      (mul_le_mul_of_nonneg_right hτTe hb0))
  have hphysical := hflux R hR χ hχ hcχ hsχ hχ1 hχK
    Tbig M hTbig u0 v hi hv s e hse.le hTe H hH hheight
  have hzeroMass := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.weighted_mass_eq_zero_of_eq_zero (v e) χ hve
  rw [hzeroMass,sub_zero] at hphysical
  have hraw : m/2 ≤ K*R^((n:ℝ)-1)*(Te^(1/p.val)*H^(2*((p.val-1)/p.val))+
      Te*R^(-(p.val-1))*H^(p.val-1)) :=
    hpers.trans ((le_abs_self _).trans hphysical)
  have hexp : 2*((p.val-1)/p.val) = 2*(p.val-1)/p.val := by ring
  have hraw' : m/2 ≤ K*(R^((n:ℝ)-1)*
      (Te^(1/p.val)*(((Te/s.val)^(1/(2-p.val)))*b)^(2*(p.val-1)/p.val)+
        Te*R^(-(p.val-1))*(((Te/s.val)^(1/(2-p.val)))*b)^(p.val-1))) := by
    simpa only [H,hexp,mul_assoc] using hraw
  have hbLower : c*(s.val/R^p.val)^(1/(2-p.val)) ≤ b :=
    hscalar R m s.val Te b hR hm0 hs0 hTe hb0
      (by simpa only [Te,scale,mul_assoc] using
        (le_refl (C*R^(p.val-(n:ℝ)*(2-p.val))*m^(2-p.val)))) hraw'
  rw [hvs] at hbE
  simpa only [hsval] using (EReal.coe_le_coe_iff.mpr hbLower).trans_eq hbE

end Wiener.LocalEnergy.Singular.Lower
