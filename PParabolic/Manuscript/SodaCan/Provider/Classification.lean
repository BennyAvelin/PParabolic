/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.Data.Real.Basic
public import Mathlib.Topology.Basic
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import PParabolic.Examples.SodaCan.Geometry
public import PParabolic.Examples.SodaCan.Irregular
public import PParabolic.Perron.API.IsRegularBoundaryPoint

import PParabolic.Analysis.ConjugateExponent
import PParabolic.Examples.SodaCan.CriticalDimension
import PParabolic.Examples.SodaCan.DegenerateEndpoint
import PParabolic.Examples.SodaCan.DoubleCriticalEndpoint
import PParabolic.Examples.SodaCan.Geometry
import PParabolic.Examples.SodaCan.HeatClassification
import PParabolic.Examples.SodaCan.Irregularity
import PParabolic.Examples.SodaCan.LowExponentClassification
import PParabolic.Examples.SodaCan.StrictSingularEndpoint
import PParabolic.Examples.SodaCan.Supercritical
import PParabolic.Perron.Perron.SodaCanInterfaces

/-! Theorem 1.1 in arXiv:2610.06497v1 classifies regularity for power soda-can domains. -/

public section

namespace PParabolic.Internal.SodaCan

/-- For 2 < p < n and 0 < l < p, the all-height irregularity theorem supplies the irregular origin
case of the classification on power soda-can domains of positive height. -/
theorem classification_degenerate_below_application {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (l θ : ℝ) (hl : 0 < l) (hlp : l < p.val) (hθ : 0 < θ) :
    ¬ PParabolic.IsRegularBoundaryPoint p
      (PParabolic.Examples.cuspDomain (n := n) l θ)
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        hn l θ hl hθ).2.2.2.2⟩ := by
  have hnot := PParabolic.Examples.SodaCan.Irregularity.origin_irregular_all_heights
    hn p (ne_of_gt hp) hpn hl hlp hθ
  intro hregular
  exact hnot ((PParabolic.Perron.SodaCan.sourceRegularity_iff_public hn p
    (PParabolic.Examples.cuspDomain (n := n) l θ)
    ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
      hn l θ hl hθ).2.2.2.2⟩).mpr hregular)

/-- In dimension at least two and for positive cusp exponent and height, the exponent, dimension and
l/p partition in Theorem 1.1 characterizes regularity at the explicit frontier point. -/
theorem classification_partition {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ) :
    PParabolic.IsRegularBoundaryPoint p
      (PParabolic.Examples.cuspDomain (n := n) l θ)
      ⟨0, PParabolic.Examples.sodaCan_origin_mem_frontier_all_parameters
        hn l θ hl hθ⟩ ↔
      (p.val < 2 * (n : ℝ) / ((n : ℝ) + 1) ∧ p.val < l) ∨
        (2 * (n : ℝ) / ((n : ℝ) + 1) ≤ p.val ∧
          p.val < (n : ℝ) ∧ p.val ≤ l) ∨
        (n : ℝ) ≤ p.val := by
  let Θ := PParabolic.Examples.cuspDomain (n := n) l θ
  let ξ : frontier Θ := ⟨0,
    PParabolic.Examples.sodaCan_origin_mem_frontier_all_parameters
      hn l θ hl hθ⟩
  let ξGeom : frontier Θ := ⟨0,
    (PParabolic.Examples.sodaCan_geometry_all_parameters
      hn l θ hl hθ).2.2.2.2⟩
  have hξ : ξ = ξGeom := by
    apply Subtype.ext
    rfl
  let pStar : ℝ := 2 * (n : ℝ) / ((n : ℝ) + 1)
  change PParabolic.IsRegularBoundaryPoint p Θ ξ ↔
    (p.val < pStar ∧ p.val < l) ∨
      (pStar ≤ p.val ∧ p.val < (n : ℝ) ∧ p.val ≤ l) ∨
      (n : ℝ) ≤ p.val
  have regular_to_geometry :
      PParabolic.IsRegularBoundaryPoint p Θ ξ →
        PParabolic.IsRegularBoundaryPoint p Θ ξGeom := by
    intro hregular
    rw [← hξ]
    exact hregular
  have regular_from_geometry :
      PParabolic.IsRegularBoundaryPoint p Θ ξGeom →
        PParabolic.IsRegularBoundaryPoint p Θ ξ := by
    intro hregular
    rw [hξ]
    exact hregular
  have hcriticalBounds := PParabolic.Perron.SodaCan.criticalExponent_bounds hn
  have hpStar_lt_n : pStar < (n : ℝ) :=
    lt_of_lt_of_le hcriticalBounds.2 (by exact_mod_cast hn)
  constructor
  · intro hregular
    by_cases hlow : p.val < pStar
    · by_cases habove : p.val < l
      · exact Or.inl ⟨hlow, habove⟩
      · have hlow' : p.val <
          PParabolic.Examples.SodaCan.LowExponentClassification.pStar n := by
          simpa [PParabolic.Examples.SodaCan.LowExponentClassification.pStar,
            pStar, PParabolic.Perron.SodaCan.criticalExponent] using hlow
        have hnot :=
          PParabolic.Examples.SodaCan.LowExponentClassification.low_at_or_below_irregular
            hn p hlow' hl (le_of_not_gt habove) hθ
        exact False.elim (hnot (regular_to_geometry hregular))
    · have hstar : pStar ≤ p.val := le_of_not_gt hlow
      by_cases hpn : p.val < (n : ℝ)
      · by_cases hpTwo : p.val = 2
        · have hpHeat : p =
            PParabolic.Examples.SodaCan.HeatClassification.heatExponent := by
            exact PParabolic.Exponent.ext (by
              simpa [PParabolic.Examples.SodaCan.HeatClassification.heatExponent]
                using hpTwo)
          subst p
          by_cases htwo_le_l : (2 : ℝ) ≤ l
          · exact Or.inr (Or.inl ⟨by simpa using hstar, hpn, htwo_le_l⟩)
          · have hl2 : l < 2 := lt_of_not_ge htwo_le_l
            have hn3 : 3 ≤ n := by
              have hnr : (2 : ℝ) < (n : ℝ) := by
                simpa [PParabolic.Examples.SodaCan.HeatClassification.heatExponent]
                  using hpn
              have hnNat : 2 < n := by exact_mod_cast hnr
              omega
            have hnot :=
              PParabolic.Examples.SodaCan.HeatClassification.heat_origin_irregular
                hn3 hl hl2 hθ
            have hregularLegacy :=
              (PParabolic.Perron.SodaCan.sourceRegularity_iff_public
                (by omega) PParabolic.Examples.SodaCan.HeatClassification.heatExponent
                Θ ξGeom).mpr (regular_to_geometry hregular)
            exact False.elim (hnot hregularLegacy)
        · by_cases hpBelowTwo : p.val < 2
          · by_cases hple : p.val ≤ l
            · exact Or.inr (Or.inl ⟨hstar, hpn, hple⟩)
            · have hlp : l < p.val := lt_of_not_ge hple
              have hnot :=
                PParabolic.Examples.SodaCan.Irregularity.origin_irregular_all_heights
                  hn p (ne_of_lt hpBelowTwo) hpn hl hlp hθ
              have hregularLegacy :=
                (PParabolic.Perron.SodaCan.sourceRegularity_iff_public
                  hn p Θ ξGeom).mpr (regular_to_geometry hregular)
              exact False.elim (hnot hregularLegacy)
          · have hpAboveTwo : 2 < p.val :=
              lt_of_le_of_ne (le_of_not_gt hpBelowTwo) (Ne.symm hpTwo)
            by_cases hple : p.val ≤ l
            · exact Or.inr (Or.inl ⟨hstar, hpn, hple⟩)
            · have hlp : l < p.val := lt_of_not_ge hple
              exact False.elim
                (classification_degenerate_below_application
                  hn p hpAboveTwo hpn l θ hl hlp hθ
                  (regular_to_geometry hregular))
      · exact Or.inr (Or.inr (le_of_not_gt hpn))
  · intro hclassification
    rcases hclassification with hlow | hmiddle | hsuper
    · rcases hlow with ⟨hp, hpl⟩
      have hp' : p.val <
          PParabolic.Examples.SodaCan.LowExponentClassification.pStar n := by
        simpa [PParabolic.Examples.SodaCan.LowExponentClassification.pStar,
          pStar, PParabolic.Perron.SodaCan.criticalExponent] using hp
      exact regular_from_geometry
        (PParabolic.Examples.SodaCan.LowExponentClassification.low_above_regular
          hn p hp' hl hpl hθ)
    · rcases hmiddle with ⟨hstar, hpn, hple⟩
      by_cases hpTwo : p.val = 2
      · have hpHeat : p =
          PParabolic.Examples.SodaCan.HeatClassification.heatExponent := by
          exact PParabolic.Exponent.ext (by
            simpa [PParabolic.Examples.SodaCan.HeatClassification.heatExponent]
              using hpTwo)
        subst p
        have hn3 : 3 ≤ n := by
          have hnr : (2 : ℝ) < (n : ℝ) := by
            simpa [PParabolic.Examples.SodaCan.HeatClassification.heatExponent]
              using hpn
          have hnNat : 2 < n := by exact_mod_cast hnr
          omega
        exact regular_from_geometry
          (PParabolic.Examples.SodaCan.HeatClassification.heat_origin_regular_higher
            hn3 hple hθ)
      · by_cases hpBelowTwo : p.val < 2
        · by_cases hpCritical : p.val = pStar
          · have hpCritical' : p.val =
              PParabolic.Examples.SodaCan.StrictSingularEndpoint.critical n := by
              simpa [PParabolic.Examples.SodaCan.StrictSingularEndpoint.critical,
                pStar, PParabolic.Perron.SodaCan.criticalExponent] using hpCritical
            have hdouble :=
              PParabolic.Examples.SodaCan.DoubleCriticalEndpoint.doubleCritical_classification
                hn p hpCritical' l θ hl hθ
            exact regular_from_geometry (hdouble.2 hple)
          · have hpStarStrict : pStar < p.val :=
              lt_of_le_of_ne hstar (Ne.symm hpCritical)
            have hpCritical :
                PParabolic.Examples.SodaCan.StrictSingularEndpoint.critical n < p.val := by
              simpa [PParabolic.Examples.SodaCan.StrictSingularEndpoint.critical,
                pStar, PParabolic.Perron.SodaCan.criticalExponent] using hpStarStrict
            by_cases heq : l = p.val
            · subst l
              have hlegacy :=
                PParabolic.Examples.SodaCan.StrictSingularEndpoint.origin_regular_singular_strict
                  hn p hpCritical hpBelowTwo hθ
              have hregular :=
                (PParabolic.Perron.SodaCan.sourceRegularity_iff_public
                  hn p Θ ξGeom).mp hlegacy
              exact regular_from_geometry hregular
            · have hneq : p.val ≠ l := by
                intro heq'
                exact heq heq'.symm
              have hplt : p.val < l := lt_of_le_of_ne hple hneq
              have hlegacy :=
                PParabolic.Examples.SodaCan.StrictSingularEndpoint.origin_regular_singular_above
                  hn p hpBelowTwo hplt hθ
              have hregular :=
                (PParabolic.Perron.SodaCan.sourceRegularity_iff_public
                  hn p Θ ξGeom).mp hlegacy
              exact regular_from_geometry hregular
        · have hpAboveTwo : 2 < p.val :=
            lt_of_le_of_ne (le_of_not_gt hpBelowTwo) (Ne.symm hpTwo)
          by_cases heq : l = p.val
          · subst l
            have hregular :=
              PParabolic.Examples.SodaCan.DegenerateEndpoint.regular_all_heights_of_exponent_le_shape
                hn p hpAboveTwo (le_of_lt hpn) p.val θ p.pos le_rfl hθ
            exact regular_from_geometry hregular
          · have hneq : p.val ≠ l := by
              intro heq'
              exact heq heq'.symm
            have hplt : p.val < l := lt_of_le_of_ne hple hneq
            exact regular_from_geometry
              (PParabolic.Examples.SodaCan.degenerateAbove_regular_native
                hn p hpAboveTwo hpn l θ hl hplt hθ)
    · by_cases hpnEq : p.val = (n : ℝ)
      · by_cases hpTwo : p.val = 2
        · have hnEq : n = 2 := by
            have hnr : (n : ℝ) = 2 := by linarith
            exact_mod_cast hnr
          subst n
          have hpHeat : p =
            PParabolic.Examples.SodaCan.HeatClassification.heatExponent := by
            exact PParabolic.Exponent.ext (by
              simpa [PParabolic.Examples.SodaCan.HeatClassification.heatExponent]
                using hpTwo)
          subst p
          exact regular_from_geometry
            (PParabolic.Examples.SodaCan.HeatClassification.heat_origin_regular_planar
              hl hθ)
        · have h2le : (2 : ℝ) ≤ p.val := by
            have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          have hpAboveTwo : 2 < p.val :=
            lt_of_le_of_ne h2le (Ne.symm hpTwo)
          by_cases hlt : l < p.val
          · exact regular_from_geometry
              (PParabolic.Examples.SodaCan.CriticalDimension.critical_below_regular
                hn p hpAboveTwo hpnEq l θ hl hlt hθ)
          · by_cases heq : l = p.val
            · subst l
              exact regular_from_geometry
                (PParabolic.Examples.SodaCan.DegenerateEndpoint.classification_endpoint_application
                  hn p hpAboveTwo hpnEq θ hθ)
            · have hneq : p.val ≠ l := by
                intro heq'
                exact heq heq'.symm
              have hplt : p.val < l := lt_of_le_of_ne (le_of_not_gt hlt) hneq
              exact regular_from_geometry
                (PParabolic.Examples.SodaCan.DegenerateEndpoint.bbgp15_p_eq_n_application
                  hn p hpAboveTwo hpnEq l θ hl hplt hθ)
      · have hpAboveN : (n : ℝ) < p.val :=
          lt_of_le_of_ne hsuper (Ne.symm hpnEq)
        have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hpAboveTwo : 2 < p.val := lt_of_le_of_lt hnR hpAboveN
        exact regular_from_geometry
          (PParabolic.Examples.SodaCan.known_supercritical_regular
            hn p hpAboveTwo hpAboveN l θ hl hθ)

/-- Theorem 1.1 of arXiv:2610.06497v1, assembled from the source's exhaustive
case split at arbitrary positive height. -/
theorem classification {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ) :
    let Θ := PParabolic.Examples.cuspDomain (n := n) l θ
    let pStar : ℝ := 2 * (n : ℝ) / ((n : ℝ) + 1)
    ∃ h0 : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ,
      PParabolic.IsRegularBoundaryPoint p Θ ⟨0, h0⟩ ↔
        (p.val < pStar ∧ p.val < l) ∨
        (pStar ≤ p.val ∧ p.val < (n : ℝ) ∧ p.val ≤ l) ∨
        (n : ℝ) ≤ p.val := by
  let h0 := PParabolic.Examples.sodaCan_origin_mem_frontier_all_parameters
    hn l θ hl hθ
  refine ⟨h0, ?_⟩
  simpa [PParabolic.Perron.SodaCan.criticalExponent] using
    classification_partition hn p l θ hl hθ

end PParabolic.Internal.SodaCan
