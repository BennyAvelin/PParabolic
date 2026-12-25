/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.OriginalMoments
public import PParabolic.Regularity.Degenerate.ReplacementFlux.RegionalEnergy
public import PParabolic.Regularity.Degenerate.ReplacementFlux.PrincipalRestriction
public import PParabolic.Regularity.Degenerate.ReplacementFlux.WeightedEnergyAbsorption
public import PParabolic.Regularity.Degenerate.ReplacementFlux.SpatialCutoff
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity
open Evolution
/-- The COMPLETE original data produce the SAME raw replacement with weighted
energy, actual smoothing and the quantitative regularized J1 bound. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_replacement_with_regularized_power_moments
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ c Cj Cj2 : ℝ, 0 < c ∧ 0 < Cj ∧ 0 < Cj2 ∧ ∀ (R : ℝ) (_hR : 0 < R) (b T : ℝ) (hbt : b < T),
    let D := PParabolic.euclideanBall (n := n) (4*R)
    let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) (4*R)
    let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) (4*R)
    let hp := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
    ∀ (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
      (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ),
      ContinuousOn U (D ×ˢ Set.univ) →
      (∃ M : ℝ, ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → |U y| ≤ M) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.Space n → ℝ)) →
      (∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → 0 ≤ U y) →
      MemLp f ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y) →
      (∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
        ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
          PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d ∧
          PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d) →
      ∃ v : PParabolic.FunctionSpaces.Evolution.HPath D b T,
      ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
      ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
      ∃ M : ℝ, 0 ≤ M ∧
        v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) ∧
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u ∧
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v z d ∧
        PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z d ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          0 ≤ (z t).val.fst x ∧ (z t).val.fst x ≤ M) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ PParabolic.FunctionSpaces.Evolution.HPath.interior v t x ∧ PParabolic.FunctionSpaces.Evolution.HPath.interior v t x ≤ U (x,t)) ∧
      ∃ (V0 : PParabolic.Space n × ℝ → ℝ) (G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V0 G0 ∧
        PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T V0 G0 ∧
        Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
        (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ V0 (y.1,y.2.val) ∧ V0 (y.1,y.2.val) ≤ U y) ∧
        essSup (fun t : ℝ => ∫ x in D, V0 (x,t)) (volume.restrict (Ioo b T)) ≤
          essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
            (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => V0 (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.fst : PParabolic.Space n → ℝ) ∧
          (fun x => G0 (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
      (∀ eps : ℝ, 0 < eps → (T-b)*((essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) + (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))+eps*(volume D).toReal)^(p.val-2) ≤ c*R^((n:ℝ)*(p.val-2)+p.val) →
        Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => (y.2.val-b)^(-(1:ℝ)/2)*(V0 (y.1,y.2.val)+eps)^(p.val/2))
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (2*R)) b T) ∧
        (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, (y.2.val-b)^(-(1:ℝ)/2)*(V0 (y.1,y.2.val)+eps)^(p.val/2)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (2*R)) b T) ≤
          Cj*((essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) + (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))+eps*(volume D).toReal)^(1+p.val*(p.val-2)/(2*((n:ℝ)*(p.val-2)+p.val)))*(T-b)^(p.val/(2*((n:ℝ)*(p.val-2)+p.val)))) ∧
      ∀ eps : ℝ, 0 < eps → (T-b)*((essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) + (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))+eps*(volume D).toReal)^(p.val-2) ≤ c*R^((n:ℝ)*(p.val-2)+p.val) →
      let L := (n:ℝ)*(p.val-2)+p.val
      let beta := (p.val-2)/(2*(p.val-1))
      let gamma := 1/(2*(p.val-1))
      Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => (V0 (y.1,y.2.val)+eps)^(beta-1)*‖G0 (y.1,y.2.val)‖^p.val*(y.2.val-b)^gamma)
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (2*R)) b T) ∧
      (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, (V0 (y.1,y.2.val)+eps)^(beta-1)*‖G0 (y.1,y.2.val)‖^p.val*(y.2.val-b)^gamma
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (2*R)) b T) ≤
        Cj2*((essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) + (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))+eps*(volume D).toReal)^(1+p.val*beta/L)*(T-b)^(gamma-(n:ℝ)*beta/L) := by
  obtain ⟨C0,cs,Cm,Cj,C1,C2,hC0,hcs,hCm,hCj,hC1,hC2,H⟩ :=
    PParabolic.Regularity.Internal.Necessity.exists_replacement_with_energy_smoothing_and_moments n hn p hp2
  obtain ⟨Ce,hCe,He⟩ := PParabolic.Regularity.Internal.Necessity.exists_regional_power_energy_constant p
  obtain ⟨K,hK,Hchi⟩ := PParabolic.Regularity.Internal.Necessity.exists_flux_spatial_cutoff_constant
  let beta := (p.val-2)/(2*(p.val-1))
  let gamma := 1/(2*(p.val-1))
  have hb : 0 < beta := (PParabolic.Regularity.Internal.Necessity.homogeneous_flux_beta_range p hp2).1
  have hb1 : beta ≤ 1 := (PParabolic.Regularity.Internal.Necessity.homogeneous_flux_beta_range p hp2).2.1.le
  have hg : 0 < gamma := (PParabolic.Regularity.Internal.Necessity.homogeneous_flux_beta_range p hp2).2.2.1
  let Cj2 := (2/beta)*((gamma/(1+beta))*C1+Ce*(beta^(1-p.val)*K^p.val*C2))
  have hCj2 : 0 < Cj2 := by
    dsimp only [Cj2]
    exact mul_pos (div_pos (by norm_num) hb) (add_pos_of_pos_of_nonneg
      (mul_pos (div_pos hg (by linarith)) hC1)
      (mul_nonneg hCe (mul_nonneg (mul_nonneg (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg hK.le _)) hC2.le)))
  refine ⟨min cs 1,Cj,Cj2,lt_min hcs zero_lt_one,hCj,hCj2,?_⟩
  intro R hR b T hbt
  dsimp only
  intro u U f hcont hbound hshare hnonneg hf hf0 henergy
  obtain ⟨v,z,d,M,hM,hinit,hlat,hE,heq,hr,horder,V0,G0,hraw,hweak,hfi,hpo,hmass,hs0,hsmoothed,hj1,hmom,hweighted⟩ :=
    H R hR b T hbt u U f hcont hbound hshare hnonneg hf hf0 henergy
  refine ⟨v,z,d,M,hM,hinit,hlat,hE,heq,hr,horder,V0,G0,hraw,hweak,hfi,hpo,hmass,hs0,?_,?_⟩
  · intro eps heps hs
    exact hj1 eps heps (hs.trans (mul_le_mul_of_nonneg_right (min_le_left cs 1) (Real.rpow_nonneg hR.le _)))
  · intro eps heps hs
    let D := PParabolic.euclideanBall (n := n) (4*R)
    let B := PParabolic.euclideanBall (n := n) (3*R)
    let B2 := PParabolic.euclideanBall (n := n) (2*R)
    let L := (n:ℝ)*(p.val-2)+p.val
    let S := essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) + (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)
    let Se := S+eps*(volume D).toReal
    let base := Se^(1+p.val*beta/L)*(T-b)^(gamma-(n:ℝ)*beta/L)
    have hBD : B ⊆ D := by intro x hx; change PParabolic.spatialLength x < 4*R; change PParabolic.spatialLength x < 3*R at hx; linarith
    have hB2D : B2 ⊆ D := by intro x hx; change PParabolic.spatialLength x < 4*R; change PParabolic.spatialLength x < 2*R at hx; linarith
    have hv := (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hraw.value_memLp).aestronglyMeasurable
    have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ V0 (x,t.val) ∧ V0 (x,t.val) ≤ M := by
      filter_upwards [hs0,hr] with t ht hrt
      filter_upwards [ht.1,hrt] with x hx hxr
      rwa [hx]
    have hvr : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ V0 (y.1,y.2.val) ∧ V0 (y.1,y.2.val) ≤ M :=
      (PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
        (fun _ => 0) (fun y => V0 (y.1,y.2.val)) aestronglyMeasurable_const hv
        (hsections.mono fun _ h => h.mono fun _ k => k.1)).and
      (PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
        (fun y => V0 (y.1,y.2.val)) (fun _ => M) hv aestronglyMeasurable_const
        (hsections.mono fun _ h => h.mono fun _ k => k.2))
    have hS := (PParabolic.Regularity.Internal.Necessity.ae_raw_mass_of_essSup_bound p (PParabolic.Analysis.isBounded_euclideanBall _) hbt V0 G0 hraw M S
      (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp hvr) hmass).1
    have hvol : 0 < (volume D).toReal := by
      simpa only [D,PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
        PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_pos (0 : PParabolic.Space n) (mul_pos (by norm_num : (0:ℝ)<4) hR)
    have hSe : 0 < Se := add_pos_of_nonneg_of_pos hS (mul_pos heps hvol)
    have hsmall : (T-b)*Se^(p.val-2) ≤ cs*R^L := hs.trans
      (mul_le_mul_of_nonneg_right (min_le_left cs 1) (Real.rpow_nonneg hR.le _))
    have hunit : (T-b)*Se^(p.val-2) ≤ R^L := by
      simpa only [one_mul] using hs.trans (mul_le_mul_of_nonneg_right (min_le_right cs 1) (Real.rpow_nonneg hR.le _))
    obtain ⟨hm1,hm2⟩ := hmom eps heps hsmall
    obtain ⟨chi,hchi,hc,hschi,h01,hone,hgrad⟩ := Hchi n R hR
    have hreg := He hn (PParabolic.Analysis.isOpen_euclideanBall _) (PParabolic.Analysis.isBounded_euclideanBall _) (PParabolic.Analysis.isOpen_euclideanBall (n := n) (3*R)).measurableSet hBD
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2) hbt v z d hE heq M hM hr beta eps gamma hb hb1 heps hg
      chi hchi hc hschi h01 V0 G0 hraw hs0 (K/R) _ _ (div_nonneg hK.le hR.le) hgrad hm1.1 hm2.1 hm1.2 hm2.2
    have hprincipal := PParabolic.Regularity.Internal.Necessity.restrict_power_principal p (PParabolic.Analysis.isOpen_euclideanBall (n := n) (2*R)).measurableSet hB2D b T beta gamma
      (fun y => V0 (y.1,y.2.val)+eps) (fun y => G0 (y.1,y.2.val))
      (hvr.mono fun _ h => by linarith [h.1]) chi (fun x => (h01 x).1) hone
      (by simpa only [mul_assoc] using hreg.1)
    have hratio := PParabolic.Regularity.Internal.Necessity.homogeneous_cutoff_moment_bound n p hp2 R (T-b) Se
      (Ce*(beta^(1-p.val)*K^p.val*C2)) hR (sub_pos.mpr hbt) hSe
      (mul_nonneg hCe (mul_nonneg (mul_nonneg (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg hK.le _)) hC2.le)) hunit
    have heK : (K/R)^p.val = K^p.val*R^(-p.val) := by
      rw [Real.div_rpow hK.le hR.le,Real.rpow_neg hR.le,div_eq_mul_inv]
    have hbound : (beta/2)*(∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, (y.2.val-b)^gamma*
        ((V0 (y.1,y.2.val)+eps)^(beta-1)*‖G0 (y.1,y.2.val)‖^p.val*(chi y.1)^p.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
        ((gamma/(1+beta))*C1)*base+Ce*((beta^(1-p.val)*K^p.val*C2)*base) := by
      apply hreg.2.trans
      rw [heK]
      calc
        _ = ((gamma/(1+beta))*C1)*base+
            (Ce*(beta^(1-p.val)*K^p.val*C2))*
              (R^(-p.val)*Se^(1+p.val*(p.val-2+beta)/L)*(T-b)^(1+gamma-(n:ℝ)*(p.val-2+beta)/L)) := by
                dsimp only [base]; ring
        _ ≤ _ := by
          have hh : (Ce*(beta^(1-p.val)*K^p.val*C2))*
              (R^(-p.val)*Se^(1+p.val*(p.val-2+beta)/L)*(T-b)^(1+gamma-(n:ℝ)*(p.val-2+beta)/L)) ≤
              Ce*((beta^(1-p.val)*K^p.val*C2)*base) := by
            simpa only [base,mul_assoc] using hratio
          exact add_le_add le_rfl hh
    refine ⟨hprincipal.1,?_⟩
    have hpr : (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, (V0 (y.1,y.2.val)+eps)^(beta-1)*‖G0 (y.1,y.2.val)‖^p.val*(y.2.val-b)^gamma ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B2 b T) ≤
        (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, (y.2.val-b)^gamma*((V0 (y.1,y.2.val)+eps)^(beta-1)*‖G0 (y.1,y.2.val)‖^p.val*(chi y.1)^p.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
      simpa only [mul_assoc] using hprincipal.2
    simpa only [Cj2,base,mul_assoc] using PParabolic.Regularity.Internal.Necessity.weighted_energy_absorption beta _ _ ((gamma/(1+beta))*C1) (beta^(1-p.val)*K^p.val*C2) Ce base hb hCe hpr hbound
end Wiener.Necessity
