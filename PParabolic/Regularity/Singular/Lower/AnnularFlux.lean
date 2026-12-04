/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Lower.EnergyFlux
public import PParabolic.Regularity.Singular.Lower.LocalBounds
public import PParabolic.Regularity.Singular.Lower.RawOrder
public import PParabolic.Regularity.Singular.Lower.HolderScaling
public import PParabolic.Regularity.Singular.Mass.Cutoffs
public import PParabolic.Regularity.Singular.Mass.Geometry
import PParabolic.Regularity.Annular.Bounds
import PParabolic.Existence.Reaction.IntervalPreservation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Lower
end Wiener.LocalEnergy.Singular.Lower


/-! Original-energy annular flux controlled by an explicitly produced local height.
The final singular lower theorem must derive that height by reflection/time order. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff
namespace Wiener.LocalEnergy.Singular.Lower
open Evolution Caccioppoli

/-- Source cutoff geometry gives the actual eta=1 plateau on the nonzero
physical chi gradient, including the inner annulus boundary. -/
private theorem lower_cutoff_gradient_plateau {n : ℕ} {R : ℝ}
    (χ η : PParabolic.Space n → ℝ) (hsχ : tsupport χ ⊆ PParabolic.euclideanBall (4*R))
    (hχ1 : ∀ x ∈ PParabolic.euclideanBall (7*R/2), χ x = 1)
    (hη1 : ∀ x, 7*R/2 ≤ PParabolic.spatialLength x → PParabolic.spatialLength x ≤ 4*R → η x = 1) :
    ∀ x, PParabolic.FunctionSpaces.smoothSpatialGradient χ x ≠ 0 → η x = 1 := by
  intro x hx
  have hlo : 7*R/2 ≤ PParabolic.spatialLength x := by
    by_contra hnot
    have hxin : x ∈ PParabolic.euclideanBall (7*R/2) := lt_of_not_ge hnot
    have hmem : ∀ᶠ y in 𝓝 x, y ∈ PParabolic.euclideanBall (7*R/2) :=
      (PParabolic.Analysis.isOpen_euclideanBall (7*R/2)).mem_nhds hxin
    have he : χ =ᶠ[𝓝 x] fun _ => 1 := hmem.mono fun y hy => hχ1 y hy
    exact hx (PParabolic.Regularity.Internal.LocalEnergy.Singular.smoothSpatialGradient_eq_zero_of_eventually_const he)
  have hin : x ∈ tsupport χ := by
    by_contra hout
    exact hx (PParabolic.Regularity.Internal.LocalEnergy.Annular.spatialGradient_eq_zero_off_tsupport hout)
  exact hη1 x hlo (hsχ hin).le

/-- The two physical flux terms are obtained from the original energy PDE on
[s,t]. The only local-height premise is explicit and concerns actual H slices. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_annular_lower_flux_constant (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (Kχ : ℝ) (hKχ : 0 < Kχ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R : ℝ), 0 < R → ∀ χ : PParabolic.Space n → ℝ,
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ PParabolic.euclideanBall (4*R) →
      (∀ x ∈ PParabolic.euclideanBall (7*R/2), χ x = 1) →
      (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient χ x‖ ≤ Kχ/R) →
      ∀ (T M : ℝ) (hT : 0 < T) (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (6*R)))
        (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (6*R)) 0 T),
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), 0 ≤ u0 x ∧ u0 x ≤ M) →
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
        (PParabolic.Analysis.isBounded_euclideanBall (6*R)) hp hT u0 (fun _ _ _ => 0) u →
      ∀ (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T), s.val ≤ t.val → 0 < t.val → ∀ (S : ℝ), 0 ≤ S →
      (∀ τ : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ τ.val → τ.val ≤ t.val →
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)),
          (3*R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 9*R/2) → u τ x ≤ S) →
      |(∫ x, u s x*χ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))) -
        (∫ x, u t x*χ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)))| ≤
        K*R^((n:ℝ)-1)*(t.val^(1/p.val)*S^(2*((p.val-1)/p.val)) +
          t.val*R^(-(p.val-1))*S^(p.val-1)) := by
  obtain ⟨Cp,hCp,henergySource⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_lower_original_energy_flux_constant p
  obtain ⟨Kη,hKη,hcuts⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_mass_cutoffs n
  let V : ℝ := (12:ℝ)^n
  let C0 : ℝ := V*(1+Cp*Kη^p.val)
  let q : ℝ := (p.val-1)/p.val
  let r : ℝ := 1/p.val
  have hV : 0 < V := pow_pos (by norm_num) _
  have hCpK : 0 ≤ Cp*Kη^p.val := mul_nonneg hCp.le (Real.rpow_nonneg hKη.le _)
  have hC0 : 0 < C0 := mul_pos hV (add_pos_of_pos_of_nonneg zero_lt_one hCpK)
  have hCV : V ≤ C0 := by
    exact (mul_one V).symm.trans_le (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right hCpK) hV.le)
  have hCB : V*(Cp*Kη^p.val) ≤ C0 :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hV.le
  let K : ℝ := V^r*(Kχ*C0^q)
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos hV _)
    (mul_pos hKχ (Real.rpow_pos_of_pos hC0 _))
  refine ⟨K,hK,?_⟩
  intro R hR χ hχ hcχ hsχ hχ1 hχK T M hT u0 u hi hsol s t hst ht S hS hheight
  obtain ⟨_χ,η,_hχ,_hcχ,_hsχ,_hχ01,_hχp,_hχgrad,_hχsupp,
    hη,hcη,hsη,hη01,hη1,hηK⟩ := hcuts R hR
  let D := PParabolic.euclideanBall (n := n) (6*R)
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure D s t
  have hD : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall _
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by unfold PParabolic.FunctionSpaces.Evolution.timeSliceMeasure; infer_instance
  let : IsFiniteMeasure ν := by dsimp only [ν,PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure]; infer_instance
  have hsχD : tsupport χ ⊆ D := fun x hx => by
    have hx' := hsχ hx
    change PParabolic.spatialLength x < 6*R
    linarith only [show PParabolic.spatialLength x < 4*R from hx',hR]
  have hsηD : tsupport η ⊆ D := fun x hx => by
    have hx' := hsη hx
    change PParabolic.spatialLength x < 6*R
    linarith only [hx'.2,hR]
  obtain ⟨z,d,U,G,hw,hrep,hglobal,hgrad,herror,henergy,hbalance⟩ :=
    henergySource n hn D (PParabolic.Analysis.isOpen_euclideanBall (6*R)) hD hp T M hT u0 u χ η
      hi hsol hχ hcχ hsχD hη hcη hsηD hη01
  have hzero : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D 0 T 0 (fun _ _ _ => 0) := by
    exact ⟨⟨fun _ => measurable_const.nullMeasurable,
      Eventually.of_forall fun _ => continuous_const⟩,
      Eventually.of_forall fun _ =>
        ⟨fun _ => by simp only [abs_zero,le_refl],antitone_const⟩⟩
  have hclosed := hsol.interval_invariant hp hT hzero hi
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => le_rfl)
  have hν : ν ≤ PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D 0 T := PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.cylinderSliceMeasure_le s t
  have hvol : μ.real univ ≤ V*R^(n:ℝ) := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_ball_volume_le n hR
  have hvolν : ν.real univ ≤ V*R^(n:ℝ)*t.val := by
    apply (PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_cylinder_slice_volume_le hR s t hst).trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hV.le (Real.rpow_nonneg hR.le _))
    exact sub_le_self _ s.property.1
  have hinitial : (∫ x, (u s x)^2*η x^p.val ∂μ) ≤ S^2*(V*R^(n:ℝ)) := by
    apply (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.cutoff_square_integral_le μ p (u s) η S hS
      (Eventually.of_forall hη01) ?_).trans
    · exact mul_le_mul_of_nonneg_left hvol (sq_nonneg S)
    · filter_upwards [hheight s le_rfl hst,hclosed s] with x hx hnn hηx
      have hxSupp : x ∈ tsupport η := subset_tsupport η hηx
      rw [abs_of_nonneg hnn.1]
      exact hx (hsη hxSupp)
  have hgradMeas : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T => ‖PParabolic.FunctionSpaces.smoothSpatialGradient η y.1‖) ν :=
    ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hη.of_le (by norm_num))).comp continuous_fst).norm.aestronglyMeasurable
  have hsec : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t, ∀ᵐ x ∂μ,
      |U (x,τ)| *‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ S*‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ := by
    filter_upwards [ae_restrict_of_ae (hrep.2.2.mono fun _ h => h.1),
      ae_restrict_mem (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s t)] with τ hshare hτ
    have hh := hheight (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) hτ.1.le hτ.2
    filter_upwards [hshare,hh,hclosed (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)] with x hx hupper hnn
    by_cases hgx : PParabolic.FunctionSpaces.smoothSpatialGradient η x = 0
    · rw [hgx,norm_zero,mul_zero,mul_zero]
    have hxs : x ∈ tsupport η := by
      by_contra hout
      exact hgx (PParabolic.Regularity.Internal.LocalEnergy.Annular.spatialGradient_eq_zero_off_tsupport hout)
    have hUx : |U (x,τ)| ≤ S := by
      rw [hx]
      change |u (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) x| ≤ S
      rw [abs_of_nonneg hnn.1]
      exact hupper (hsη hxs)
    exact mul_le_mul_of_nonneg_right hUx (norm_nonneg _)
  have hprod : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T => |U y| *‖PParabolic.FunctionSpaces.smoothSpatialGradient η y.1‖) ≤ᵐ[ν]
      (fun y => S*‖PParabolic.FunctionSpaces.smoothSpatialGradient η y.1‖) :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.ae_le_of_spatial_sections
      ((continuous_abs.comp_aestronglyMeasurable (hrep.1.mono_measure hν)).mul hgradMeas)
      (hgradMeas.const_mul S) hsec
  have herrorBound : (∫ y, |U y|^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient η y.1‖^p.val ∂ν) ≤
      (S^p.val*(Kη/R)^p.val)*(V*R^(n:ℝ)*t.val) := by
    have hpoint : ∀ᵐ y ∂ν,
        ‖|U y|^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient η y.1‖^p.val‖ ≤ S^p.val*(Kη/R)^p.val := by
      filter_upwards [hprod] with y hy
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
        (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))]
      have hpow := Real.rpow_le_rpow (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hy p.pos.le
      rw [Real.mul_rpow (abs_nonneg _) (norm_nonneg _),Real.mul_rpow hS (norm_nonneg _)] at hpow
      exact hpow.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (hηK y.1) p.pos.le) (Real.rpow_nonneg hS _))
    exact ((le_abs_self _).trans (norm_integral_le_of_norm_le_const hpoint)).trans
      (mul_le_mul_of_nonneg_left hvolν (mul_nonneg (Real.rpow_nonneg hS _)
        (Real.rpow_nonneg (div_nonneg hKη.le hR.le) _)))
  have herrorScale : (S^p.val*(Kη/R)^p.val)*(V*R^(n:ℝ)*t.val) =
      V*Kη^p.val*t.val*S^p.val*R^((n:ℝ)-p.val) := by
    rw [Real.div_rpow hKη.le hR.le,Real.rpow_sub hR]
    ring
  have henergyBound : (∫ y, ‖G y‖^p.val*η y.1^p.val ∂ν) ≤
      C0*(S^(2:ℝ)*R^(n:ℝ)+t.val*S^p.val*R^((n:ℝ)-p.val)) := by
    have hE := henergy s t hst
    have hlast : 0 ≤ ∫ x, (u t x)^2*η x^p.val ∂μ :=
      integral_nonneg fun x => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hη01 x).1 _)
    have hS0 : 0 ≤ S^(2:ℝ)*R^(n:ℝ) := mul_nonneg (Real.rpow_nonneg hS _) (Real.rpow_nonneg hR.le _)
    have hT0 : 0 ≤ t.val*S^p.val*R^((n:ℝ)-p.val) :=
      mul_nonneg (mul_nonneg ht.le (Real.rpow_nonneg hS _)) (Real.rpow_nonneg hR.le _)
    have hinit' : S^2*(V*R^(n:ℝ)) = V*(S^(2:ℝ)*R^(n:ℝ)) := by rw [Real.rpow_two]; ring
    have herr' := herrorBound.trans_eq herrorScale
    have hsum : (∫ y, ‖G y‖^p.val*η y.1^p.val ∂ν) ≤
        V*(S^(2:ℝ)*R^(n:ℝ))+(V*(Cp*Kη^p.val))*(t.val*S^p.val*R^((n:ℝ)-p.val)) := by
      have hinit := hinitial.trans_eq hinit'
      have herr := mul_le_mul_of_nonneg_left herr' hCp.le
      change _ ≤ _ at hE
      nlinarith only [hE,hlast,hinit,herr]
    apply hsum.trans
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hCV hS0) (mul_le_mul_of_nonneg_right hCB hT0)
  have hplateau := Wiener.LocalEnergy.Singular.Lower.lower_cutoff_gradient_plateau χ η hsχ hχ1 hη1
  have hholder := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_joint_flux_holder hD s t (Lp.memLp G)
    hχ hη.continuous hη01 hplateau (div_nonneg hKχ.le hR.le) hχK
  have hE0 : 0 ≤ ∫ y, ‖G y‖^p.val*η y.1^p.val ∂ν :=
    integral_nonneg fun y => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (hη01 y.1).1 _)
  have hscale := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.annular_holder_energy_bound n p.val R S t.val Kχ C0
    (∫ y, ‖G y‖^p.val*η y.1^p.val ∂ν) p.one_lt hR hS ht hKχ.le hC0.le hE0 henergyBound
  rw [hbalance s t hst]
  apply hholder.trans
  have htimePow : (V*R^(n:ℝ)*t.val)^r = V^r*(t.val*R^(n:ℝ))^r := by
    rw [show V*R^(n:ℝ)*t.val = V*(t.val*R^(n:ℝ)) by ring]
    exact Real.mul_rpow hV.le (mul_nonneg ht.le (Real.rpow_nonneg hR.le _))
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr p.one_lt.le) p.pos.le
  have hr : 0 ≤ r := (one_div_pos.mpr p.pos).le
  calc
    _ ≤ (Kχ/R)*(∫ y, ‖G y‖^p.val*η y.1^p.val ∂ν)^q*(V*R^(n:ℝ)*t.val)^r :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg hvolν hr)
        (mul_nonneg (div_nonneg hKχ.le hR.le) (Real.rpow_nonneg hE0 _))
    _ = V^r*((Kχ/R)*(∫ y, ‖G y‖^p.val*η y.1^p.val ∂ν)^q*(t.val*R^(n:ℝ))^r) := by
      rw [htimePow]; ring
    _ ≤ V^r*((Kχ*C0^q)*R^((n:ℝ)-1)*(t.val^(1/p.val)*S^(2*q)+
        t.val*R^(-(p.val-1))*S^(p.val-1))) :=
      mul_le_mul_of_nonneg_left hscale (Real.rpow_nonneg hV.le _)
    _ = _ := by dsimp only [K,r,q]; ring

end Wiener.LocalEnergy.Singular.Lower
