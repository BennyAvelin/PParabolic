/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.MeasureToPoint.HolderStep
public import PParabolic.Regularity.Degenerate.MeasureToPoint.CylinderGeometry
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

/-! The lower-sublevel Holder estimate, derived from original weak data. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Wiener.LocalEnergy.Degenerate

private theorem holder_energy_powers (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (S L V P : ℝ≥0∞)
    (hP : P ≤ S*(L*V)^(1+p.val/(n:ℝ))) :
    P^(1/(p.val*(n+2)/(n:ℝ)))*V^(1-1/(p.val*(n+2)/(n:ℝ))) ≤
      S^(1/(p.val*(n+2)/(n:ℝ))) * L^(((n:ℝ)+p.val)/(p.val*(n+2))) *
        V^(1+1/((n:ℝ)+2)) := by
  let q := p.val*(n+2)/(n:ℝ)
  let γ := ((n:ℝ)+p.val)/(p.val*(n+2))
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq : 1 < q := by
    dsimp only [q]
    apply (lt_div_iff₀ hn0).2
    have h := mul_pos (sub_pos.mpr p.one_lt) hn0
    nlinarith only [h,p.pos]
  have hqi : 0 ≤ 1/q := div_nonneg zero_le_one (zero_lt_one.trans hq).le
  have hγ : 0 ≤ γ := by
    dsimp only [γ]
    exact div_nonneg (add_nonneg (Nat.cast_nonneg n) p.pos.le)
      (mul_pos p.pos (by positivity)).le
  have hθ : 0 ≤ 1-1/q := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans hq)).2 hq.le)
  have heγ : (1+p.val/(n:ℝ))*(1/q) = γ := by
    dsimp only [q,γ]
    field_simp [hn0.ne',p.pos.ne']
  have heV : γ+(1-1/q) = 1+1/((n:ℝ)+2) := by
    dsimp only [q,γ]
    field_simp [hn0.ne',p.pos.ne']
    ring
  have h := mul_le_mul' (ENNReal.rpow_le_rpow hP hqi) (le_refl (V^(1-1/q)))
  change P^(1/q)*V^(1-1/q) ≤ _
  calc
    _ ≤ (S*(L*V)^(1+p.val/(n:ℝ)))^(1/q)*V^(1-1/q) := h
    _ = (S^(1/q)*(L*V)^γ)*V^(1-1/q) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hqi,← ENNReal.rpow_mul,heγ]
    _ = S^(1/q)*L^γ*(V^γ*V^(1-1/q)) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hγ]
      ac_rfl
    _ = _ := by rw [← ENNReal.rpow_add_of_nonneg _ _ hγ hθ,heV]

/-- Original source data yield the exact gain 1+1/(n+2) in the lower-set
Holder step. Structural constants precede all levels, radii, and solution data. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_holder_iteration :
    ∀ (p : PParabolic.Exponent), ∃ b : ℝ, 1 < b ∧ ∀ (n : ℕ), 2 ≤ n →
      ∃ Cs Ce : ℝ, 0 < Cs ∧ 0 < Ce ∧
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (x₀ : PParabolic.Space n) (t₀ r μ M a : ℝ),
      0 < r → 0 < M → 0 < a → a < 1 →
      closure (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p) ⊆ U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p), μ ≤ u y) →
      ∀ j : ℕ,
      ENNReal.ofReal ((1-a)*M/(2:ℝ)^(j+1)) *
          volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a (j+1)) ≤
        ENNReal.ofReal Cs ^ (1/(p.val*(n+2)/(n:ℝ))) *
          ENNReal.ofReal (Ce*b^j*(Real.rpow M p.val+M^2)*Real.rpow r (-p.val)) ^
            (((n:ℝ)+p.val)/(p.val*(n+2))) *
          volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j) ^
            (1+1/((n:ℝ)+2)) := by
  intro p
  obtain ⟨b,hb,_Ct,_hCt,hdata⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_backward_energy_interior p
  refine ⟨b,hb,?_⟩
  intro n hn
  obtain ⟨_Csp,Ce,_hCsp,hCe,hdata⟩ := hdata n hn
  obtain ⟨Cs,hCs,hsob⟩ := PParabolic.Regularity.Internal.exists_parabolic_sobolev_all_exponents n hn p
  refine ⟨Cs,Ce,hCs,hCe,?_⟩
  intro U hU x₀ t₀ r μ M a hr hM ha ha1 hQ u G hu hfloor
  obtain ⟨ζ,hζ,henergy⟩ := hdata U hU x₀ t₀ r μ M a hr hM ha ha1 hQ u G hu hfloor
  intro j
  let D := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ (r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j)
  let s := t₀-Real.rpow (r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j) p.val
  let ν := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t₀
  let f := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardTruncation u (ζ j) μ M a j p
  let A := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j
  let B := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a (j+1)
  let L := Ce*b^j*(Real.rpow M p.val+M^2)*Real.rpow r (-p.val)
  have hR : 0 < r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j :=
    mul_pos hr (lt_of_lt_of_le (by norm_num) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).1)
  have hR' : 0 < r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius (j+1) :=
    mul_pos hr (lt_of_lt_of_le (by norm_num) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds (j+1)).1)
  obtain ⟨hD,hcD⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_open_compact x₀ hR
  have hQj : MeasurableSet (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j) :=
    hD.measurableSet.prod measurableSet_Ioo
  have hQj' : MeasurableSet (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p (j+1)) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_open_compact x₀ hR').1.measurableSet.prod measurableSet_Ioo
  have hν : ν = volume.restrict (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j) :=
    Measure.prod_restrict D (Ioo s t₀)
  have hBA : B ⊆ A := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointLowSet_succ_subset p x₀ t₀ hr hM.le ha1.le u μ j
  have hmass (E : Set (PParabolic.Space n × ℝ)) (hE : E ⊆ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j) :
      ν E = volume E := by
    rw [hν,Measure.restrict_apply' hQj,inter_eq_left.mpr hE]
  have hA : A ⊆ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j := fun _ hy => hy.1
  have hB : B ⊆ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j := fun _ hy => hA (hBA hy)
  have hAtop : volume A ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (measure_mono hA)
    change volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ (r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j) p) ≠ ⊤
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder_volume p x₀ t₀ hR.le]
    exact ENNReal.ofReal_ne_top
  obtain ⟨H,hE,hen⟩ := henergy j
  obtain ⟨_hs,hc,_h01,hsupport,_hlat,_hbottom,hone,_hspace,_htime⟩ := hζ j
  have hslices := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_truncation_zeroTrace_slices p hD
    (hcD.isBounded.subset subset_closure) u (ζ j) H hE hc
    (fun t ht => hsupport t ⟨ht.1.le,ht.2.le⟩)
  have hraw := hu.1.2.2 D hD hcD s t₀
    (sub_lt_self _ (Real.rpow_pos_of_pos hR _))
    ((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_closed_nested_subset p x₀ t₀ hr j).trans hQ)
  have hBnull : NullMeasurableSet B ν := by
    exact hQj'.nullMeasurableSet.inter
      (hraw.value_memLp.aestronglyMeasurable.aemeasurable.nullMeasurableSet_preimage measurableSet_Iio)
  have hq1 : 1 < p.val*(n+2)/(n:ℝ) := by
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    apply (lt_div_iff₀ hn0).2
    have h := mul_pos (sub_pos.mpr p.one_lt) hn0
    nlinarith only [h,p.pos]
  let q : PParabolic.Exponent := ⟨p.val*(n+2)/(n:ℝ),hq1⟩
  have hhold := PParabolic.Regularity.Internal.lower_set_holder ν q f hE.value_memLp.aestronglyMeasurable A B hBnull hBA
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a (j+1))
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointTruncation_ge_gap p x₀ t₀ r μ M a u (ζ j) j hone)
  rw [hmass A hA,hmass B hB,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel_gap] at hhold
  let MM := essSup (fun t => ∫⁻ x in D, ‖f (x,t)‖ₑ ^ (2:ℝ)) (volume.restrict (Ioo s t₀))
  let EE := ∫⁻ y, ‖H y‖ₑ ^ p.val ∂ν
  have hsquare (v : ℝ) : ‖v‖ₑ ^ (2:ℝ) = ENNReal.ofReal (v^2) := by
    rw [Real.enorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_two,sq_abs]
  have hgrad (y : PParabolic.Space n × ℝ) : ENNReal.ofReal (Real.rpow ‖H y‖ p.val) = ‖H y‖ₑ ^ p.val := by
    rw [Real.rpow_eq_pow,← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le,ofReal_norm]
  have hMM : MM = essSup (fun t => ∫⁻ x in D, ENNReal.ofReal (f (x,t)^2))
      (volume.restrict (Ioo s t₀)) := by
    apply congrArg (fun F : ℝ → ℝ≥0∞ => essSup F (volume.restrict (Ioo s t₀)))
    funext t
    exact lintegral_congr fun x => hsquare (f (x,t))
  have hEE : EE = ∫⁻ y, ENNReal.ofReal (Real.rpow ‖H y‖ p.val) ∂ν :=
    lintegral_congr fun y => (hgrad y).symm
  have hen' : MM+EE ≤ ENNReal.ofReal L * volume A := by
    rw [hMM,hEE]
    exact hen
  have hMle : MM ≤ ENNReal.ofReal L*volume A := (le_add_of_nonneg_right bot_le).trans hen'
  have hEle : EE ≤ ENNReal.ofReal L*volume A := (le_add_of_nonneg_left bot_le).trans hen'
  have hMtop : MM ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAtop) hMle
  have hGE : (∫⁻ t in Ioo s t₀, ∫⁻ x in D, ‖H (x,t)‖ₑ ^ p.val) = EE := by
    rw [← lintegral_prod_symm _ (hE.gradient_memLp.aestronglyMeasurable.enorm.pow_const p.val)]
    rfl
  have hPF : (∫⁻ t in Ioo s t₀, ∫⁻ x in D, ‖f (x,t)‖ₑ ^ q.val) =
      ∫⁻ y, ‖f y‖ₑ ^ q.val ∂ν := by
    rw [← lintegral_prod_symm _ (hE.value_memLp.aestronglyMeasurable.enorm.pow_const q.val)]
    rfl
  have hsob' := hsob D hD (hcD.isBounded.subset subset_closure)
    (volume.restrict (Ioo s t₀)) (fun t x => f (x,t)) (fun t x => H (x,t)) hslices hMtop
  rw [hGE,hPF] at hsob'
  have hθ : 0 ≤ p.val/(n:ℝ) := div_nonneg p.pos.le (Nat.cast_nonneg n)
  have hmoment : (∫⁻ y, ‖f y‖ₑ ^ q.val ∂ν) ≤
      ENNReal.ofReal Cs*(ENNReal.ofReal L*volume A)^(1+p.val/(n:ℝ)) := by
    calc
      _ ≤ ENNReal.ofReal Cs*EE*MM^(p.val/(n:ℝ)) := hsob'
      _ ≤ ENNReal.ofReal Cs*(ENNReal.ofReal L*volume A)*
          (ENNReal.ofReal L*volume A)^(p.val/(n:ℝ)) :=
        mul_le_mul' (mul_le_mul' le_rfl hEle) (ENNReal.rpow_le_rpow hMle hθ)
      _ = _ := by
        rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hθ,ENNReal.rpow_one]
        ac_rfl

  exact hhold.trans (Wiener.LocalEnergy.Degenerate.holder_energy_powers n hn p (ENNReal.ofReal Cs)
    (ENNReal.ofReal L) (volume A) (∫⁻ y, ‖f y‖ₑ ^ q.val ∂ν) hmoment)

end Wiener.LocalEnergy.Degenerate
