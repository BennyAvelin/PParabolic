/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Capacity.IntrinsicScaling
public import PParabolic.Equation.Scaling.Height
import PParabolic.Equation.Weak.CarrierAdapters
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

public section
noncomputable section
namespace Wiener.Capacity
open Set MeasureTheory Filter Wiener
open LocalEnergy.Weak Wiener.Comparison
open scoped Topology ENNReal ContDiff

private theorem height_coherent_gradient_congr_on {n : ℕ} (p : PParabolic.Exponent)
    (V : Set (PParabolic.Space n × ℝ)) (hV : IsOpen V)
    (f g : PParabolic.Space n × ℝ → ℝ) (hfg : EqOn f g V)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V f G) :
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V g G := by
  have hAE : f =ᵐ[volume.restrict V] g := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    exact hfg hz
  refine ⟨hG.1, ?_⟩
  intro D hD a c hac hc hsub
  have hC : PParabolic.spaceTimeCylinder D a c ⊆ V := by
    intro z hz
    exact hsub (subset_closure hz)
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c ≤ volume.restrict V := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_mono hC le_rfl
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hG.2 D hD a c hac hc hsub)) (ae_mono hmeasure hAE) EventuallyEq.rfl)


private theorem height_finite_riesz_identification {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (u : PParabolic.Space n × ℝ → ℝ)
    (μ : Measure (PParabolic.Capacity.cylinder d)) (hμloc : IsLocallyFiniteMeasure μ)
    (hμreg : Measure.Regular μ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.cylinder d) u G)
    (hrep : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.cylinder d),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict (PParabolic.Capacity.cylinder d)) ∧
      (∫ z in PParabolic.Capacity.cylinder d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) = ∫ z : PParabolic.Capacity.cylinder d, φ.val z.val ∂μ)
    (hpoint : ∀ z ∈ PParabolic.Capacity.cylinder d, (u z : EReal) =
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z) :
    μ = PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d := by
  let Q := PParabolic.Capacity.cylinder d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioo
  have hEq : Set.EqOn u P Q := by
    intro z hz
    have h := congrArg EReal.toReal (hpoint z hz)
    simpa [P] using h
  have hGP : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q P G :=
    height_coherent_gradient_congr_on p Q hQ u P hEq G hG
  have hrepP (φ : PParabolic.Analysis.smoothTestSubmodule Q) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict Q) ∧
      (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) = ∫ z : Q, φ.val z.val ∂μ := by
    have hAE : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val =ᵐ[volume.restrict Q]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val := by
      filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hEq hz]
    exact ⟨(hrep φ).1.congr hAE, (integral_congr_ae hAE.symm).trans (hrep φ).2⟩
  have huniq := (PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization
    hn p hp d).2.2.2.2.2.2
  exact huniq μ ⟨hμloc,hμreg,G,hGP,hrepP⟩

/-- Actual compact-potential Riesz mass under the source height transformation. -/
theorem _root_.PParabolic.parabolicCapacity_height_scaling {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (d : PParabolic.CapacityDatum n) (a : ℝ) (ha : 0 < a) :
    let dA : PParabolic.CapacityDatum n := { d with height := a, height_pos := ha }
    let S := PParabolic.Equation.LocalEnergy.Scaling.heightMap (n := n) p a d.bottom
    let M := (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dA)
      (Subtype.val ⁻¹' d.compactSet)
    ∃ d₁ : PParabolic.CapacityDatum n,
      d₁.radius = d.radius ∧ d₁.bottom = 0 ∧
      d₁.top = a ^ (p.val - 2) * (d.top - d.bottom) ∧ d₁.height = 1 ∧
      d₁.compactSet = S '' d.compactSet ∧ PParabolic.Capacity.cylinder d₁ = S '' PParabolic.Capacity.cylinder dA ∧
      let M₁ := (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d₁)
        (Subtype.val ⁻¹' d₁.compactSet)
      M = ENNReal.ofReal a * M₁ ∧ M.toReal = a * M₁.toReal := by
  dsimp only
  let dA : PParabolic.CapacityDatum n := { d with height := a, height_pos := ha }
  let s : ℝ := a ^ (2 - p.val) * (1 : ℝ) ^ p.val
  let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) d.bottom 1 s
  let S := PParabolic.Equation.LocalEnergy.Scaling.heightMap (n := n) p a d.bottom
  have hs : 0 < s := by dsimp [s]; positivity
  have hprod : a ^ (2-p.val) * a ^ (p.val-2) = 1 := by
    rw [← Real.rpow_add ha]
    have h : 2-p.val+(p.val-2)=0 := by ring
    rw [h, Real.rpow_zero]
  have hsinv : s⁻¹ = a ^ (p.val-2) := by
    dsimp [s]
    simpa only [Real.one_rpow, mul_one] using (inv_eq_of_mul_eq_one_right hprod)
  let E := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) d.bottom
    (by norm_num : (0:ℝ)<1) hs
  have hT (z : PParabolic.Space n × ℝ) : T z = E z := by simp [T,E,s]
  have hS (z : PParabolic.Space n × ℝ) : E.symm z = S z := by
    simp only [E, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph_symm_apply,
      S, PParabolic.Equation.LocalEnergy.Scaling.heightMap, inv_one, sub_zero, one_smul, div_eq_mul_inv, hsinv]
    congr 1
    ring
  have hpre (F : Set (PParabolic.Space n × ℝ)) : T ⁻¹' F = S '' F := by
    ext z
    constructor
    · intro hz
      refine ⟨T z, hz, ?_⟩
      rw [← hS, hT]
      exact E.symm_apply_apply z
    · rintro ⟨y,hy,rfl⟩
      change T (S y) ∈ F
      rw [← hS, hT]
      simpa using hy
  obtain ⟨d₁,hR,hb,htop,hheight,hK,hQ,_hC,_hpot,u,v,G,H,μA,μ₁,
    hu,hv,_hvscale,_huweak,_hvweak,hG,hH,hμAloc,hμAreg,hμ₁loc,hμ₁reg,
    hμArep,hμ₁rep,_huniqA,_huniq₁,_hmassF,hmassK⟩ :=
    PParabolic.Capacity.Internal.Comparison.intrinsic_capacitary_potential_mass_transport_source hn p hp dA a 1
      d.bottom ha (by norm_num : (0:ℝ)<1)
  have hR' : d₁.radius = d.radius := by simpa [dA] using hR
  have hb' : d₁.bottom = 0 := by simpa [dA] using hb
  have htop' : d₁.top = a^(p.val-2)*(d.top-d.bottom) := by
    rw [htop]
    simp only [dA, div_eq_mul_inv, ← hsinv, s]
    ring
  have hheight' : d₁.height = 1 := by simpa [dA,ha.ne'] using hheight
  have hK' : d₁.compactSet = S '' d.compactSet := by
    simpa only [dA, ← hpre, T, s] using hK
  have hQ' : PParabolic.Capacity.cylinder d₁ = S '' PParabolic.Capacity.cylinder dA := by
    rw [← hpre]
    exact hQ.symm
  have hμAeq := Wiener.Capacity.height_finite_riesz_identification hn p hp dA u μA hμAloc hμAreg G hG hμArep
    (fun z hz => hu z ⟨hz.1, hz.2.1⟩)
  have hμ₁eq := Wiener.Capacity.height_finite_riesz_identification hn p hp d₁ v μ₁ hμ₁loc hμ₁reg H hH hμ₁rep
    (fun z hz => hv z ⟨hz.1, hz.2.1⟩)
  rw [hμAeq, hμ₁eq] at hmassK
  let M := (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dA)
    (Subtype.val ⁻¹' d.compactSet)
  let M₁ := (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d₁)
    (Subtype.val ⁻¹' d₁.compactSet)
  have hmass : M₁ = ENNReal.ofReal ((a * (1 : ℝ)^n)⁻¹) * M := by
    simpa [M,M₁,dA] using hmassK
  have hfactor : ENNReal.ofReal a * ENNReal.ofReal ((a * (1 : ℝ)^n)⁻¹) = 1 := by
    simp only [one_pow,mul_one]
    rw [← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one]
  have hmass' : M = ENNReal.ofReal a * M₁ := by
    rw [hmass, ← mul_assoc, hfactor, one_mul]
  refine ⟨d₁,hR',hb',htop',hheight',hK',hQ',hmass',?_⟩
  change M.toReal = a * M₁.toReal
  rw [hmass']
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le]

end Wiener.Capacity
