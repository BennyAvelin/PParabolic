/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.CompactCapacityHeightConsistency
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

private theorem fixed_base_height_transport {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (a : ℝ) (ha : 0 < a) :
    let S := PParabolic.Equation.LocalEnergy.Scaling.heightMap (n := n) p a d.bottom
    ∃ d' : PParabolic.CapacityDatum n,
      d'.radius = d.radius ∧ d'.bottom = 0 ∧
      d'.top = a ^ (p.val - 2) * (d.top - d.bottom) ∧
      d'.height = d.height / a ∧ d'.compactSet = S '' d.compactSet ∧
      PParabolic.Capacity.cylinder d' = S '' PParabolic.Capacity.cylinder d ∧
      (∀ z ∈ PParabolic.Capacity.continuation d,
        PParabolic.balayage p d'.radius d'.bottom (PParabolic.Capacity.obstacle d') (S z) =
          ((a⁻¹ : ℝ) : EReal) *
            PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z) ∧
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d = ENNReal.ofReal a * PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d' ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d).toReal = a * (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d').toReal := by
  dsimp only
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
  have hTS (z : PParabolic.Space n × ℝ) : T (S z) = z := by
    rw [← hS, hT]
    exact E.apply_symm_apply z
  have hpre (F : Set (PParabolic.Space n × ℝ)) : T ⁻¹' F = S '' F := by
    ext z
    constructor
    · intro hz
      refine ⟨T z, hz, ?_⟩
      rw [← hS, hT]
      exact E.symm_apply_apply z
    · rintro ⟨y,hy,rfl⟩
      change T (S y) ∈ F
      rw [hTS]
      exact hy
  obtain ⟨d',hR,hb,htop,hheight,hK,hQ,hC,hpot,u,v,G,H,μA,μ₁,
    hu,hv,_hvscale,_huweak,_hvweak,hG,hH,hμAloc,hμAreg,hμ₁loc,hμ₁reg,
    hμArep,hμ₁rep,_huniqA,_huniq₁,_hmassF,hmassK⟩ :=
    PParabolic.Capacity.Internal.Comparison.intrinsic_capacitary_potential_mass_transport_source hn p hp d a 1
      d.bottom ha (by norm_num : (0:ℝ)<1)
  have hR' : d'.radius = d.radius := by simpa using hR
  have hb' : d'.bottom = 0 := by simpa using hb
  have htop' : d'.top = a^(p.val-2)*(d.top-d.bottom) := by
    rw [htop]
    simp only [div_eq_mul_inv, ← hsinv, s]
    ring
  have hK' : d'.compactSet = S '' d.compactSet := by
    simpa only [← hpre, T, s] using hK
  have hQ' : PParabolic.Capacity.cylinder d' = S '' PParabolic.Capacity.cylinder d := by
    rw [← hpre]
    exact hQ.symm
  have hpot' (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.Capacity.continuation d) :
      PParabolic.balayage p d'.radius d'.bottom (PParabolic.Capacity.obstacle d') (S z) =
        ((a⁻¹ : ℝ) : EReal) *
          PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z := by
    have hz' : S z ∈ PParabolic.Capacity.continuation d' := by
      rw [← hC]
      change T (S z) ∈ PParabolic.Capacity.continuation d
      simpa only [hTS] using hz
    have hh := hpot (S z) hz'
    change PParabolic.balayage p d'.radius d'.bottom (PParabolic.Capacity.obstacle d') (S z) =
      ((a⁻¹ : ℝ) : EReal) *
        PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (T (S z)) at hh
    simpa only [hTS] using hh
  have hμAeq := height_finite_riesz_identification hn p hp d u μA hμAloc hμAreg G hG hμArep
    (fun z hz => hu z ⟨hz.1, hz.2.1⟩)
  have hμ₁eq := height_finite_riesz_identification hn p hp d' v μ₁ hμ₁loc hμ₁reg H hH hμ₁rep
    (fun z hz => hv z ⟨hz.1, hz.2.1⟩)
  rw [hμAeq, hμ₁eq] at hmassK
  let M := (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
    (Subtype.val ⁻¹' d.compactSet)
  let M₁ := (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d')
    (Subtype.val ⁻¹' d'.compactSet)
  have hmass : M₁ = ENNReal.ofReal ((a * (1 : ℝ)^n)⁻¹) * M := by
    simpa [M,M₁] using hmassK
  have hfactor : ENNReal.ofReal a * ENNReal.ofReal ((a * (1 : ℝ)^n)⁻¹) = 1 := by
    simp only [one_pow,mul_one]
    rw [← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one]
  have hmass' : M = ENNReal.ofReal a * M₁ := by
    rw [hmass, ← mul_assoc, hfactor, one_mul]
  refine ⟨d',hR',hb',htop',hheight,hK',hQ',hpot',hmass',?_⟩
  change M.toReal = a * M₁.toReal
  rw [hmass']
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le]

private theorem compactCapacity_eq_continuation_total {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d =
      (Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p hp d)) Set.univ := by
  classical
  have h := PParabolic.Capacity.Internal.Capacity.compactCapacity_height_source_consistency hn p hp d
  dsimp only at h
  rcases h with ⟨μ, _, hreg, _, hsupp, _, _, _, hμeq, _, _, hcap, _⟩
  let : Measure.Regular μ := hreg
  have hmass : μ (Subtype.val ⁻¹' d.compactSet) = μ Set.univ := by
    apply measure_congr
    filter_upwards [μ.support_mem_ae_of_regular] with z hz
    exact propext (iff_of_true (hsupp hz) (Set.mem_univ z))
  rw [← hμeq]
  exact hcap.trans hmass

/-- For `0 < h ≤ a`, scaling by height `a` maps both potentials to the same
transformed ball and compact set, and scales both Riesz masses by the same
factor. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.height_comparison_arbitrary_base_capacity_use {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (a h : ℝ) (ha : 0 < a) (hh : 0 < h) (_hha : h ≤ a) :
    let hp' : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inr hp
    let dA : PParabolic.CapacityDatum n := { d with height := a, height_pos := ha }
    let dH : PParabolic.CapacityDatum n := { d with height := h, height_pos := hh }
    let S := PParabolic.Equation.LocalEnergy.Scaling.heightMap (n := n) p a d.bottom
    (∀ z : PParabolic.Space n × ℝ, S z = (z.1, a ^ (p.val - 2) * (z.2 - d.bottom))) ∧
    ∃ d₁ dη : PParabolic.CapacityDatum n,
      d₁.radius = d.radius ∧ dη.radius = d.radius ∧ d₁.bottom = 0 ∧ dη.bottom = 0 ∧
      d₁.top = a ^ (p.val - 2) * (d.top - d.bottom) ∧
      dη.top = a ^ (p.val - 2) * (d.top - d.bottom) ∧
      d₁.height = 1 ∧ dη.height = h / a ∧
      d₁.compactSet = S '' d.compactSet ∧ dη.compactSet = S '' d.compactSet ∧
      PParabolic.Capacity.cylinder d₁ = S '' PParabolic.Capacity.cylinder d ∧ PParabolic.Capacity.cylinder dη = S '' PParabolic.Capacity.cylinder d ∧
      (∀ z ∈ PParabolic.Capacity.continuation d,
        PParabolic.balayage p d₁.radius d₁.bottom (PParabolic.Capacity.obstacle d₁) (S z) =
          ((a⁻¹ : ℝ) : EReal) *
            PParabolic.balayage p dA.radius dA.bottom (PParabolic.Capacity.obstacle dA) z ∧
        PParabolic.balayage p dη.radius dη.bottom (PParabolic.Capacity.obstacle dη) (S z) =
          ((a⁻¹ : ℝ) : EReal) *
            PParabolic.balayage p dH.radius dH.bottom (PParabolic.Capacity.obstacle dH) z) ∧
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp' dA = ENNReal.ofReal a * PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp' d₁ ∧
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp' dH = ENNReal.ofReal a * PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp' dη ∧
      (Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p hp' dA)) Set.univ =
        ENNReal.ofReal a *
          (Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p hp' d₁)) Set.univ ∧
      (Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p hp' dH)) Set.univ =
        ENNReal.ofReal a *
          (Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p hp' dη)) Set.univ ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp' dA).toReal = a * (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp' d₁).toReal ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp' dH).toReal = a * (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp' dη).toReal := by
  dsimp only
  let hp' : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inr hp
  let dA : PParabolic.CapacityDatum n := { d with height := a, height_pos := ha }
  let dH : PParabolic.CapacityDatum n := { d with height := h, height_pos := hh }
  have hA := Wiener.Capacity.fixed_base_height_transport hn p hp' dA a ha
  have hH := Wiener.Capacity.fixed_base_height_transport hn p hp' dH a ha
  dsimp only at hA hH
  rcases hA with ⟨d₁, hR₁, hb₁, ht₁, hh₁, hK₁, hQ₁, hP₁, hm₁, hr₁⟩
  rcases hH with ⟨dη, hRη, hbη, htη, hhη, hKη, hQη, hPη, hmη, hrη⟩
  have hh₁' : d₁.height = 1 := by simpa [dA, ha.ne'] using hh₁
  refine ⟨fun _ => rfl, d₁, dη, hR₁, hRη, hb₁, hbη, ht₁, htη, hh₁', hhη,
    hK₁, hKη, hQ₁, hQη, ?_, hm₁, hmη, ?_, ?_, hr₁, hrη⟩
  · intro z hz
    exact ⟨hP₁ z hz, hPη z hz⟩
  · rw [← Wiener.Capacity.compactCapacity_eq_continuation_total hn p hp' dA,
      ← Wiener.Capacity.compactCapacity_eq_continuation_total hn p hp' d₁]
    exact hm₁
  · rw [← Wiener.Capacity.compactCapacity_eq_continuation_total hn p hp' dH,
      ← Wiener.Capacity.compactCapacity_eq_continuation_total hn p hp' dη]
    exact hmη

end Wiener.Capacity
