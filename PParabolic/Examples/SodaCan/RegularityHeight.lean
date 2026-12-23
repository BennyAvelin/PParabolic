module

public import PParabolic.Equation.Analysis.SpaceTimeDilation
public import PParabolic.Examples.SodaCan.Geometry
public import PParabolic.Perron.Perron.SodaCanInterfaces

@[expose] public section

noncomputable section

open Set
open scoped Topology

namespace PParabolic.Examples.SodaCan

/-- For p ≠ 2 in dimension at least two, positive time dilation preserves Perron regularity at the
corresponding frontier point. On soda-can domains this gives the time-only case of
arXiv:2604.27516v1, Lemma 3.6. -/
theorem isPerronRegular_spaceTimeDilation_iff {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : p.val ≠ 2) {b : ℝ} (hb : 0 < b)
    (D : Set (PParabolic.Space n × ℝ))
    (ξ : frontier (PParabolic.Equation.Analysis.bb26TimeDilation b ⁻¹' D)) :
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p
        (PParabolic.Equation.Analysis.bb26TimeDilation b ⁻¹' D) ξ ↔
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p D
        (PParabolic.Equation.Analysis.bb26TimeDilationFrontierHomeomorph b hb D ξ) := by
  have hleft := PParabolic.Perron.SodaCan.sourceRegularity_iff_public
    hn p (PParabolic.Equation.Analysis.bb26TimeDilation b ⁻¹' D) ξ
  have hright := PParabolic.Perron.SodaCan.sourceRegularity_iff_public
    hn p D (PParabolic.Equation.Analysis.bb26TimeDilationFrontierHomeomorph b hb D ξ)
  exact (hleft.trans ((PParabolic.Equation.Analysis.isRegular_spaceTimeDilation_bb26_iff
    p hp hb D ξ).trans hright.symm))

/-- Pulling the unit-height cusp back by `(x,t) ↦ (x,t/θ)` gives the
height-`θ` cusp. -/
theorem cuspDomain_timeDilation_preimage {n : ℕ} {l θ : ℝ} (hθ : 0 < θ) :
    PParabolic.Equation.Analysis.bb26TimeDilation (1 / θ) ⁻¹'
        PParabolic.Examples.cuspDomain (n := n) l 1 =
      PParabolic.Examples.cuspDomain (n := n) l θ := by
  have hb : 0 < (1 / θ : ℝ) := one_div_pos.mpr hθ
  have hmul : (1 / θ : ℝ) * θ = 1 := by
    field_simp [hθ.ne']
  ext z
  rcases z with ⟨x, t⟩
  simp only [Set.mem_preimage, PParabolic.Examples.cuspDomain,
    PParabolic.Equation.Analysis.bb26TimeDilation, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ht0, htime, hspace⟩
    refine ⟨?_, ?_, ?_⟩
    · have h' : 0 < (1 / θ : ℝ) * (-t) := by simpa [neg_mul] using ht0
      have h'' := (mul_pos_iff_of_pos_left hb).mp h'
      exact h''
    · have h' := mul_lt_mul_of_pos_left htime hθ
      have hleft : θ * (-( (1 / θ : ℝ) * t)) = -t := by
        calc
          θ * (-((1 / θ : ℝ) * t)) = -(θ * ((1 / θ : ℝ) * t)) := by ring
          _ = -((θ * (1 / θ : ℝ)) * t) := by rw [mul_assoc]
          _ = -t := by
            have hmul' : θ * (1 / θ : ℝ) = 1 := by
              rw [mul_comm]
              exact hmul
            rw [hmul']
            ring
      rw [hleft] at h'
      simpa [mul_one] using h'
    · have h' := mul_lt_mul_of_pos_left hspace hθ
      simpa [mul_one] using h'
  · rintro ⟨ht0, htime, hspace⟩
    refine ⟨?_, ?_, ?_⟩
    · have h' : 0 < (1 / θ : ℝ) * (-t) := mul_pos hb ht0
      calc
        0 < (1 / θ : ℝ) * (-t) := h'
        _ = -((1 / θ : ℝ) * t) := by ring
    · have h' := mul_lt_mul_of_pos_left htime hb
      have hright : (1 / θ : ℝ) * (θ * PParabolic.spatialLength x ^ l) =
          PParabolic.spatialLength x ^ l := by
        calc
          (1 / θ : ℝ) * (θ * PParabolic.spatialLength x ^ l) =
              ((1 / θ : ℝ) * θ) * PParabolic.spatialLength x ^ l := by rw [mul_assoc]
          _ = PParabolic.spatialLength x ^ l := by rw [hmul, one_mul]
      rw [hright] at h'
      simpa [mul_neg] using h'
    · have h' := mul_lt_mul_of_pos_left hspace hb
      have hleft : (1 / θ : ℝ) * (θ * PParabolic.spatialLength x ^ l) =
          PParabolic.spatialLength x ^ l := by
        rw [← mul_assoc, hmul, one_mul]
      rw [hleft, hmul] at h'
      simpa only [one_mul] using h'

end PParabolic.Examples.SodaCan

end
