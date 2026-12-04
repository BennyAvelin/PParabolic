/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.CellObjectiveSource
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.GivenFiniteChain
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.CellMidpointSource
public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.Replacement

private theorem exists_dirichlet_limit_from_value_gradient_source
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (z : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (v : PParabolic.FunctionSpaces.ValueLp D)
    (g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hv : Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z j)) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)))
      atTop (𝓝 v))
    (hg : Tendsto (fun j => (z j).gradientLp) atTop (𝓝 g)) :
    ∃ Z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := Z) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)) = v ∧ Z.gradientLp = g ∧
      Tendsto z atTop (𝓝 Z) ∧
      Tendsto (fun j => (z j).scalarLp) atTop (𝓝 Z.scalarLp) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn D (Z.scalarLp : PParabolic.Space n → ℝ) (fun x i => g x i) := by
  have hcz : CauchySeq z := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hg.cauchySeq ε hε
    refine ⟨N,fun i hi j hj => ?_⟩
    rw [← PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry.isometry.dist_eq]
    exact hN i hi j hj
  obtain ⟨Z,hZ⟩ := cauchySeq_tendsto_of_complete hcz
  have hval : (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := Z) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)) = v :=
    tendsto_nhds_unique ((PParabolic.FunctionSpaces.DirichletSpace.continuous_toValueLinear
      (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)).tendsto Z |>.comp hZ) hv
  have hgrad : Z.gradientLp = g :=
    tendsto_nhds_unique (PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry.continuous.tendsto Z |>.comp hZ) hg
  refine ⟨Z,hval,hgrad,hZ,PParabolic.FunctionSpaces.DirichletSpace.continuous_scalarLp.tendsto Z |>.comp hZ,?_⟩
  rw [← hgrad]
  exact PParabolic.FunctionSpaces.Internal.zeroTraceGraph_le_sobolevGraph p ho Z.toClass.property


private theorem shifted_power_quotient_bound_source (p : PParabolic.Exponent) {n : ℕ}
    (a z v : PParabolic.HilbertVec n) (r : ℝ) (hr : 0 < |r|) (hr1 : |r| ≤ 1) :
    |(‖a+z+r • v‖^p.val/p.val-‖a+z‖^p.val/p.val)/r| ≤
      3^(p.val-1)*(‖a‖^(p.val-1)+‖z‖^(p.val-1)+‖v‖^(p.val-1))*‖v‖ := by
  let M := max ‖a‖ (max ‖z‖ ‖v‖)
  have hM : 0 ≤ M := (norm_nonneg a).trans (le_max_left _ _)
  have ha : ‖a‖ ≤ M := le_max_left _ _
  have hz : ‖z‖ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hv : ‖v‖ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have he : 0 ≤ p.val-1 := sub_nonneg.mpr p.one_lt.le
  have hsum : M^(p.val-1) ≤ ‖a‖^(p.val-1)+‖z‖^(p.val-1)+‖v‖^(p.val-1) := by
    rcases max_choice ‖a‖ (max ‖z‖ ‖v‖) with h | h
    · dsimp only [M]; rw [h]
      linarith only [Real.rpow_nonneg (norm_nonneg z) (p.val-1),Real.rpow_nonneg (norm_nonneg v) (p.val-1)]
    · rcases max_choice ‖z‖ ‖v‖ with h' | h'
      · dsimp only [M]; rw [h,h']
        linarith only [Real.rpow_nonneg (norm_nonneg a) (p.val-1),Real.rpow_nonneg (norm_nonneg v) (p.val-1)]
      · dsimp only [M]; rw [h,h']
        linarith only [Real.rpow_nonneg (norm_nonneg a) (p.val-1),Real.rpow_nonneg (norm_nonneg z) (p.val-1)]
  let f := fun s : ℝ => ‖a+z+s • v‖^p.val/p.val
  have hd (s : ℝ) := PParabolic.Equation.Internal.hasDerivAt_gradient_energy p (a+z) v s
  have hb (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) :
      ‖deriv f s‖ ≤ (3*M)^(p.val-1)*‖v‖ := by
    rw [(hd s).deriv]
    have hn : ‖a+z+s • v‖ ≤ 3*M := by
      have ht : |s| ≤ 1 := abs_le.mpr hs
      have ht' := (norm_smul s v).le.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg v))
      have hl := (norm_add_le (a+z) (s • v)).trans (add_le_add (norm_add_le a z) ht')
      linarith only [hl,ha,hz,hv]
    exact (norm_inner_le_norm _ _).trans (by
      rw [PParabolic.Equation.Internal.norm_pFlux]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hn he) (norm_nonneg v))
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hd s).differentiableAt) hb (convex_Icc (-1 : ℝ) 1)
    (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by constructor <;> norm_num)
    (abs_le.mp hr1)
  change ‖f r-f 0‖ ≤ _ at hm
  simp only [f,zero_smul,add_zero,Real.norm_eq_abs,sub_zero] at hm
  rw [abs_div]
  apply (div_le_iff₀ hr).mpr
  calc
    _ ≤ (3*M)^(p.val-1)*‖v‖*|r| := hm
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hM]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum
          (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 3) _)) (norm_nonneg v)) (abs_nonneg r)

private theorem integrable_shifted_power_majorant_source
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent)
    {a z v : α → PParabolic.HilbertVec n} (ha : MemLp a p.q μ) (hz : MemLp z p.q μ)
    (hv : MemLp v p.q μ) (C : ℝ) :
    Integrable (fun y => C*(‖a y‖^(p.val-1)+‖z y‖^(p.val-1)+‖v y‖^(p.val-1))*‖v y‖) μ := by
  have hnorm {f : α → PParabolic.HilbertVec n} (hf : MemLp f p.q μ) :
      MemLp (fun y => ‖f y‖^(p.val-1)) p.dual.q μ := by
    simpa only [PParabolic.Equation.Internal.norm_pFlux,PParabolic.Exponent.dual_q] using (PParabolic.Equation.Internal.memLp_pFlux p hf).norm
  have hi := p.holder_conjugate.symm
  have h := (((hnorm ha).add (hnorm hz)).add (hnorm hv)).integrable_mul hv.norm
  simpa only [Pi.add_apply,Pi.mul_apply,← mul_assoc] using h.const_mul C

private theorem source_shifted_euler_first_variation :
      ∀ (p : PParabolic.Exponent),
          ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (hp : 2 < p.val)
            (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
            (b T : ℝ) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val)
            (q f : PParabolic.FunctionSpaces.ValueLp D)
            (a : Lp (PParabolic.HilbertVec n) p.q
              ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)))
            (z φ : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
            let ν := PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst
            let μ := (PParabolic.FunctionSpaces.spatialMeasure D).prod ν
            let Q := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
              (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)
            let J := PParabolic.Existence.Internal.Replacement.cellStepFunctional ν hn p ho hb hp (t.val-s.val) q f a
            Integrable (fun y =>
              C*(‖a y‖^(p.val-1)+‖z.gradientLp y.1‖^(p.val-1)+
                ‖φ.gradientLp y.1‖^(p.val-1))*‖φ.gradientLp y.1‖) μ ∧
            (∀ r : ℝ, 0 < |r| → |r| ≤ 1 → ∀ᵐ y ∂μ,
              |(‖a y+z.gradientLp y.1+r • φ.gradientLp y.1‖^p.val/p.val-
                ‖a y+z.gradientLp y.1‖^p.val/p.val)/r| ≤
              C*(‖a y‖^(p.val-1)+‖z.gradientLp y.1‖^(p.val-1)+
                ‖φ.gradientLp y.1‖^(p.val-1))*‖φ.gradientLp y.1‖) ∧
            HasDerivAt (fun r : ℝ => J (z+r • φ))
              ((t.val-s.val)⁻¹*inner ℝ (Q z-q) (Q φ)+
                (∫ y, inner ℝ (PParabolic.Equation.pFlux p (a y+z.gradientLp y.1)-PParabolic.Equation.pFlux p (a y))
                  (φ.gradientLp y.1) ∂μ)+inner ℝ f (Q φ)) 0
 := by
  intro p
  refine ⟨3^(p.val-1), Real.rpow_pos_of_pos (by norm_num) _, ?_⟩
  intro n hn hp D ho hb b T s t hst q f a z phi
  dsimp only
  let ν := PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst
  let G := PParabolic.Existence.Internal.Replacement.cellGradient (hn := hn) (p := p) (ho := ho) (hb := hb) ν
  have hfield (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
      MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => u.gradientLp y.1) p.q
        ((PParabolic.FunctionSpaces.spatialMeasure D).prod ν) := (Lp.memLp (G u)).ae_eq (PParabolic.Existence.Internal.Replacement.cellGradient_ae ν u)
  refine ⟨integrable_shifted_power_majorant_source p (Lp.memLp a) (hfield z) (hfield phi) _, ?_, ?_⟩
  · intro r hr hr1
    exact Eventually.of_forall (fun y => shifted_power_quotient_bound_source p (a y)
      (z.gradientLp y.1) (phi.gradientLp y.1) r hr hr1)
  · have h := PParabolic.Existence.Internal.Replacement.hasDerivAt_averagedStepFunctional p G
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))
      (t.val-s.val) q f a z phi
    change HasDerivAt _ (_ + PParabolic.Existence.Internal.Replacement.cellFlux ν hn p ho hb a z phi + _) 0 at h
    rw [PParabolic.Existence.Internal.Replacement.cellFlux_apply] at h
    exact h


private theorem source_shifted_euler_given_cell :
      ∀ (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
          (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
          (b T : ℝ) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val)
          (M : ℝ) (a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
          (ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
          (f : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
          (hf : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f y.1 y.2)
            (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
          (hbound : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f y.1 y.2| ≤ M)
          (q : PParabolic.FunctionSpaces.ValueLp D),
          let ν := PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst
          let A := (PParabolic.Existence.Internal.Replacement.memLp_normalizedCell p ha s t hst).toLp a
          let F := PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound s t hst
          let J := PParabolic.Existence.Internal.Replacement.cellStepFunctional ν hn p ho hb hp (t.val-s.val) q F A
          MemLp (fun y => PParabolic.Equation.pFlux p (a y)) p.dual.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod ν) ∧
          (∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
            MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => z.gradientLp y.1) p.q
              ((PParabolic.FunctionSpaces.spatialMeasure D).prod ν) ∧
            Integrable (fun x => PParabolic.Existence.Internal.Replacement.cellForcing s t f x*
              (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp) x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
            Integrable (fun y => PParabolic.Equation.Internal.Replacement.shiftedEnergy p (a y) (z.gradientLp y.1))
              ((PParabolic.FunctionSpaces.spatialMeasure D).prod ν) ∧
            J z = ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))-q‖^2/(2*(t.val-s.val))+
              (∫ y, PParabolic.Equation.Internal.Replacement.shiftedEnergy p (a y) (z.gradientLp y.1) ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod ν)+
              (∫ x, PParabolic.Existence.Internal.Replacement.cellForcing s t f x*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp) x)
                ∂PParabolic.FunctionSpaces.spatialMeasure D)) ∧
          (∃! z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb, ∀ w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb, J z ≤ J w) ∧
          (∃! z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
            PParabolic.Existence.Internal.Replacement.SatisfiesGivenCellEuler hn p hp ho hb s t hst (a := a) (f := f) q z) ∧
          (∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
            (∀ w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb, J z ≤ J w) ↔
              PParabolic.Existence.Internal.Replacement.SatisfiesGivenCellEuler hn p hp ho hb s t hst (a := a) (f := f) q z)
 := by
  intro n hn p hp D ho hb b T s t hst M a ha f hf hbound q
  dsimp only
  let ν := PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst
  let A := (PParabolic.Existence.Internal.Replacement.memLp_normalizedCell p ha s t hst).toLp a
  let F := PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound s t hst
  let J := PParabolic.Existence.Internal.Replacement.cellStepFunctional ν hn p ho hb hp (t.val-s.val) q F A
  let G := PParabolic.Existence.Internal.Replacement.cellGradient (hn := hn) (p := p) (ho := ho) (hb := hb) ν
  let Q := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb)
    (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)
  have hfield (z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
      MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => z.gradientLp y.1) p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod ν) :=
    (Lp.memLp (G z)).ae_eq (PParabolic.Existence.Internal.Replacement.cellGradient_ae ν z)
  have hload (z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
      inner ℝ F (Q z) = ∫ x, PParabolic.Existence.Internal.Replacement.cellForcing s t f x * Q z x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [PParabolic.Existence.Internal.Replacement.cellForcingLp_ae hb hf hbound s t hst] with x hx
    rw [hx,Real.inner_apply]
  have himplies (z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (hm : ∀ w, J z ≤ J w) :
      PParabolic.Existence.Internal.Replacement.SatisfiesGivenCellEuler hn p hp ho hb s t hst (a := a) (f := f) q z := by
    intro v
    have hlocal : IsLocalMin (fun r : ℝ => J (z+r • v)) 0 := by
      apply Eventually.of_forall
      intro r
      simpa only [zero_smul,add_zero] using hm (z+r • v)
    have he := hlocal.hasDerivAt_eq_zero
      (PParabolic.Existence.Internal.Replacement.hasDerivAt_averagedStepFunctional p G Q (t.val-s.val) q F A z v)
    change (t.val-s.val)⁻¹*inner ℝ (Q z-q) (Q v) + PParabolic.Existence.Internal.Replacement.cellFlux ν hn p ho hb A z v + inner ℝ F (Q v) = 0 at he
    rw [PParabolic.Existence.Internal.Replacement.cellFlux_apply,hload] at he
    have hflux : (∫ y, inner ℝ (PParabolic.Equation.pFlux p (A y+z.gradientLp y.1)-PParabolic.Equation.pFlux p (A y))
        (v.gradientLp y.1) ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod ν) =
        ∫ y, inner ℝ (PParabolic.Equation.pFlux p (a y+z.gradientLp y.1)-PParabolic.Equation.pFlux p (a y))
          (v.gradientLp y.1) ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod ν := by
      apply integral_congr_ae
      filter_upwards [(PParabolic.Existence.Internal.Replacement.memLp_normalizedCell p ha s t hst).coeFn_toLp] with y hy
      rw [hy]
    rw [hflux] at he
    exact eq_neg_of_add_eq_zero_left he
  obtain ⟨z0,hz0,he0⟩ := PParabolic.Existence.Internal.Replacement.exists_givenCell_minimizer hn p hp ho hb s t hst ha hf hbound q
  have hunique := PParabolic.Existence.Internal.Replacement.exists_unique_givenCellEuler hn p hp ho hb s t hst ha hf hbound q
  have heq (x y : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (hx : PParabolic.Existence.Internal.Replacement.SatisfiesGivenCellEuler hn p hp ho hb s t hst (a := a) (f := f) q x)
      (hy : PParabolic.Existence.Internal.Replacement.SatisfiesGivenCellEuler hn p hp ho hb s t hst (a := a) (f := f) q y) : x = y := by
    obtain ⟨z,hz,hzuniq⟩ := hunique
    exact (hzuniq x hx).trans (hzuniq y hy).symm
  refine ⟨?_,?_,?_,hunique,?_⟩
  · simpa only [PParabolic.Exponent.dual_q] using PParabolic.Equation.Internal.memLp_pFlux p (PParabolic.Existence.Internal.Replacement.memLp_normalizedCell p ha s t hst)
  · intro z
    have hforce : MemLp (PParabolic.Existence.Internal.Replacement.cellForcing s t f) 2 (PParabolic.FunctionSpaces.spatialMeasure D) :=
      (Lp.memLp F).ae_eq (PParabolic.Existence.Internal.Replacement.cellForcingLp_ae hb hf hbound s t hst)
    refine ⟨hfield z,?_,PParabolic.Equation.Internal.Replacement.integrable_shiftedEnergy p (PParabolic.Existence.Internal.Replacement.memLp_normalizedCell p ha s t hst) (hfield z),?_⟩
    · exact hforce.integrable_mul (Lp.memLp (Q z))
    · exact PParabolic.Existence.Internal.Replacement.givenCell_functional_eq hn p hp ho hb s t hst ha hf hbound q z
  · refine ⟨z0,hz0,?_⟩
    intro z hz
    exact heq z z0 (himplies z hz) he0
  · intro z
    constructor
    · exact himplies z
    · intro hz
      rw [heq z z0 hz he0]
      exact hz0


private theorem shifted_euler_construction_source :
    (
      ∀ (p : PParabolic.Exponent) (_hp2 : 2 < p.val),
          0 < PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p / p.val ∧
          ∀ (n : ℕ) (a xi : PParabolic.HilbertVec n),
            (‖a+xi‖^p.val/p.val-‖a‖^p.val/p.val-inner ℝ (PParabolic.Equation.pFlux p a) xi) =
              (∫ s : ℝ in (0 : ℝ)..1, inner ℝ (PParabolic.Equation.pFlux p (a+s • xi)-PParabolic.Equation.pFlux p a) xi) ∧
            (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p/p.val)*‖xi‖^p.val ≤
              (‖a+xi‖^p.val/p.val-‖a‖^p.val/p.val-inner ℝ (PParabolic.Equation.pFlux p a) xi)
    ) ∧
    (
      ∀ (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
          (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
          (b T : ℝ) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val)
          (q : PParabolic.FunctionSpaces.ValueLp D) (f : PParabolic.Space n → ℝ)
          (hf2 : MemLp f 2 (PParabolic.FunctionSpaces.spatialMeasure D))
          (hfp : MemLp f (ENNReal.ofReal p.conjugate) (PParabolic.FunctionSpaces.spatialMeasure D))
          (a : Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)))
          (z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
          ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp2))-q‖^2/(2*(t.val-s.val)) +
            (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p/p.val)*‖z‖^p.val -
              ‖hfp.toLp f‖ * ‖z.toClass.val.fst‖ ≤
          PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp2
            (t.val-s.val) q (hf2.toLp f) a z
    ) ∧
    (
      ∀ (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
          (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
          (b T : ℝ) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val)
          (q : PParabolic.FunctionSpaces.ValueLp D) (f : PParabolic.Space n → ℝ)
          (hf2 : MemLp f 2 (PParabolic.FunctionSpaces.spatialMeasure D))
          (_hfp : MemLp f (ENNReal.ofReal p.conjugate) (PParabolic.FunctionSpaces.spatialMeasure D)),
          (∃ B : ℝ, ∀ a : Lp (PParabolic.HilbertVec n) p.q
              ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)),
            ∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
              B ≤ PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp2
                (t.val-s.val) q (hf2.toLp f) a z) ∧
          (∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
            ∀ a : Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)),
            ∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb, R ≤ ‖z‖ →
              M ≤ PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp2
                (t.val-s.val) q (hf2.toLp f) a z)
    ) ∧
    (
      ∀ (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
          (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
          (b T : ℝ) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val)
          (q f : PParabolic.FunctionSpaces.ValueLp D),
          ∃ B : ℝ, 0 < B ∧ ∀ a : Lp (PParabolic.HilbertVec n) p.q
              ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)),
            ∃ z : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
              (∀ j, PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp
                (t.val-s.val) q f a (z j) ≤
                PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp
                (t.val-s.val) q f a 0 + 1) ∧
              Tendsto (fun j => PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp
                (t.val-s.val) q f a (z j)) atTop
                (𝓝 (sInf (Set.range (PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)
                  hn p ho hb hp (t.val-s.val) q f a)))) ∧
              (∀ j, ‖(z j).gradientLp‖ ≤ B ∧
                ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z j)) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))-q‖ ≤ B) ∧
              ∃ K : ℝ, ∀ j,
                Integrable (fun y => ‖a y + (z j).gradientLp y.1‖^p.val)
                  ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)) ∧
                (∫ y, ‖a y + (z j).gradientLp y.1‖^p.val
                  ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)) ≤ K
    ) ∧
    (
      ∀ (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
          (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
          (b T : ℝ) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val)
          (q f : PParabolic.FunctionSpaces.ValueLp D)
          (a : Lp (PParabolic.HilbertVec n) p.q
            ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)))
          (z : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
          (_hmin : Tendsto (fun j => PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)
            hn p ho hb hp (t.val-s.val) q f a (z j)) atTop
            (𝓝 (sInf (Set.range (PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)
              hn p ho hb hp (t.val-s.val) q f a))))),
          let ν := PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst
          let μ := (PParabolic.FunctionSpaces.spatialMeasure D).prod ν
          let Q := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
            (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)
          let G := PParabolic.Existence.Internal.Replacement.cellGradient (hn := hn) (p := p) (ho := ho) (hb := hb) ν
          let J := PParabolic.Existence.Internal.Replacement.cellStepFunctional ν hn p ho hb hp (t.val-s.val) q f a
          let α := sInf (Set.range J)
          (∃ K : ℝ, ∀ j, Integrable (fun y => ‖a y+(z j).gradientLp y.1‖^p.val) μ ∧
            (∫ y, ‖a y+(z j).gradientLp y.1‖^p.val ∂μ) ≤ K) ∧
          (∀ j l : ℕ,
            ‖Q (z j)-Q (z l)‖^2/(8*(t.val-s.val)) +
              (∫ y, PParabolic.Analysis.Internal.euclideanMidpointDefect p
                (a y+(z j).gradientLp y.1) (a y+(z l).gradientLp y.1) ∂μ) =
              (J (z j)+J (z l))/2-J ((1/2 : ℝ) • (z j+z l))) ∧
          (∀ j l : ℕ,
            0 ≤ ‖Q (z j)-Q (z l)‖^2/(8*(t.val-s.val)) ∧
            0 ≤ (∫ y, PParabolic.Analysis.Internal.euclideanMidpointDefect p
              (a y+(z j).gradientLp y.1) (a y+(z l).gradientLp y.1) ∂μ) ∧
            (J (z j)+J (z l))/2-J ((1/2 : ℝ) • (z j+z l)) ≤
              (J (z j)+J (z l))/2-α) ∧
          Tendsto (fun jl : ℕ × ℕ => (J (z jl.1)+J (z jl.2))/2-α)
            (atTop ×ˢ atTop) (𝓝 0) ∧
          Tendsto (fun jl : ℕ × ℕ =>
            ‖Q (z jl.1)-Q (z jl.2)‖^2/(8*(t.val-s.val)) +
              (∫ y, PParabolic.Analysis.Internal.euclideanMidpointDefect p
                (a y+(z jl.1).gradientLp y.1) (a y+(z jl.2).gradientLp y.1) ∂μ))
            (atTop ×ˢ atTop) (𝓝 0) ∧
          CauchySeq (fun j => Q (z j)) ∧
          CauchySeq (fun j => a+G (z j)) ∧
          CauchySeq (fun j => (z j).gradientLp) ∧
          (∀ j l : ℕ, (a+G (z j))-(a+G (z l)) = G (z j-z l)) ∧
          (∀ j l : ℕ, ‖(a+G (z j))-(a+G (z l))‖ =
            ‖(z j).gradientLp-(z l).gradientLp‖) ∧
          (∀ j l : ℕ,
            (∫ y, ‖(a y+(z j).gradientLp y.1)-(a y+(z l).gradientLp y.1)‖^p.val ∂μ) =
              ∫ x, ‖(z j).gradientLp x-(z l).gradientLp x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)
    ) ∧
    (
      ∀ (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
          (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
          (z : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (v : PParabolic.FunctionSpaces.ValueLp D)
          (g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
          (_hv : Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z j)) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)))
            atTop (𝓝 v))
          (_hg : Tendsto (fun j => (z j).gradientLp) atTop (𝓝 g)),
          ∃ Z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := Z) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)) = v ∧ Z.gradientLp = g ∧
            Tendsto z atTop (𝓝 Z) ∧
            Tendsto (fun j => (z j).scalarLp) atTop (𝓝 Z.scalarLp) ∧
            PParabolic.FunctionSpaces.HasWeakGradientOn D (Z.scalarLp : PParabolic.Space n → ℝ) (fun x i => g x i)
    ) ∧
    (
      ∀ (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
          (ho : IsOpen D) (hb : Bornology.IsBounded D)
          (hp2 : 2 < p.val)
          (b T : ℝ) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val)
          (a : Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)))
          (z : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (Z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
          (_hgrad : Tendsto z atTop (𝓝 Z)) (q f : PParabolic.FunctionSpaces.ValueLp D),
          let hp := PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp2
          
          (∀ j, |∫ y, inner ℝ (PParabolic.Equation.pFlux p (a y))
            ((z j).gradientLp y.1 - Z.gradientLp y.1)
              ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)| ≤
            (∫ y, ‖a y‖^p.val ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst))^
              (1/p.conjugate) * ‖z j-Z‖) ∧
          Tendsto (fun j => ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z j)) hp)-q‖^2) atTop (𝓝 (‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := Z) hp)-q‖^2)) ∧
          Tendsto (fun j => inner ℝ f ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z j)) hp))) atTop
            (𝓝 (inner ℝ f ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := Z) hp)))) ∧
          Continuous (PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp2
            (t.val-s.val) q f a) ∧
          Tendsto (fun j => PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp2
            (t.val-s.val) q f a (z j)) atTop
            (𝓝 (PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp2
              (t.val-s.val) q f a Z))
    ) ∧
    (
      ∀ (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
          (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
          (b T : ℝ) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val)
          (q f : PParabolic.FunctionSpaces.ValueLp D)
          (a : Lp (PParabolic.HilbertVec n) p.q
            ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)))
          (z : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (Z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
          (_hz : Tendsto z atTop (𝓝 Z))
          (_hmin : Tendsto (fun j => PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)
              hn p ho hb hp (t.val-s.val) q f a (z j)) atTop
            (𝓝 (sInf (Set.range (PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)
              hn p ho hb hp (t.val-s.val) q f a))))),
          (
          ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a u v : PParabolic.HilbertVec n),
            |‖a+u‖^p.val - ‖a+v‖^p.val| ≤
              C*(‖a‖^(p.val-1)+‖u‖^(p.val-1)+‖v‖^(p.val-1))*‖u-v‖) ∧ (
          Tendsto (fun j => ∫ y, ‖a y+(z j).gradientLp y.1‖^p.val
            ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)) atTop
            (𝓝 (∫ y, ‖a y+Z.gradientLp y.1‖^p.val
              ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst))) ∧
          PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp
            (t.val-s.val) q f a Z = sInf (Set.range
              (PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp
                (t.val-s.val) q f a)))
    ) ∧
    (
      ∀ (p : PParabolic.Exponent),
          ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (hp : 2 < p.val)
            (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
            (b T : ℝ) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val)
            (q f : PParabolic.FunctionSpaces.ValueLp D)
            (a : Lp (PParabolic.HilbertVec n) p.q
              ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)))
            (z φ : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
            let ν := PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst
            let μ := (PParabolic.FunctionSpaces.spatialMeasure D).prod ν
            let Q := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
              (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)
            let J := PParabolic.Existence.Internal.Replacement.cellStepFunctional ν hn p ho hb hp (t.val-s.val) q f a
            Integrable (fun y =>
              C*(‖a y‖^(p.val-1)+‖z.gradientLp y.1‖^(p.val-1)+
                ‖φ.gradientLp y.1‖^(p.val-1))*‖φ.gradientLp y.1‖) μ ∧
            (∀ r : ℝ, 0 < |r| → |r| ≤ 1 → ∀ᵐ y ∂μ,
              |(‖a y+z.gradientLp y.1+r • φ.gradientLp y.1‖^p.val/p.val-
                ‖a y+z.gradientLp y.1‖^p.val/p.val)/r| ≤
              C*(‖a y‖^(p.val-1)+‖z.gradientLp y.1‖^(p.val-1)+
                ‖φ.gradientLp y.1‖^(p.val-1))*‖φ.gradientLp y.1‖) ∧
            HasDerivAt (fun r : ℝ => J (z+r • φ))
              ((t.val-s.val)⁻¹*inner ℝ (Q z-q) (Q φ)+
                (∫ y, inner ℝ (PParabolic.Equation.pFlux p (a y+z.gradientLp y.1)-PParabolic.Equation.pFlux p (a y))
                  (φ.gradientLp y.1) ∂μ)+inner ℝ f (Q φ)) 0
    ) ∧
    (
      ∀ (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
          (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
          (b T : ℝ) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val)
          (M : ℝ) (a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
          (ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
          (f : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
          (hf : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f y.1 y.2)
            (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
          (hbound : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f y.1 y.2| ≤ M)
          (q : PParabolic.FunctionSpaces.ValueLp D),
          let ν := PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst
          let A := (PParabolic.Existence.Internal.Replacement.memLp_normalizedCell p ha s t hst).toLp a
          let F := PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound s t hst
          let J := PParabolic.Existence.Internal.Replacement.cellStepFunctional ν hn p ho hb hp (t.val-s.val) q F A
          MemLp (fun y => PParabolic.Equation.pFlux p (a y)) p.dual.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod ν) ∧
          (∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
            MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => z.gradientLp y.1) p.q
              ((PParabolic.FunctionSpaces.spatialMeasure D).prod ν) ∧
            Integrable (fun x => PParabolic.Existence.Internal.Replacement.cellForcing s t f x*
              (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp) x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
            Integrable (fun y => PParabolic.Equation.Internal.Replacement.shiftedEnergy p (a y) (z.gradientLp y.1))
              ((PParabolic.FunctionSpaces.spatialMeasure D).prod ν) ∧
            J z = ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))-q‖^2/(2*(t.val-s.val))+
              (∫ y, PParabolic.Equation.Internal.Replacement.shiftedEnergy p (a y) (z.gradientLp y.1) ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod ν)+
              (∫ x, PParabolic.Existence.Internal.Replacement.cellForcing s t f x*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp) x)
                ∂PParabolic.FunctionSpaces.spatialMeasure D)) ∧
          (∃! z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb, ∀ w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb, J z ≤ J w) ∧
          (∃! z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
            PParabolic.Existence.Internal.Replacement.SatisfiesGivenCellEuler hn p hp ho hb s t hst (a := a) (f := f) q z) ∧
          (∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
            (∀ w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb, J z ≤ J w) ↔
              PParabolic.Existence.Internal.Replacement.SatisfiesGivenCellEuler hn p hp ho hb s t hst (a := a) (f := f) q z)
    ) ∧
    (
      ∀ (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
          (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
          (b T M : ℝ) (hbt : b < T) (K : ℕ) (hK : 0 < K)
          (a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
          (f : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
          (_ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
          (_hf : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f y.1 y.2)
            (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
          (_hbound : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f y.1 y.2| ≤ M),
          ∃! u : Fin (K+1) → PParabolic.FunctionSpaces.ValueLp D,
            PParabolic.Existence.Internal.Replacement.IsGivenFiniteEulerChain hn p hp ho hb hbt hK a f 0 u
    ) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p hp2
    exact PParabolic.Existence.Internal.Replacement.shifted_energy_segment_and_coefficient p hp2
  · intro n hn p hp2 D ho hb b T s t hst q f hf2 hfp a z
    exact PParabolic.Existence.Internal.Replacement.cellStepFunctional_retained_quadratic n hn p hp2 D ho hb b T s t hst q f hf2 hfp a z
  · intro n hn p hp2 D ho hb b T s t hst q f hf2 hfp
    exact PParabolic.Existence.Internal.Replacement.cellStepFunctional_bounded_below_and_coercive n hn p hp2 D ho hb b T s t hst q f hf2 hfp
  · exact PParabolic.Existence.Internal.Replacement.exists_cell_minimizing_sequence_uniform_bounds
  · intro n hn p hp D ho hb b T s t hst q f a z hmin
    exact PParabolic.Existence.Internal.Replacement.cell_minimizing_sequence_midpoint_source n hn p hp D ho hb b T s t hst q f a z hmin
  · intro n hn p hp D ho hb z v g hv hg
    exact exists_dirichlet_limit_from_value_gradient_source n hn p hp D ho hb z v g hv hg
  · intro n hn p D ho hb hp2 b T s t hst a z Z hgrad q f
    exact PParabolic.Existence.Internal.Replacement.normalized_cell_linear_limits n hn p D ho hb hp2 b T s t hst a z Z hgrad q f
  · intro n hn p hp D ho hb b T s t hst q f a z Z hz hmin
    exact PParabolic.Existence.Internal.Replacement.source_cell_objective_energy_limit n hn p hp D ho hb b T s t hst q f a z Z hz hmin
  · exact source_shifted_euler_first_variation
  · intro n hn p hp D ho hb b T s t hst M a ha f hf hbound q
    exact source_shifted_euler_given_cell n hn p hp D ho hb b T s t hst M a ha f hf hbound q
  · intro n hn p hp D ho hb b T M hbt K hK a f ha hf hbound
    exact PParabolic.Existence.Internal.Replacement.exists_unique_givenFiniteEulerChain hn p hp ho hb hbt hK a f ha hf hbound 0

end Wiener.Replacement
