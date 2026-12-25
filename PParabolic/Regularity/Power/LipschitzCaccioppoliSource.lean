/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Power.SteklovPassage
import PParabolic.Equation.Weak.TruncatedEnergy
import Mathlib.Topology.Instances.ENNReal.Lemmas
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal NNReal ContDiff
namespace Wiener.LocalEnergy.Power

private theorem source_power_cutoff_zero_off_space {n : ℕ} {U : Set (PParabolic.Space n)} {a c : ℝ}
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hsupp : ∀ t ∈ Ioo a c, tsupport (fun x => φ (x,t)) ⊆ U)
    {x : PParabolic.Space n} (hx : x ∉ U) {t : ℝ} (ht : t ∈ Ioo a c) : φ (x,t) = 0 := by
  apply image_eq_zero_of_notMem_tsupport (f := fun x : PParabolic.Space n => φ (x,t))
  exact fun h => hx (hsupp t ht h)

private theorem source_power_cutoff_global_bounds {n : ℕ} {U : Set (PParabolic.Space n)} {a c : ℝ}
    (φ : PParabolic.Space n × ℝ → ℝ)
    (h01 : ∀ y ∈ PParabolic.spaceTimeCylinder U a c, 0 ≤ φ y ∧ φ y ≤ 1)
    (hsupp : ∀ t ∈ Ioo a c, tsupport (fun x => φ (x,t)) ⊆ U) :
    ∀ x : PParabolic.Space n, ∀ t ∈ Ioo a c, 0 ≤ φ (x,t) ∧ φ (x,t) ≤ 1 := by
  intro x t ht
  by_cases hx : x ∈ U
  · exact h01 (x,t) ⟨hx,ht⟩
  · rw [source_power_cutoff_zero_off_space φ hsupp hx ht]
    exact ⟨le_rfl, zero_le_one⟩

private theorem source_power_cutoff_fderiv_bound {n : ℕ} {a c : ℝ} {L : ℝ≥0}
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : LipschitzOnWith L φ (univ ×ˢ Ioo a c))
    (x : PParabolic.Space n) {t : ℝ} (ht : t ∈ Ioo a c) : ‖fderiv ℝ φ (x,t)‖ ≤ L := by
  exact norm_fderiv_le_of_lipschitzOn ℝ ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ x,ht⟩) hφ

private theorem source_power_cutoff_time_derivative_bound {n : ℕ} {a c : ℝ} {L : ℝ≥0}
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : LipschitzOnWith L φ (univ ×ˢ Ioo a c))
    (x : PParabolic.Space n) {t : ℝ} (ht : t ∈ Ioo a c) : |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t)| ≤ L := by
  change ‖fderiv ℝ φ (x,t) (0,1)‖ ≤ _
  have h := (fderiv ℝ φ (x,t)).le_opNorm (0,1)
  have hn : ‖((0 : PParabolic.Space n),(1:ℝ))‖ = 1 := by simp only [Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one]
  rw [hn, mul_one] at h
  exact h.trans (source_power_cutoff_fderiv_bound φ hφ x ht)

private theorem source_power_cutoff_spatial_lipschitz {n : ℕ} {a c : ℝ} {L : ℝ≥0}
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : LipschitzOnWith L φ (univ ×ˢ Ioo a c))
    {t : ℝ} (ht : t ∈ Ioo a c) : LipschitzWith L (fun x : PParabolic.Space n => φ (x,t)) := by
  intro x y
  simpa only [Prod.edist_eq, edist_self, max_eq_left (show (0 : ℝ≥0∞) ≤ _ from bot_le)] using
    hφ (x := (x,t)) (y := (y,t)) ⟨mem_univ x,ht⟩ ⟨mem_univ y,ht⟩

private theorem source_power_cutoff_gradient_coordinate_bound {n : ℕ} {a c : ℝ} {L : ℝ≥0}
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : LipschitzOnWith L φ (univ ×ˢ Ioo a c))
    (x : PParabolic.Space n) {t : ℝ} (ht : t ∈ Ioo a c) (i : Fin n) :
    |(PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (x,t)) i| ≤ L*‖((PParabolic.FunctionSpaces.Internal.basisVec i),(0:ℝ))‖ := by
  change ‖fderiv ℝ φ (x,t) (PParabolic.FunctionSpaces.Internal.basisVec i,0)‖ ≤ _
  exact ((fderiv ℝ φ (x,t)).le_opNorm (PParabolic.FunctionSpaces.Internal.basisVec i,0)).trans
    (mul_le_mul_of_nonneg_right (source_power_cutoff_fderiv_bound φ hφ x ht) (norm_nonneg _))

private theorem source_power_cutoff_slice_compact_support {n : ℕ} {U : Set (PParabolic.Space n)} {a c : ℝ}
    (hU : IsCompact (closure U)) (φ : PParabolic.Space n × ℝ → ℝ)
    (hsupp : ∀ t ∈ Ioo a c, tsupport (fun x => φ (x,t)) ⊆ U)
    {t : ℝ} (ht : t ∈ Ioo a c) : HasCompactSupport (fun x => φ (x,t)) := by
  exact hU.of_isClosed_subset (isClosed_tsupport _) ((hsupp t ht).trans subset_closure)

private theorem exists_bounded_lipschitz_extension_source {n : ℕ} {a c : ℝ} {L : ℝ≥0}
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : LipschitzOnWith L φ (univ ×ˢ Ioo a c))
    (h01 : ∀ x : PParabolic.Space n, ∀ t ∈ Ioo a c, 0 ≤ φ (x,t) ∧ φ (x,t) ≤ 1) :
    ∃ F : PParabolic.Space n × ℝ → ℝ, LipschitzWith L F ∧
      (∀ y, 0 ≤ F y ∧ F y ≤ 1) ∧ EqOn φ F (univ ×ˢ Ioo a c) := by
  obtain ⟨G,hG,hEq⟩ := hφ.extend_real
  let F := fun y => max 0 (min (G y) 1)
  refine ⟨F,(hG.min_const 1).const_max 0,?_,?_⟩
  · intro y
    exact ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
  · intro y hy
    dsimp [F]
    rw [← hEq hy, min_eq_left (h01 y.1 y.2 hy.2).2, max_eq_right (h01 y.1 y.2 hy.2).1]

private theorem time_clamp_lipschitz_source {n : ℕ} (a c : ℝ) :
    LipschitzWith 1 (fun y : PParabolic.Space n × ℝ => (y.1,min (max y.2 a) c)) := by
  have hcl : LipschitzWith 1 (fun t : ℝ => min (max t a) c) :=
    (LipschitzWith.id.max_const a).min_const c
  apply LipschitzWith.of_dist_le_mul
  intro y z
  simp only [Prod.dist_eq,NNReal.coe_one,one_mul]
  exact max_le_max le_rfl (by simpa only [NNReal.coe_one,one_mul] using hcl.dist_le_mul y.2 z.2)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.lipschitz_mul_unit_interval_source {α : Type*} [PseudoMetricSpace α]
    {f g : α → ℝ} {L M : ℝ≥0} (hf : LipschitzWith L f) (hg : LipschitzWith M g)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    LipschitzWith (L+M) (fun x => f x*g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have he : f x*g x-f y*g y = f x*(g x-g y)+g y*(f x-f y) := by ring
  rw [Real.dist_eq,he]
  calc
    _ ≤ |f x*(g x-g y)|+|g y*(f x-f y)| := abs_add_le _ _
    _ = f x*|g x-g y|+g y*|f x-f y| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (hf01 x).1,abs_of_nonneg (hg01 y).1]
    _ ≤ |g x-g y|+|f x-f y| := add_le_add
      (mul_le_of_le_one_left (abs_nonneg _) (hf01 x).2)
      (mul_le_of_le_one_left (abs_nonneg _) (hg01 y).2)
    _ ≤ (M:ℝ)*dist x y+(L:ℝ)*dist x y :=
      add_le_add (hg.dist_le_mul x y) (hf.dist_le_mul x y)
    _ = _ := by rw [NNReal.coe_add]; ring

private theorem exists_clamped_power_cutoff_source {n : ℕ} {U : Set (PParabolic.Space n)} {a c : ℝ}
    (hac : a < c) {L : ℝ≥0} (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : LipschitzOnWith L φ (univ ×ˢ Ioo a c))
    (h01 : ∀ y ∈ PParabolic.spaceTimeCylinder U a c, 0 ≤ φ y ∧ φ y ≤ 1)
    (hsupp : ∀ t ∈ Ioo a c, tsupport (fun x => φ (x,t)) ⊆ U) :
    ∃ F : PParabolic.Space n × ℝ → ℝ, LipschitzWith L F ∧
      (∀ y, 0 ≤ F y ∧ F y ≤ 1) ∧ EqOn φ F (univ ×ˢ Ioo a c) ∧
      (∀ x ∉ U, ∀ t : ℝ, F (x,t) = 0) ∧
      (∀ (x : PParabolic.Space n) (t : ℝ), t ≤ a → F (x,t) = F (x,a)) := by
  obtain ⟨G,hG,hG01,hEq⟩ := exists_bounded_lipschitz_extension_source φ hφ
    (source_power_cutoff_global_bounds φ h01 hsupp)
  let F := fun y : PParabolic.Space n × ℝ => G (y.1,min (max y.2 a) c)
  have hF : LipschitzWith L F := by
    simpa only [F,Function.comp_def,mul_one] using hG.comp (time_clamp_lipschitz_source (n := n) a c)
  have hclamp (t : ℝ) : min (max t a) c ∈ Icc a c :=
    ⟨le_min (le_max_right _ _) hac.le,min_le_right _ _⟩
  refine ⟨F,hF,fun y => hG01 _,?_,?_,?_⟩
  · intro y hy
    have ht : min (max y.2 a) c = y.2 := by rw [max_eq_left hy.2.1.le,min_eq_left hy.2.2.le]
    dsimp [F]
    rw [ht]
    exact hEq hy
  · intro x hx t
    have hzero : Ioo a c ⊆ {t : ℝ | G (x,t) = 0} := by
      intro s hs
      change G (x,s) = 0
      rw [← hEq (show (x,s) ∈ univ ×ˢ Ioo a c from ⟨mem_univ x,hs⟩)]
      exact source_power_cutoff_zero_off_space φ hsupp hx hs
    have hclosed : IsClosed {t : ℝ | G (x,t) = 0} :=
      isClosed_eq (hG.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const
    have hzero' : Icc a c ⊆ {t : ℝ | G (x,t) = 0} := by
      rw [← closure_Ioo hac.ne]
      exact closure_minimal hzero hclosed
    exact hzero' (hclamp t)
  · intro x t ht
    dsimp [F]
    rw [max_eq_right ht,max_self]

private theorem exists_compact_global_power_cutoff_source {n : ℕ} {U D : Set (PParabolic.Space n)}
    {b T a c : ℝ} (hba : b < a) (hac : a < c) (hcT : c < T)
    (hcU : IsCompact (closure U)) (hUD : closure U ⊆ D)
    {L : ℝ≥0} (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : LipschitzOnWith L φ (univ ×ˢ Ioo a c))
    (h01 : ∀ y ∈ PParabolic.spaceTimeCylinder U a c, 0 ≤ φ y ∧ φ y ≤ 1)
    (hsupp : ∀ t ∈ Ioo a c, tsupport (fun x => φ (x,t)) ⊆ U)
    (hbottom : ∃ d : ℝ, a < d ∧ ∀ x ∈ U, ∀ t ∈ Ioo a (min c d), φ (x,t) = 0) :
    ∃ (F : PParabolic.Space n × ℝ → ℝ) (C : ℝ≥0), LipschitzWith C F ∧ HasCompactSupport F ∧
      (∀ y, 0 ≤ F y ∧ F y ≤ 1) ∧ EqOn φ F (univ ×ˢ Ioo a c) ∧
      tsupport F ⊆ D ×ˢ Ioo b T ∧ (∀ x ∉ U, ∀ t : ℝ, F (x,t) = 0) ∧
      ∃ d0 : ℝ, a < d0 ∧ d0 < c ∧ ∀ (x : PParabolic.Space n) (t : ℝ), t ≤ d0 → F (x,t) = 0 := by
  obtain ⟨Q,hQ,hQ01,hEq,hQzero,hQleft⟩ := exists_clamped_power_cutoff_source hac φ hφ h01 hsupp
  obtain ⟨d,had,hbot⟩ := hbottom
  obtain ⟨d0,had0,hd0⟩ := exists_between (lt_min hac had)
  have hd0c : d0 < c := hd0.trans_le (min_le_left _ _)
  have hQbot (x : PParabolic.Space n) : ∀ t : ℝ, t ≤ d0 → Q (x,t) = 0 := by
    have hzer : Ioo a d0 ⊆ {t : ℝ | Q (x,t) = 0} := by
      intro t ht
      change Q (x,t) = 0
      rw [← hEq (show (x,t) ∈ univ ×ˢ Ioo a c from ⟨mem_univ x,ht.1,ht.2.trans hd0c⟩)]
      by_cases hx : x ∈ U
      · exact hbot x hx t ⟨ht.1,ht.2.trans hd0⟩
      · exact source_power_cutoff_zero_off_space φ hsupp hx ⟨ht.1,ht.2.trans hd0c⟩
    have hclosed : IsClosed {t : ℝ | Q (x,t) = 0} :=
      isClosed_eq (hQ.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const
    have hzer' : Icc a d0 ⊆ {t : ℝ | Q (x,t) = 0} := by
      rw [← closure_Ioo had0.ne]
      exact closure_minimal hzer hclosed
    intro t ht
    by_cases hat : a ≤ t
    · exact hzer' ⟨hat,ht⟩
    · rw [hQleft x t (le_of_not_ge hat)]
      exact hzer' ⟨le_rfl,had0.le⟩
  have hKU : Icc a c ⊆ Ioo b T := fun _ ht => ⟨hba.trans_le ht.1,ht.2.trans_lt hcT⟩
  obtain ⟨θ,hθ,hcθ,hsθ,hθ01,hθ1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff isCompact_Icc isOpen_Ioo hKU
  obtain ⟨M,hM⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcθ hθ (by simp)
  have hMT : LipschitzWith M (fun y : PParabolic.Space n × ℝ => θ y.2) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    exact (hM.dist_le_mul y.2 z.2).trans (by
      rw [Prod.dist_eq]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) M.coe_nonneg)
  let F := fun y : PParabolic.Space n × ℝ => Q y*θ y.2
  have hF : LipschitzWith (L+M) F := PParabolic.Regularity.Internal.LocalEnergy.Power.lipschitz_mul_unit_interval_source hQ hMT hQ01 (fun y => hθ01 _)
  have hs : tsupport F ⊆ closure U ×ˢ tsupport θ := by
    apply closure_minimal _ (isClosed_closure.prod (isClosed_tsupport θ))
    intro y hy
    have hne : Q y ≠ 0 ∧ θ y.2 ≠ 0 := mul_ne_zero_iff.mp hy
    constructor
    · apply subset_closure
      by_contra hx
      exact hne.1 (hQzero y.1 hx y.2)
    · exact subset_tsupport θ hne.2
  refine ⟨F,L+M,hF,(hcU.prod hcθ).of_isClosed_subset (isClosed_tsupport F) hs,?_,?_,
    hs.trans (Set.prod_mono hUD hsθ),?_,d0,had0,hd0c,?_⟩
  · intro y
    exact ⟨mul_nonneg (hQ01 y).1 (hθ01 _).1,
      mul_le_one₀ (hQ01 y).2 (hθ01 _).1 (hθ01 _).2⟩
  · intro y hy
    change φ y = Q y*θ y.2
    rw [hθ1.self_of_nhdsSet y.2 ⟨hy.2.1.le,hy.2.2.le⟩,mul_one]
    exact hEq hy
  · intro x hx t
    change Q (x,t)*θ t = 0
    rw [hQzero x hx t,zero_mul]
  · intro x t ht
    change Q (x,t)*θ t = 0
    rw [hQbot x t ht,zero_mul]

private theorem power_cutoff_derivatives_eq_on_strip_source {n : ℕ} {a c : ℝ}
    (φ F : PParabolic.Space n × ℝ → ℝ) (hEq : EqOn φ F (univ ×ˢ Ioo a c))
    (x : PParabolic.Space n) {t : ℝ} (ht : t ∈ Ioo a c) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (x,t) = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F (x,t) ∧
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t) = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative F (x,t) := by
  have he : φ =ᶠ[𝓝 (x,t)] F := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ x,ht⟩] with y hy
    exact hEq hy
  have hd : fderiv ℝ φ (x,t) = fderiv ℝ F (x,t) := he.fderiv_eq
  constructor
  · simp only [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient,hd]
  · simp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,hd]

private theorem nonnegative_cutoff_fderiv_off_space_zero_source {n : ℕ} {U : Set (PParabolic.Space n)}
    (F : PParabolic.Space n × ℝ → ℝ) (hF0 : ∀ y, 0 ≤ F y)
    (hzero : ∀ x ∉ U, ∀ t : ℝ, F (x,t) = 0) (x : PParabolic.Space n) (hx : x ∉ U) (t : ℝ) :
    fderiv ℝ F (x,t) = 0 := by
  have hmin : IsLocalMin F (x,t) := by
    apply Eventually.of_forall
    intro y
    rw [hzero x hx t]
    exact hF0 y
  exact hmin.fderiv_eq_zero


private theorem tendsto_eLpNorm_of_sub_source {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {q : ℝ≥0∞}
    (hq : 1 ≤ q) {f : ℕ → α → E} {g : α → E}
    (hf : ∀ j, MemLp (f j) q μ) (hg : MemLp g q μ)
    (ht : Tendsto (fun j => eLpNorm (fun x => f j x-g x) q μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (f j) q μ) atTop (𝓝 (eLpNorm g q μ)) := by
  let : Fact (1 ≤ q) := ⟨hq⟩
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).mpr ht
  have he := (continuous_enorm.tendsto (hg.toLp g)).comp h
  simpa only [Function.comp_def, Lp.enorm_toLp] using he

private theorem tendsto_eLpNorm_measure_le_source {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ ν : Measure α} {q B : ℝ≥0∞}
    (hB : B ≠ ⊤) (hν : ν ≤ B • μ) {f : ℕ → α → E}
    (ht : Tendsto (fun j => eLpNorm (f j) q μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (f j) q ν) atTop (𝓝 0) := by
  have hb : B ^ (1/q).toReal ≠ ⊤ := by simp [hB]
  have hm0 : Tendsto (fun j => B ^ (1/q).toReal * eLpNorm (f j) q μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul ht (Or.inr hb)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm0
    (fun _ => zero_le) (fun _ => eLpNorm_le_of_measure_le_smul hν)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.tendsto_weighted_norm_rpow_source {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hqt : q ≠ ⊤) {w : α → ℝ} {B : ℝ}
    (hw : AEStronglyMeasurable w μ) (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hwB : ∀ᵐ x ∂μ, w x ≤ B) {f : ℕ → α → E} {g : α → E}
    (hf : ∀ j, MemLp (f j) q μ) (hg : MemLp g q μ)
    (ht : Tendsto (fun j => eLpNorm (fun x => f j x-g x) q μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫⁻ x, ENNReal.ofReal (w x * ‖f j x‖ ^ q.toReal) ∂μ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (w x * ‖g x‖ ^ q.toReal) ∂μ)) := by
  let ν := μ.withDensity (fun x => ENNReal.ofReal (w x))
  have hν : ν ≤ ENNReal.ofReal B • μ := by
    rw [← withDensity_const]
    exact withDensity_mono (hwB.mono (fun _ h => ENNReal.ofReal_le_ofReal h))
  have hfν (j : ℕ) := (hf j).of_measure_le_smul ENNReal.ofReal_ne_top hν
  have hgν := hg.of_measure_le_smul ENNReal.ofReal_ne_top hν
  have hq0 : q ≠ 0 := ne_of_gt (zero_lt_one.trans_le hq)
  have hqR : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  have hn := Wiener.LocalEnergy.Power.tendsto_eLpNorm_of_sub_source hq hfν hgν
    (Wiener.LocalEnergy.Power.tendsto_eLpNorm_measure_le_source ENNReal.ofReal_ne_top hν ht)
  have heq (z : α → E) (hz : MemLp z q μ) :
      (∫⁻ x, ENNReal.ofReal (w x * ‖z x‖ ^ q.toReal) ∂μ) =
        (eLpNorm z q ν) ^ q.toReal := by
    rw [eLpNorm_eq_eLpNorm' hq0 hqt (hz.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)),
      ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hqR]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable.ennreal_ofReal
      (hz.aestronglyMeasurable.enorm.pow_const _)]
    apply lintegral_congr_ae
    filter_upwards [hw0] with x hx
    rw [ENNReal.ofReal_mul hx, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hqR.le]
    simp only [Pi.mul_apply, ofReal_norm]
  simp_rw [heq _ (hf _), heq _ hg]
  exact hn.ennrpow_const q.toReal


theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.le_liminf_add_ennreal_source (f g : ℕ → ℝ≥0∞) :
    liminf f atTop + liminf g atTop ≤ liminf (fun j => f j+g j) atTop := by
  have hm (u : ℕ → ℝ≥0∞) : Monotone (fun k => ⨅ j ≥ k, u j) := by
    intro k l hkl
    exact le_iInf (fun j => le_iInf (fun hj => iInf_le_of_le j (iInf_le _ (hkl.trans hj))))
  rw [liminf_eq_iSup_iInf_of_nat, liminf_eq_iSup_iInf_of_nat,
    ENNReal.iSup_add_iSup_of_monotone (hm f) (hm g), liminf_eq_iSup_iInf_of_nat]
  refine iSup_le (fun k => le_iSup_of_le k ?_)
  exact le_iInf (fun j => le_iInf (fun hj => add_le_add
    (iInf_le_of_le j (iInf_le _ hj)) (iInf_le_of_le j (iInf_le _ hj))))

private theorem energy_le_of_pointwise_cutoff_limit_source {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (σ : Measure γ)
    (f : ℕ → β → α → ℝ≥0∞) (g : ℕ → γ → ℝ≥0∞)
    (F : β → α → ℝ≥0∞) (G : γ → ℝ≥0∞)
    (hfm : ∀ j, ∀ᵐ t ∂ν, AEMeasurable (f j t) μ)
    (hgm : ∀ j, AEMeasurable (g j) σ)
    (hf : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, Tendsto (fun j => f j t x) atTop (𝓝 (F t x)))
    (hg : ∀ᵐ y ∂σ, Tendsto (fun j => g j y) atTop (𝓝 (G y)))
    {R : ℕ → ℝ≥0∞} {B : ℝ≥0∞} (hR : Tendsto R atTop (𝓝 B))
    (h : ∀ᶠ j in atTop, essSup (fun t => ∫⁻ x, f j t x ∂μ) ν + ∫⁻ y, g j y ∂σ ≤ R j) :
    essSup (fun t => ∫⁻ x, F t x ∂μ) ν + ∫⁻ y, G y ∂σ ≤ B := by
  have hfl : ∀ᵐ t ∂ν, (∫⁻ x, F t x ∂μ) ≤ liminf (fun j => ∫⁻ x, f j t x ∂μ) atTop := by
    filter_upwards [ae_all_iff.mpr hfm,hf] with t hmt ht
    calc
      _ = ∫⁻ x, liminf (fun j => f j t x) atTop ∂μ :=
        lintegral_congr_ae (ht.mono (fun _ hx => hx.liminf_eq.symm))
      _ ≤ _ := lintegral_liminf_le' hmt
  have hgl : (∫⁻ y, G y ∂σ) ≤ liminf (fun j => ∫⁻ y, g j y ∂σ) atTop := by
    calc
      _ = ∫⁻ y, liminf (fun j => g j y) atTop ∂σ :=
        lintegral_congr_ae (hg.mono (fun _ hy => hy.liminf_eq.symm))
      _ ≤ _ := lintegral_liminf_le' hgm
  calc
    _ ≤ liminf (fun j => essSup (fun t => ∫⁻ x, f j t x ∂μ) ν) atTop +
        liminf (fun j => ∫⁻ y, g j y ∂σ) atTop :=
      add_le_add ((essSup_mono_ae hfl).trans (ENNReal.essSup_liminf_le _)) hgl
    _ ≤ liminf (fun j => essSup (fun t => ∫⁻ x, f j t x ∂μ) ν + ∫⁻ y, g j y ∂σ) atTop :=
      PParabolic.Regularity.Internal.LocalEnergy.Power.le_liminf_add_ennreal_source _ _
    _ ≤ liminf R atTop := liminf_le_liminf h
    _ = B := hR.liminf_eq


private theorem exists_spatial_buffer_source {n : ℕ} {U D : Set (PParabolic.Space n)}
    (hcU : IsCompact (closure U)) (hD : IsOpen D) (hUD : closure U ⊆ D) :
    ∃ V : Set (PParabolic.Space n), IsOpen V ∧ IsCompact (closure V) ∧ closure U ⊆ V ∧ closure V ⊆ D := by
  obtain ⟨V0,hV0,hUV0,hcV0⟩ := exists_isOpen_superset_and_isCompact_closure hcU
  obtain ⟨V,hV,hUV,hVD⟩ := hcU.exists_isOpen_closure_subset
    ((hD.inter hV0).mem_nhdsSet.mpr (subset_inter hUD hUV0))
  exact ⟨V,hV,hcV0.of_isClosed_subset isClosed_closure
    ((hVD.trans inter_subset_right).trans subset_closure),hUV,hVD.trans inter_subset_left⟩

private theorem joint_smoothing_support_and_bottom_source {n : ℕ} {U V : Set (PParabolic.Space n)}
    {F : PParabolic.Space n × ℝ → ℝ} (hcF : HasCompactSupport F)
    (hV : IsOpen V) (hUV : closure U ⊆ V)
    (hzero : ∀ x ∉ U, ∀ t : ℝ, F (x,t) = 0)
    {a d0 : ℝ} (had0 : a < d0) (hbottom : ∀ x t, t ≤ d0 → F (x,t) = 0) :
    ∃ d1 : ℝ, a < d1 ∧ d1 < d0 ∧
      (∀ j, HasCompactSupport (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) F)) ∧
      ∀ᶠ j in atTop,
        (∀ t : ℝ, tsupport (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) F (x,t)) ⊆ V) ∧
        (∀ x t, t < d1 → PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) F (x,t) = 0) := by
  obtain ⟨d1,had1,hd1d0⟩ := exists_between had0
  have hs : tsupport F ⊆ closure U ×ˢ Ici d0 := by
    apply closure_minimal _ (isClosed_closure.prod isClosed_Ici)
    intro y hy
    have hx : y.1 ∈ U := by
      by_contra hx
      exact hy (hzero y.1 hx y.2)
    have ht : d0 ≤ y.2 := by
      by_contra ht
      exact hy (hbottom y.1 y.2 (le_of_not_ge ht))
    exact ⟨subset_closure hx,ht⟩
  have hsub : tsupport F ⊆ V ×ˢ Ioi d1 := fun y hy =>
    ⟨hUV (hs hy).1,hd1d0.trans_le (hs hy).2⟩
  obtain ⟨hcψ,hsψ⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth_support_eventually hcF
    (V ×ˢ Ioi d1) (hV.prod isOpen_Ioi) hsub
  refine ⟨d1,had1,hd1d0,hcψ,?_⟩
  filter_upwards [hsψ] with j hj
  constructor
  · intro t x hx
    have hslic := tsupport_comp_subset_preimage
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) F)
      (show Continuous (fun x : PParabolic.Space n => (x,t)) from continuous_id.prodMk continuous_const) hx
    exact (hj hslic).1
  · intro x t ht
    apply image_eq_zero_of_notMem_tsupport
    exact fun hy => (not_lt_of_ge ht.le) (hj hy).2


private theorem tendsto_eLpNorm_one_of_sub_source {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ] (p : PParabolic.Exponent)
    {f : ℕ → α → E} (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (ht : Tendsto (fun j => eLpNorm (f j) p.q μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (f j) 1 μ) atTop (𝓝 0) := by
  have hB : μ univ ^ (1-1/p.val) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
    (sub_nonneg.mpr ((div_le_one p.pos).mpr p.one_lt.le)) (measure_ne_top μ univ)
  have hm : Tendsto (fun j => eLpNorm (f j) p.q μ * μ univ ^ (1-1/p.val)) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const ht (Or.inr hB)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm (fun _ => zero_le)
  intro j
  simpa only [ENNReal.toReal_one,div_one,PParabolic.Exponent.q_toReal] using
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ p.q) (hf j)

private theorem tendsto_power_rhs_joint_smoothing_source {n : ℕ} (p : PParabolic.Exponent)
    {μ : Measure (PParabolic.Space n × ℝ)} [IsFiniteMeasure μ] (hμ : μ ≤ volume)
    {F : PParabolic.Space n × ℝ → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hcF : HasCompactSupport F) {w : PParabolic.Space n × ℝ → ℝ} {B : ℝ}
    (hw : AEStronglyMeasurable w μ) (hw0 : ∀ᵐ y ∂μ, 0 ≤ w y)
    (hwB : ∀ᵐ y ∂μ, w y ≤ B) :
    Tendsto (fun j => ∫⁻ y, ENNReal.ofReal (w y *
      (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) F) y‖ ^ p.val +
        |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) F) y|)) ∂μ) atTop
      (𝓝 (∫⁻ y, ENNReal.ofReal (w y *
        (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F y‖ ^ p.val + |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative F y|)) ∂μ)) := by
  let ψ := fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) F
  have hFp : MemLp F p.q volume := hF.continuous.memLp_of_hasCompactSupport hcF
  have hψ (j : ℕ) : ContDiff ℝ ∞ (ψ j) := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.contDiff_jointSmooth p hFp _
  have hcψ (j : ℕ) : HasCompactSupport (ψ j) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth_support_eventually hcF univ isOpen_univ (subset_univ _)).1 j
  have hgF : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F) p.q μ := by
    apply MemLp.of_eval_piLp
    intro i
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.memLp_partial_lipschitz_compact hF hcF p (PParabolic.FunctionSpaces.Internal.basisVec i,0)).mono_measure hμ
  have htF : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative F) p.dual.q μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.memLp_partial_lipschitz_compact hF hcF p.dual (0,1)).mono_measure hμ
  have hgψ (j : ℕ) : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j)) p.q μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1 ((hψ j).of_le (by simp)) (hcψ j) p.q volume).mono_measure hμ
  have htψ (j : ℕ) : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j)) p.dual.q μ :=
    (PParabolic.Regularity.Internal.LocalEnergy.Power.memLp_testTimeDerivative_C1 ((hψ j).of_le (by simp)) (hcψ j) p.dual.q volume).mono_measure hμ
  have hg := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.tendsto_spatialGradient_jointSmooth hF hcF p) (fun _ => zero_le)
    (fun j => eLpNorm_mono_measure (fun y => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y-PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F y) hμ)
  have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.tendsto_timeDerivative_jointSmooth hF hcF p.dual) (fun _ => zero_le)
    (fun j => eLpNorm_mono_measure (fun y => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j) y-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative F y) hμ)
  have htg := tendsto_eLpNorm_one_of_sub_source p.dual
    (fun j => (htψ j).aestronglyMeasurable.sub htF.aestronglyMeasurable) ht
  have hgp := PParabolic.Regularity.Internal.LocalEnergy.Power.tendsto_weighted_norm_rpow_source (Fact.out : 1 ≤ p.q) p.q_lt_top.ne
    hw hw0 hwB hgψ hgF hg
  have htp := PParabolic.Regularity.Internal.LocalEnergy.Power.tendsto_weighted_norm_rpow_source le_rfl (by simp : (1 : ℝ≥0∞) ≠ ⊤)
    hw hw0 hwB (fun j => (htψ j).mono_exponent (Fact.out : 1 ≤ p.dual.q))
    (htF.mono_exponent (Fact.out : 1 ≤ p.dual.q)) htg
  have heq (G : PParabolic.Space n × ℝ → ℝ) (hm : AEStronglyMeasurable (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient G) μ) :
      (∫⁻ y, ENNReal.ofReal (w y * (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient G y‖ ^ p.val + |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative G y|)) ∂μ) =
      (∫⁻ y, ENNReal.ofReal (w y * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient G y‖ ^ p.val) ∂μ) +
        (∫⁻ y, ENNReal.ofReal (w y * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative G y|) ∂μ) := by
    have he : (fun y => ENNReal.ofReal (w y * (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient G y‖ ^ p.val + |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative G y|))) =ᵐ[μ]
        fun y => ENNReal.ofReal (w y * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient G y‖ ^ p.val) +
          ENNReal.ofReal (w y * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative G y|) := by
      filter_upwards [hw0] with y hy
      rw [mul_add,ENNReal.ofReal_add (mul_nonneg hy (Real.rpow_nonneg (norm_nonneg _) _))
        (mul_nonneg hy (abs_nonneg _))]
    rw [lintegral_congr_ae he]
    exact lintegral_add_left' (hw.mul ((Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hm.norm)).aemeasurable.ennreal_ofReal _
  simp only [PParabolic.Exponent.q_toReal] at hgp
  simp only [ENNReal.toReal_one,Real.rpow_one,Real.norm_eq_abs] at htp
  have hconv := hgp.add htp
  rw [← heq F hgF.aestronglyMeasurable] at hconv
  apply hconv.congr
  intro j
  exact (heq (ψ j) (hgψ j).aestronglyMeasurable).symm


private theorem cylinder_lintegral_eq_of_off_space_zero_source {n : ℕ} {U V : Set (PParabolic.Space n)}
    (hU : MeasurableSet U) (hV : MeasurableSet V) (hUV : U ⊆ V) (a c : ℝ) (q : PParabolic.Space n × ℝ → ℝ≥0∞)
    (hq : ∀ x ∉ U, ∀ t : ℝ, q (x,t) = 0) :
    (∫⁻ y, q y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V a c) = ∫⁻ y, q y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c := by
  simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
  calc
    _ = ∫⁻ y in V ×ˢ Ioo a c, (U ×ˢ Ioo a c).indicator q y := by
      apply setLIntegral_congr_fun (hV.prod measurableSet_Ioo)
      intro y hy
      by_cases hx : y.1 ∈ U
      · rw [indicator_of_mem (show y ∈ U ×ˢ Ioo a c from ⟨hx,hy.2⟩)]
      · rw [indicator_of_notMem (s := U ×ˢ Ioo a c) (fun h => hx h.1), hq y.1 hx y.2]
    _ = _ := by
      rw [lintegral_indicator (hU.prod measurableSet_Ioo),
        Measure.restrict_restrict_of_subset (Set.prod_mono hUV Subset.rfl)]
      rfl

private theorem exists_source_power_caccioppoli_constant (n : ℕ) (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (b T : ℝ)
      (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsOpen D → PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T v g →
      ∀ U : Set (PParabolic.Space n), IsOpen U → IsCompact (closure U) → closure U ⊆ D →
      ∀ a c : ℝ, b < a → a < c → c < T → ∀ M : ℝ,
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 1 ≤ v y ∧ v y ≤ M) →
      ∀ eps : ℝ, 0 < eps → ∀ phi : PParabolic.Space n × ℝ → ℝ,
      (ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c) ∨
        ∃ L : ℝ≥0, LipschitzOnWith L phi (univ ×ˢ Ioo a c)) →
      (∀ y ∈ PParabolic.spaceTimeCylinder U a c, 0 ≤ phi y ∧ phi y ≤ 1) →
      (∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U) →
      (∃ d : ℝ, a < d ∧ ∀ x ∈ U, ∀ t ∈ Ioo a (min c d), phi (x,t) = 0) →
      essSup (fun t => ∫⁻ x in U, ENNReal.ofReal
        (v (x,t) ^ (1+eps) * phi (x,t) ^ p.val)) (volume.restrict (Ioo a c)) +
        (∫⁻ y, ENNReal.ofReal (v y ^ (eps-1) * ‖g y‖ ^ p.val * phi y ^ p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) ≤
        ENNReal.ofReal (C * (1+eps) ^ p.val / (min 1 eps) ^ p.val) *
          ∫⁻ y, ENNReal.ofReal (v y ^ (p.val-1+eps) *
            (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖ ^ p.val + |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|))
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c := by
  obtain ⟨C,hC,hsmooth⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.power_caccioppoli_after_steklov_passage n _hn p hp
  refine ⟨C,hC,?_⟩
  intro D b T v g hD H U hU hcU hUD a c hba hac hcT M hr eps heps phi hreg h01 hs hbottom
  rcases hreg with hsm | hlip
  · exact hsmooth D b T v g hD H U hU hcU hUD a c hba hac hcT M hr eps heps phi hsm h01 hs hbottom
  · obtain ⟨L,hL⟩ := hlip
    obtain ⟨F,L0,hF,hFc,hF01,hEq,hFs,hFzero,d0,had0,hd0c,hFbottom⟩ :=
      exists_compact_global_power_cutoff_source hba hac hcT hcU hUD phi hL h01 hs hbottom
    have hderivs : ∀ (x : PParabolic.Space n) (t : ℝ), t ∈ Ioo a c →
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi (x,t) = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F (x,t) ∧
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi (x,t) = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative F (x,t) :=
      fun x t ht => power_cutoff_derivatives_eq_on_strip_source phi F hEq x ht
    have hoff : ∀ x ∉ U, ∀ t : ℝ, fderiv ℝ F (x,t) = 0 :=
      fun x hx t => nonnegative_cutoff_fderiv_off_space_zero_source F (fun y => (hF01 y).1) hFzero x hx t
    obtain ⟨V,hV,hcV,hUV,hVD⟩ := exists_spatial_buffer_source hcU hD hUD
    have hUV' : U ⊆ V := subset_closure.trans hUV
    obtain ⟨d1,had1,hd1d0,hcψ,hsψ⟩ := joint_smoothing_support_and_bottom_source
      hFc hV hUV hFzero had0 hFbottom
    let ψ := fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) F
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V a c
    let ν := volume.restrict (Ioo a c)
    let μx := volume.restrict V
    let K := ENNReal.ofReal (C*(1+eps)^p.val/(min 1 eps)^p.val)
    have hψ (j : ℕ) : ContDiff ℝ ∞ (ψ j) := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.contDiff_jointSmooth p
      (hF.continuous.memLp_of_hasCompactSupport hFc : MemLp F p.q volume) _
    have hψ01 (j : ℕ) (y : PParabolic.Space n × ℝ) : 0 ≤ ψ j y ∧ ψ j y ≤ 1 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth_unit_interval hF hFc hF01 p _ y
    let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr
      (hcV.isBounded.subset subset_closure).measure_lt_top.ne
    let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod ν))
    have hμ : μ ≤ volume := by
      rw [show μ = volume.restrict (PParabolic.spaceTimeCylinder V a c) from Measure.prod_restrict V (Ioo a c)]
      exact Measure.restrict_le_self
    have hEv := H.localEnergy V hV hcV hVD a c hba hac hcT
    have hrv : ∀ᵐ y ∂μ, 1 ≤ v y ∧ v y ≤ M := ae_mono
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hVD)
        (fun _ ht => ⟨hba.trans ht.1,ht.2.trans hcT⟩)) hr
    let w := fun y => v y^(p.val-1+eps)
    have hwm : AEStronglyMeasurable w μ := PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le
      hEv.value_memLp.aestronglyMeasurable (hrv.mono (fun _ hy => hy.1)) _
    have hw0 : ∀ᵐ y ∂μ, 0 ≤ w y := hrv.mono (fun _ hy => Real.rpow_nonneg (zero_le_one.trans hy.1) _)
    have hwB : ∀ᵐ y ∂μ, w y ≤ max 1 (M^(p.val-1+eps)) := hrv.mono (fun _ hy =>
      (le_abs_self _).trans (PParabolic.Regularity.Internal.LocalEnergy.Power.rpow_bound_of_one_le hy.1 hy.2))
    have hRlim := tendsto_power_rhs_joint_smoothing_source p hμ hF hFc hwm hw0 hwB
    have hKRlim : Tendsto (fun j => K * ∫⁻ y, ENNReal.ofReal (w y *
        (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y‖ ^ p.val + |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j) y|)) ∂μ) atTop
        (𝓝 (K * ∫⁻ y, ENNReal.ofReal (w y *
          (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F y‖ ^ p.val + |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative F y|)) ∂μ)) :=
      ENNReal.Tendsto.const_mul hRlim (Or.inr ENNReal.ofReal_ne_top)
    have hEst : ∀ᶠ j in atTop,
        essSup (fun t => ∫⁻ x in V, ENNReal.ofReal (v (x,t)^(1+eps)*(ψ j (x,t))^p.val)) ν +
        (∫⁻ y, ENNReal.ofReal (v y^(eps-1)*‖g y‖^p.val*(ψ j y)^p.val) ∂μ) ≤
        K * ∫⁻ y, ENNReal.ofReal (w y *
          (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j) y|)) ∂μ := by
      filter_upwards [hsψ] with j hj
      exact hsmooth D b T v g hD H V hV hcV hVD a c hba hac hcT M hr eps heps
        (ψ j) (hψ j).contDiffOn (fun y _ => hψ01 j y) (fun t _ => hj.1 t)
        ⟨d1,had1,fun x _ t ht => hj.2 x t (ht.2.trans_le (min_le_right _ _))⟩
    have hvE := PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le hEv.value_memLp.aestronglyMeasurable
      (hrv.mono (fun _ hy => hy.1)) (1+eps)
    have hvG := PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le hEv.value_memLp.aestronglyMeasurable
      (hrv.mono (fun _ hy => hy.1)) (eps-1)
    have hgM := (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hEv.gradient_memLp.aestronglyMeasurable.norm
    have hψM (j : ℕ) : AEStronglyMeasurable (fun y => ψ j y^p.val) μ := (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable
      (hψ j).continuous.aestronglyMeasurable
    have hlim (y : PParabolic.Space n × ℝ) : Tendsto (fun j => ψ j y^p.val) atTop (𝓝 (F y^p.val)) :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.tendsto_jointSmooth_apply hF y).rpow_const (Or.inr p.pos.le)
    have hVF :
        essSup (fun t => ∫⁻ x in V, ENNReal.ofReal (v (x,t)^(1+eps)*F (x,t)^p.val)) ν +
        (∫⁻ y, ENNReal.ofReal (v y^(eps-1)*‖g y‖^p.val*F y^p.val) ∂μ) ≤
        K * ∫⁻ y, ENNReal.ofReal (w y *
          (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative F y|)) ∂μ := by
      apply energy_le_of_pointwise_cutoff_limit_source μx ν μ
        (fun j t x => ENNReal.ofReal (v (x,t)^(1+eps)*ψ j (x,t)^p.val))
        (fun j y => ENNReal.ofReal (v y^(eps-1)*‖g y‖^p.val*ψ j y^p.val))
        (fun t x => ENNReal.ofReal (v (x,t)^(1+eps)*F (x,t)^p.val))
        (fun y => ENNReal.ofReal (v y^(eps-1)*‖g y‖^p.val*F y^p.val))
        (fun j => (hvE.mul (hψM j)).prodMk_right.mono (fun _ ht => ht.aemeasurable.ennreal_ofReal))
        (fun j => ((hvG.mul hgM).mul (hψM j)).aemeasurable.ennreal_ofReal)
        (Eventually.of_forall (fun t => Eventually.of_forall (fun x =>
          ENNReal.tendsto_ofReal ((hlim (x,t)).const_mul _))))
        (Eventually.of_forall (fun y => ENNReal.tendsto_ofReal ((hlim y).const_mul _)))
        hKRlim hEst
    have hReq : (∫⁻ y, ENNReal.ofReal (w y *
        (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative F y|)) ∂μ) =
        ∫⁻ y, ENNReal.ofReal (v y^(p.val-1+eps) *
          (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|))
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c := by
      rw [cylinder_lintegral_eq_of_off_space_zero_source hU.measurableSet hV.measurableSet hUV' a c _]
      · simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
        apply setLIntegral_congr_fun (hU.measurableSet.prod measurableSet_Ioo)
        rintro ⟨x,t⟩ hy
        dsimp only [w]
        rw [(hderivs x t hy.2).1,(hderivs x t hy.2).2]
      · intro x hx t
        have hg0 : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F (x,t) = 0 := by
          apply PiLp.ext
          intro i
          change fderiv ℝ F (x,t) (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
          rw [hoff x hx t,zero_apply]
        have ht0 : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative F (x,t) = 0 := by
          change fderiv ℝ F (x,t) (0,1) = 0
          rw [hoff x hx t,zero_apply]
        simp only [hg0,ht0,norm_zero,Real.zero_rpow p.pos.ne',abs_zero,add_zero,mul_zero,ENNReal.ofReal_zero]
    have hLeft :
        essSup (fun t => ∫⁻ x in U, ENNReal.ofReal (v (x,t)^(1+eps)*phi (x,t)^p.val)) ν +
        (∫⁻ y, ENNReal.ofReal (v y^(eps-1)*‖g y‖^p.val*phi y^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) ≤
        essSup (fun t => ∫⁻ x in V, ENNReal.ofReal (v (x,t)^(1+eps)*F (x,t)^p.val)) ν +
        (∫⁻ y, ENNReal.ofReal (v y^(eps-1)*‖g y‖^p.val*F y^p.val) ∂μ) := by
      apply add_le_add
      · refine essSup_mono_ae ?_ (hf := by isBoundedDefault)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        calc
          _ = ∫⁻ x in U, ENNReal.ofReal (v (x,t)^(1+eps)*F (x,t)^p.val) := by
            apply setLIntegral_congr_fun hU.measurableSet
            intro x _
            dsimp only
            rw [hEq (x := (x,t)) ⟨mem_univ x,ht⟩]
          _ ≤ _ := lintegral_mono_set hUV'
      · calc
          _ = ∫⁻ y, ENNReal.ofReal (v y^(eps-1)*‖g y‖^p.val*F y^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c := by
            simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
            apply setLIntegral_congr_fun (hU.measurableSet.prod measurableSet_Ioo)
            intro y hy
            dsimp only
            rw [hEq (x := y) ⟨mem_univ y.1,hy.2⟩]
          _ ≤ _ := lintegral_mono' (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hUV' Subset.rfl) le_rfl
    exact hLeft.trans (hVF.trans_eq (congrArg (fun r => K*r) hReq))


end Wiener.LocalEnergy.Power
