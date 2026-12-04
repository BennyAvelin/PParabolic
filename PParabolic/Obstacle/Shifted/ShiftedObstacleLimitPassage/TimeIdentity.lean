/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SingularObstacleStability.RegSolEnergy
public import PParabolic.Existence.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyObjects
import PParabolic.Analysis.TestFunctions.SmoothTest
import PParabolic.Equation.Weak.Basic.Definitions
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.JointTest
import PParabolic.Obstacle.Resolutivity.Dirichlet.BarrierSandwich.NeighborhoodGraphEnergy
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.Equation.Weak.Basic.Integrability
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Set Wiener Evolution Dirichlet
open scoped ENNReal Topology
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

private theorem c29Time_integral (T : ℝ) (f : ℝ → ℝ) :
    (∫ t, f t ∂PParabolic.FunctionSpaces.timeMeasure T) = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, f t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
  change (∫ t in Ioo (0 : ℝ) T, f t) = _
  exact (integral_subtype_comap measurableSet_Ioo f).symm

/-- The time derivative `z.lim.du` of the solution path satisfies the graph
derivative identity on the source time interval. -/
private theorem c29_regsol_graph_derivative {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d z) (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => z.lim.du t.val) := by
  have hc := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_regsol_c14_witness d z
  have hrep := hc.2.2.1
  have hweak := hc.2.2.2.1
  have hrepT : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T,
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d z).interior τ =
        PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T z.lim.u τ.val :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hrep
  constructor
  intro v η hη hcη hsη
  have h := hweak v η hη hcη hsη
  have hd : (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, z.lim.du τ.val v * η τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        d.T z.lim.u t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv η t ∂PParabolic.FunctionSpaces.timeMeasure d.T) := (c29Time_integral d.T (fun t => z.lim.du t v * η t)).symm.trans h
  have hu : (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d z).interior τ)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * deriv η τ.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      ∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        d.T z.lim.u t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv η t ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    calc
      _ = ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T z.lim.u τ.val)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * deriv η τ.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
        apply integral_congr_ae
        filter_upwards [hrepT] with τ hτ
        exact congrArg (fun x : d.H => inner ℝ x
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * deriv η τ.val) hτ
      _ = _ := (c29Time_integral d.T (fun t => inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T z.lim.u t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * deriv η t)).symm
  exact hu.trans (neg_eq_iff_eq_neg.mp hd.symm)

private theorem c29Time_dd2_C1_test_path_data
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a H : ℝ} (Q : ℝ → PParabolic.FunctionSpaces.ValueLp D) (hQ : ContDiff ℝ 1 Q) :
    ∃ V : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H),
    ∃ B : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → StrongDual ℝ (PParabolic.MixedGraph p hD),
      MemLp B p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) ∧
      (∀ t, V t = Q t.val) ∧
      (∀ t z, B t z = inner ℝ (deriv Q t.val) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z)) ∧
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative p hD V B := by
  have hBex := @PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_C1_value_path_graph_dual n p D hD a H Q hQ
  obtain ⟨B,hBm,hBval,hBdist⟩ := hBex
  let V : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H) := ⟨fun t => Q t.val,hQ.continuous.comp continuous_subtype_val⟩
  have hVder : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative p hD V B := by
    refine ⟨?_⟩
    intro z θ hθ hcθ hsθ
    exact hBdist z θ hθ hcθ hsθ
  exact ⟨V,B,hBm,fun _ => rfl,hBval,hVder⟩

private theorem c29Time_dd2_full_time_slice {a H : ℝ} (hH : 0 < H) :
    PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right a hH))
      (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right a hH)) = PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) := by
  let hab : a < a + H := lt_add_of_pos_right a hH
  change (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)).restrict (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hab) (PParabolic.FunctionSpaces.Evolution.terminalTime hab)) = _
  have hs : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hab) (PParabolic.FunctionSpaces.Evolution.terminalTime hab) = univ := by
    ext t
    exact iff_true_intro ⟨t.property.1,t.property.2.le⟩
  rw [hs,Measure.restrict_univ]

private theorem c29Time_dd2_graph_product_zero_endpoints
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a H : ℝ} (hH : 0 < H)
    (u v : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD)
    (W V : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H))
    (d e : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hV0 : V (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right a hH)) = 0)
    (hV1 : V (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right a hH)) = 0)
    (hp : inner ℝ (W (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right a hH)))
          (V (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right a hH))) -
        inner ℝ (W (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right a hH)))
          (V (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right a hH))) =
        (∫ τ, d τ (v τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right a hH))
          (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right a hH))) +
        ∫ τ, e τ (u τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right a hH))
          (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right a hH))) :
    (∫ τ, d τ (v τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
      -(∫ τ, e τ (u τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := by
  rw [hV0,hV1] at hp
  simp only [inner_zero_right,sub_self] at hp
  have hm := @c29Time_dd2_full_time_slice a H hH
  have hA := congrArg (fun μ : Measure (PParabolic.FunctionSpaces.Evolution.Time a (a + H)) => ∫ τ, d τ (v τ) ∂μ) hm
  have hB := congrArg (fun μ : Measure (PParabolic.FunctionSpaces.Evolution.Time a (a + H)) => ∫ τ, e τ (u τ) ∂μ) hm
  have hsum := congrArg₂ (fun x y : ℝ => x + y) hA.symm hB.symm
  have hz := hsum.trans hp.symm
  linarith only [hz]

private theorem c29Time_dd2_C1_dual_path_integral
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a H : ℝ} (u : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD)
    (W : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H)) (Q : ℝ → PParabolic.FunctionSpaces.ValueLp D)
    (B : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hB : ∀ t z, B t z = inner ℝ (deriv Q t.val) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z))
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H), PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) = W.interior t) :
    (∫ t, B t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), inner ℝ (deriv Q t.val) (W.interior t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) := by
  apply integral_congr_ae
  filter_upwards [hshare] with t ht
  rw [hB,ht]


private theorem c29Time_memLp_subtype {E : Type*} [NormedAddCommGroup E]
    {q : ℝ≥0∞} {T : ℝ} (f : Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f.1 t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
  PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr (Lp.memLp f)

private def c29TimeIdentityBody {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (a b : ℝ) : Prop :=
    ∀ (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (f : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (W : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (_hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (_hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (_hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) = W.interior t)
    (_hW : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative p hD W f)
    (ψ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (_hψ : MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (Q : ℝ → PParabolic.FunctionSpaces.ValueLp D) (_hQ : ContDiff ℝ 1 Q)
    (_hψQ : ∀ t, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (ψ t) = Q t.val)
    (_hQa : Q a = 0) (_hQb : Q b = 0),
    (∫ t, f t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (deriv Q t.val) (W.interior t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)

private theorem c29Time_generic_identity
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a H : ℝ} (hH : 0 < H) : c29TimeIdentityBody p hD a (a + H) := by
  intro u f W hu hf hshare hW ψ hψ Q hQ hψQ hQa hQb

  obtain ⟨V,B,hBm,hV,hBval,hVder⟩ := @c29Time_dd2_C1_test_path_data n p D hD a H Q hQ
  have hVshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (ψ t) = V.interior t := by
    filter_upwards [] with t
    exact (hψQ t).trans (hV (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).symm
  let hab : a < a + H := lt_add_of_pos_right a hH
  have hV0 : V (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0 := (hV (PParabolic.FunctionSpaces.Evolution.initialTime hab)).trans hQa
  have hV1 : V (PParabolic.FunctionSpaces.Evolution.terminalTime hab) = 0 := (hV (PParabolic.FunctionSpaces.Evolution.terminalTime hab)).trans hQb
  have hp := @PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_graph_path_product n p D hD a H hH u ψ W V f B
    hu hψ hf hBm hshare hVshare hW hVder (PParabolic.FunctionSpaces.Evolution.initialTime hab) (PParabolic.FunctionSpaces.Evolution.terminalTime hab) hab.le
  have hprod := @c29Time_dd2_graph_product_zero_endpoints n p D hD a H hH
    u ψ W V f B hV0 hV1 hp
  have hBint := @c29Time_dd2_C1_dual_path_integral n p D hD a H u W Q B hBval hshare
  exact hprod.trans (congrArg Neg.neg hBint)


private theorem c29Time_zero_identity
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {T : ℝ} (hT : 0 < T) : c29TimeIdentityBody p hD 0 T :=
  Eq.mp (congrArg (c29TimeIdentityBody p hD 0) (_root_.zero_add T))
    (@c29Time_generic_identity n p D hD 0 T hT)

/-- The graph path agrees almost everywhere with the source state. -/
private theorem c29_regsol_source_path_agreement {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (z.lim.u.1 τ.val) =
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d z).interior τ := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  have hc := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_regsol_c14_witness d z
  have hsection := PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p hD d.T z.lim.u
  have hshare : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z.lim.u.1 τ.val) = (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d z).interior τ := by
    have hr : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z.lim.u.1 t) = z.ULimit t := by
      filter_upwards [hsection, hc.2.2.1] with t hs ht
      exact hs.symm.trans ht.symm
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hr
  exact hshare

/-- Assuming `hψQ` represents the graph test `ψ` by `Q`, and `hQ0` and `hQT`
give zero endpoint values, integration by parts identifies the source-derivative
pairing with the negative time pairing of `Q`'s derivative and the solution path. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_regsol_C1_test_identity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (ψ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V) (hψ : MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (Q : ℝ → d.H) (hQ : ContDiff ℝ 1 Q)
    (hψQ : ∀ t, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (ψ t) = Q t.val)
    (hQ0 : Q 0 = 0) (hQT : Q d.T = 0) :
    (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, z.lim.du τ.val (ψ τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ (deriv Q τ.val) ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d z).interior τ)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  exact Wiener.Resolutivity.Obstacle.c29Time_zero_identity p hD d.T_pos (fun τ => z.lim.u.1 τ.val) (fun τ => z.lim.du.1 τ.val)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d z) (Wiener.Resolutivity.Obstacle.c29Time_memLp_subtype z.lim.u)
    (Wiener.Resolutivity.Obstacle.c29Time_memLp_subtype z.lim.du) (Wiener.Resolutivity.Obstacle.c29_regsol_source_path_agreement d z)
    (Wiener.Resolutivity.Obstacle.c29_regsol_graph_derivative d z)
    ψ hψ Q hQ hψQ hQ0 hQT

end Wiener.Resolutivity.Obstacle
end
