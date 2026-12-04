/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.RemovalRetainedObstacleComposition
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
private theorem removal_ball_positive_sign_test_mass_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R b T a tstar : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 < a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hend : ∀ y, tstar < y.2 → φ y = 0) (j : ℕ) :
    let D := PParabolic.euclideanBall (n := n) R
    let Q := PParabolic.spaceTimeCylinder D b T
    let cap := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
      ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
    ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U Z V : PParabolic.Space n × ℝ → ℝ)
      (GU GZ GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Z GZ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V GV ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        tstar < t.val →
          ((j+1:ℕ):ℝ)*max (max (ψ (x,t.val)) (φ (x,t.val))-max (V (x,t.val)) 0) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ (x,t.val)-max (U (x,t.val)) 0) 0) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y-U y) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
        (∀ y ∈ tsupport η.val, tstar < y.2) →
        (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) ∧
      (∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => V (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => U (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, |V (x,t)|^2)+(∫ x in D, |U (x,t)|^2) ≤ C) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => V (x,t)-U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w.toW1pFunction.toFun ∧
        (fun x i => (GV (x,t)-GU (x,t)) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w.toW1pFunction.grad) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (V (x,t)-U (x,t))) ≤
          ∫⁻ y, ENNReal.ofReal (((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (V (x,t)-U (x,t))) ≤ cap) := by
  classical
  dsimp only
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let χ : PParabolic.Space n × ℝ → ℝ := fun y => max (ψ y) (φ y)
  have hχ : Continuous χ := hψ.max hφ
  have hχa (y : PParabolic.Space n × ℝ) : 0 ≤ χ y ∧ χ y ≤ a :=
    ⟨(hψa y).1.trans (le_max_left _ _),max_le (hψa y).2 (hφa y).2⟩
  have hχsupp : tsupport χ ⊆ tsupport ψ ∪ tsupport φ := by
    apply closure_minimal ?_ ((isClosed_tsupport ψ).union (isClosed_tsupport φ))
    intro y hy
    change χ y ≠ 0 at hy
    by_contra hnot
    have hp : ψ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot (Or.inl h))
    have hq : φ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot (Or.inr h))
    exact hy (by simp [χ,hp,hq])
  have hcχ : HasCompactSupport χ :=
    (hcψ.union hcφ).of_isClosed_subset isClosed_closure hχsupp
  have hsχ : tsupport χ ⊆ PParabolic.spaceTimeCylinder D b T := hχsupp.trans (union_subset hsψ hsφ)
  obtain ⟨hpE,u,z,v,U,Z,V,GU,GZ,GV,hu,hz,hv,hEU,hEZ,hEV,hshare,
      _heqU,_heqZ,_heqV,horder,hpositive,hf,hf0,hg,hgf,heq,hunforced⟩ :=
    PParabolic.Boundary.Internal.Necessity.removal_penalty_raw_unforced_source hn p hp2 R b T a tstar hR hbT ha.le
      ψ φ hψ hφ hψa hφa hend (j+1)
  have hUsec := hshare.mono fun _ h => h.1
  have hZsec := hshare.mono fun _ h => h.2.1
  have hVsec := hshare.mono fun _ h => h.2.2
  obtain ⟨C,_hC,hL2⟩ := PParabolic.Boundary.Internal.Necessity.removal_hpath_uniform_L2_slices hbT v u V U hVsec hUsec
  have htrace := PParabolic.Boundary.Internal.Necessity.removal_actual_raw_pair_zero_trace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
    (PParabolic.Analysis.isBounded_euclideanBall R) hpE hbT (j+1) a ha.le χ ψ hχ hψ hχa hψa
    v u hv hu V U GV GU hEV hEU hVsec hUsec
  obtain ⟨δ,hδ,_hδT,hstrip⟩ := PParabolic.Boundary.Internal.Necessity.removal_penalty_pair_initial_zero_strip hn p
    (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hpE hbT (j+1) a ha.le
    χ ψ hχ hψ hcχ hcψ hsχ hsψ hχa hψa v u hv hu
  have hinitial := PParabolic.Boundary.Internal.Necessity.removal_initial_l2_limit_from_path_zero_strip D (PParabolic.Analysis.isOpen_euclideanBall R)
    (PParabolic.Analysis.isBounded_euclideanBall R) V U GV GU hEV hEU v u hVsec hUsec δ hδ hstrip
  have hcap := PParabolic.Boundary.Internal.Necessity.removal_raw_penalty_source_capacity_bound hn p hp2 R b T a hR hbT ha
    φ hφ hcφ hsφ hφa j hpE z hz Z GZ hEZ hZsec
  have hmass := PParabolic.Boundary.Internal.Necessity.original_bounded_signed_forcing_slice_mass hn p D
    (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hbT V U GV GU hEV hEU
    ⟨C,hL2⟩ htrace hpositive
    (fun y => ((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0) hf hf0
    (fun y => ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-max (V y) 0) 0 -
      ((j+1:ℕ):ℝ)*max (ψ y-max (U y) 0) 0) hg hgf heq hinitial
  have hlate : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      tstar < t.val →
        ((j+1:ℕ):ℝ)*max (max (ψ (x,t.val)) (φ (x,t.val))-max (V (x,t.val)) 0) 0 ≤
        ((j+1:ℕ):ℝ)*max (ψ (x,t.val)-max (U (x,t.val)) 0) 0 := by
    filter_upwards [horder] with t ht
    filter_upwards [ht] with x hx
    exact hx.2.2.2
  have hmasscap := hmass.mono fun _ ht => ht.trans hcap
  exact ⟨hpE,u,z,v,U,Z,V,GU,GZ,GV,hu,hz,hv,hEU,hEZ,hEV,hshare,hlate,hpositive,
    hunforced,⟨C,hL2⟩,htrace,hmass,hmasscap⟩


theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_ball_sign_test_closed_time_primitives {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R b T a tstar : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 < a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hend : ∀ y, tstar < y.2 → φ y = 0) (j : ℕ) :
    let D := PParabolic.euclideanBall (n := n) R
    let Q := PParabolic.spaceTimeCylinder D b T
    let cap := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
      ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
    ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U Z V : PParabolic.Space n × ℝ → ℝ)
      (GU GZ GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Z GZ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V GV ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        tstar < t.val →
          ((j+1:ℕ):ℝ)*max (max (ψ (x,t.val)) (φ (x,t.val))-max (V (x,t.val)) 0) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ (x,t.val)-max (U (x,t.val)) 0) 0) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y-U y) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
        (∀ y ∈ tsupport η.val, tstar < y.2) →
        (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) ∧
      (∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => V (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => U (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, |V (x,t)|^2)+(∫ x in D, |U (x,t)|^2) ≤ C) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => V (x,t)-U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w.toW1pFunction.toFun ∧
        (fun x i => (GV (x,t)-GU (x,t)) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w.toW1pFunction.grad) ∧
      (∀ k : ℝ, 0 < k →
        ∃ P : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ),
          (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k ((PParabolic.spaceTimeCylinder D b T).indicator (fun y => V y-U y) (x,t.val))) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
            (fun t => P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, P t ≤ k*(∫ y, (((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (V (x,t)-U (x,t))) ≤
          ∫⁻ y, ENNReal.ofReal (((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (V (x,t)-U (x,t))) ≤ cap) := by
  classical
  dsimp only
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let χ : PParabolic.Space n × ℝ → ℝ := fun y => max (ψ y) (φ y)
  have hχ : Continuous χ := hψ.max hφ
  have hχa (y : PParabolic.Space n × ℝ) : 0 ≤ χ y ∧ χ y ≤ a :=
    ⟨(hψa y).1.trans (le_max_left _ _),max_le (hψa y).2 (hφa y).2⟩
  have hχsupp : tsupport χ ⊆ tsupport ψ ∪ tsupport φ := by
    apply closure_minimal ?_ ((isClosed_tsupport ψ).union (isClosed_tsupport φ))
    intro y hy
    change χ y ≠ 0 at hy
    by_contra hnot
    have hp : ψ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot (Or.inl h))
    have hq : φ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot (Or.inr h))
    exact hy (by simp [χ,hp,hq])
  have hcχ : HasCompactSupport χ :=
    (hcψ.union hcφ).of_isClosed_subset isClosed_closure hχsupp
  have hsχ : tsupport χ ⊆ PParabolic.spaceTimeCylinder D b T := hχsupp.trans (union_subset hsψ hsφ)
  obtain ⟨hpE,u,z,v,U,Z,V,GU,GZ,GV,hu,hz,hv,hEU,hEZ,hEV,hshare,
      _heqU,_heqZ,_heqV,horder,hpositive,hf,hf0,hg,hgf,heq,hunforced⟩ :=
    PParabolic.Boundary.Internal.Necessity.removal_penalty_raw_unforced_source hn p hp2 R b T a tstar hR hbT ha.le
      ψ φ hψ hφ hψa hφa hend (j+1)
  have hUsec := hshare.mono fun _ h => h.1
  have hZsec := hshare.mono fun _ h => h.2.1
  have hVsec := hshare.mono fun _ h => h.2.2
  obtain ⟨C,_hC,hL2⟩ := PParabolic.Boundary.Internal.Necessity.removal_hpath_uniform_L2_slices hbT v u V U hVsec hUsec
  have htrace := PParabolic.Boundary.Internal.Necessity.removal_actual_raw_pair_zero_trace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
    (PParabolic.Analysis.isBounded_euclideanBall R) hpE hbT (j+1) a ha.le χ ψ hχ hψ hχa hψa
    v u hv hu V U GV GU hEV hEU hVsec hUsec
  obtain ⟨δ,hδ,_hδT,hstrip⟩ := PParabolic.Boundary.Internal.Necessity.removal_penalty_pair_initial_zero_strip hn p
    (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hpE hbT (j+1) a ha.le
    χ ψ hχ hψ hcχ hcψ hsχ hsψ hχa hψa v u hv hu
  have hinitial := PParabolic.Boundary.Internal.Necessity.removal_initial_l2_limit_from_path_zero_strip D (PParabolic.Analysis.isOpen_euclideanBall R)
    (PParabolic.Analysis.isBounded_euclideanBall R) V U GV GU hEV hEU v u hVsec hUsec δ hδ hstrip
  have hcap := PParabolic.Boundary.Internal.Necessity.removal_raw_penalty_source_capacity_bound hn p hp2 R b T a hR hbT ha
    φ hφ hcφ hsφ hφa j hpE z hz Z GZ hEZ hZsec
  have hmass := PParabolic.Boundary.Internal.Necessity.original_bounded_signed_forcing_slice_mass hn p D
    (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hbT V U GV GU hEV hEU
    ⟨C,hL2⟩ htrace hpositive
    (fun y => ((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0) hf hf0
    (fun y => ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-max (V y) 0) 0 -
      ((j+1:ℕ):ℝ)*max (ψ y-max (U y) 0) 0) hg hgf heq hinitial
  have hlate : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      tstar < t.val →
        ((j+1:ℕ):ℝ)*max (max (ψ (x,t.val)) (φ (x,t.val))-max (V (x,t.val)) 0) 0 ≤
        ((j+1:ℕ):ℝ)*max (ψ (x,t.val)-max (U (x,t.val)) 0) 0 := by
    filter_upwards [horder] with t ht
    filter_upwards [ht] with x hx
    exact hx.2.2.2
  have hmasscap := hmass.mono fun _ ht => ht.trans hcap
  have hclosed (k : ℝ) (hk : 0 < k) := PParabolic.Boundary.Internal.Necessity.original_bounded_signed_forcing_cap_endpoint hn p D
    (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hbT V U GV GU hEV hEU
    ⟨C,hL2⟩ htrace hpositive
    (fun y => ((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0) hf hf0
    (fun y => ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-max (V y) 0) 0 -
      ((j+1:ℕ):ℝ)*max (ψ y-max (U y) 0) 0) hg hgf heq hinitial k hk
  have hclosed' : ∀ k : ℝ, 0 < k →
      ∃ P : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ),
        (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k ((PParabolic.spaceTimeCylinder D b T).indicator (fun y => V y-U y) (x,t.val))) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
          (fun t => P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, P t ≤ k*(∫ y, (((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) := by
    intro k hk
    obtain ⟨P,hP,hbound,_hint,_he⟩ := hclosed k hk
    exact ⟨P,hP,hbound⟩
  exact ⟨hpE,u,z,v,U,Z,V,GU,GZ,GV,hu,hz,hv,hEU,hEZ,hEV,hshare,hlate,hpositive,
    hunforced,⟨C,hL2⟩,htrace,hclosed',hmass,hmasscap⟩

end Wiener.Necessity
