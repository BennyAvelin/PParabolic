/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Capacity.API.ParabolicCapacity
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Geometry.IsReferenceDomainEuclideanBall

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference

def ofBall {n : ℕ} (d : PParabolic.CapacityDatum n) : CapacityDatum n where
  domain := ⟨euclideanBall d.radius, isReferenceDomain_euclideanBall d.radius d.radius_pos⟩
  bottom := d.bottom
  top := d.top
  bottom_lt_top := d.bottom_lt_top
  height := d.height
  compactSet := d.compactSet
  height_pos := d.height_pos
  isCompact := d.isCompact
  subset := d.subset

end PParabolic.GeneralReference
