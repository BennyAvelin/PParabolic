/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Examples.Roots.PowerDomainRegularityDegenerate
public import PParabolic.Examples.Roots.PowerDomainRegularitySingular
public import PParabolic.Examples.Roots.PowerDomainCriticalHeights

@[expose] public section

alias Wiener.Examples.power_domain_critical_heights := PParabolic.Examples.Internal.Legacy.Examples.power_domain_critical_heights
alias Wiener.Examples.power_domain_regularity_degenerate := PParabolic.Examples.Internal.Legacy.Examples.power_domain_regularity_degenerate
alias Wiener.Examples.power_domain_regularity_singular := PParabolic.Examples.Internal.Legacy.Examples.power_domain_regularity_singular
