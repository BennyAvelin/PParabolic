/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public meta import Lean.LibrarySuggestions.Basic
/-!
When a module is written, Lean's library-suggestions extension computes symbol frequencies
over the theorem types of that module. On the time-space carriers used here, this traversal
can dominate the build. Adding `PParabolic` to the premise deny list makes the extension skip
this project's declarations; it changes only which lemmas premise-suggestion tools offer.
-/
open Lean Lean.LibrarySuggestions

run_cmd modifyEnv fun env => nameDenyListExt.addEntry env "Wiener"
run_cmd modifyEnv fun env => nameDenyListExt.addEntry env "PParabolic"
