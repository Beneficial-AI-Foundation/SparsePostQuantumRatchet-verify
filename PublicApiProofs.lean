/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Zhang-Liao
-/
module

import Batteries.Tactic.Alias
public import Spqr.Specs.Lib.EmptyState
public import Spqr.Specs.Lib.InitialState
public import Spqr.Specs.Lib.CurrentVersion
public import Spqr.Specs.Lib.Send
public import Spqr.Specs.Lib.Recv

/-!
# Proofs for the public API challenge

Expose the existing proofs under the challenge names. Lean infers their statements from
the original declarations so that Comparator can detect changes to their signatures.
-/

public section

namespace Spqr.PublicApi

/-- Existing proof of `spqr.empty_state_spec`. -/
alias empty_state_spec := spqr.empty_state_spec

/-- Existing proof of `spqr.initial_state_spec_v0`. -/
alias initial_state_spec_v0 := spqr.initial_state_spec_v0

/-- Existing proof of `spqr.initial_state_spec_v1`. -/
alias initial_state_spec_v1 := spqr.initial_state_spec_v1

/-- Existing proof of `spqr.current_version_spec`. -/
alias current_version_spec := spqr.current_version_spec

/-- Existing proof of `spqr.send_spec`. -/
alias send_spec := spqr.send_spec

/-- Existing proof of `spqr.recv_spec`. -/
alias recv_spec := spqr.recv_spec

end Spqr.PublicApi
