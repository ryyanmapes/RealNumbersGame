import Lake
open Lake DSL

def leanVersion : String := s!"v{Lean.versionString}"

/-- GameServer — always use the sibling local copy in this workspace. -/
require "hhu-adam" / GameServer from "../lean4game/server"

/--
Local Mathlib dependency: reuses the copy inside the sibling NNG4 game so we
don't download or compile Mathlib twice on dev machines. Selected by default.
-/
def LocalMathlib : Dependency := {
  name := `mathlib
  scope := "leanprover-community"
  src? := DependencySrc.path "../NNG4/.lake/packages/mathlib"
  version? := none
  opts := ∅
}

/--
Remote Mathlib dependency: fetches Mathlib from git. Selected by passing
`-Kmathlib.remote` to `lake` — use this in CI / GitHub Actions so the build
doesn't rely on an adjacent NNG4 checkout.
-/
def RemoteMathlib : Dependency := {
  name := `mathlib
  scope := "leanprover-community"
  src? := DependencySrc.git "https://github.com/leanprover-community/mathlib4.git" leanVersion none
  version? := s!"git#{leanVersion}"
  opts := ∅
}

open Lean in
#eval (do
  let mathlibName := if get_config? mathlib.remote |>.isSome then
    ``RemoteMathlib else ``LocalMathlib
  modifyEnv (fun env => Lake.packageDepAttr.ext.addEntry env mathlibName)
  : Elab.Command.CommandElabM Unit)

package Game where
  leanOptions := #[
    ⟨`linter.all, false⟩,
    ⟨`tactic.hygienic, false⟩]
  moreLeanArgs := #[
    "-Dtrace.debug=false"]
  moreServerOptions := #[
    ⟨`trace.debug, true⟩]

@[default_target]
lean_lib Game
