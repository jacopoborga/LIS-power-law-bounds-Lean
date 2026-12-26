module

import Lean.CoreM
import Lean.Replay

/-! Kernel replay of exactly ONE module's own constants against the environment of its imports,
with a count check.

(1) Replay: the same code as `replayFromImports` in the toolchain's `LeanChecker.lean` (lines 17–39),
    but without `leanchecker`'s module-name prefix expansion (`LeanChecker.lean:110`: a target matches
    every module it prefixes, so `leanchecker LISPowerLaw` replays the whole library in one process).
    REPLAYED = constants of the module's last ("most private") olean part that are absent from the
    imports' kernel environment before the replay and present after it. `Kernel.Environment.replay`
    skips `unsafe` and `partial` constants; each is printed. An unsafe constant (e.g. the derived
    `Sign.ctorIdx._impl`) can never occur in a safe declaration the kernel accepts, so it cannot
    affect a theorem; a skipped `partial` constant fails the module.
(2) DECLARED, by a second path: import the module itself (private level) and count the constants that
    the environment attributes to it (`getModuleIdxFor?`).
Exit 0 only if the replay succeeds, REPLAYED + SKIPPED_UNSAFE = DECLARED and SKIPPED_PARTIAL = 0.
usage: `lake env lean --run scripts/ReplayOne.lean MODULE`
prints `REPLAYED r DECLARED d SKIPPED_UNSAFE u SKIPPED_PARTIAL q`. -/
open Lean

public unsafe def main (args : List String) : IO UInt32 := do
  let [arg] := args | throw <| IO.userError "usage: ReplayOne MODULE"
  initSearchPath (← findSysroot)
  let module := arg.toName
  -- (1) replay, as leanchecker's replayFromImports
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file '{mFile}' of module {module} does not exist"
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  if h : parts.size = 0 then throw <| IO.userError "failed to read module data" else
  let (mod, _) := parts[0]
  let (_, s) ← importModulesCore mod.imports |>.run
  let env ← finalizeImport s mod.imports {} 0 false false (isModule := true)
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  for name in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
    newConstants := newConstants.insert name ci
  let base := env.toKernelEnv
  let kenv ← base.replay newConstants
  let mut replayed := 0
  let mut unsafeN := 0
  let mut partialN := 0
  for (n, ci) in newConstants.toList do
    if ci.isUnsafe then
      unsafeN := unsafeN + 1
      IO.println s!"SKIPPED_UNSAFE {n}"
    else if ci.isPartial then
      partialN := partialN + 1
      IO.println s!"SKIPPED_PARTIAL {n}"
    else if (base.find? n).isNone && (kenv.find? n).isSome then
      replayed := replayed + 1
  env.freeRegions
  -- (2) declared: the constants the imported environment attributes to the module
  let env2 ← importModules #[{ module }] {} (loadExts := false) (level := .private)
  let some idx := env2.getModuleIdx? module
    | throw <| IO.userError s!"module {module} not in its own import"
  let declared := env2.constants.map₁.fold
    (fun k n _ => if env2.getModuleIdxFor? n == some idx then k + 1 else k) 0
  env2.freeRegions
  IO.println s!"REPLAYED {replayed} DECLARED {declared} SKIPPED_UNSAFE {unsafeN} SKIPPED_PARTIAL {partialN}"
  return if replayed + unsafeN == declared && partialN == 0 then 0 else 1
