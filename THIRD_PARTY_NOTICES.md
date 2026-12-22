# Third-party notices

## Statement, axiom and frozen declaration checks

LeanAutoformalizationSkills by Scott Armstrong, <https://github.com/scottnarmstrong/LeanAutoformalizationSkills>, licensed under CC BY 4.0.

Copyright © 2026 Scott Armstrong. See the [CC BY 4.0 license](https://creativecommons.org/licenses/by/4.0/) and the [included legal code](LICENSES/CC-BY-4.0.txt).

The following files derive from [the upstream checker directory](https://github.com/scottnarmstrong/LeanAutoformalizationSkills/tree/ad66167fc8997111c3e227a50bdbca622ce69d20/skills/lean-orchestrator/scripts) at revision `ad66167fc8997111c3e227a50bdbca622ce69d20`. Changes are listed relative to that revision.

| File | Changes |
|---|---|
| [axiom_check.py](scripts/axiom_check.py) | Reworded the descriptions of the audit, submitted code and temporary directory. No executable change. |
| [StmtCheckDriver.lean](scripts/StmtCheckDriver.lean) | For Lean 4.37, iterate over the requested imported modules and their `constNames` instead of enumerating the old constants map and looking up each module. Keep the internal-name filter and axiom collection. |
| [stmt_check.py](scripts/stmt_check.py) | Updated the SHA-256 pin for the adapted driver. Generate the random module suffix with `os.urandom(8).hex()` and remove the previous random-hex import. Renamed temporary-directory parameters to `work_dir` and updated their uses and documentation. Reworded the description of the axiom check and submitted code. |
| [check_frozen_anchors.py](scripts/check_frozen_anchors.py) | Accept apostrophes, question marks and exclamation marks after the first character of Lean name components. Accept inductive types and named instances as whole-file definition anchors. Use “lexeme” and “lexical item” in variable names, documentation and diagnostics. Updated a local variable and the approval diagnostic. Removed internal design references from the added comments. |

## Kernel replay

[ReplayOne.lean](scripts/ReplayOne.lean) adapts `replayFromImports` from [Lean 4.37.0’s LeanChecker.lean](https://github.com/leanprover/lean4/blob/v4.37.0/src/lean/LeanChecker.lean). Copyright (c) 2023 Kim Morrison. All rights reserved. Authors Kim Morrison and Sebastian Ullrich. Distributed under the [Apache License 2.0](LICENSES/Apache-2.0.txt). The adaptation replays one exact module, counts its declared and replayed constants independently and reports skipped unsafe and partial constants.

The project’s [replay.py](scripts/replay.py) runs the driver from its own directory. Its usage note omits a private wrapper. Its default project root is now the current directory and it discovers the active toolchain unless one is supplied.
