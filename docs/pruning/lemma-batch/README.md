# Verification of the 942 declaration cuts

The official Calderón comparator accepted `3274f144603dd3c665d455442113696064b4c968` on
`trial/942-lemma-cuts`. The project built with all 942 declarations removed from
481 modules. The batch deleted 15,679 original lines. Comparing the unique
named source declarations in Lean's compiled indexes gave exactly the 942
inventory names as the difference, from 24,042 before the cut to 23,100 after.

| Version | Branch | Compiled inventory names present |
| --- | --- | ---: |
| Before these cuts | `trial/full-cuts` at `8872dd50042a` | 942 |
| After these cuts | `trial/942-lemma-cuts` at `3274f144603d` | 0 |

The [inventory](removed-declarations.tsv) gives inclusive line ranges in the
preserved branch. It records which short names occur in the expanded local
write-up. The previous branch retains all those lemmas for the paper
comparison. All 144 declarations cited by the previous branch's paper map
also occur in the new compiled sources.

## Checks

| Check | Result |
| --- | --- |
| Default Lake build | Passed in 2h 12m 46s. Lake compiled 2,993 project modules in this run. |
| `lake env lean Check.lean` | The theorem statement and the axiom report match the previous version. Lean lists `propext`, `Classical.choice`, and `Quot.sound`. |
| Official challenge comparator | Lean's default kernel accepted the exported proof. The full comparator command took 57m 14s. |
| Compiled signature comparison | The theorem, the ten shared definitions, and both constructors produced the same expression dump as the challenge. |

The new worktree uses private Lake build outputs. Only the 117 modules with
unchanged sources and unchanged transitive imports were copied from the
previous checkout. The [verification record](verification.json) includes the
source revisions, commands, exit codes, proof dependency counts, and log hashes.
The installed checkout keeps raw logs in `.lake/lemma-batch-audit/`.

For a fresh check from the root of this branch, run the following commands.

```sh
lake build
lake env lean Check.lean
lake comparator --config ComparatorChallenges/AnisotropicCalderon.json
```

## Build storage

Lake writes a generated `*.setup.json` file for each module it compiles in
`.lake/build/ir/`. Each includes paths for imported artifacts. These files were
moved aside in each trial checkout, then removed after
`lake --rehash --no-build build` confirmed that the full default build was
current. This recovered 40.7 GiB
across the two worktrees while retaining both sets of compiled libraries.
