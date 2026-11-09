# Verification of the reduced Calderón proof

The baseline is `d6704c49395a38eb07e0249afeb8ea83d67971cc`. The tested proof
is `7a9d0c4987b6f166762fd651d935a453f9ac9aca` on `trial/full-cuts`.
The comparison covers the Lean sources in `Calderon/`, `OAI/`, and `TauCeti/`.

| Measure | Baseline | Reduced proof |
| --- | ---: | ---: |
| Project modules | 3,530 | 3,110 |
| Physical lines of project Lean source | 488,112 | 422,034 |
| Project modules contributing a declaration to `main` | 3,112 | 3,110 |
| Project declarations reachable from `main`, including generated constants | 29,752 | 29,748 |

All 418 modules listed in the forwarded report were removed together. They
contained 54,596 lines. Some surviving files imported those modules, used their
lemmas in side results, or relied on their namespace and simplifier effects.
Repairing those files included dropping 263 named source entries, redirecting
two references to surviving copies of lemmas, and constructing an operator's
normed space directly with Mathlib's instance. The comparison counts 66,078
net lines removed across the project. The [declaration inventory](removed-declarations.tsv)
identifies the 263 entries by name and line in the baseline. All 263 were
already outside the original proof's declaration dependencies.

Two additional files could be removed. [Main.lean](../../OAI/Analysis/AnisotropicCalderon/Main.lean)
now applies the existing chosen-cover coercivity-to-isometry theorem directly,
bypassing `Calderon.ActualCurrentMainConditionalTransferIntegration`. Checking
the resulting proof exposed `Calderon.ActualReferenceAdjointHalfNativeTaylor`
as the last surviving file with zero reachable declarations. Its only importer
already obtained the prerequisites elsewhere. Removing this file required
rechecking 23 downstream modules.

## What was checked

Lake compiled the affected project sources in an isolated checkout. Across the
trial, 2,926 of the final 3,110 modules were checked from source. The 184 reused
artifacts came from unchanged modules whose transitive project imports were
also unchanged. Fixes reused completed work. Two Lake runs briefly overlapped
during a retry, which duplicated some compilation. Before the final 23-module
check, the previous compiled outputs for those modules and the deleted Taylor
module were moved out of Lake's search path.

The official comparator accepted the reduced solution against the original
challenge on 2026-11-08. The 56-minute run included an independent replay by
Lean's default kernel. The comparator built the standalone challenge and reused
every project module. A separate Lake check with recompilation disabled also
confirmed that all 12,064 default build targets were current.

The challenge, the shared definitions file, the toolchain pin, and the
comparator configuration match the baseline byte for byte. Independent imports
of the challenge, the baseline solution, and the reduced solution produced
identical Lean expressions for the statement of `main`, its ten shared
definitions, and both structure constructors. The check compared definition
bodies wherever the environment supplied a definition. Lean's axiom report for
the reduced theorem lists exactly `propext`, `Classical.choice`, and `Quot.sound`.

[InspectProof.lean](InspectProof.lean) starts at `OAI.AnisotropicCalderon.main`
and traverses `ConstantInfo.getUsedConstantsAsSet` within the three project
namespaces. Every surviving module supplies a reachable declaration. Individual
modules can still contain unused lemmas. The baseline and reduced proofs
share 29,736 reachable qualified names, including generated constants.

Four units in the English proof map
(`U3.3a`, `U3.3b`, `U5.1a`, and `U5.3b`) and one reverse-map entry (`X06`)
cited a removed declaration. None of those five declarations occurred in the
baseline proof of `main`. Only `U3.3a`, the local elliptic Carleman estimate,
loses its sole citation. The [paper-map locators](paper-map-locators.json)
give updated source ranges and dependency flags for all 144 surviving citations
and identify the five names available in the original checkout.

The [verification record](verification.json) gives the full module deletion
list, the changes in reachable declaration names, and the commands and results.

## Reproduce the checks

From this checkout, with the pinned Lean toolchain and dependencies installed,
run the following commands. Lake reuses valid build products.

```sh
lake build
lake env lean Check.lean
lake comparator --config ComparatorChallenges/AnisotropicCalderon.json
```

To inspect the project declarations reachable from the theorem, choose a fresh
output directory and run the following commands in Bash.

```sh
audit_dir=$(mktemp -d)
lake env lean --run docs/pruning/InspectProof.lean OAI.Analysis.AnisotropicCalderon.Main "$audit_dir/signature.txt" "$audit_dir/closure.tsv"
wc -l "$audit_dir/closure.tsv"
cut -f1 "$audit_dir/closure.tsv" | sort -u | wc -l
```

The last two commands should report 29,748 declarations and 3,110 modules,
respectively. The challenge and the solution define `main` under the same name
and must be inspected in separate Lean processes.
