# Local verification on 13 December 2026

The check used Lean 4.34.1 (release commit `5045d0056413266e57c625dcd7c365b10e377c52`, Windows x86-64) and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). The exact source for [OpenAI's Lean library](https://github.com/openai/math/tree/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/lean) was checked against the Git blob IDs in `upstream-files.txt`.

The local build used the Mathlib binary cache and direct dependency-ordered Lean invocations for all 750 upstream modules and the 12 Lean files in this project. The commands for upstream modules used `lean -j2 -DautoImplicit=false -R <source root> <source file> -o <output file>`. Three transient file-read failures were retried successfully without source changes. The complete local build used this direct route. The Lake configuration was also exercised separately for `TwoTriples` and `OAI.NumberTheory.ABC.Effective.Statement`, with local package paths for the pinned dependencies.

After compilation, the twelve project sources were matched to the tested files with line endings normalized. A fresh Lean process imported the final modules. The [audit script](audit.py) checked the indexed theorem against the problem's two-argument definition of `Full` and the exact existential proof binder. It also checked all 15 transitive axiom lists. The allowed set was `propext`, `Classical.choice` and `Quot.sound`.

## Output of the audit

```text
'OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRadicalBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.NumberTheory.ABC.Effective.log_radical_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos364.three_powerful' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos364.erdos_364.variants.strong' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos936.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos936.erdos_936.variants.two_pow_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos936.erdos_936.variants.two_pow_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos936.erdos_936.variants.factorial_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos936.erdos_936.variants.factorial_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos936.growing_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos936.nearest_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos936.nearest_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoTriples.first' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoTriples.second' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoTriples.question_one' depends on axioms: [propext, Classical.choice, Quot.sound]
Checked 15 declarations.
```
