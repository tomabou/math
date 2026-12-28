# Checking the formalization

Use a shell in the directory containing [lean-toolchain](../lean-toolchain). The project uses Lean 4.28.0, Mathlib v4.28.0 and the revisions in [lake-manifest.json](../lake-manifest.json). A first build needs access to those dependencies. Keep the manifest in place.

## Standard check

~~~sh
lake exe cache get
bash scripts/verify.sh
~~~

The [script](../scripts/verify.sh) builds the library and the additional Mathlib dependencies for the checks. It then invokes Lean directly with warnings treated as errors on the root theorem, Audit and Witness. The expected report for the root is

~~~text
'WeightedEdmonds.strong_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The two supplementary files import the main development. Neither is needed by the main declaration.

## Clean project compilation and replay

~~~sh
bash scripts/verify.sh --replay
~~~

The additional [Python check](../recheck.py) requires Python 3.9 or later. It checks [SHA256SUMS](../SHA256SUMS), checks that all 120 project modules belong to the root import closure, and compiles them into a temporary directory with prior project builds excluded. It retains externally built dependencies. It treats warnings as errors, checks the root axiom list and invokes Lean's kernel replay tool. To run that phase alone with one compiler process, use

~~~sh
lake env python3 recheck.py --replay -j 1
~~~

The expected final line is `Verified WeightedEdmonds.strong_degree in 120 modules.` The digest list covers the Lean files, Lake configuration, toolchain and Python checker. It does not authenticate the manuscript or repository documentation.

## Evidence for this version

The 120 main source files are byte-identical to the development checked by a clean project compilation and kernel replay. An additional fresh replay included imports. In the publication layout, the standard check reused local builds of the pinned dependencies and proof modules, then rechecked the root and both supplementary files directly. No compiled modules are distributed.

The formal claim is about the specified high-level instruction semantics. It does not bound wall-clock time, prove every sentence in the paper, or establish priority over other work.
