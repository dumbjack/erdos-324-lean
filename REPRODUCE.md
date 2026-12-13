# Reproduction and scope

Lean 4.34.1 (upstream toolchain file verified), upstream openai/math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. The upstream Lake file pins its direct dependencies and applies compatibility patches. The build script uses a fresh disposable upstream checkout, adds the local modules to a targeted Lake library, runs the upstream dependency setup, checks the Mathlib revision, fetches Mathlib caches, builds local sources with their upstream dependencies, and runs the target axiom audit. It does not claim a clean source build of Mathlib itself or an independent kernel replay.

```sh
git clone https://github.com/dumbjack/erdos-324-lean.git
cd erdos-324-lean
git clone https://github.com/openai/math.git upstream
git -C upstream checkout --detach 0a7d702ba75db81ba09de7600adeefcd637588c1
# Install elan first.
bash scripts/build.sh "$PWD/upstream"
```

Use a new checkout for each run; the script intentionally refuses to overwrite existing local modules. Historical R20 build logs report exit zero and standard axioms only, but were produced in a recovered environment. New CI must be judged by its own output; a passing run will not by itself establish independent kernel verification or award acceptance.

Target: JSP000270.Round20.erdos324, with companion JSP000270.Round20.erdos324_target in R20/FinalUnconditional.lean. Supplemental R21–R23 modules are not required by this target and are not included in this build.
