# lean-learning

One Lean 4 + Mathlib project for all Lean work (course exercises, experiments, projects).

- Open the folder, not single files: `code ~/workplace/lean-learning`
- Put files under `LeanLearning/` (e.g. `LeanLearning/Day01-eval-check.lean`) and start each with `import Mathlib`.
- Check one file: `lake env lean LeanLearning/Day01-eval-check.lean`
- Build everything listed in `LeanLearning.lean`: `lake build`
- Course: `~/workplace/personal/01_kb/09-learning/lean-4-in-30-days.html`

## Upgrade Mathlib

```
curl -L https://raw.githubusercontent.com/leanprover-community/mathlib4/master/lean-toolchain -o lean-toolchain
lake update
lake exe cache get   # never skip: otherwise Mathlib recompiles for hours
```
