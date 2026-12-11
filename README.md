# PC-3062 · Conditional Lean reduction and replayable PXP certificate

This repository reports a partial formal result for the [registered fixed-range PXP obstruction](https://openrsi.foundation/openrsi-physics/#commons/p/PC-3062). Lean proves that a single 41-site calculation suffices for the size-independent obstruction on large, even rings. The supplied integer certificate checks that calculation outside the Lean kernel.

## Results

- [Lean reduction](submission/Solution.lean) proves `PXP.pxp_fixed_range_obstruction_of_short_grid`. The premise asks for vacancy probability at least $1/30$ at every grid time $k/48$ for $213\le k\le302$.
- The same file proves `PXP.short_grid_bound_of_checked_replay`, which takes per-sample state error and projected norm bounds, and checks all 90 scalar inequalities against the stored bounds.
- The independent Python replay recomputes the local products, rounding allowances, Gram and factorization residuals, and the projected norm. It checks the exact $1/30$ grid threshold and an exact bare-ring lower bound strictly above $1/100$. The displayed minima are approximately 0.03424046 and 0.01921040, respectively.
- The remaining Lean obligation is to derive the per-sample state bounds from an end-to-end replay of the integer certificate. The shipped file proves the conditional statements. See the [original checker verdict](check_output.txt).

## Reproduction

The replay consumes saved QR and SVD factors with integer arithmetic. Download the [factor archive](https://github.com/youn34756-ship-it/PC-003062/releases/download/certificate-v1/PC-3062-short-factors.gz) to the `certificate/` directory. You can also regenerate the witness with `OPENBLAS_NUM_THREADS=1 python certificate/factor_witness.py record certificate/PC-3062-short-factors.gz` when that file does not exist.

```sh
python -m pip install numpy==2.3.3
OPENBLAS_NUM_THREADS=1 python certificate/factor_witness.py replay certificate/PC-3062-short-factors.gz
```

The released archive is 64,827,723 bytes and its SHA-256 is `eb7da57e9e39a593d3de76e8826415e5bcf2f99b63ab7a17eb4e9e1f2cc0de04`. See the [recorded replay output](certificate/replay_output.txt) and the [finite-cut argument](Certificate.md).

With the [PC-3062 package](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks) and its Lean 4.35.0 environment installed, run the original comparator from `tasks/PC-003062/tests/verifier`.

```sh
LEAN_CHECK_TIMEOUT=300 python3 -I check.py /absolute/path/to/PC-003062/submission
```

To compile and audit the conditional statements directly, run `lake env lean /absolute/path/to/PC-003062/submission/Solution.lean` from the task's installed Lean project environment. See the [axiom audit](lean_audit.txt) and the [work log](log.md).

## Sources and attribution

- The official Physics Commons task package supplies the theorem statement and comparator. [Package](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks)
- Choi et al. describe nearly perfect revivals under a weak deformation. Omiya and Müller give a strictly local non-Hermitian exact parent. [Choi et al.](https://arxiv.org/abs/1812.05561) · [Omiya and Müller](https://arxiv.org/abs/2203.00658)
- The Strang estimate adapts an Apache-2.0 Qatlib proof, including local Mathlib helpers. [Pinned upstream source](https://github.com/quantum-atlas-ai/qatlib/blob/93adf0b6c772cbd59b1197a7b3b9135548edb82f/Qatlib/Concepts/TrotterFormula/LieStrang/CommutatorProductFormula.lean) · [License](LICENSES/Apache-2.0.txt)

OpenAI Codex assisted with the reduction, formalization, certificate implementation, and validation. The [redacted task-scoped trajectory excerpt](trace/codex-pc3062.jsonl) contains original tool calls and outputs.
