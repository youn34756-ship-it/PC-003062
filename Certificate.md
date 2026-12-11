# The 41-site certificate

The cut keeps flip centers 1 through 39 on sites 0 through 40. The initial state is the Néel product with sites 0, 2, ..., 40 occupied. The observable is the vacancy projection at site 20. The ample time window in the Lean reduction is $[568/128,805/128]$.

## Propagation and local error

The simulation uses an even half-layer, an odd full layer, and an even half-layer. Same-parity gates commute. Consecutive even half-layers are fused before the first sample. Reflection preserves the parity of the sites and is used to sweep from the side closer to the canonical center. In the occupation-phase basis the allowed flip is a real sine-cosine rotation. Alternating rational Taylor sums check both rotation coefficients to within $2^{-31}$.

The matrix-product state stores dyadic entries with denominator $D=2^{31}$. The witness contains 61,964 factor matrices of bond rank at most 14, including shapes and ranks inferred or checked from the current operation. Replaying the witness checks the operands before every multiplication. Squared Euclidean norms of the operand vectors are bounded by $(5D/4)^2$. Cauchy–Schwarz bounds the absolute values of individual dot-product partial sums by $(5D/4)^2<2^{63}$. Products round back to denominator $D$. Each rounding contributes at most $1/(2D)$ per entry, giving an explicit Frobenius allowance.

At each center move or gate, the integer code reconstructs the proposed local factorization and bounds its residual by an integer square root, including rounding allowances. It verifies each canonical tensor against the identity with Frobenius Gram error at most $2^{-17}$. Composing these estimates bounds the unchanged environments by 1.01 in operator norm and by 0.99 from below on their input space. The replay increments the state error budget by the rounded-up environment factor times the checked local costs. Unitarity of the exact gates propagates existing state error without amplification.

## Samples and transfer to the ring

At each of 90 samples $k/48$ for $213\le k\le302$, let $e_k$ denote the total replay error in units of $1/D$ and $q_k$ the floor of the Euclidean norm of the central vacancy slice in the same units. The cut vacancy amplitude is bounded below in the certificate by

$$
\max\!\left(0,\frac{99q_k}{100D}-\frac{e_k}{D}-38k(1/48)^3\right).
$$

The last term is the finite-cut Strang error. Squaring yields a probability bound. The exact integer replay checks a minimum of at least $1/30$. The vacancy expectation is 1-Lipschitz in time, and the grid covers the interval within $1/96$. The difference between the cut and bare-ring expectations is at most $4t^{21}/21!$. After subtracting both allowances the replay checks a bare-ring vacancy probability above $1/100$ throughout the interval.

Lean proves the conditional implication from the grid lower bound to the registered obstruction. Its norm and locality estimates bound the difference between each exact parent and the 41-site cut, and pressure bounds confine the revival time below the norm threshold to the interval covered by the samples. Exact parent revival would force the vacancy expectation back to zero.

Lean also proves that the stored scalar inequalities suffice when the state error and center projection bounds are supplied. The construction of those state witnesses from the complete integer replay remains external to Lean. [Conditional reduction and scalar checks](submission/Solution.lean) · [Integer replay output](certificate/replay_output.txt)

## Provenance

The Python certificate uses the registered PXP definitions and derives the integer update and residual checks in this repository. The Strang inequality in the Lean proof is adapted from Qatlib under Apache 2.0. [Pinned upstream proof](https://github.com/quantum-atlas-ai/qatlib/blob/93adf0b6c772cbd59b1197a7b3b9135548edb82f/Qatlib/Concepts/TrotterFormula/LieStrang/CommutatorProductFormula.lean)
