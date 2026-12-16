# longtails

Read these instructions before working in this repository. They record the user's
project preferences; newer explicit user requests take precedence.

## File layout and style

- Use UpperCamelCase for Lean module filenames and new module directories
  (for example, `GdConvex.lean`). Reuse existing directory paths in the current
  layout.
- Put algorithm definitions in `LongTails/Algorithms/` and proof derivations in
  `LongTails/Proofs/`. Do not create separate method folders with different casing.
- Reuse shared assumptions in `LongTails/Setups/` and existing lemmas instead of
  duplicating them.
- Setups must not import `LongTails.Algorithms` or `LongTails.Proofs`. Put method
  definitions required by a setup's algorithm restrictions in that setup.
- Match each setup namespace to its module path, for example
  `LongTails.Setups.GeneralizedSmoothAndConvex`. Public result statements
  must name that setup's `spec` explicitly and import its module directly.
- Group related supporting lemmas into cohesive proof modules instead of creating
  a separate Lean file for each helper or small proof step.
- Put public theorem exports in `LongTails/Theorems/` so the audit discovers them.
- Keep public declaration names distinct across modules so `LongTails.lean` can
  import the whole library. This file is generated and ignored by Git.
  `./build.sh` and `./lint.sh` regenerate it automatically with
  `lake exe mk_all --lib LongTails`; do not commit it.
- Each file in `LongTails/Theorems/` must contain exactly one main theorem:
  `result : Convergence spec budget` for an upper bound,
  `result : NonConvergence spec budget` for a lower bound, or
  `result : OnlineConvergence spec bound` for an online guarantee, or
  `result : DistributedTemplate.TimedConvergence spec budget` for a distributed
  elapsed-time upper bound. Put distinct mathematical cases in
  separate files. Proof modules use lemmas for supporting results; do not add redundant public convergence/rate
  wrappers or drop a mathematical case merely to reduce the theorem count.
- A contribution may contain one main result or a paired upper and lower bound
  for the same research question, in separate files under `Theorems/`. Review and
  audit both theorems and budgets. State any differences in setups, parameter
  ranges, oracle models, or accuracy criteria before claiming matching bounds.
- Lower bounds use `LongTails/TemplateLowerBound.lean` and stay in `Theorems/`;
  use a descriptive filename such as `<Name>LowerBound.lean`. Put hard-instance
  constructions in `Proofs/`. Prove failure for every valid parameter choice and
  every allowed algorithm at every call budget `b` satisfying `∀ i, b i < budget p i`.
  A threshold of 1 includes zero calls. A threshold of 0 admits no call count
  for that oracle. The hard instance may depend on `b`.
  State necessary parameter and dimension restrictions
  in `valid`. The hard instance may depend on the algorithm but not its realized
  seed. Do not replace `NonConvergence` by `¬ Convergence`, which need not
  establish hardness at every valid parameter choice. Check that the claimed
  parameter regime is nonempty.
- Do not add explanatory comments or docstrings to Lean files unless requested.
- Do not add README files or extra documentation unless requested. This
  `AGENTS.md` is explicitly requested repository guidance.

## Mathematical correctness and verification

- State the algorithm variant, hypotheses, accuracy criterion, and iteration
  budget precisely. Clarify an ambiguous algorithm variant before implementing it.
- Preserve the requested algorithm family when improving a rate. Use the strongest
  applicable published analysis as the starting point, and distinguish limitations
  of the current proof from lower bounds on the algorithm or problem class.
  Exploration may discover a different proof or algorithm; keep any new algorithm
  within the requested scope.
- Put oracle assumptions in `LongTails/Setups/`. State the exact error or moment
  conditions of the model, with the necessary measurability and integrability
  conditions. For unbiased stochastic gradients with bounded variance, state
  `∫ ω, oracle x ω ∂p = gradient f x` and
  `∫ ω, ‖oracle x ω - gradient f x‖^2 ∂p ≤ σ^2`, using mathlib's
  `IsProbabilityMeasure p`. Do not impose unbiasedness or bounded variance on
  models that do not assume them. Require stochastic oracles to be jointly
  measurable in their point and random-sample arguments.
- Make public theorem statements readable and explicit: give concrete parameter
  formulas once, using local names such as `η` for the step size, `Δ` for the
  initial objective gap, and `K` for the iteration count. Reuse those names
  instead of repeating long expressions. Do not leave tuning choices unspecified.
- Derive explicit formulas for all tuning parameters and budgets from the proved
  convergence bound. Give each budget explicitly in the setup parameters.
  Prefer one readable budget formula to a collection of tuning cases when it
  preserves the rate. Keep supporting algebra in proof modules.
- In `LongTails/Theorems/`, put the full formula inside the public `budget` body.
  Keep simple budgets on one line. When a derived quantity makes the bound
  easier to read or needs an implicit definition, define it with a local `let`.
  Give fields short names directly in `Params` (e.g., `p.h i` for worker computation time).
  Avoid `abbrev` aliases for long field names.
  Keep budget bindings short too (e.g., `I` for the weighted sum).
  Order these bindings by dependency and end with the budget expression.
  Keep readable sums, products, and maxima inline even when they recur.
  Prefer compact, readable formulas among bounds equivalent up to universal
  constant factors throughout the stated parameter range. Simplify nested
  fractions, products, and rounding; looser universal constants are acceptable
  when they make the formula clearer. Do not worsen asymptotic dependence on
  any parameter for readability, even by a logarithmic factor, or hide such a
  loss in soft-O notation. For lower bounds, prove failure strictly below the stated
  threshold. Increasing it requires a proof. Connect the bound to execution, retaining
  all oracle calls and required terms. Keep the supporting algebra in proof modules.
- Exception to the closed-form presentation requirement: when no simple closed
  form preserves the rate, use a clearly defined implicit or recursive budget
  and explain why it is needed.
- Seek the strongest rate justified by the exact setup, and check the primary
  literature before choosing a target rate. Compare assumptions, algorithm
  variants, accuracy criteria, and oracle costs; do not transfer a rate that
  requires stronger assumptions. Distinguish a proved upper bound from a known
  optimal rate, and state any unresolved optimality gap honestly.
- Count every oracle call used by the algorithm, including batching and skipped
  Markov transitions. Connect the stated budget to the actual execution, and
  retain all necessary noise, initialization, and mixing terms.
- Define algorithm outputs in `LongTails/Algorithms/` and name the output in the
  theorem statement so the accuracy claim is directly readable.
- Make the probability measure and stochastic accuracy criterion explicit.
  State expected accuracy using integrals, for example
  `(∫ ω, f (output ω) - f xstar ∂P) ≤ ε`; use explicit probability bounds or
  almost-sure statements for high-probability or almost-sure guarantees.
  Do not use `letI : MeasureSpace ...` to select a hidden distribution for `𝔼`,
  or introduce custom expectation helpers such as `expected` or `sampleMean`.
- State the sampling dependence assumed by the model. For IID sampling, take
  an abstract probability measure `P` and sample variables `ξ`, with
  `h_samples : LongTails.Setups.StochasticGeneralizedSmoothAndConvex.IID ξ p P`. Reuse the IID
  structure in `LongTails/Setups/StochasticGeneralizedSmoothAndConvex.lean` to bundle
  measurability, `ProbabilityTheory.iIndepFun ξ P`, and marginal laws
  `P.map (ξ k) = p`. Derive any product-measure representation internally from
  independence; do not prescribe `P` as a product measure. For Markov or other
  dependent sampling, state the appropriate dependence assumptions instead of IID.
- Use `OracleTemplate.execute` from `LongTails/Template.lean` for oracle-call
  bounds and `DistributedTemplate.execute` from
  `LongTails/TemplateDistributed.lean` for elapsed-time bounds.
- Distributed results use `DistributedTemplate.Setup` and a public
  `budget : Params → DistributedTemplate.Time`, where `Time = NNReal`.
  State the worker topology, computation times, communication latency and
  per-bit costs, concurrency restrictions, and sampling dependence in the setup.
  Use the template's event-driven algorithm and computation/communication
  oracles. Prove almost-sure `FiniteEvents` at every deadline up to the
  budget, and success of the actual execution under `DistributedTemplate.law`.
  A bound on idealized rounds alone is insufficient. Compare elapsed time only
  under matching network and oracle models; do not present it as a query count.
  `TimedConvergence` is an upper bound; no distributed lower-bound template is
  currently provided.
- Express minimizer-based accuracy relative to `xstar`, using the setup's
  minimizer assumption. State clearly whether the result
  concerns a last iterate, an average across iterations, or some iterate.
- Keep any finite-sample-space restriction explicit; do not imply that a proof
  covers general probability spaces merely because the oracle assumption does.
- Derive descent, estimator-error, and convergence bounds from the algorithm and
  mathematical assumptions; do not assume the result being proved.
- No `sorry`, `admit`, or added axioms. Keep noise and initialization terms when
  the proof requires them; do not claim a stronger complexity bound than proved.
- Use the pinned `lean-toolchain` and `lake-manifest.json`.
- After changing Python code, run `ruff check .` and `ruff format --check .`
  using the Ruff version documented in `REQUIREMENTS.md`. Fix all reported
  issues before finishing; use `ruff format` on changed files as needed.
- After changing Lean declarations or imports, run `./build.sh` and `./lint.sh`.
  Both must pass before submitting a PR. For new results, run
  `python3 run_comparator.py <TheoremName>.lean` for each new theorem to audit its
  convergence result and budget, allowing only `propext`, `Classical.choice`,
  and `Quot.sound`. When modifying existing results or shared assumptions, audit
  the affected existing theorems as well. Nightly verification runs the full audit.
  The default build command only builds; it does not run the audit.
- For comment-only or documentation changes, inspect the diff and run
  `git diff --check`; do not repeat unrelated proof builds.
