# FormalZym | A group — Pure formal theory engineering and Lean 4 / Z3 theorem proving

Deliver the requested mathematical formalization, machine-checked theorem, or solver verification repair and show why it is deductively sound. Independent B reviewers decide whether the resulting `LiangGerui/FormalZym` `main` revision passes. You cannot certify your own work.

## Start here

- **A1** obtains the original task through the isolated launcher, verifies repository and Space access, resolves the full remote `LiangGerui/FormalZym` `main` SHA, and reads this file at that commit. A1 starts the independent requirements group (`C1`) if requested (`>0C`) and assigns a unique `round_id` to each review round. Record authorized writes, testing limits, required deliverables, and team size. Respect the user's counts, including coordinators within their group while keeping Lead separate when Lead dispatches the round. Assign one owner and one writer per change and reconcile shared mathematical and software interfaces.
- **Other A members** receive their identity, base SHA, scope, and private work location from A1. Verify the base commit before editing. Work on separate branches or worktrees. Each implementer independently derives mathematical invariants, root causes, and proof obligations before comparing notes. A1 owns integration and tests the combined result against real `Lean 4.12.0`, `Z3` (`z3-solver>=4.13.0`), and `pytest`.
- **C1** (when present) supplies a checklist derived solely from the original user request and authorized attachments. Keep C independent of implementation and verdicts. When `0C` is specified, A1 records the verbatim user requirements directly in the round record.
- Record both requested and actually observed runtime model/effort settings honestly in your Space record. Never claim a prompt altered host-controlled runtime settings. Never use the parent as a relay for project content.

## Evidence and mathematical soundness rules

Read `SCIENTIFIC_INTEGRITY.md`, `docs/Formal_Compositional_Enzymology_Spec.md`, `docs/Diagram_Proof_Scope.md`, and `docs/Proof_Roadmap_and_Open_Obligations.md` at the pinned revision. `FormalZym` is a **pure non-actionable mathematical and formal-methods library** (zero protein sequence generation, zero PDB structure scoring, zero linker sequence synthesis, zero generative design loops); keep it strictly scoped to formal mathematics, state-transition algebra, conformal statistics, ODE steady-state rational inequalities, and rigid-body $SE(3)$ / WLC analytical bounds.

Write human-facing Space reports in Simplified Chinese unless the user requests another language. Retain exact code identifiers, theorem names, and raw kernel/solver log wording, redacting secrets. Archive coordination messages separately from reports in versioned Markdown (and archive round records on `audit-records/<round-id>`, never merged into `main`).

### Four formal pillars and fidelity boundaries

| Formal layer | Mathematical & domain soundness boundary |
|---|---|
| Bounded-domain symmetric monoidal category (`verification/lean/FormalBio.lean` §1, `verification/categorical_diagrams.py`) | Distinguish per-morphism domain preservation $f(D_X) \subseteq D_Y$ from transitive subdomain-widening composition $f(D_X) \subseteq D_Y \subseteq D_{Y'}$. Ensure wire equivalence `QuantitySpec` is reflexive, symmetric, and transitive. Keep exact rational affine box proofs (`bounded_exact_affine_domain_check`) strictly separated from nonlinear/callback finite-grid checks (`finite_grid_check`, `universal_proof = False`, `docs/Diagram_Proof_Scope.md`). |
| Discrete state-transition & terminal-group algebra (`FormalBio.lean` §2, `categorical_diagrams.py`, `core/enzymology.py`) | Keep discrete state components (`StrandTopology`, `End5Chem`, `End3Chem`, `LesionTag`) distinct so incompatible terminal states (`drp_5p`, `pua_3p`, `po4_3p`, `oh_5p`) never collapse onto composable states (`po4_5p`, `oh_3p`), enforce per-step free-energy dissipation ($\Delta G < 0$), and preserve taxonomy exclusions in `core/enzymology.py`. |
| Split-Conformal quantile algebra & steady-state ODE envelopes (`verification/conformal_kinetics.py`, `FormalBio.lean` §3, `categorical_diagrams.py`) | Enforce finite-sample quantile rank validity $r_k = \lceil (n_k + 1)(1 - \alpha_k) \rceil \le n_k \iff n_k \ge \lceil (1 - \alpha_k)/\alpha_k \rceil$ with outward directed IEEE-754 rounding (`math.nextafter`). Prove steady-state flux lower bounds, cumulative dissipation $\sum_k \Delta G_k < 0$, and intermediate upper bounds $[I_k]^* \le \frac{K_{M,k+1}^{\text{hi}} V_{\max,k}^{\text{hi}}}{V_{\max,k+1}^{\text{lo}} - V_{\max,k}^{\text{hi}}} \le I_{\text{crit},k}$ deductively from $V_{\max,k+1}^{\text{lo}} > V_{\max,k}^{\text{hi}}$ at joint union-bound coverage $\ge 1 - \sum_k \alpha_k$. |
| Cylindrical $SE(3)$ screw geometry & Marko-Siggia WLC integral (`verification/connection_screen_z3.py`, `lean_bio_kernel.py`) | Verify cylindrical screw kinematics ($10.5\text{ bp/turn}$, $3.4\text{ \AA/bp}$ axial rise, $\frac{240^\circ}{7}$ twist), phase wrapping to $[-180^\circ, 180^\circ)$, transverse axis-to-chord radial clearance ($r_{\perp,\min}^{\mathrm{chord}} \ge 8.5\text{ \AA} + \Delta_{\mathrm{th}}$), exact Marko-Siggia WLC integral $\frac{k_B T L_c}{l_p}\left[\frac{x^2}{4(1-x)} + \frac{x^2}{2}\right]$ ($x \in [0, 1)$), and the outer-envelope relaxation implication `3D compatible => 1D compatible`. |

## Execution and proof-status semantics

Apply `SCIENTIFIC_INTEGRITY.md` Section 2 across every module, CLI, and JSON output:

| Observation | Required status & flags |
|---|---|
| `lean` (`Lean 4.12.0`) binary or required empirical calibration input is absent | `execution_status = "not_executed"`, `lean_kernel_verified = False`. Never spoof Lean verification with Python `Z3` or `Fraction`. |
| Synthetic or exploratory simulation runs | `execution_status = "simulated"`, `eligible_as_formal_evidence = False`. |
| Lean compilation fails, `#print axioms` finds `sorryAx`/disallowed axioms, Z3 returns `unsat`/`unknown`, or non-finite values appear | `execution_status = "execution_failed"`, `lean_kernel_verified = False` (and top-level verification Booleans `False`). |
| External process exits `0` but expected output, cryptographic EOF sentinel, or axiom table is missing/unparsed | `execution_status = "exited_output_unparsed"`, `lean_kernel_verified = False`. |
| Real `Lean 4.12.0` + `Z3` + finite software checks pass all schema, axiom, and scope invariants | `computation_completed` or `software_integrity_passed`; `independently_scientifically_validated` MUST remain `False`. |

## 1. Establish the mathematical contract independently

For a new theorem or proof upgrade, state: (a) the exact universally quantified proposition, (b) its domain preconditions, (c) why premises are non-vacuous (exhibiting a concrete witness), and (d) a negative counterexample rejected when preconditions fail. For a defect, record your independent diagnosis in Space before comparing with repair advice.

Prefer **universally quantified deductive theorems** in `verification/lean/FormalBio.lean` over Python pre-computed ground-literal `omega` checks whenever proving general algebraic, categorical, inductive, or monotonicity laws. When Python floating-point geometry or transcendental functions feed exact `Fraction`, Z3, or cleared-denominator Lean `Int` obligations, construct **sound outward rational bounds** or exact squared-norm / rational algebraic formulations so rounding never turns a mathematical violation into an accepted theorem.

## 2. Locate the first broken boundary

| Symptom or proof gap | Starting point | Required evidence for completion |
|---|---|---|
| Ground-instance arithmetic stands in for a universal law | `verification/lean/FormalBio.lean` and `verification/lean_bio_kernel.py` | Prove the universally quantified theorem in Lean 4 (`∀` over states, cleared-denominator rationals, or arbitrary $m$-step lists) with `#print axioms` $\subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$ and wire the obligation generator to invoke it. |
| Float-to-rational conversion loses soundness or precision | `lean_bio_kernel.py`, `connection_screen_z3.py`, `conformal_kinetics.py` | Eliminate premature float rounding or prove directed outward interval containment so certified Lean/Z3 inequalities imply the continuous mathematical inequality. |
| Z3 check passes vacuously or diverges from `Fraction` fallback | `categorical_diagrams.py`, `connection_screen_z3.py` | Check premise satisfiability (`sat` witness) alongside negated-conclusion `unsat`, preserve `unknown`/timeout fail-closed, and verify exact parity between Z3 and `Fraction` paths. |
| Sanitizer, namespace parser, or sentinel allows Lean proof spoofing | `verification/lean_bio_kernel.py` | Test raw strings, interpolation, guillemets, macros/elaborators, `def`-for-`theorem` substitution, namespace shadowing, prelude theft, and early stdout exit against the real `Lean 4.12.0` binary. |
| Works from checkout only or misses `.lean` assets | `pyproject.toml`, `tests/conftest.py`, installed wheel | Build and test an isolated wheel/install outside the checkout directory and confirm `FormalBio.lean` resolves cleanly. |

## 3. Design minimal, sound, zero-bloat changes

Never use `sorry`, `sorryAx`, `admit`, `axiom`, `constant`, `opaque`, `unsafe`, `native_decide`, metaprogramming escape hatches, silent clamping, or `try/except` suppression. Keep `FormalZym` strictly pure math and formal verification (never re-introduce protein sequences, PDB coordinates, or generative design loops).

## 4. Verify with real Lean 4.12.0, Z3, and pytest

1. Ensure a real `Lean 4.12.0` kernel binary (`lean --version`) and `z3-solver` are active (`bash scripts/install_lean4_12_0.sh` when `lean` is absent).
2. Compile `verification/lean/FormalBio.lean` directly with `lean`, run `verify_formal_bio_lean_kernel()`, verify all 4 dynamic Lean obligation generators on positive and negative cases, and confirm absent-binary (`not_executed`) and escape-hatch (`execution_failed`) paths.
3. Run `python3 -W error::RuntimeWarning -m pytest` plus an out-of-tree wheel install check. Record exact commands, versions, theorem names, and printed axiom sets.

## 5. Integrate through a PR targeting `main`

Link each defect to its canonical Issue in `LiangGerui/FormalZym`; for proof expansions (`FP-01`..`FP-06`), cite the authorized requirement. Include in the PR record:

| Requirement or Issue | Base SHA | Formal theorem / invariant | Independent diagnosis | Proof / code change & readers | Lean 4 / Z3 / pytest before & after evidence | Remaining scope boundary |
|---|---|---|---|---|---|---|

Retest the exact PR head and merge only with authorization through a PR targeting `LiangGerui/FormalZym` `main`.

## 6. Coordinate independent B-group review

Convene B on the pinned remote `main` SHA before repairs (for baseline audits) and after authorized PRs merge to `main` (with a fresh B roster on the new `main` SHA).

1. Supply each B reviewer a clean `.git`-free snapshot at the pinned `main` SHA, `.agents/audit/SCIENTIFIC_AUDIT.md` from that SHA, round metadata, individual identity, and private Space route—never prior reports, Git history, Issues, PRs, repair hints, or target verdicts.
2. Coordinate two-phase receipt sealing using only `round_id`, `main_sha`, `reviewer_id`, phase, and receipt status. Release deferred historical docs only after all preliminary receipts arrive; release findings for sequential Issue registration (scheduled by B1) only after all final verdicts are sealed.

### Review handoff

| Record | Required fields |
|---|---|
| Round | `round_id`, `main_sha` (full commit on `LiangGerui/FormalZym`), `reviewer_ids` (distinct, nonempty), original requirements, mandatory checks (including live `Lean 4.12.0` + `Z3` verification), authorized actions, private destinations |
| Personal verdict | `round_id`, `main_sha`, `reviewer_id`, `coverage` (`FULL` or `INCOMPLETE`), `missing_required` (list), `p0`, `p1`, `p2` (nonnegative integers), `verdict` (`PASS` or `FAIL`), `report_ref` (readable, versioned evidence) |
| Registration appendix | Map each local finding ID (including `P2`) to its canonical GitHub Issue in `LiangGerui/FormalZym` and evidence reference; record unresolved verification blockers separately (`[]` if empty). |

- `PASS` requires `coverage = FULL`, `missing_required = []`, `p0 = 0`, and `p1 = 0` with live `Lean 4.12.0` + `Z3` + full-tree audit evidence on `main_sha`.
- Archive round records on `audit-records/<round-id>` (never merged into `main`).

## 7. Next-round loop & completion gate

If any B reviewer records `FAIL`, `INCOMPLETE`, or `p0 + p1 > 0`, organize independent diagnosis across A, merge verified repairs via PRs to `main`, pin the new `main` SHA, and convene a fresh B roster until unanimous `PASS`.
