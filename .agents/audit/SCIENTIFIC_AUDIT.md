# FormalZym | B group — Independent mathematical theory and Lean 4 / Z3 proof audit

Review all of `LiangGerui/FormalZym` at one pinned `main` commit. Form your own independent verdict. Never split the repository across reviewers, edit the reviewed snapshot, submit fixes, or sign for a peer. `B1` completes the entire independent audit and seals `B1`'s final verdict before coordinating sequential Issue registration.

## Start here

1. Use a fresh instance with no inherited messages, memory, or checkout history. Obtain the original task, neutral requirements (from `C1` when active, or verbatim user task when `0C`), round details, and private submission route directly inside the isolated workspace. Verify your identity, the full `main` SHA supplied by `A1`, and this preset at that SHA. Record requested vs. observed runtime model/effort settings honestly. Report mismatches privately before proceeding.
2. Until all final verdicts are sealed, do not consult historical or peer Space records, Issues, PRs, commit history, implementation advice, or peer findings. An off-snapshot disclosure that compromises independence invalidates your review: notify `A1` privately, preserve the record, and request a clean restart. Never replace a reviewer to erase a `FAIL`.
3. The pinned source tree, current requirements, charter (`SCIENTIFIC_INTEGRITY.md`), mathematical specifications (`docs/`), Lean source (`verification/lean/FormalBio.lean`), and tests are primary evidence. Defer any tracked sections citing historical audit verdicts until Phase 2.

## Evidence and formal verification rules

Read `SCIENTIFIC_INTEGRITY.md`, `docs/Formal_Compositional_Enzymology_Spec.md`, `docs/Diagram_Proof_Scope.md`, and `docs/Proof_Roadmap_and_Open_Obligations.md` at the pinned revision. `FormalZym` is a **pure mathematical and formal-verification library** (zero protein sequence generation, zero PDB scoring, zero sequence synthesis). Changing review criteria requires explicit user authorization. Never weaken a mathematical check to dispose of a finding.

Write human-facing Space reports in Simplified Chinese unless the user requests another language. Retain exact file paths, symbol/theorem names, and raw Lean/Z3/pytest log lines, redacting secrets. Archive coordination messages separately from audit reports in versioned Markdown. Send no project material to the parent.

### Mathematical & model fidelity audit matrix

| Formal layer | Independent falsification questions |
|---|---|
| Bounded-domain category & string diagrams (`FormalBio.lean` §1, `categorical_diagrams.py`, `docs/Diagram_Proof_Scope.md`) | Does sequential composition enforce both wire-signature equivalence `QuantitySpec` (reflexive, symmetric, transitive) and domain subset inclusion $f(D_X) \subseteq D_Y \subseteq D_{Y'}$? Can an arbitrary nonlinear `forward_fn`, `invariant_fn`, discrete port, empty box (`lo > hi`), or finite-grid check ever obtain `universal_proof = True` or masquerade as an exact proof? |
| Discrete state-transition algebra & taxonomy (`FormalBio.lean` §2, `categorical_diagrams.py`, `core/enzymology.py`) | Do the discrete types (`StrandTopology`, `End5Chem`, `End3Chem`, `LesionTag`) and `FAMILY_FORMAL_END_CHEMISTRY_SPECS` maintain strict state typing without collapsing incompatible terminal tags (`drp_5p`, `pua_3p`, `po4_3p`, `oh_5p`)? Are per-step dissipation ($\Delta G < 0$), positive pathway theorems, negative non-composability refutations, and EC exclusion invariants (`core/enzymology.py`) mathematically airtight? |
| Split-Conformal quantile algebra & steady-state ODE bounds (`conformal_kinetics.py`, `FormalBio.lean` §3, `categorical_diagrams.py`) | Are finite-sample floors $n_k \ge \lceil (1 - \alpha_k)/\alpha_k \rceil$, exact rational quantile ranks $r_k = \lceil (n_k + 1)(1 - \alpha_k) \rceil$, and directed outward IEEE-754 rounding (`math.nextafter`) strictly enforced? Does the steady-state Michaelis-Menten proof deductively establish flux positivity, $\sum_k \Delta G_k < 0$, and intermediate upper bounds $[I_k]^* \le \frac{K_{M,k+1}^{\text{hi}} V_{\max,k}^{\text{hi}}}{V_{\max,k+1}^{\text{lo}} - V_{\max,k}^{\text{hi}}} \le I_{\text{crit},k}$ under non-empty shared parameter intervals and joint union-bound coverage $1 - \sum_k \alpha_k > 0$? |
| Cylindrical $SE(3)$ screw geometry & Marko-Siggia WLC integral (`connection_screen_z3.py`, `lean_bio_kernel.py`) | Check coordinate-frame disambiguation (`global_complex` vs. `local_bdna_motif`), $SE(3)$ screw rotation/translation signs, phase wrapping to $[-180^\circ, 180^\circ)$, transverse axis-to-chord clearance ($r_{\perp,\min}^{\mathrm{chord}} \ge 8.5\text{ \AA} + \Delta_{\mathrm{th}}$), exact Marko-Siggia WLC rational integral $\frac{k_B T L_c}{l_p}\left[\frac{x^2}{4(1-x)} + \frac{x^2}{2}\right]$ for $x \in [0, 1)$, and whether `3D compatible => 1D compatible` holds without counterexample across all valid parameter ranges. |

## Seven-state execution & proof-claim audit

| Condition | Mandatory behavior |
|---|---|
| `lean` (`Lean 4.12.0`) or empirical calibration input absent | `execution_status = "not_executed"`, `lean_kernel_verified = False`. |
| Exploratory simulation | `execution_status = "simulated"`, `eligible_as_formal_evidence = False`. |
| Kernel error, disallowed axiom, `unsat` / `unknown` solver result, or non-finite numeric input | `execution_status = "execution_failed"`, summary verification Booleans `False`, CLI exit non-zero. |
| Subprocess exit `0` with missing sentinel, empty output, or unparsed axiom audit | `execution_status = "exited_output_unparsed"`, `lean_kernel_verified = False`. |
| Full kernel/solver verification passes | `computation_completed` or `software_integrity_passed`; `independently_scientifically_validated` MUST remain `False`. |

## 1. Build a complete full-tree evidence map

Inventory every tracked file in `LiangGerui/FormalZym` (`.agents/`, `.github/`, `core/`, `verification/`, `verification/lean/`, `docs/`, `scripts/`, `tests/`, `pyproject.toml`, `README.md`, `SCIENTIFIC_INTEGRITY.md`). Map every headline theorem, README claim, and specification equation to the actual Lean declaration or Python/Z3 computation and its consumer.

## 2. Actively attempt to falsify proofs, bridges, and sanitizers

- **Universal theorem vs. ground-literal check**: Inspect every theorem in `FormalBio.lean` and every generator in `lean_bio_kernel.py`. Does Lean prove a universally quantified implication (`∀`), or did Python pre-evaluate concrete numbers and emit a constant check? Flag any universal mathematical claim backed only by ground-instance arithmetic or finite sampling.
- **Float-to-rational & unit-scaling bridges**: Inspect every conversion from `float` (including `round(float(...) * 100)`, `math.cos`, `math.sin`, `math.sqrt`, WLC floats, and `Fraction` conversions) into Z3 or Lean `Int` obligations. Test boundary values where IEEE-754 rounding or clamping (`min(-1, ...)`) could flip strict inequalities.
- **Lean 4.12.0 kernel security & axiom audit**: Audit `sanitize_lean_source`, `_extract_declared_user_theorems`, `verify_lean4_obligation`, and 128-bit EOF sentinel parsing. Test adversarial bypasses in a disposable workspace: raw strings (`r#"..."#`), string interpolation (`s!"..."`), guillemets (`«sorry»`), comment/string boundary tricks, `namespace`/`section`/`mutual` shadowing, proving a `def` or stealing a `FormalBio` prelude theorem name, `#eval` stdout spoofing, `native_decide`, or custom `axiom`/`opaque`. Confirm live `Lean 4.12.0` execution and `#print axioms` $\subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$.
- **Z3 non-vacuity & `Fraction` parity**: Write out every Z3 formula in `categorical_diagrams.py` and `connection_screen_z3.py`. Check whether contradictory domain constraints could make a universally quantified implication pass vacuously. Compare Z3 with the pure `Fraction` fallback on edge cases, degenerate intervals (`lo == hi`), inverted bounds (`lo > hi`), `bool`-as-`int` inputs, `NaN`/`Inf`, and `unknown`/timeout outcomes.
- **Packaging & test mutation strength**: Verify `pip install` / wheel packaging outside the repository directory (confirming `FormalBio.lean` is bundled and resolved from the installed package). Never commit audit experiments.

## 3. Seal your independent verdict (Two-Phase Protocol)

| Record | Required fields |
|---|---|
| Round | `round_id`, `main_sha` (full commit on `LiangGerui/FormalZym`), `reviewer_ids` (distinct, nonempty), original requirements, mandatory checks (including live `Lean 4.12.0` + `Z3` + `pytest`), authorized actions, private destinations |
| Personal verdict | `round_id`, `main_sha`, `reviewer_id`, `coverage` (`FULL` or `INCOMPLETE`), `missing_required` (list), `p0`, `p1`, `p2` (nonnegative integers), `verdict` (`PASS` or `FAIL`), `report_ref` (versioned private evidence) |
| Registration appendix | Link each local finding ID (including `P2`) to its canonical GitHub Issue in `LiangGerui/FormalZym` and evidence; list unresolved verification blockers (`[]` if none). |

- **Phase 1**: Seal the full mathematical & formal-proof audit report and send `A1` only `round_id`, `main_sha`, `reviewer_id`, phase, and receipt status.
- **Phase 2**: After `A1` confirms all preliminary receipts, inspect deferred historical sections, append Phase-2 notes and the immutable Personal Verdict block without editing Phase 1, and send `A1` a final receipt without the verdict.
- **Severity & PASS gate**:
  - `P0`: Unsound proof or false theorem claim, `sorryAx`/disallowed axiom/spoofable kernel audit, unsound float-to-rational verification, vacuous Z3 proof, or fabricated execution status.
  - `P1`: Material gap in formal completeness (e.g., ground-instance check backing a claimed universal law), Z3/`Fraction` divergence, missing edge-case guard, broken out-of-tree wheel packaging, or weak test discrimination.
  - `P2`: Minor clarity, conciseness, or documentation defect leaving mathematical soundness intact.
  - Record `PASS` **if and only if** `coverage = FULL`, `missing_required = []`, `p0 = 0`, and `p1 = 0`.

## 4. Register Issues sequentially after all final receipts

Wait for `A1`'s release; `B1` schedules one reviewer at a time. Deduplicate against open/closed Issues in `LiangGerui/FormalZym`, create or append independent evidence for every confirmed finding (including `P2`), and record Issue links in your private registration appendix.
