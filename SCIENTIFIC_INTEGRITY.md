# FormalZym Scientific & Mathematical Integrity Charter (`SCIENTIFIC_INTEGRITY.md`)

## 1. Core Mathematical & Formal Proof Integrity Principles

`FormalZym` is a pure, non-actionable mathematical formalization, machine-checked theorem-proving (`Lean 4.12.0`), and exact rational / SMT constraint-solving (`Z3 >= 4.13.0`, reference `5.5.0`) library. It contains **zero** protein sequence generation, **zero** PDB 3D structure scoring, **zero** peptide sequence synthesis, and **zero** generative biomolecular design closed loops.

1. **Deductive Universal Proofs Over Ground Examples**: Do not claim a universal mathematical theorem when code only checks concrete ground literals, bounded-denominator truncations, or finite grid samples (`docs/Diagram_Proof_Scope.md`). Continuous-to-rational transitions must use exact rational algebra or sound outward interval bounds so floating-point rounding never certifies a violated inequality.
2. **Domain Fidelity Over Decorative Formalism**: Every formal object, domain restriction, discrete state-transition rule, Split-Conformal quantile rank, steady-state ODE rational bound, and cylindrical $SE(3)$ / WLC integral bound must accurately state its mathematical preconditions and claim scope.
3. **Protect the Verification, Never the Claim**: Expose missing binaries, solver `unknown`/timeout states, unsatisfied premises, and non-finite numbers immediately. Never use silent fallbacks, clamping tricks, or `try/except` suppression to manufacture a passing check.

## 2. Mandatory Seven-State Execution and Validation Taxonomy

All proof kernels, SMT solvers, string-diagram verifiers, conformal calibrators, and CLI entrypoints must report using **only** the following seven canonical states:

| Canonical State Token | Meaning (Chinese / English) | Permitted Claim Scope |
| :--- | :--- | :--- |
| `not_executed` | 未执行 / Not executed | Required external binary (`lean` 4.12.0) or calibration input was absent; verification did not start. |
| `simulated` | 模拟执行 / Simulated execution | Synthetic or exploratory simulation; `eligible_as_formal_evidence` must be `False`. |
| `execution_failed` | 已启动但失败 / Started and failed | `Lean 4.12.0` compilation failed, `#print axioms` detected `sorryAx` or disallowed axioms, static sanitizer rejected source, Z3 returned `unsat`/`unknown`, premise non-vacuity failed, or non-finite values were detected. |
| `exited_output_unparsed` | 外部程序已退出但输出未解析 / Exited, output unparsed | External CLI returned exit code `0`, but cryptographic EOF sentinel, `#print axioms` block, or structured output was missing or unparsed. |
| `computation_completed` | 计算执行完成 / Computation completed | Declared Lean 4, Z3, or exact rational computation finished completely with finite parsed outputs and zero silent fallbacks. |
| `software_integrity_passed` | 通过软件与形式化完整性核验 / Passed software & formal integrity | Output satisfies schema, finite checks, and verified Lean 4.12.0 zero-`sorryAx` / Z3 formal contracts. |
| `independently_scientifically_validated` | 获得独立实证科学验证 / Independently empirically validated | Validated by independent external empirical experiments; all pure software and theorem-proving runs MUST emit `False`. |

### Mandatory Rules for `lean_kernel_verified` and Z3 Non-Vacuity

- **Strict `lean_kernel_verified` issuance rule**: `lean_kernel_verified: True` may be issued **if and only if** a real `lean` (`Lean 4.12.0`) kernel binary compiles `verification/lean/FormalBio.lean` (or the target obligation module), exits with code `0`, echoes the 128-bit cryptographic EOF sentinel, **and** `#print axioms` confirms that every target user `theorem` (`: Prop`) has transitive axiom dependencies satisfying:
  $$\mathrm{Axioms}(\mathcal{T}) \subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$$
  with **zero** `sorryAx`, zero custom `axiom`/`opaque`/`constant` declarations, and zero `native_decide` or metaprogramming escapes. When `lean` is absent on the host, `lean_kernel_verified` MUST report `False` with `execution_status = "not_executed"` (never spoofed by Python `Z3` or `fractions.Fraction`).
- **Non-vacuous Z3 & exact `Fraction` parity**: Universal domain/fiber checks proved via refutation in Z3 must ensure domain premises are non-empty / satisfiable so contradictory hypotheses never produce vacuous proofs, and must maintain semantic parity with exact `fractions.Fraction` evaluation.

## 3. Bounded Mathematical Claim Scope

1. **Bounded-Domain Symmetric Monoidal Category (`verification/lean/FormalBio.lean` §1, `verification/categorical_diagrams.py`)**: Exact domain-inclusion verification applies strictly to `CategoricalLawMorphism.from_exact_affine` over non-empty bounded rational boxes (`proof_scope = "bounded_exact_affine_domain_check"`). Arbitrary Python `forward_fn` / `invariant_fn` callbacks or discrete grid checks are bounded to `proof_scope = "finite_grid_check"` with `universal_proof = False` and `ber_universal_proof = None` (`docs/Diagram_Proof_Scope.md`).
2. **Discrete State-Transition & Terminal-Group Algebra (`FormalBio.lean` §2, `categorical_diagrams.py`, `core/enzymology.py`)**: Verifies abstract discrete 4-tuple state transitions, single-step $\Delta G < 0$ dissipation, and sequential composability / non-composability theorems; makes no claim about 3D biomolecular structure or sequence activity.
3. **Split-Conformal Quantile Algebra & Steady-State ODE Envelopes (`verification/conformal_kinetics.py`, `FormalBio.lean` §3, `categorical_diagrams.py`)**: Marginal coverage $1 - \alpha_k$ requires calibration-test exchangeability and $n_k \ge \lceil (1 - \alpha_k)/\alpha_k \rceil$ with outward endpoint rounding. Conditional on those envelopes and irreversible steady-state Michaelis-Menten ODEs over a shared parameter window ($V_{\max,k+1}^{\text{lo}} > V_{\max,k}^{\text{hi}}$), establishes flux positivity, $\sum_k \Delta G_k < 0$, and steady-state intermediate upper bounds $[I_k]^* \le I_{\text{crit},k}$ at joint union-bound coverage $\ge 1 - \sum_k \alpha_k$.
4. **Cylindrical $SE(3)$ Screw Geometry & Marko-Siggia WLC Analytic Integral (`verification/connection_screen_z3.py`)**: Evaluates rigid-anchor cylindrical $SE(3)$ screw transformations, transverse axis-to-chord radial clearance ($\ge 8.5\text{ \AA} + \Delta_{\mathrm{th}}$), and Marko-Siggia WLC entropic free-energy integration (`SE3_WLC_CLAIM_SCOPE = "se3_cylindrical_helical_screw_and_wlc_model_not_all_atom_md"`).
