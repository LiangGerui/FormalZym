# FormalZym Scientific & Mathematical Integrity Charter (`SCIENTIFIC_INTEGRITY.md`)

## 1. Core Scientific & Formal Proof Integrity Principles

`FormalZym` is a dedicated formal compositional enzymology, machine-checked theorem-proving (`Lean 4.12.0`), SMT constraint-solving (`Z3 >= 4.13.0`, reference `5.5.0`), and biophysical verification repository for the 9 canonical DNA-acting enzyme families.

1. **Biochemical Reality Over Decorative Formalism**: Every formal type, domain restriction, terminal-chemistry contract, steady-state kinetic envelope, and $SE(3)$/WLC geometric bound must accurately represent physical and biochemical reality. A valid formal deduction from a biochemically false axiom or a silently collapsed chemical state is a scientific defect.
2. **Universal Proofs Over Ground Examples**: Do not claim a universal mathematical theorem when code only checks concrete ground literals, bounded-denominator truncations, or finite grid samples (`docs/Diagram_Proof_Scope.md`). Continuous-to-rational transitions must use exact rational algebra or sound outward interval bounds so floating-point rounding never certifies an inadmissible physical state.
3. **Protect the Verification, Never the Hypothesis**: Expose missing binaries, solver `unknown`/timeout states, non-finite numbers, and unsatisfied preconditions immediately. Never use silent fallbacks, clamping tricks, threshold relaxation, or `try/except` suppression to manufacture a passing check.

## 2. Mandatory Seven-State Execution and Validation Taxonomy

All proof kernels, SMT screeners, string-diagram verifiers, biophysical certificates, benchmarks, and CLI entrypoints must report using **only** the following seven canonical states (never collapsing them into bare booleans or inventing eighth status strings):

| Canonical State Token | Meaning (Chinese / English) | Permitted Claim Scope |
| :--- | :--- | :--- |
| `not_executed` | 未执行 / Not executed | Required external binary (including `lean` 4.12.0 or `apbs`), oracle, or empirical calibration input was absent; verification did not start. |
| `simulated` | 模拟执行 / Simulated execution | Synthetic fault-injection benchmark (`bio_fault_benchmark.py`), analytic proxy, or exploratory dry-run; `eligible_as_formal_evidence` must be `False`. |
| `execution_failed` | 已启动但失败 / Started and failed | `Lean 4.12.0` kernel compilation failed, `#print axioms` detected `sorryAx` or disallowed axioms, static sanitizer rejected source, Z3 returned `unsat`/`unknown`, premise non-vacuity failed, or non-finite values were detected. |
| `exited_output_unparsed` | 外部程序已退出但输出未解析 / Exited, output unparsed | External CLI returned exit code `0`, but cryptographic EOF sentinel, `#print axioms` block, or numeric output was missing or unparsed. |
| `computation_completed` | 计算执行完成 / Computation completed | Declared Lean 4, Z3, or numerical computation finished completely with finite parsed outputs and zero silent fallbacks. |
| `software_integrity_passed` | 通过软件与形式化完整性核验 / Passed software & formal integrity | Output satisfies schema, 9-family & EC biosafety firewall, role-separated provenance, finite checks, and verified Lean 4.12.0 zero-`sorryAx` / Z3 formal contracts. |
| `independently_scientifically_validated` | 获得独立湿实验科学验证 / Independently scientifically validated | Validated by independent wet-lab enzymatic assays; all pure software and theorem-proving runs MUST emit `False`. |

### Mandatory Semantic Rules for `lean_kernel_verified`, Z3, and Provenance

- **Strict `lean_kernel_verified` issuance rule**: `lean_kernel_verified: True` may be issued **if and only if** a real `lean` (`Lean 4.12.0`) kernel binary compiles `verification/lean/FormalBio.lean` (or the target obligation module), exits with code `0`, echoes the 128-bit cryptographic EOF sentinel, **and** `#print axioms` confirms that every target user `theorem` (`: Prop`) has transitive axiom dependencies satisfying:
  $$\mathrm{Axioms}(\mathcal{T}) \subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$$
  with **zero** `sorryAx`, zero custom `axiom`/`opaque`/`constant` declarations, and zero `native_decide` or metaprogramming escapes. When `lean` is absent on the host, `lean_kernel_verified` MUST report `False` with `execution_status = "not_executed"` (never spoofed by Python `Z3` or `fractions.Fraction`).
- **Non-vacuous Z3 & exact `Fraction` parity**: Universal domain/fiber checks proved via refutation in Z3 must ensure domain premises are non-empty / satisfiable so contradictory hypotheses never produce vacuous proofs, and must maintain semantic parity with exact `fractions.Fraction` evaluation.
- **Role-separated oracle provenance & `isfinite` gating**: Production oracle allowlists in `PhysicsVerificationCertificate` are strictly isolated by biophysical role (folding, co-folding, APBS electrostatics, inverse-folding, kinetics, ThermoMPNN stability, structure search, linker fiber) with zero cross-role or substring matching. Any `bool`-for-`float`, `NaN`, or `±Inf` value across nested candidate fields or PDB atom coordinates must fail gating immediately.
- **Immutable Gate-0 thresholds**: `IMMUTABLE_GATE0_THRESHOLDS` (`MappingProxyType` in `verification/supervisor_revisit.py`) must never be relaxed during failure attribution or revisit routing.

## 3. Bounded Mathematical Claim Scope

1. **Bounded-Domain Symmetric Monoidal Category (`verification/lean/FormalBio.lean` §1, `verification/categorical_diagrams.py`)**: Exact domain-inclusion verification applies strictly to `CategoricalLawMorphism.from_exact_affine` over non-empty bounded rational boxes (`proof_scope = "bounded_exact_affine_domain_check"`). Arbitrary Python `forward_fn` / `invariant_fn` callbacks or discrete grid checks are bounded to `proof_scope = "finite_grid_check"` with `universal_proof = False` and `ber_universal_proof = None` (`docs/Diagram_Proof_Scope.md`).
2. **Pillar 1 — DNA $5'/3'$ End-Chemistry & Strand-Topology Resource Algebra (`FormalBio.lean` §2, `categorical_diagrams.py`, `core/enzymology.py`)**: Verifies discrete chemical-group reaction typing, single-step $\Delta G < 0$ dissipation, and sequential pathway composability across the 9 approved DNA-acting enzyme families (including machine-verified positive and negative 4-step mono-/bifunctional BER theorems); does not prove 3D all-atom binding or catalytic turnover.
3. **Pillar 2 — Split-Conformal Steady-State Kinetic Envelope Functor (`supervisor_revisit.py`, `FormalBio.lean` §3, `categorical_diagrams.py`)**: Marginal coverage $1 - \alpha_k$ requires calibration-test exchangeability and $n_k \ge \lceil (1 - \alpha_k)/\alpha_k \rceil$ with outward endpoint rounding. Conditional on those envelopes and irreversible steady-state Michaelis-Menten kinetics over a shared buffer window ($V_{\max,k+1}^{\text{lo}} > V_{\max,k}^{\text{hi}}$), establishes flux positivity, $\sum_k \Delta G_k < 0$, and transient cytotoxic intermediate upper bounds $[I_k]^* \le I_{\text{crit},k}$ at joint union-bound coverage $\ge 1 - \sum_k \alpha_k$.
4. **Pillar 3 — B-DNA $SE(3)$ Helical Screw Pullback & Marko-Siggia WLC Pre-Screen (`connection_screen_z3.py`)**: Evaluates rigid-anchor cylindrical B-DNA $SE(3)$ screw geometry, transverse helix-axis radial chord clearance ($\ge 8.5\text{ \AA} + \Delta_{\mathrm{th}}$), and Marko-Siggia WLC entropic free-energy integration (`SE3_WLC_CLAIM_SCOPE = "se3_cylindrical_helical_screw_and_wlc_model_not_all_atom_md"`), serving as a necessary-condition geometric/statistical-mechanics pre-screen rather than an all-atom MD/co-folding sufficiency proof.

## 4. Biosafety Firewall

`FormalZym` enforces an unconditional biosafety scope firewall across all 9 approved DNA-acting enzyme families (`core/enzymology.py`, `verification/physics_certificate.py`): `EC 3.2.2.22` (rRNA N-glycosylase toxins such as ricin/shiga A-chains), bare wildcard `"3.2.2.*"`, truncated `"3.2.2"`, and all prefixes in `EXCLUDED_NON_DNA_EC_PREFIXES` are hard-blocked across every module.
