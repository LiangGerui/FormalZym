# What the diagram verifier report establishes

The diagram command reports its verifier's outputs, not a proof of its executable numerical mappings. The JSON field `ber_universal_proof` is now `null`, with status `not_established`. The previous internal Boolean, when present, is reported separately as `ber_reported_verifier_flag`. A missing legacy flag no longer prevents reporting. On the reporting path, exit 0 indicates only that the report was emitted, including when an admissibility check reported failure. `--help` also exits 0 without a report. Neither the raw internal flag nor the exit status is proof. Consumers that require a Boolean proof field or reject extra JSON keys must update their schema. The admissibility fields remain internal verifier outcomes; the bending numerical result is based on model assumptions, not an empirical measurement.

The symbolic checks use bounded-denominator rational representations. Even an exact result about the represented formula transfers to the executed mapping only if the representation is justified on the stated domain and all obligations are covered. A failed search for a violation is distinct from a confirmed proof that none exists. Finite samples say what happened at sampled points; missing samples do not support a universal conclusion.

Two abstract counterexamples:

- On `[0,1]`, the slope `2^-22` in `f(x) = 2^-22 x` becomes zero when limited to a rational denominator of 1,000,000. The represented function is zero, but `f(1) = 2^-22 > 10^-7`. That approximation cannot establish a `10^-7` bound for the original function.
- The polynomial `g(x) = product(x - k/4, k=0..4)` is zero at each of the five grid points on `[0,1]`, yet `g(1/8) = 105/32768`. Those sampled equalities do not establish identity on the interval.

This correction changes reporting, not the verifier, its internal flags, its decisions, or model calculations. It does not establish that internal flags are suitable as acceptance criteria.
