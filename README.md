# Lean proofs for "Permutations avoiding 13-24"

Paper: Zackary Loevseth, *Permutations avoiding 13-24: Davenport-Schinzel degrees and differential transcendence*, [hexagon:2612.08534](https://hexagonmath.org/2612.08534).

Lean 4 with Mathlib (both v4.37.0-rc1). No `sorry`, no extra hypothesis. The only axioms are Lean's three standard ones (`propext`, `Classical.choice`, `Quot.sound`).

Read `Challenge.lean` first: it holds the final statements and all definitions that they need, and imports only Mathlib. `Solution.lean` proves the same statements from the library `DS`. `scripts/verify-comparator.sh` compares the two files with `lake comparator`; GitHub runs it on every change. `formalization.yaml` describes the project for the [Palomar](https://palomar-registry.org/) registry.

`DS/Statements.lean` has the statements once more in the library, with the coefficients A(r,L) of the paper by name.

## What is proved

| Paper | Statement | In Lean (`DS.`) |
|---|---|---|
| Theorem 1 | The number of permutations of n letters that avoid 13-24 and have k descents is a sum of positive multiples of binomials, and a polynomial in n of degree exactly λ₃(k+1) − 1 | `Theorem_1` |
| Theorem 2(a) | All mixed derivatives of F(x,q) are algebraically independent over K[x][q], for every field K of characteristic 0 | `Theorem_2a` |
| Theorem 3 (He) | (cn/log n)^n ≤ a_n ≤ (Cn/log n)^n for n ≥ 2 | `Theorem_3` |
| Proposition 7 | The criterion for algebraic independence | `crit` |
| Facts on λ₃ | λ₃(r) is attained, λ₃(r)/r → ∞, and (λ₃(r)/r)^t/r → 0 for every t | `lam_isGreatest`, `lam_superlinear`, `lam_upper` |

Independence over K[x][q] is the same as independence over the field K(x,q): clear the denominators. `algebraMap_q`, `algebraMap_x` and `algebraMap_const` show that a polynomial acts as the power series that it is.

## What is not covered

- Theorem 2(b) and (c) (special values), Corollary 4 (not D-finite), Remark 5 (set partitions).
- The formula λ₃(r) = 2r α(r) + O(r) of Hart, Sharir and Pettie. The proofs don't use it.
- The equality of 13-24 and 24-13 (Kasraoui 2013).

## Files

| File | Content |
|---|---|
| `Words.lean` | The pattern, descents, and the bijection between permutations and words |
| `Longest.lean`, `Degree.lean` | Davenport–Schinzel sequences of order 3 and Theorem 1 |
| `Lower.lean`, `Growth.lean` | λ₃ is superlinear, and at most of order r log r |
| `Nonvanish.lean`, `Crit.lean`, `Transfer.lean`, `Main.lean` | Theorem 2(a) |
| `Count.lean`, `Bell.lean`, `Rate.lean` | Theorem 3 |
| `Axioms.lean` | Prints the final statements and the axioms they rest on |

## Programs for Section 5

`programs/` has two C++ programs. They are not part of the Lean proofs.

- `reduced_words.cpp` computes the numbers A(r,L) of the table: `g++ -O2 -std=c++17 reduced_words.cpp -o reduced_words`, then `./reduced_words 5 0`.
- `count_avoiders.cpp` counts the avoiders one by one, by descents: `g++ -O2 -std=c++17 -pthread count_avoiders.cpp -o count_avoiders`, then `./count_avoiders 10`.

## Build and check

```
lake exe cache get
lake build
```

- `logs/axioms.txt`: the statements as Lean prints them, and their axioms.
- `logs/second-check.sh`: exports the proofs and runs [nanoda](https://github.com/ammkrn/nanoda_lib), a checker written in Rust apart from Lean's kernel. It accepted all 28,537 declarations (`logs/nanoda.log`). Two controls were refused, as they should be: the axiom of choice not allowed, and the statements of two theorems swapped.
- `logs/comparator.log`: `lake comparator` accepts `Solution.lean` for the statements in `Challenge.lean`, with Lean's kernel, nanoda and con-ron.
- `logs/comparator-controls.log`: seven altered statement files are refused, and one with a changed comment is accepted.

Licence: Apache 2.0.
