# Uniform bounds and uniqueness of the smaller extension

The proofs share the construction of a degree-twelve cover and the relative spectral estimates. The [source record](SOURCES.md) distinguishes these dependencies from the applications to Diophantine tuples.

| Problem | Formal statements | Mathematical argument |
|---|---|---|
| 1.12 | [`Dujella.problem_1_12`, `Dujella.quadratic_bound`](Dujella112.lean) | [Quadratic specialization](../../dujella-problems-1.12-1.13/stronger-bound.md) |
| 1.13 | [`Dujella.bound_in_integers`, `Dujella.problem_1_13`](Dujella113.lean) | [Height intervals and the spectral estimate](../../dujella-problems-1.12-1.13/stronger-bound.md) |
| 4.4 | [`Dujella.problem_4_4`, `Dujella.no_quintuple`](Enunciado44.lean) | [Pell recurrences and finite certificate](../../dujella-problem-4.4/second-proof.md) |

## Building the proofs

For 1.12 and 1.13 alone use `lake build Dujella112`. For the complete project, first restore the pinned simultaneous approximation modules used in 4.4.

```sh
python3 get_d1.py
lake build
lake env lean -j1 -s65536 ReleaseCheck.lean
python3 verify_44.py
```

The installer checks all 55 resulting files against [D1-SHA256.txt](D1-SHA256.txt). Alternatively, use `python3 get_d1.py /path/to/d1-bound5-lean` with a local checkout of the [specified revision](SOURCES.md). A file with different contents is preserved and the installer reports a mismatch.

## Additional checks

```sh
lake env lean -j1 -s65536 Auditoria113.lean
lake env lean -j1 -s65536 Auditoria44.lean
lake env lean -j1 -s65536 Teste.lean
lake env lean -j1 -s65536 --run Reverificar113.lean
lake env lean -j1 -s65536 --run Reverificar44.lean
```

The last two commands replay the local declarations from the two module lists. The original module names and paths are retained so that the imports and the lists agree.
