# Optional zkFOL solver reference

Use a trusted local [zkFOL checkout](https://github.com/zkFOL/zkfol/tree/b7800687dec3c4de248520f7450c7b2003ac738f)
with its test build and dependencies already compiled. The reference run used that
revision, zkFOL 0.7.0, AL 0.6.1, Elixir 1.18.4 and Erlang/OTP 27.3.4.
Put Elixir and Erlang on `PATH`. The adapter runs the existing modules directly,
with no downloads or Mix build. Set `ZKFOL_BUILD` if the directory containing
`lib/zkfol/ebin` differs from `$ZKFOL_ROOT/_build/test`.

From the No checkout, with the release binary built, choose an available logical
CPU for both solvers. For example, on Linux with CPU 6 available, run

```sh
export ZKFOL_ROOT=/path/to/zkfol
python3 benchmarks/solve.py --cpu 6 --compare zkfol \
  --case scalar17 --case scalar80 --case scalar81 --case fib12 --case total32 \
  --samples 31 --warmups 3 --json results.json
```

The adapter starts one BEAM scheduler and a private, disposable AL test store.
It opens a fresh query on every iteration and stops after one ground answer.
The Python driver checks every answer, including warmups, against the shared
Sudoku solution, Fibonacci value or independent Python sum. Missing dependencies,
timeouts and wrong answers fail the comparison. Cases without a mapping are omitted.

| No cases | zkFOL query |
| --- | --- |
| `scalar17`, `list17` | `ESudoku.solved()` with the entire grid free. The relation supplies the 17 clues. |
| `scalar80`, `list80` | Same relation with the first cell of `ESudoku.act()` replaced by an AL variable. |
| `scalar81`, `list81` | Same relation with the complete grid supplied for validation. |
| `fib12`, `recursive12` | `EUser.fib()` with 12 and a free output. |
| `total32` | `EUser.total()` with integers 1 through 32 and a free output. |

The [crew dispatch](../SCHEDULING.md#crew-dispatch) cases also use this
adapter. The Python driver sends the same quote table, budget and shift
order used to generate the No query. The adapter builds one zkFOL relation
with `nth`, `all_distinct`, a balanced sum and one budget comparison.
Constructing the relation precedes `Query.open`. The first `Query.next`
must yield an affordable schedule or exhaust the query as the independent
enumeration predicts. Each negative case gets a fresh, untimed positive
control before its warmups.

The No encodings on each row share one reference sample series. Each sample uses
a new AL installation and a query heap limit of 32 million words.

* `first_ms` spans `Query.open` through the return of `Query.next`.
* `setup_ms` covers just `Query.open`, including translation and installation.
* `warm_ms` covers just `Query.next`, including substitution and answer delivery.

All three use monotonic wall time. They exclude VM startup, source parsing and
compilation, relation and argument construction, query cleanup and result checks.
The adapter runs no traced witness pass, lowering, prover or proof verifier.
The recorded Git revision identifies the source checkout. Use a matching test
build, especially when overriding its path.
