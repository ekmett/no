# Checking integer openings and native projections in Lean

Build this optional executable with the project's Rust and Lean toolchains
and a C compiler. From the checkout root, run

```sh
cargo build --release --locked --bin no --bin no-check
proof/lean/build.sh
cargo build --release --locked --manifest-path proof/Cargo.toml --bin no-replay
r=${CARGO_TARGET_DIR:-proof/target}/release/no-replay
k=proof/lean/.lake/build/bin/no-lean-projection
python3 tests/lean_projection.py "$r" "$k"
```

The test compares exact checks in Rust and Lean, then checks fresh
native proofs for both layouts and both opening encodings.

Only `SOURCE` operands use literate syntax for a `.lno` path. The
256 KiB limit and UTF-8 check apply to the original file. Natural and
signed queries use the extracted code and keep their usual arithmetic
meaning. Plans, records, cases, nonces, graphs and proof files keep
their own formats regardless of filename.

For `--spine-plan`, `--spine-values`, `--link-spine`, `--prove-gold-spine`
and `--verify-gold-spine`, use the same source bytes throughout. The
[spine plan](../../formal/GoldSpine.lean) includes the original UTF-8
bytes as public constants. Even an edit to prose alone requires a new
plan and proof.

## Experimental Goldilocks proofs

**Proofs can disclose witness data.** For a proof from an arithmetic
assignment, use a public `NO-NAT-1` plan (at most 256 KiB), a full
`$values` record (at most 1 MiB) and a new output path. Choose one
command. In either mode, give the writer the original plan and record.

```sh
"$k" --prove-gold plain "$plan" "$values" "$proof"
"$k" --prove-gold padded "$plan" "$values" "$proof"
```

The producer reads `/dev/urandom` and accepts no seed or nonce argument.
It opens the output only after generating the proof. Exclusive creation
requests Unix mode `0600`, subject to the process umask. A write or close
error may leave a partial file. Use the result only on a successful exit.

The plain writer uses one 32-byte nonce per packet. The padded writer
also draws three keys, five tables of salts, field masks and padding.
It derives its byte budget from the effective plan and reads
at most 64 KiB at a time. A short entropy supply, exhausted budget or
failed challenge stops the attempt. The command never retries issuance.

The [writer](../../formal/GoldAdmission.lean) checks the assignment
against the original plan. When it lowers the plan, it also checks
the converted assignment. Under the XOF law, [verified](../../formal/GoldAdmissionSound.lean)
links successful issuance to acceptance by the public reader.
To check an LF query too, use `--verify-gold-relation` or
`--verify-gold-signed`.

The pure interpreter and CLI use the same read requests. `plain_raw`
and `padded_stream` relate the interpreter to the [plain nonce
reader](../../formal/GoldPlainReceipt.lean) and [padded stream
replay](../../formal/GoldPaddedStream.lean), including refusals.
[BoundedRead.issue_ok](../../formal/BoundedRead.lean) relates the CLI
loop to that interpreter, including the exact unread entropy suffix.
It distinguishes a short entropy tape from an ordinary writer refusal.
The OS entropy distribution and primitive filesystem operations remain
external assumptions.
The [test harness](GoldMerkleCases.lean) compares plain and padded
proofs byte for byte on shared test tapes. For padded issuance it
also checks that the two writers agree on the byte limit after any
lowering and on the consumed length. A tape of rejected field words
tests refusal with too little budget left for a full chunk. A separate
short tape tests an incomplete read. After success, [`padded_suffix`](../../formal/BoundedRead.lean)
shows that changing the unread suffix preserves the Lean proof
under the XOF law. These tests exercise interoperability on fixed
inputs. The privacy experiment requires independent uniform tapes.

For plan verification, supply the exact public plan used by the Lean producer or
[`no-gold prove`](../../PROOFS.md#experimental-assignment-proofs-with-no-gold).
Choose the command for the mode you expect. The verifier needs only
the mode, plan and proof file.

```sh
"$k" --verify-gold plain "$plan" "$proof"
"$k" --verify-gold padded "$plan" "$proof"
```

If [comparison lowering](../../PROOFS.md#updating-proofs-after-comparison-lowering)
removed two unused literals, regenerate both plain and padded proofs.
This includes `--prove-gold-spine` even when `--spine-plan` and
`--spine-values` produce the same bytes as before.

### Which plan does the verifier use?

The [selector](../../formal/GoldAdmission.lean) uses the public plan
and the requested mode before reading any proof bytes. The resulting
plan is the **effective plan** for the packet reader.

- `plain` keeps the original plan. For a retained divisor cap `C`,
  the [batch reader](../../formal/GoldCRTReader.lean) requires `C + 1`
  packets of type `NO-GOLD-EXPERIMENT-1`. They share the early root
  and use distinct certified primes.
- `padded` keeps an eligible zero-cap plan. For a positive cap, both
  sides automatically [lower wide arithmetic](../../PROOFS.md#padded-proofs-for-wide-arithmetic)
  to 117-bit digits in a 240-bit plan. The effective plan must have
  cap zero. The reader checks one `NO-GOLD-EXPERIMENT-3` packet with
  [salted openings](../../formal/SaltedMerkle.lean) in all five tables.
  Regenerate v1 and v2 padded proofs.

Both plans and their comparison expansions must fit 4,096 slots,
16,384 gates and 256 KiB. For padded mode the [size checks](../../formal/GoldAdmission.lean)
apply before and after lowering. The late table has at most `2^15`
rows. For the early table, `scalarBytes + 2048` must be below `2^18`.
Here [scalarBytes](../../formal/GoldRequest.lean) includes the retained
payload and 192 reserve bytes. A failed check rejects padded mode.
The verifier never tries another mode or takes a replacement plan
from the proof.

Under the [Gold assumptions](../../SOUNDNESS.md#selecting-the-effective-plan),
`--verify-gold` supports existence of an assignment to the original plan.
It leaves the assignment open. The same proof also verifies as bare
arithmetic against the exact effective plan. To check the LF claim,
use the corresponding source verifier with the original inputs.

[GoldAdmission.verify_iff](../../formal/GoldAdmissionSound.lean) relates
the raw inputs and any unmarked source check to the [packet reader](../../formal/GoldVerifierInput.lean)
on the effective plan.
The CLI checks one packet at a time, limits each to 8 MiB and rejects
trailing bytes. Each selected-prime challenge allows up to 256
consecutive 32-byte candidates. Exhaustion aborts the attempt,
including during the separate search over at most 128 outside points.

The [CLI read loop](../../formal/BoundedRead.lean) asks for at most
64 KiB per primitive read. A positive read may return a shorter prefix.
The primitive must advance by the bytes it returns and report zero
only at EOF. Under that assumption, `chunking` and `verifier` prove
that any fragmentation gives the in-memory verdict when I/O succeeds.
`accepted_end` proves that acceptance leaves no unread bytes.

For one admitted `padded` attempt, [streamed](../../formal/GoldAdmissionStream.lean)
proves that the writer and any requested reader complete when each read
succeeds as above and the entropy source supplies at least the
effective allowance. Under the XOF law every emitted proof, read back
unchanged, verifies through EOF. A sampler refusal produces no file.
This covers the arithmetic, [marked and LF](../../formal/GoldSourceStream.lean)
preparations after the input bytes or snapshot are available. The
[ideal privacy bound](../../SOUNDNESS.md#one-sequential-byte-stream)
assumes independent uniform entropy and excludes filesystem failures,
diagnostics and timing.

### Checking a public LF graph

Use this when the verifier needs to check **the supplied graph**.
The writer takes event rows for that graph. The verifier takes the
graph, source and proof. Both derive the same event plan in memory.

```sh
d=$(mktemp -d)
s=examples/push.no
k=proof/lean/.lake/build/bin/no-lean-projection
target/release/no --proof-graph "$s" > "$d/graph"
target/release/no-check --events "$d/graph" "$s" > "$d/rows"
for mode in plain padded; do
  "$k" --prove-gold-events "$mode" "$d/graph" "$s" "$d/rows" "$d/$mode.gold"
  "$k" --verify-gold-events "$mode" "$d/graph" "$s" "$d/$mode.gold"
done
```

For several `%synth` goals in the
[explicit relative fragment](../../LF.md#checking-a-proof-relative-to-declarations),
the same commands issue one proof for the whole sequence. Try the
following input in place of `examples/push.no` above.

```
a : type
x : a
y : a
pair : a -> a -> type
out : type
rule : {0 t : type}. out
requires : out -> type
ok : requires (rule {pair x y})
%synth chosen : out
%synth done : requires chosen
%synth carry : a -o a
```

The second goal uses the checked body of `chosen`. With
`chosen = rule {pair x y}`, the constant `ok` supplies the proof.
The final function must use its input once. Lean checks the types
using the earlier definitions in the public graph. The integer plan
checks usage for those derivations.

A fixed source `%check` after a binding uses only the declarations
and definitions available at its position. It adds no proof row.
For example, `%synth n : nat` followed by `%check decide : lt 36 n`
accepts the binding `n = 37`. Changing the bound to 35 leaves the
same graph and usage rows valid. The public event plan changes, so
issue a new proof for the edited source.

A public graph can also answer a query with variables. For example,
suppose `x : a`, `p : a -> a -> type` and `xx : p x x`. The request
`%synth pick : a` followed by `%query p X X` admits

```
pick = x
%check xx : p pick x
```

The answer is public and closed. Both occurrences of `X` agree because
`pick` unfolds to `x`. Repeated uses of a variable must agree in type
and value within a query. Each `_` is fresh. The
[source-only planner](#open-query-patterns) can use `xx` to answer
`p x x`. Its graph input must spell that instance exactly, so it
rejects the `p pick x` graph above.

The writer checks a chronological `NO-EVENTS-3` table covering the
bindings followed by every query answer in order. The public plan
includes the graph and the extracted LF source. Changing an earlier
definition or renaming a query variable can change the statement even
if the usage assignment stays the same.

Source and graph are each limited to 256 KiB. Rows are limited to
4 MiB. Only the source path selects literate syntax. The usual plan
and mode limits apply. A failed row check stops issuance. To check a
particular event table directly, use `no-lean --verify-events ROWS DAG SOURCE`.

Under the [Gold assumptions](../../SOUNDNESS.md#lf-typing-for-a-public-graph),
acceptance supports typing and linear usage relative to the declared
globals. The public [event plan](../../BACKEND.md#proving-typing-and-linear-usage)
determines its integer assignment. Omitting the record from verification
does not hide the caller or the assignment.

### LF proofs from public sources

For a supported LF goal, the [writer](../../formal/GoldSpineDispatch.lean)
checks a supplied `NO-LF-1` graph against the original source (UTF-8,
at most 256 KiB each). It derives the plan and assignment in memory.
Use a new proof path. A supplied graph that fails checking always
causes rejection.

```sh
"$k" --prove-gold-spine plain "$source" "$graph" "$proof"
"$k" --verify-gold-spine plain "$source" "$proof"
```

You can omit the graph for [single-file relative LF plans](../../LF.md#one-plan-for-both-receipt-proofs),
[dependent choices across several goals](#an-adapter-for-the-talk),
[ground queries](#terminal-ground-queries), [open query patterns](#open-query-patterns),
[checked class dispatch](#checked-class-dispatch)
and [class-function refinements](#checking-one-function-on-several-inputs).
In `--prove-gold-spine MODE SOURCE NEW_PROOF` the writer searches for
one satisfying assignment. It can work even if `--spine-proof` cannot
print that caller. Both forms support `plain` and `padded`.

The [verifier](../../formal/GoldSpineDispatch.lean) regenerates the original
`--spine-plan` from the source and applies the same [selection rules](#which-plan-does-the-verifier-use).
The `--spine-values` output remains an assignment to the original plan.
Under the [Gold assumptions](../../SOUNDNESS.md#lf-inhabitation-from-the-source-alone),
acceptance establishes that some well-typed term meets the goal and
its linear usage requirements. For a declaration-only signature, the
reader reports `inhabitation relative to the declared globals`. See
[the route example](../../BACKEND.md#linear-applications-from-the-source-alone)
for graph generation and separate graph attribution.

The relative verdict alone does not imply that search is available.
For an [ordinary application plan](../../LF.md#reusing-an-ordinary-application-plan),
the writer keeps a successful rule-tree proposal and on a miss can
search the selected Core rule for another caller. Both proposals use
the original graph projector. A failed search leaves the supplied
graph form available. For
[exchange](../../LF.md#calling-a-linear-function), either form uses the
original plan and checks the function and both arguments.
[Swap](../../examples/swap.no) also permits either form. Its two
projections consume the same linear pair in separate alternatives.

For an ordinary indexed plan such as [route](../../examples/route.no),
the writer can use the assignment retained by the mixed compiler.
It needs no caller text. Supplying a graph still selects exactly its
own assignment, and a rejected graph ends that request.
The source verifier still checks inhabitation relative to the declared
globals. On these single-file indexed plans, [plain writer preparation](../../formal/IndexedAdmission.lean)
succeeds once the plan compiles. In padded mode [Gold admission](#which-plan-does-the-verifier-use)
can require limb conversion or refuse a plan even when `--spine-values`
succeeds. If the ordinary planner finds no plan, the [relative solver](../../formal/README.md#searching-a-relative-lf-plan)
tries the symbolic plan first.

If both planners decline, the [ground planner](../../formal/LFGroundTape.lean)
can use facts and rules with atomic inputs and results. For a closed goal,
a successful ground plan already [establishes inhabitation](../../formal/GoldRelativeSound.lean)
(`ground_established`), so a Gold proof of existence is redundant there.

For [a goal with linear inputs](../../LF.md#requiring-both-readings), a
plan can exist even when no assignment uses every input exactly once.
Under the same assumptions, [`linear_reports`](../../formal/GoldLFAdmissionSound.lean)
covers existence of one term that meets the goal and uses all inputs as
required. Both fragments use the same verifier. A failed search can
reflect the [plan’s height limit](../../formal/README.md#linear-inputs-in-rule-trees).

For a declaration-only signature split across siblings, import every
module that declares a global directly in the entry file. For example,
from the checkout root, this proof applies a linear operation to two
arguments in reverse order.

```sh
d=$(mktemp -d)
printf '%s\n' 'Two sorts' '' '> a : type' '> b : type' > "$d/types.lno"
printf '%s\n' '%import types' '%open types' 'join : a -o a -o b' > "$d/ops.no"
printf '%s\n' '%import types' '%open types' '%import ops' '%open ops' \
  '%synth exchange : 1 x y : a. b' > "$d/exchange.no"
printf '%s\n' 'exchange = x y => join y x' > "$d/term"
target/release/no-check --compile-proof "$d/term" "$d/exchange.no" > "$d/graph"
"$k" --prove-gold-spine plain "$d/exchange.no" "$d/graph" "$d/proof"
"$k" --verify-gold-spine plain "$d/exchange.no" "$d/proof"
```

Verification needs the proof, entry and imported sources. You can move
the directory, but changing a sibling’s name, extension or prose requires
a new plan and proof.

For a goal built from generated data and typed definitions, the verifier
can instead report `inhabitation from checked data and definitions`.
Put the data first and define each name before use. This check includes
unused bodies and excludes arbitrary postulates. In the example below,
`join` consumes each input once. The same commands work with directly
imported data and definitions.

```sh
d=$(mktemp -d)
cat > "$d/use.no" <<'EOF'
%data token : type where
  tick : token
%data parcel : type where
  pack : token -o token -o parcel
join : token -o token -o parcel = x y => pack y x
%synth use : 1 x y : token. parcel
EOF
printf '%s\n' 'use = x y => join x y' > "$d/term"
target/release/no-check --compile-proof "$d/term" "$d/use.no" > "$d/graph"
"$k" --prove-gold-spine plain "$d/use.no" "$d/graph" "$d/proof"
"$k" --verify-gold-spine plain "$d/use.no" "$d/proof"
```

Verification establishes existence under the same Gold assumptions.
It takes the public sources and proof alone and leaves the choice of
term open.

### An adapter for the talk

In [projector.lno](../../examples/projector.lno), the speaker needs
a room and a matching adapter. The attic takes VGA, which the speaker
left at home. Run No to find a complete setup and check its graph.

```sh
d=$(mktemp -d)
s=examples/projector.lno
check=target/release/no-check
lean=formal/.lake/build/bin/no-lean
k=proof/lean/.lake/build/bin/no-lean-projection
target/release/no --proof-graph "$s" > "$d/setup.graph"
"$check" --verify-proof "$d/setup.graph" "$s"
```

The hall and studio both work. Derive a single plan from the source,
then project each answer into its own assignment. Read back each
assignment to see which room it selects. Keep these files on the
producer's side.

```sh
"$lean" --spine-plan "$s" > "$d/plan"
cat > "$d/hall" <<'EOF'
venue = hall
plug = hdmi
connection = hallPort
ready = inBag
EOF
cat > "$d/studio" <<'EOF'
venue = studio
plug = usbc
connection = studioPort
ready = inCase
EOF
for room in hall studio; do
  "$check" --compile-proof "$d/$room" "$s" > "$d/$room.graph"
  "$lean" --spine-values "$d/$room.graph" "$s" > "$d/$room.values"
  "$lean" --link-spine "$s" "$d/plan" "$d/$room.values" "$d/$room.graph"
  "$lean" --spine-proof "$d/$room.values" "$s"
done
```

The link check rejects the hall assignment paired with the studio
graph. To prove that a setup exists, let the writer find one directly.
The verifier needs only the source and the resulting proof.

```sh
"$k" --prove-gold-spine padded "$s" "$d/talk.gold"
"$k" --verify-gold-spine padded "$s" "$d/talk.gold"
```

Under the [Gold assumptions](../../SOUNDNESS.md#lf-inhabitation-from-the-source-alone),
acceptance means the choices fit together under the declared facts.
It leaves the room open. The [privacy bound](../../SOUNDNESS.md#one-sequential-byte-stream)
for padding uses an ideal model. Real proofs can disclose witness data.
[`--verify-gold-events`](#checking-a-public-lf-graph)
checks a public graph. The hall and studio give different public
statements even though both graphs make the same use of resources.

### Terminal ground queries

A supported ground `%query` can stand alone or depend on earlier
`%synth` bindings. All queries use the same choices. Here either `x`
or `y` has a proof of `p`, but only `y` has a proof of `q`.

```sh
d=$(mktemp -d)
s="$d/item.no"
cat > "$s" <<'NO'
a : type
x : a
y : a
p : a -> type
q : a -> type
px : p x
py : p y
alt : p y
qy : q y
%synth item : a
%query p item
%query q item
NO
k=proof/lean/.lake/build/bin/no-lean-projection
"$k" --prove-gold-spine plain "$s" "$d/item.gold"
"$k" --verify-gold-spine plain "$s" "$d/item.gold"
```

Under the [Gold assumptions](../../SOUNDNESS.md#lf-inhabitation-from-the-source-alone),
acceptance supports a single choice of `item` and a proof for each
query. It leaves open whether `py` or `alt` supplies the first proof.
Query proofs introduce no new names. The sequence route requires
typed queries and excludes `%query all`.

The same commands can prove that one assignment
satisfies all [fixed source checks](../../LF.md#checking-a-proof-relative-to-declarations).
Each written proof must work at its original position. For example,
`%check later : mark n` can use an earlier assumption `later : mark 37`.
This establishes a judgment relative to that assumption. The verifier
does not need the graph or a separate answer for the check.

This route also accepts natural literals in declaration types and
query operands. For example, given `cell : nat -> nat -> type` and
`first : cell 0 12`, both `%query cell 0 12` and `%query cell 0 N`
can use `first`. The second query takes `12` from the fact. The planner
compares fixed literals by value. Write `0` or decimal digits without a
leading zero, with value below `2^256`. Signs and implicit integer
widening are outside this fragment. A ground query can also use a
[computed index](#computing-two-indices-from-one-binding).

Forming a query can itself constrain a choice. For example, if
`r : (0 u : a) -> p u -> type`, using `py` in `%query r item py`
requires it to have type `p item`. If `py : p y`, the source-only
planner keeps `item = y` and can also admit `item = middle` when
`middle` is an earlier binding that resolves to `y`. The choices
give distinct records. If the extra alternatives exceed the work
or layout limit, the direct plan remains available. A graph can
still pass `--verify-relative` outside that plan.

### Natural bindings in comparisons

Here each binding can take any natural below the word limit that satisfies the check.

```text
%synth n : nat
%synth m : nat
%check decide : lt n m
```

A supplied graph may choose `n = 2` and `m = 5` even when neither numeral
appears in the source. The [comparison plan](../../formal/LFSequenceDispatch.lean)
can represent values below `2^256`. It keeps the spelling of an earlier
alias and the identity of a named comparison proof. Graph-free discovery
is bounded and can miss an assignment.

`--spine-plan` prints the original public plan. Plain proofs use that
plan. When its cap is positive, padded proofs use the checked limb
plan selected by [Gold admission](../../formal/GoldAdmission.lean).
The writer and verifier derive it from the same source and mode.
If the comparison plan cannot be admitted, selection tries the
finite planner before reading any graph. Regenerate
records and proofs when the public plan changes.

### A comparison and a function argument

Here `join` takes a proof of `lt 1 2` and a token. The term
`join decide (lift (x => x))` supplies both. Start with the Rust
graph and check that its projected assignment reopens the same caller.

```sh
d=$(mktemp -d)
s="$d/win.no"
cat > "$s" <<'NO'
u : type
token : type
lift : (u -o u) -> token
win : type
join : lt 1 2 -> token -> win
%query win
NO
lean=formal/.lake/build/bin/no-lean
k=proof/lean/.lake/build/bin/no-lean-projection
target/release/no --proof-graph "$s" > "$d/graph"
target/release/no-check --verify-proof "$d/graph" "$s"
"$lean" --spine-plan "$s" > "$d/plan"
"$lean" --spine-values "$d/graph" "$s" > "$d/values"
"$lean" --link-spine "$s" "$d/plan" "$d/values" "$d/graph"
"$lean" --spine-proof "$d/values" "$s"
```

The binder name can change. To verify a source-only claim, let the
writer choose a caller. To verify this particular public graph, give
the event writer the graph and its checked usage rows.

```sh
"$k" --prove-gold-spine plain "$s" "$d/source.gold"
"$k" --verify-gold-spine plain "$s" "$d/source.gold"
target/release/no-check --events "$d/graph" "$s" > "$d/rows"
"$k" --prove-gold-events plain "$d/graph" "$s" "$d/rows" "$d/events.gold"
"$k" --verify-gold-events plain "$d/graph" "$s" "$d/events.gold"
```

Under the [source-only assumptions](../../SOUNDNESS.md#lf-inhabitation-from-the-source-alone),
the first proof supports the existence of a checked caller for `win`
relative to the declarations. The verifier takes the source and proof.
Under the [public graph assumptions](../../SOUNDNESS.md#lf-typing-for-a-public-graph),
the second proof supports typing and linear use for the specified graph.
Neither route guarantees secrecy, even with `padded` in place of `plain`.

Try changing `lt 1 2` to `lt 1 3`. Both comparisons are true, but the
previous source-only proof fails on the new statement.

Here `decide` compares two literals below `2^256`. It can also
[check an earlier choice](#a-comparison-can-constrain-an-earlier-choice).
A named proof such as `given : lt 1 2` is a separate candidate and
relies on that declaration as an assumption.

### Choosing a natural index

The only numeral available for `n` here is the `1` in the type of
`one`. Check the graph produced by Rust and read back its assignment.

```sh
d=$(mktemp -d)
s="$d/index.lno"
cat > "$s" <<'NO'
Pick an index supported by a fact.

> p : nat -> type
> one : p 1
> %synth n : nat
> %query p n
NO
target/release/no --proof-graph "$s" > "$d/index.graph"
target/release/no-check --verify-proof "$d/index.graph" "$s"
lean=formal/.lake/build/bin/no-lean
"$lean" --verify-relative "$s" "$d/index.graph"
"$lean" --spine-values "$d/index.graph" "$s" > "$d/index.values"
"$lean" --spine-proof "$d/index.values" "$s"
```

The result keeps the name in the query.

```
n = 1
%check one : (p n)
```

The Gold writer can find an assignment independently. Keep the graph
and record on the producer's side. Only the source uses literate
syntax, and changing even its prose changes the public plan.

```sh
k=proof/lean/.lake/build/bin/no-lean-projection
"$k" --prove-gold-spine padded "$s" "$d/index.gold"
"$k" --verify-gold-spine padded "$s" "$d/index.gold"
```

Under the [Gold assumptions](../../SOUNDNESS.md#lf-inhabitation-from-the-source-alone),
acceptance supports the existence of a binding and a proof at that
binding, relative to the declarations. It does not identify the Rust
graph. The source already reveals the only choice here. Real proofs
can disclose witness data even with padding.

An application can take a literal from the goal at the same site.
Save the following as `make.no` and run
`formal/.lake/build/bin/no-lean --spine-proof make.no`.

```no
p : nat -> type
mk : (0 i : nat) -> p i
%query p 37
```

The result is `%check (mk 37) : (p 37)`. Inserting `%synth n : nat`
before that query leaves `n` without a candidate. A whole numeral
binding can come from an earlier visible fact type or a
[direct comparison](../../formal/LFSequenceWindow.lean) that bounds
that very name. For example, the following source yields `n = 37`
and a separate `decide` proof for each query.

```no
%synth n : nat
%query lt 36 n
%query lt n 38
```

The upper bound can also reach an earlier choice through another
natural binding. Save this source as `chain.no` and run
`formal/.lake/build/bin/no-lean --spine-proof chain.no`.

```no
%synth x : nat
%synth y : nat
%query lt x y
%query lt y 2
```

The result binds `x` to `0` and `y` to `1` and checks both comparisons.
Even without an upper bound, a query can suggest a single fresh
value for each operand. For example, `%query ne x 0` can supply
`x = 1`. The planner keeps prior choices if the additions do not fit.

For a different example, add `known : p 37` before the binding and
change the query to `%query p n`. With `n = 37`, the graphs for
`%check (mk n) : (p n)` and `%check (mk 37) : (p n)` give distinct
records. Reading each record back preserves the argument as supplied.

### Computing two indices from one binding

A shipment contains three boxes and two loose screws. The packing
slips allow four or seven screws per box. The audit of six boxes
requires seven. Search and reopen Rust's graph on the same source.

```sh
d=$(mktemp -d)
s="$d/slip.no"
cat > "$s" <<'NO'
shipped : nat -> type
red : shipped 14
blue : shipped 23
%synth n : nat
%query shipped (add (mul 3 n) 2)
counted : nat -> type
audit : counted 42
%query counted (mul 6 n)
NO
lean=formal/.lake/build/bin/no-lean
"$lean" --spine-proof "$s"
target/release/no --proof-graph "$s" > "$d/graph"
"$lean" --verify-relative "$s" "$d/graph"
"$lean" --spine-values "$d/graph" "$s" > "$d/values"
"$lean" --spine-proof "$d/values" "$s"
```

Both answers bind `n = 7` and use `blue` at `shipped 23` and `audit`
at `counted 42`. The planner subtracts two from each slip and divides
by three, keeping only exact natural results. The audit can constrain
the same binding even though its declaration comes later. Removing
the final query leaves both choices available.

[Graph checking](../../LF.md#checking-a-proof-relative-to-declarations)
also handles expressions that the planner cannot invert. A valid
graph can therefore fall outside the finite source plan.

### A comparison can constrain an earlier choice

The types of `one` and `two` supply the candidates `1` and `2` for `n`.
The comparison in `accept decide` can also supply `3`, the first
value above `1` missing from those facts.

```sh
d=$(mktemp -d)
s="$d/check.no"
cat > "$s" <<'NO'
mark : nat -> type
one : mark 1
two : mark 2
q : nat -> type
%synth n : nat
accept : lt 1 n -> q n
%query q n
NO
lean=formal/.lake/build/bin/no-lean
"$lean" --spine-proof "$s" > "$d/answer"
cat "$d/answer"
target/release/no-check --verify-proof "$d/answer" "$s"
```

The result keeps the name in the goal.

```
n = 2
%check (accept decide) : (q n)
```

The plan requires `1 < n` only when the proof uses this `decide`.
Add a separate assumption after the query. Queries see the complete
signature, so `direct` can prove `q n` even for `n = 1`.

```sh
echo 'direct : q n' >> "$s"
printf 'n = 1\n%%check direct : (q n)\n' > "$d/direct"
target/release/no-check --compile-proof "$d/direct" "$s" > "$d/graph"
"$lean" --spine-values "$d/graph" "$s" > "$d/values"
"$lean" --spine-proof "$d/values" "$s"
```

Under the [Gold assumptions](../../SOUNDNESS.md#lf-inhabitation-from-the-source-alone),
a source-only proof supports a consistent binding and query proof
relative to the declarations. The claim leaves the caller unspecified,
though the proof bytes can disclose it. Both `2` and `3` work in the
first request. The modified source requires a new plan and proof.

### Open query patterns

A repeated variable asks for the same operand in both positions.
In this example `cross` proves a different judgment. The other three
facts match, giving two possible answers.

```sh
d=$(mktemp -d)
s="$d/pair.no"
cat > "$s" <<'NO'
a : type
x : a
y : a
pair : a -> a -> type
cross : pair x y
both : pair x x
again : pair x x
other : pair y y
%query pair X X
NO
k=proof/lean/.lake/build/bin/no-lean-projection
"$k" --prove-gold-spine plain "$s" "$d/pair.gold"
"$k" --verify-gold-spine plain "$s" "$d/pair.gold"
```

Under the [Gold assumptions](../../SOUNDNESS.md#lf-inhabitation-from-the-source-alone),
acceptance supports the existence of a closed instance and a proof
of it. The verdict leaves both choices open. The proof bytes can
disclose them. Replacing `X X` with `_ _` gives two independent slots
and also allows `cross`. Each query has its own variables.

The [planner](../../formal/LFSequenceRows.lean) first tries named proofs
visible in the completed signature. It fills variable positions from
the declared result type and keeps fixed operands as written.
A fact of type `pair pick x` can supply `pair X X` when the selected
earlier binding `pick` agrees with `x`. The wider table can offer the
same fact at `pair pick x` and `pair pick pick`. Both alternatives
carry the equality condition. An unrelated fact carries no such
obligation.

A supplied graph must match both the chosen goal and the proof term
exactly. For example, `both` and `again` prove the same goal but yield
distinct records. If a fact has type `p pick` and the pattern is `p X`,
a graph using that fact at `p x` also fails projection, even when those
types are convertible. Use [public graph verification](#checking-a-public-lf-graph)
to check a specific answer.

#### Applying a dependent rule

The planner can apply a visible function to several named arguments.
Try a rule whose first argument fixes both the next premise and the
result of the query.

```sh
d=$(mktemp -d)
s="$d/send.no"
cat > "$s" <<'NO'
a : type
x : a
p : a -> type
q : a -> type
px : p x
send : {0 k : a} -> p k -o q k
%query q X
NO
formal/.lake/build/bin/no-lean --spine-proof "$s" > "$d/answer"
cat "$d/answer"
target/release/no-check --verify-proof "$d/answer" "$s"
```

The writer prints `%check (send {x} px) : (q x)`. The braces supply
the hidden argument `k`. Choosing `x` makes the next premise `p x`,
so `px` completes the proof and `X` receives `x`. A ground query
`%query q x` can use the same proof. For a binding with goal
`p x -o q x`, the planner can stop at `send {x}`.

If adding applications exceeds the work or size limits, the planner
keeps the earlier choices. When new choices change the plan, regenerate
proofs against that plan.

#### Passing a function

A hidden argument can determine what a callback is allowed to do.
Save this example as `lift.no` and run
`formal/.lake/build/bin/no-lean --spine-proof lift.no`.

```no
u : type
v : type
token : type
tag : type -> type
lift : {0 a : type}. (a -o v) -> tag a -> token
ku : tag u
kv : tag v
%query token
```

One possible answer is `%check (lift {v} (X0 => X0) kv) : token`.
Choosing `v` makes the function's domain and codomain agree. Its
linear input is used once. The same choice requires a proof of
`tag v`, which `kv` supplies. The printed braces keep the actual
type argument visible in the proof text.

### One caller satisfying open equations

In [drift.lno](../../examples/drift.lno) the meter must log the readings
in the specified order. Either sign convention is allowed for the
difference. After building the tools, run from the checkout root.

```sh
d=$(mktemp -d)
s=examples/drift.lno
k=proof/lean/.lake/build/bin/no-lean-projection
"$k" --prove-gold-spine padded "$s" "$d/meter.gold"
"$k" --verify-gold-spine padded "$s" "$d/meter.gold"
```

Supply a checked graph between the source and the new proof path to
select its exact caller. Verification takes the original source and the
packet alone. Its claim is that **some LF caller satisfies all supported
equations**. In this example the compiler already constructs one by
choosing the first checked term for each free component. Acceptance
does not identify a caller or establish the prover's knowledge, prior use or commitment
to one. Use public inputs only. Experimental proofs can disclose data.

If no private choice remains, as in [ticket.lno](../../examples/ticket.lno),
the two Gold commands decline the request. Use
`formal/.lake/build/bin/no-lean --spine-proof examples/ticket.lno`
to display the public caller.

When the equation compares two outputs, the choices can depend on each
other. In [polarity.lno](../../examples/polarity.lno) each display can
swap the leads. They must both use the same order. Check the supplied
caller in either proof mode.

```sh
d=$(mktemp -d)
s=examples/polarity.lno
k=proof/lean/.lake/build/bin/no-lean-projection
printf '%s\n' 'meter = read x y => <read y x, read y x>' > "$d/caller"
target/release/no-check --compile-proof "$d/caller" "$s" > "$d/graph"
"$k" --prove-gold-spine plain "$s" "$d/graph" "$d/meter.gold"
"$k" --verify-gold-spine plain "$s" "$d/meter.gold"
```

Omit the graph to request bounded search. A comparison plan can compile
even if no tuple meets its equations. Only a proved inconsistency rules
out a caller within the compiled choices. A search limit leaves that
question open. The reader checks the packet against the full source
without running the solver.

### Checked class dispatch

In [the theme example](../../examples/theme.lno), the instance defines
`background` before `foreground`. The class fixes the dictionary order.
After [building the tools](#checking-integer-openings-and-native-projections-in-lean),
run these commands from the checkout root.

```sh
d=$(mktemp -d)
s=examples/theme.lno
k=proof/lean/.lake/build/bin/no-lean-projection
printf '%s\n' 'swatch = <foreground, background>' > "$d/term"
target/release/no-check --compile-proof "$d/term" "$s" > "$d/theme.dag"
"$k" --prove-gold-spine plain "$s" "$d/theme.dag" "$d/theme.gold"
"$k" --verify-gold-spine plain "$s" "$d/theme.gold"
```

Look for `proof of inhabitation from checked class instances with coherent dispatch`
under the [hash binding and sampling assumptions](../../SOUNDNESS.md#lf-inhabitation-from-the-source-alone).
The writer checks the graph against the source. The reader needs only
the public sources, mode and proof. Try `swatch = <background, foreground>`
in a fresh directory. Both orders use the same public plan and give
different openings. Verification leaves the order open. A pair of
constructors such as `<black, white>` makes no method call and fails
projection. **Proofs can disclose witness data**, even in padded mode.

Use the [closed class fragment](../../LF.md#checking-class-methods-in-a-closed-proof).
Every helper and instance must check, including unused ones. The caller
must refer to a method, directly or through a helper. A helper can
discard the result of a call. For calls across files, directly import
each module supplying the method or helper, its
concrete type or its instance.
The two initial single-class searches specialize a call when its
final result determines the carrier. If neither builds a candidate,
the ordered dictionary planner also considers visible carriers whose
calls return another type. A supplied graph then passes both checks.
An existing plan always wins, even when it excludes the supplied graph.
The planner supports local variables, visible nullary constructors, applications, linear and
unrestricted lambdas, and additive pairs.
The planner can miss valid graphs. The plan format requires at least
one private slot and one gate. A refusal leaves inhabitation open.

For [the dispenser](../../examples/dispenser.lno), the carrier is
`dispenser` and the result is `lamp`. Try both callers with the
same public source.

```sh
d=$(mktemp -d)
s=examples/dispenser.lno
k=proof/lean/.lake/build/bin/no-lean-projection
for method in readLamp afterFeed; do
  printf 'inspect = x => %s x\n' "$method" > "$d/caller"
  target/release/no-check --compile-proof "$d/caller" "$s" > "$d/$method.dag"
  "$k" --prove-gold-spine plain "$s" "$d/$method.dag" "$d/$method.gold"
  "$k" --verify-gold-spine plain "$s" "$d/$method.gold"
done
```

Both report
`proof of inhabitation from checked class instances with ordered dictionary dispatch`.
The reader rebuilds the plan from the
source before reading the proof. The direct call needs only `panel`.
`afterFeed` needs `feeder` followed by `panel`. The grouped planner
requires a visible carrier and a local or directly imported instance
for each constraint. The verdict leaves the caller and lamp color open.

Omit the graph to use a [minimum-size caller](../../formal/ClassAssignmentSound.lean)
from the same plan. For the dispenser this chooses the bare `readLamp`
with one implicit dictionary. To inspect the assignment or run the
writer directly, use the same `s`, `d` and `k` as above.

```sh
formal/.lake/build/bin/no-lean --spine-values "$s"
"$k" --prove-gold-spine padded "$s" "$d/chosen.gold"
"$k" --verify-gold-spine padded "$s" "$d/chosen.gold"
```

A published class dispatch plan already has such an assignment.
Gold admission and sampling can still fail. To inspect the caller
you supplied, read its record back before proving.

```sh
lean=formal/.lake/build/bin/no-lean
"$lean" --spine-values "$d/afterFeed.dag" "$s" > "$d/after.values"
"$lean" --spine-proof "$d/after.values" "$s"
```

This prints `inspect = X0 => afterFeed {dispenser} X0`. Omitting the
record displays the source-only choice. These commands use no proof
bytes. A caller can exceed the display budget and still have a valid
assignment.

### Checking a class function on one input

Here `step` sends `red` to `green`. To reach `amber`, call `step` twice
or use the helper `twice`. Both choices fit the same public plan.
Run from the checkout root after [building the tools](#checking-integer-openings-and-native-projections-in-lean).

```sh
d=$(mktemp -d)
k=proof/lean/.lake/build/bin/no-lean-projection
cat > "$d/find.no" <<'NO'
%use foundation
%data color : type where
  red : color
  green : color
  amber : color
%class action a where
  start : a
  step : a ⊸ a
twice : [action A]. A ⊸ A
twice x = step (step x)
%instance action color where
  start = red
  step c = case c of
    red => green
    green => amber
    amber => red
%synth findAction : refine (color ⊸ color) (f => eq color (f red) amber)
NO
target/release/no --proof "$d/find.no"
target/release/no --proof-graph "$d/find.no" > "$d/find.dag"
target/release/no-check --verify-proof "$d/find.dag" "$d/find.no"
"$k" --prove-gold-spine plain "$d/find.no" "$d/find.dag" "$d/find.gold"
"$k" --verify-gold-spine plain "$d/find.no" "$d/find.gold"
```

Look for `proof of an LF function satisfying the checked input/output constraint`.
Under the [Gold assumptions](../../SOUNDNESS.md#lf-inhabitation-from-the-source-alone),
this establishes that some linear function in the plan sends `red` to
`amber`. The verdict leaves the choice of calls open. **Proofs can
disclose witness data.**

Put `%use foundation` in the entry alone, after imports and opens and
before declarations. Use the same parameterless data type throughout
the goal. All its constructors must be visible and take no arguments.

The solver can return `findAction = b x => x twice (p x' => x')`.
Here `x` is the continuation that receives the function `twice` and
its erased equality proof. To supply a lambda yourself, compile
an explicit package and use a fresh output path.

```sh
cat > "$d/term" <<'NO'
findAction = pack (color ⊸ color) (f => eq color (f red) amber)
  (x => twice x) (refl color amber)
NO
target/release/no-check --compile-proof "$d/term" "$d/find.no" > "$d/written.dag"
"$k" --prove-gold-spine plain "$d/find.no" "$d/written.dag" "$d/written.gold"
"$k" --verify-gold-spine plain "$d/find.no" "$d/written.gold"
```

For a single call, `twice` and `x => twice x` give distinct assignments.
Use a lambda for a longer chain such as `x => step (step x)`. Each
call must use a visible linear method or a visible helper that refers
to a method, possibly through earlier helpers.

With `n` constructors the plan allows one to `n` calls, including
repeats. Each helper counts as one call. The ordinary `no` solver can
still return a graph outside this fragment or exceed the
[planner's limits](../../formal/README.md#class-functions-on-finite-data).

**Compatibility.** The plan binds the exact source bytes. Regenerate the
plan, assignment and proof after rewriting a helper with bracketed
constraints. Do the same for plans that predate the function form bit.
If you already have that bit, the
[balanced sums](../../formal/README.md#class-functions-on-finite-data)
change the plan when any incoming or outgoing row has at least four
edges, counting stop edges. Rerun `--spine-plan` and `--spine-values`
for those plans. Even with unchanged rows, [comparison lowering](../../PROOFS.md#updating-proofs-after-comparison-lowering)
requires fresh Gold proofs for these refinements.

### Checking one function on several inputs

Two steps restore a barrier whether it started lowered or raised.
Putting both observations inside one `refine` requires
[one shared function](../../LF.md#one-function-for-both-barrier-positions).
Run from the checkout root with the [proof tools](#checking-integer-openings-and-native-projections-in-lean)
and [`no-lean`](../../formal/README.md#checked-specifications) built.

```sh
d=$(mktemp -d)
k=proof/lean/.lake/build/bin/no-lean-projection
cat > "$d/restore.no" <<'NO'
%use foundation
%data barrier : type where
  lowered : barrier
  raised : barrier
%class action a where
  step : a ⊸ a
twice : [action A]. A ⊸ A
twice x = step (step x)
%instance action barrier where
  step b = case b of
    lowered => raised
    raised => lowered
%synth restore : refine (barrier ⊸ barrier)
  (f => eq barrier (f lowered) lowered & eq barrier (f raised) raised)
NO
lean=formal/.lake/build/bin/no-lean
"$k" --prove-gold-spine plain "$d/restore.no" "$d/restore.gold"
"$k" --verify-gold-spine plain "$d/restore.no" "$d/restore.gold"
```

For this refinement, omitting the graph asks the writer to find
a shortest **nonempty** chain satisfying all observations. Each
specialized method or helper call costs one. Lean picks `twice` over
`x => step (step x)` even though the helper body also takes two steps.

Under the [Gold assumptions](../../SOUNDNESS.md#lf-inhabitation-from-the-source-alone),
verification establishes that some nonempty chain meets both equations.
It leaves the chain and its length open.
**Proofs can disclose witness data**, even in `padded` mode.

To inspect the assignment separately, `--spine-values SOURCE` runs the
[same search](../../formal/README.md#searching-for-a-class-function)
and prints a full `$values` record. Check it against the source plan.

```sh
"$lean" --spine-plan "$d/restore.no" > "$d/plan"
"$lean" --spine-values "$d/restore.no" > "$d/values"
"$lean" --link-spine "$d/restore.no" "$d/plan" "$d/values"
```

To check a particular function, supply its graph. Here the direct
checker evaluates the function at **both** inputs. The writer uses
the two calls as supplied, even though `twice` is shorter.

```sh
echo 'restore = b k => k (x => step (step x)) <refl barrier lowered, refl barrier raised>' > "$d/term"
target/release/no-check --compile-proof "$d/term" "$d/restore.no" > "$d/restore.dag"
target/release/no-check --verify-proof "$d/restore.dag" "$d/restore.no"
"$lean" --verify-closed "$d/restore.no" "$d/restore.dag"
"$k" --prove-gold-spine plain "$d/restore.no" "$d/restore.dag" "$d/written.gold"
"$k" --verify-gold-spine plain "$d/restore.no" "$d/written.gold"
```

Try removing the two lines defining `twice` and running
`target/release/no --proof "$d/restore.no"`. The
[ordinary solver](../../LF.md#choosing-a-synthesis-depth) can return
the identity `x => x`. This solves the LF goal but makes no class call.
If you supply that identity graph from `--proof-graph`, both
`--spine-values DAG SOURCE` and the writer reject it without searching.
Omit the graph and Lean finds two calls to `step`.

If you also change `lowered => raised` to `lowered => lowered`,
every call leaves the barrier lowered. The diagnostic
`no permitted nonempty class-function path matches the observations`
rules out all nonempty chains of the admitted calls, even beyond the
plan's length bound. Other LF terms remain possible.

With `n` constructors and `d` distinct starting positions, the planner
first allows up to `n^d` calls. The barrier plan allows four, and
`twice` counts as one. If the original plan fails to compile, the planner
uses [distinct requested outputs](../../formal/README.md#class-functions-on-finite-data)
to try a tighter bound. The source alone determines the plan. If any
nonempty chain works in the compiled table, one fits the chosen bound.
The direct checker can accept longer chains within its own budgets.

The bound cannot exceed 4,096 calls. The entire plan must fit
4,096 slots, 16,384 gates and 256 KiB. Repeated observations still
count toward evaluation work. An unsupported source or a planning
failure leaves existence open. A [successful search](../../formal/GoldLFSearchSound.lean)
prepares the writer in either mode. Sampling can still fail. To use
`padded`, select it at both ends.

### Checking a reversing relay

The [winch](../../examples/winch.lno) must stop in neutral, lower
its hook on `wind` and raise it on `unwind`. A single function from
`selector` to `motion` must meet all three observations. The helper
`reversed` needs both the relay and the monitor. Its expanded body
uses the same operations directly.

```sh
d=$(mktemp -d)
s=examples/winch.lno
k=proof/lean/.lake/build/bin/no-lean-projection
tests='f => eq motion (f neutral) stopped & (eq motion (f wind) falling & eq motion (f unwind) rising)'
evidence='<refl motion stopped, <refl motion falling, refl motion rising>>'
printf 'test = pack (selector ⊸ motion) (%s) (reversed) %s\n' "$tests" "$evidence" > "$d/helper"
printf 'test = pack (selector ⊸ motion) (%s) (x => readHook (invert x)) %s\n' "$tests" "$evidence" > "$d/expanded"
for p in "$d/helper" "$d/expanded"; do
  target/release/no-check --compile-proof "$p" "$s" > "$p.dag"
  formal/.lake/build/bin/no-lean --verify-closed "$s" "$p.dag"
  "$k" --prove-gold-spine plain "$s" "$p.dag" "$p.gold"
  "$k" --verify-gold-spine plain "$s" "$p.gold"
done
```

Look for `proof that one linear LF function satisfies every listed observation`.
The verifier uses the source and proof alone under the
[Gold assumptions](../../SOUNDNESS.md#lf-inhabitation-from-the-source-alone).
The two callers give different records under the same public plan.
A supplied graph must pass direct checking and fit that plan.
Changing an observation changes the statement. Proofs can disclose
witness data. For another example, see [the dispenser](../../LF.md#reading-the-panel-after-feeding).

Omit the graph to search for a shortest nonempty sequence of
registered calls. Each use of a helper counts once. On this goal,
the single call to `reversed` wins. Read back the record of the
expanded caller to compare it with that solution.

```sh
lean=formal/.lake/build/bin/no-lean
"$lean" --spine-proof "$s"
"$lean" --spine-values "$d/expanded.dag" "$s" > "$d/expanded.values"
"$lean" --spine-proof "$d/expanded.values" "$s" > "$d/read.term"
target/release/no-check --verify-proof "$d/read.term" "$s"
"$k" --prove-gold-spine plain "$s" "$d/chosen.gold"
"$k" --verify-gold-spine plain "$s" "$d/chosen.gold"
```

Readback uses a Church package and one identity proof per equation.
It preserves the selected function, including a bare method or a
lambda. The writer uses the assignment directly and can work even
when the displayed text would be too large.

When the full table exceeds a planning limit, the source alone can
select a smaller layout that keeps the types on possible routes from
input to output. With either layout, a successful search or graph
projection [prepares the writer](../../formal/GoldLFSearchSound.lean)
in both modes. To try `padded`, use it for both proving and verification.
Sampling can still fail.

### Natural relation proofs

`--verify-gold` checks existence of an assignment to the public plan.
To check the [transparent natural query](../../formal/README.md#checking-a-source-relation)
as well, supply its source file (UTF-8, at most 256 KiB).

```sh
"$k" --verify-gold-relation plain "$source" "$plan" "$proof"
"$k" --verify-gold-relation padded "$source" "$plan" "$proof"
```

[GoldRelation.check](../../formal/GoldRelation.lean) checks one family
and one `%query` against the same plan before reading the proof. It
resolves supported `where` and `let` helpers, checks literal arguments
and preserves shared variables. Success means **some assignment within
the plan bounds satisfies the query**. The verifier needs no values
file and prints no grounded answer. This covers only the supported
natural fragment.

Both commands rely on hash binding and the challenge, agreement and FRI
sampling hypotheses. The [formal bound](../../formal/GoldAdmissionSound.lean)
for false queries uses an ideal oracle. The runtime and hash trust
boundary still applies. Proofs can disclose witness information.

### Fixing public arguments

A case file gives one or more `ARG=VALUE` entries on one line, separated
by whitespace. Natural queries may also use `NAME=VALUE` for declared
public locals. Number the displayed query arguments from 1. Each entry
must identify a distinct result. You may name either occurrence
of a shared variable once. A computed argument fixes its result and can
leave its operands private. Positional marks cannot target literals.

Here `1=4` makes the first argument public. The driver checks `4 < 10`
directly and keeps `y < 10` and `4 ≠ y` in the plan. The original
assignment `4 9` becomes `9`. Run from the checkout root with
`target/release/no` and the Lean driver built.

```sh
d=$(mktemp -d)
k=proof/lean/.lake/build/bin/no-lean-projection
cat > "$d/mix.no" <<'NO'
mix : nat -> nat -> type = x y => lt x 10 & lt y 10 & ne x y
%query mix X Y
NO
target/release/no --air 16 "$d/mix.no" > "$d/plan"
echo '1=4' > "$d/case"
echo '$values 4 9' > "$d/values"
"$k" --specialize natural "$d/mix.no" "$d/plan" "$d/case" \
  "$d/fixed" "$d/values" "$d/projected"
"$k" --prove-gold plain "$d/fixed" "$d/projected" "$d/proof"
"$k" --verify-gold-relation plain "$d/mix.no" "$d/plan" --public "$d/case" "$d/proof"
```

To require particular arguments in the source, prefix each one with
`public`. Marking a parenthesized expression publishes its result. The
case file must name exactly the marked positions and locals in any order.
Even when two positions share a wire, only the marked position may be
used. An unmarked query still allows a caller-selected case.

For the same plan and assignment, the following prints only `1=4` and a
newline to the case file. `--publish` checks the full assignment before
releasing values. It refuses unmarked sources, marked literal arguments and
multiple marks on the same wire.

```sh
sed 's/^%query mix X Y/%query mix public X Y/' "$d/mix.no" > "$d/marked.no"
"$k" --publish natural "$d/marked.no" "$d/plan" "$d/values" > "$d/shown"
"$k" --verify-gold-relation plain "$d/marked.no" "$d/plan" --public "$d/shown" "$d/proof"
```

A natural family can mark a scalar in its outer `where` group. For
example, `--publish natural` with the original record `$values 2` prints
`square=4` for this source.

```text
digit : nat -> type
digit x = lt x 10
  where
    public square = mul x x
%query digit X
```

The original plan checks only `x < 10`. The publisher and verifier
rebuild the missing multiplication from the marked definition and check
its output against the case. Use the original plan and record throughout
publication and specialization. Every new intermediate must fit the
original width. A named literal is checked directly against the case.

With both kinds of marks, `--publish` prints positional entries first and
names in declaration order. Signed queries support only positional marks.

The verifier rebuilds the [specialized statement](../../formal/PublicStatement.lean)
from the **original** source and plan plus the case. It needs neither
assignment file. Both commands [propagate](../../formal/PublicPropagate.lean)
known values through equalities in either direction and through sums
and products with both operands known. They replace derived public wires
with literals, check each fully determined gate and keep every gate
that still reads a variable. A public result alone can leave a
multiplication to prove. The reduced plan determines the packet count
and mode limits. Regenerate any proof whose specialized plan changed.

Omit both assignment paths for plan-only output. When no equations
remain, omit **all** output paths. The driver checks satisfaction
exactly and rejects proof files. Unused variables may remain free, so
success identifies no particular assignment. For example, run

```sh
echo '1=4 2=9' > "$d/both"
"$k" --specialize natural "$d/mix.no" "$d/plan" "$d/both"
```

For signed queries use `--specialize signed BITS` with the original
`--signed-air` plan and, for projection, its `--signed-air-values` record.
Use signed source values in the case file. For a marked source,
`--publish signed BITS SOURCE PLAN VALUES` reads the full arithmetic
record and prints those values in their signed source form. Verify with
`--verify-gold-signed MODE BITS SOURCE PLAN --public CASE PROOF`.

The case file is limited to 256 KiB and 4,096 entries. Output files
must be new and distinct. The driver checks the original assignment
and removes both supplied and inferred public values from the record
before writing either file. The two writes are
separate. Use the files only after a successful exit.

### Proving directly from a marked query

Use `--prove-gold-public` with the marked source, original plan, full
assignment and a fresh proof path. The [writer](../../formal/PublicAdmission.lean)
first specializes the plan and projects the assignment in memory.
Both sides select the effective plan from that residual. The writer makes
one issuance attempt. Only after the proof file closes successfully
does it print exactly the `--publish` line. For the example above, run

```sh
"$k" --prove-gold-public plain natural "$d/marked.no" "$d/plan" "$d/values" \
  "$d/marked.gold" > "$d/marked.case" &&
"$k" --verify-gold-relation plain "$d/marked.no" "$d/plan" \
  --public "$d/marked.case" "$d/marked.gold"
```

For signed queries replace `natural` with `signed BITS` and verify with
`--verify-gold-signed MODE BITS` as above. Use the same `plain` or
`padded` mode at both ends. **Proofs can disclose witness data.**
Check the exit status before sharing either file. If no equations
remain, the command refuses issuance. Use `--publish` followed by
`--specialize` without output paths for an exact check.

### A receipt and five seating blocks

The [purchase](../../examples/purchase.no) asks for a function that
spends one ticket and returns a receipt for the same station. It
assumes the declared operations, including `pay`. The
[seating query](../../examples/seat-blocks.no) asks whether five
rectangular blocks can total 600 seats. It permits zero dimensions.

#### Issue and verify two real proofs

Run from the checkout root after the [build](#checking-integer-openings-and-native-projections-in-lean)
above. The LF writer searches for a caller. For seating, supply five
positive pairs of dimensions followed by the intermediate values in
plan order. The block sizes are 100, 120, 120, 100 and 160. This uses
`--air` to compile the query and works even if a separate search for
dimensions exhausts its budget.

```sh
k=proof/lean/.lake/build/bin/no-lean-projection
d=$(mktemp -d)
s=examples/purchase.no
q=examples/seat-blocks.no
target/release/no --air 512 "$q" > "$d/seats.plan"

"$k" --prove-gold-spine padded "$s" "$d/purchase.gold" &&
  "$k" --verify-gold-spine padded "$s" "$d/purchase.gold"

printf '%s\n' '$values 10 10 8 15 5 24 4 25 8 20 100 120 220 120 100 220 160 380 600' > "$d/seats.values"
"$k" --prove-gold padded "$d/seats.plan" "$d/seats.values" "$d/seats.gold" &&
  "$k" --verify-gold-relation padded "$q" "$d/seats.plan" "$d/seats.gold"
```

Under the [proof assumptions](../../SOUNDNESS.md), the first verifier
establishes inhabitation relative to the declarations. It leaves open
whether the caller uses `credit` or widens `coins`. The second verifier
establishes that some bounded assignment satisfies the seating query.
It needs only the source, plan and proof. **Proofs can disclose witness
data.** Use public examples.

#### Run the optional simulator

The [sample](SeriesSample.lean) takes only the two public sources and
the seating plan. To run it independently, use a fresh directory after
the same build.

```sh
(cd proof/lean && lake --wfail build series-sample)
d=$(mktemp -d)
target/release/no --air 512 examples/seat-blocks.no > "$d/seats.plan"
proof/lean/.lake/build/bin/series-sample examples/purchase.no \
  examples/seat-blocks.no "$d/seats.plan"
```

The caller requests the receipt first. On approval it checks that a
longer reply to an earlier oracle query preserves the original prefix,
then requests the seating proof. Expect model decisions `[true, true]`.
A second run forces a first refusal and stops before releasing the
seating frame.

The sample uses fixed test bytes and a zero background stream. Its
frames and simulated oracle replies stay in memory. These decisions
establish neither claim and supply no files for external verification.
[SeriesSample.audited](SeriesSample.lean) compares transcript distributions
under the [ideal model](../../SOUNDNESS.md#different-statements-on-one-suite).
It assumes a sufficiently large finite ideal oracle, independent uniform
tapes and eligible inputs fixed before the first query.

[SeriesSample.after_receipt](SeriesSample.lean) also allows the seating
input to depend on the issued receipt bytes. That choice must be eligible
for every receipt the first writer can issue. A refusal stops the caller
before it selects a seating input. The [comparison](../../SOUNDNESS.md#choosing-each-private-input-from-the-public-history)
still requires an eligible seating input to exist. It covers public
statements, files, refusals, verdicts and oracle traffic. The deterministic
run gives no estimate of that bound or privacy guarantee for real files.

[SeriesSample.handles](SeriesSample.lean) preserves that bound for the
prepared writer and reader loops. The first writer can use a graph or
a successful source-only search. [stop_refusal](SeriesSample.lean)
shows that a refused receipt needs no second tape. These statements
assume reliable handles and the same ideal sampling model.

## Pinned exact replay

Pin the root and the original plan independently. Use a full `$values`
record or its canonical `$boundary` and the same 32-byte nonce.

```sh
"$k" --verify-exact "$root" "$plan" "$record" "$nonce"
```

[NativeExact](../../formal/NativeExact.lean) checks all integer gates
and the pinned digest of the expanded assignment. This works for
comparison-only plans too. It discloses the record and checks no LF
source judgment. It needs no field, trace, proof or layout. Use the
canonical exported plan syntax accepted by the Lean plan reader.
The digest covers the exact plan bytes, including the final newline
when present.

To recover the grounded answer from that same pinned opening, supply a
[supported natural query](../../formal/README.md#checking-a-source-relation).
Both record formats work. No FRI proof or statement is needed.

```sh
"$k" --verify-exact-relation "$root" "$source" "$plan" "$record" "$nonce" > answer.proof &&
  target/release/no-check --verify-proof answer.proof "$source"
```

On success stdout contains only the `%check decide` command and any
`%inputs` line needed for computed arguments. This discloses the answer
and those inputs. [NativeExact.relation_ground](../../formal/NativeExact.lean)
ties the result to the exact words checked against the pin, including
literals and reconstructed intermediates. Keep the root check when
passing the result to another reader. The certificate alone carries no
commitment.

## Signed queries

For the [signed fragment](../../formal/README.md#checking-a-signed-relation),
fix the source width and use the exact `--signed-air` output, including
its final newline. This plan retains comparisons. The older `--signed-plan`
emits the expanded ring for `--link-signed`. At eight bits, signed source
values and intermediates must fit −128 through 127. The 16-bit natural
plan allows room for scratch values.

After the [signed build](../../PROOFS.md#signed-arithmetic) and the
[Gold build](../../PROOFS.md#experimental-assignment-proofs-with-no-gold),
try the same assignment both ways.

```sh
d=$(mktemp -d)
s=formal/.lake/build/bin/no-lean
k=proof/lean/.lake/build/bin/no-lean-projection
r=proof/target/release/no-replay
source=examples/signed.no
"$s" --signed-air 8 "$source" > "$d/plan"
echo '$values -3 -5 2 -7' > "$d/answer"
"$s" --signed-air-values 8 "$source" "$d/answer" > "$d/record"
proof/target/release/no-gold prove plain "$d/plan" "$d/record" "$d/proof"
"$k" --verify-gold-signed plain 8 "$source" "$d/plan" "$d/proof"
root=$("$r" --commit "$d/plan" "$d/record" "$d/nonce")
"$k" --verify-exact-signed "$root" 8 "$source" "$d/plan" "$d/record" "$d/nonce"
```

[Gold verification](../../formal/GoldAdmissionSound.lean) checks existence
under the same ideal assumptions and mode limits as above. It reads no
record. [Exact verification](../../formal/NativeExact.lean) checks a full
or compact opening against the independently pinned root and prints the
ground answer, including any `%inputs`. For `(X*X)`, those inputs distinguish
`-2` from `2` even when both display `4`.

## Linked projections

Both linked checks require the proof, a full `$values` or compact
`$boundary` record and its nonce. Pin the root, plan and complete public
FRI statement independently.

```sh
"$k" --verify-projection "$root" "$plan" "$record" "$nonce" "$statement" "$proof"
```

`--verify-projection` links the proof to the plan and opened assignment.
`--verify-relation` also checks a
[supported natural-number query](../../formal/README.md#checking-a-source-relation)
such as `examples/pythagoras.no` against the plan. Unsupported LF sources
are rejected.

```sh
"$k" --verify-relation "$root" "$source" "$plan" "$record" "$nonce" "$statement" "$proof"
```

[`NativeRelation.verify`](../../formal/NativeRelation.lean) checks the decoded
query against the plan and returns the public grounded answer. The displayed
`%check` describes the claim under the reported checks. For a full opening,
retained ring gates still rely on the sampled proof. Use the separate
`no-lean --relation` command for exact replay of the full record.

The [driver](CheckProjection.lean) parses the canonical statement with
`NativeFri.parse` and derives the layout from the presence of the active
count, including zero. [NativeProjection](../../formal/NativeProjection.lean)
checks the opening against the pinned root, selects the late prime, checks
the sampled proof and compares the five outside evaluations with the plan.
On a full record it checks side comparisons and omitted definitions exactly.
The sampled proof covers retained ring gates. Compact reconstruction also
checks every integer gate exactly. This public check discloses the assignment.

An invalid input or failed check returns a nonzero status. The nonce must
be 32 bytes and the proof may be at most 2 MiB. This driver allows up to
256 draws per field challenge. Exhaustion rejects, even if a longer stream
would have succeeded. The standalone Rust `NO-FRI-4` and `NO-FRI-5`
commands keep their original unbounded inner sampler.

## Runtime boundary

The optional Lake package imports the formal verifier. Its hash functions
are parameters in the formal library. [RuntimeHash](RuntimeHash.lean) supplies
them to this executable and the optional test targets, including the
[known-answer checks](HashCases.lean).
The [C shim](hash.c) borrows a Lean byte array and allocates a fresh output.
The [Rust archive](hash.rs) fills it using only unkeyed BLAKE3 XOF and
SHAKE256 from the existing [locked dependencies](../Cargo.lock). The input
is a byte string and the count is in bytes. No statement, transcript,
challenge selection or acceptance logic is delegated to Rust. The shim also
creates the new proof file and writes the bytes returned by Lean.

The checker trusts the compiler, runtime and these hash implementations.
The build runs vectors covering empty and multi-block input, partial output
and multiple output blocks. These are interoperability checks. The library
axiom audit covers the parameterized Lean definitions and theorems. It does
not prove the linked hash implementations or the executable correct. The
ordinary `no-lean` and formal audit builds are unchanged.

## Disclosed quartic test

The FULL suite builds the separate [combined-packet-cases](CombinedPacketCases.lean)
target. For one triangle it rebuilds the retained header and hashes the
physical body before field selection. It takes the public table digest
as input, computes the outside point and linear replies, then derives
the challenges for both the honest and non-Boolean packet. Each round
draw absorbs the four canonical coefficients in the Rust byte stream.
The recorded field and draws serve as cross-checks. Changing the test
nonce or table digest must invalidate the fixture. This internal test
uses the unmasked rounds and checks the terminal by direct evaluation
on disclosed data. It does not verify the table or any FRI proof.
