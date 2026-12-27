# Quantitative LF in No

Run `no examples/linear.no`.

## Layout

No uses Haskell-style layout. The first token sets the column for top-level
declarations and commands. Start each on a new line in that column.
Indent continuation lines further. A `#` starts a line comment. Blank
lines and comments do not affect layout. Tab stops are eight columns
apart. End of file closes the last declaration.

Indent the [constructors or case arms](#data-declarations-and-case-analysis)
after `%data … where` or `case … of` beyond the enclosing declaration or
arm. The same rule applies to [methods](#type-classes) after `%class … where`
and `%instance … where`. Align the rest of the block with its first item.
Moving left of that column closes the block. Parentheses, brackets, braces
and additive pairs suspend the surrounding layout until the closing
delimiter. A nested `case` still has its own arm layout.

Layout ends declarations. In a [dependent type](#terms-types-and-quantities)
such as `1 x : A. B x`, the dot separates the binders from the result.
Indent a result that starts on the next line. The same layout applies to
[text certificates](#replaying-compiled-lf-evidence).

## Literate source files

Use `.lno` to interleave prose and No code. Try
`no examples/ticket.lno` to check [a choice of seat or refund](examples/ticket.lno).
The Rust tools preserve source line numbers and apply [layout](#layout)
across all code in the file.

- In Bird style, start each code line with `>` in column one. No replaces
  the marker with one space. Leave a blank line wherever prose meets
  Bird code. A line containing only `>` still counts as code.
- In LaTeX style, put `\begin{code}` and `\end{code}` in column one.
  Trailing text on either delimiter line is ignored. The code between
  them is read verbatim. No blank lines are required around the block.
  Nested, unmatched or unclosed delimiters are errors.

Both styles can share a file. The two spaces before `%norm` below
align it with `fare` after the Bird marker becomes a space.

```text
A reservation adds a flat fee to the price.

> fare : nat -o nat
> fare price =
>   add price 2

Check a ticket priced at 40.
\begin{code}
  %norm fare 40 : nat
\end{code}
The total is 42.
```

## Declarations and commands

| Form | Meaning |
| --- | --- |
| `x : A` | Introduce a constant, assumption or family |
| `x : A = t` | Check a transparent definition at the given type |
| `x = t` | Infer a type and check a transparent definition |
| `%contra g = f` | Derive a structural refutation map and validate its cut equation |
| `%synth f : A` | Find a checked definition for the goal type |
| `%use lists` | Load the checked polymorphic list declaration and enable bracket notation in LF terms |
| `%use constraints` | Open lists and the [checked global constraints](RELATIONS.md#global-constraints-on-lists) for natural numbers |
| `%use foundation` | Load the bundled equality, refinement and quotient interface |
| `%class action a where` | Declare [methods](#type-classes) for a type parameter `a` |
| `%instance action color where` | Implement the methods of `action` for `color` |
| `%check t : A` | Check an explicit term |
| `%norm t : A` | Check a term and read back its normal form |
| `%find h through n : A` | Search for and check a natural counterexample |
| `%block b : block {1 h : a}` | Declare a graded block of local hypotheses |
| `%worlds (b) (p _ _)` | Check hypothetical extensions against a family’s context schema |
| `%covers p +X -Y` | Check one layer of frozen constructor inputs in the empty world |
| `%freeze p q` | Reject new constructors and incoming product dependencies for these families |
| `%terminates X (p X _)` | Check direct recursive descent on a known input |
| `%mode p +X -Y` | Check input and output dependencies in direct LF clauses |
| `%query goal` | Search the executable fragment |
| `%query all goal` | Enumerate ground answers |
| `%rule label : premises -> goal` | Install a [search-only clause](RELATIONS.md#constraint-rules) for a predicate outside the LF signature |

Definitions are nonrecursive. Lambdas and evidence such as `decide` require
an expected type. See [search](RELATIONS.md) for typed proof reconstruction.

```
alpha : type
beta : type
f : alpha -o beta
g : alpha ⊸ beta
both : alpha ⊸ beta & beta =
  x => <f x, g x>
%check (x => fst (both x)) : alpha ⊸ beta
```

`f` and `g` have the same type. Both spellings of the linear arrow
require the function to use its argument exactly once.

## Equations and local definitions

Put a signature immediately before the equation for the same name.
Together they form one definition. A function with named arguments to
the left of `=` requires an explicit signature. Give the arguments
distinct names in binder order. A top-level signature on its own
declares a constant.

Run `no examples/quote.no` for a [choice of pickup or delivery](examples/quote.no).
The two projections give 42 and 47.

```no
quote : nat -o nat -> nat & nat
quote price = postage =>
  let delivered = add pickup postage
  in <pickup, delivered>
  where
    pickup = add price handling
    handling = 2

%norm fst (quote 40 5) : nat
%norm snd (quote 40 5) : nat
```

The `where` block belongs to the equation. Its definitions can see
`price` on the left of `=`. The lambda on the right binds `postage` only
in its body, so define `delivered` there with `let … in …`.

Align the definitions in a `where` or `let` block. Every local signature
needs a definition. Forward references such as `handling` are allowed.
No checks even unused definitions and rejects cycles, including through
type annotations and implicit arguments.

No counts resource use where each local name occurs. Here each
[alternative](#terms-types-and-quantities) uses `price` once through
`pickup`. Changing the delivery calculation to `add pickup pickup` would
consume the linear price twice in one branch.

The [independent Lean checker](formal/README.md#checking-a-source-relation)
accepts separate signatures and equations for scalar families. Its
natural reader also checks first-order `nat` helpers, including forward
references and nested `let` groups. See the [triangle with local
equations](tests/fixtures/triangle-locals.no). Linear helpers such as
the branches of `quote`, higher-order definitions and signed local
arithmetic remain outside this independent fragment.

### Publishing selected arithmetic values

In a bounded query, put `public` before a displayed argument to include
its value in the [public case](proof/lean/README.md#fixing-public-arguments).
A natural family can also mark a value in its outer `where` block.

```no
below : nat -> nat -> nat -> type
below x y bound = lt x bound & lt y bound
  where
    public total = add x y

%query below X Y public B
```

For `X = 3`, `Y = 4` and `B = 10`, the Lean driver's `--publish` command
prints `3=10 total=7`. The number 3 is the argument position. The case
also fits `X = 1` and `Y = 6`. The predicate never uses `total`, so the
original record has only three inputs. Specialization adds the equation
that checks `X + Y = 7`.

Every intermediate in a published calculation must fit the plan width.
Mark distinct results. A local function or a `let` binding cannot be
marked. The case must supply exactly the marked values. An unlisted
input may still be inferable from them.

## Modules

[imports.no](examples/imports.no) loads the sibling file
[arithmetic.no](examples/arithmetic.no). Directives precede declarations.
Plain and literate modules can import each other. `%import arithmetic`
looks for `arithmetic.no` or `arithmetic.lno` and rejects the import as
ambiguous if both exist.
Repository modules use lowercase names with underscores between words.
For example, `%import program_counter` loads `program_counter.no` and
makes `program_counter::alignBlock` available. The qualifier must match
the imported name exactly. Existing capitalized names still work.

```
%import arithmetic
%open arithmetic
%check arithmetic::double 21 : nat
%synth exact : square 9
%query square 16
```

Importing exposes qualified names. Opening also introduces short names,
adds object declarations to synthesis, and activates typed relational
clauses in opening order. For example, a proof of a query about
`arithmetic::square` can name `arithmetic::nine` with just the import.
Searching with those clauses also requires `%open arithmetic`, even
when the query uses the qualified name. Collisions are errors. Imports are direct.
Dependencies shared by several modules have one identity per kernel.
The loader rejects cycles and checks modules before checking the entry
file. Imported files can use `%use`, LF declarations, definitions, data
blocks, [classes and instances](#type-classes) and `%check`. Keep search
commands in the entry file.

Each invocation checks the dependency graph from the original source.
`no --proof` checks the imports once, then starts discovery and replay
from independent copies of the checked signature. Replay checks the
entry declarations again in order. The certificate supplies terms. The checked files,
including all imported assumptions, are the statement. Store the exact
sources alongside any certificate intended for later replay. A
[compiled certificate](#replaying-compiled-lf-evidence) also records
which declarations the evidence depends on.

[Startup](src/core/library.rs) checks the [unit definitions](src/core/units.no)
against the primitive kernel before the entry file's budget starts.
Each `%use` directive checks its bundled declarations
once in the shared kernel, using the caller's budget. Within a file,
`%use` makes the bundle's names available from that point on. Include
`%use lists` or `%use constraints` in each file that needs LF list literals. For example,
if `rows.no` uses lists and defines `empty : list nat = []`, a client
can write

```no
%import rows
%open rows
%use lists
%check empty : list nat
```

Opening `rows` exposes `empty`. Only the client's own `%use` exposes
`list`, the constructors and generated eliminators. The two files share
the exact same list type, including through diamond imports. Likewise
quotient reduction follows its checked declaration identities even
when an imported definition uses the foundation privately. Reopening
a bundle checks for conflicts with local and opened names. A failed
installation rolls back its declarations while retaining the cost of
the attempt.

### Replaying one statement repeatedly

A verifier checking several candidates for the same source can prepare
a [checked statement](src/core/statement.rs) in memory. The verifier
supplies the file path, entry text and step limit. The proof supplies
only evidence.

```rust
use no_core::lf_parse::Modules;

let files = Modules::load(path, source)?;
let mut statement = files.statement(source, budget)?;
let graph = statement.compile_proof(candidate)?;
let count = statement.replay(&graph)?;
```

For an entry with only queries, preparation checks the full signature
and lowers all queries. If the source asks for a binding with `%synth`,
`%find` or `%contra`, preparation checks through the first requested
type and saves the remaining source. Each replay checks that assignment
and resumes at the next declaration. A later type can mention the new
definition. Even a query written before the binding uses the completed
signature.

Each attempt has the same result and remaining step allowance as a fresh
replay under the same snapshot. Both success and failure discard temporary
declarations, terms and integers. A file edit requires a new snapshot.
The [one-shot commands](#replaying-compiled-lf-evidence) still check
the source directly. [Replay costs](PERFORMANCE.md#repeated-lf-replay)
separate this work from repeated certificate checking.

### Revising imports

The verifier owns each [checked import revision](src/core/modules.rs).
For example, a client with an in-memory source resolver can check a new
revision while keeping the previous one available.

```rust
let before = files.checked(budget)?;
let next = files.revision("Main", edited_source, read_module)?;
let after = before.recheck(&next)?;
let mut current = after.statement(edited_source)?;
let accepted = current.replay(candidate)?;
```

Resolution reads every reachable file once. Identical names and source
bytes permit reuse of a parsed header. Checking starts from the longest
unchanged prefix in dependency order, with its addresses, modes,
termination orders and remaining fuel. The entry always binds its
current imports and opens afresh.

After that prefix, the checker can also move an unchanged chain or
diamond of imports. For example, if an edit before `base` shifts its
addresses, both of its unchanged clients can move, followed by their
common importer. Each direct dependency needs a verified correspondence
with the old revision. The shared prefix and successful moves supply
these directly.

A fresh check can also restore this correspondence for later importers.
Suppose `bridge` imports `secret`, exports `n = 3` and checks a fact
about `secret` afterwards. An edit to that fact can leave every export
unchanged. The checker runs the new check in full and retains its actual
cost, declarations and settings. It compares the syntax through the last
declaration, including binder names, argument grades, complete integer
values, declaration roots and editor objects. Only the matching ranges
can be used by later files. Trailing checks grant no addresses.

If `bridge` instead exports `n = secret::value`, changing `value`
can leave every address in `bridge` unchanged. References into earlier
files must translate through verified ranges even when the old and new
addresses coincide. Without a match the importer is checked afresh.

Both revisions must contain only ordinary declarations and `%check`
after the headers from the end of the prefix through the file being
moved. A directive like `%freeze` can affect a family even outside
the direct imports. Implicit and signed elaboration settings must agree
on entry. The current header always determines visibility and open-name
conflicts.

The [kernel](src/core/relocate.rs) keeps addresses in the shared prefix,
rebases local addresses and interns integers by value. For each completed
move it records the old and new ranges of syntax nodes and binder names.
A reference through an imported definition can use those ranges even
when the underlying name is private. Only the verifier builds these maps.
They live for one revision and use space linear in the number of files.

An unmapped reference cancels the move. The checker charges the original
checking cost and takes the ordinary path if the remaining allowance is
at or below that cost. Editor revisions retain discovery costs.
Standalone replay excludes temporary search projections.

A failed edit leaves the old revision intact. A change to a private
definition can invalidate a graph even when the public type and the
importer's source stay the same. Each candidate still has to pass
[canonical replay](#replaying-compiled-lf-evidence). The
[relocation law](formal/ModuleRelocation.lean) models the address
translation for a checker whose inputs are the matched source,
dependencies and ambient state. The [differential test](tests/bench/revision.rs)
compares concrete LF revisions of numeric modules with the Lean model.

The [revision benchmark](tests/bench/bench_statement.rs) resolves a
diamond with 1,000 definitions in one branch. In a separate run using
`use = big::answer` as the proof, changing the small module before the
large one took 1.33 ms with prefix reuse alone and 0.39 ms with sibling
reuse. Reordering the imports took 1.29 ms and 0.26 ms. A change to
the shared private dependency still rechecks both branches and took
1.33 ms and 1.49 ms. These are medians of seven batches on CPU 8 of
an i9-12900K using Rust 1.87.0, including in-memory reads and graph replay.

```sh
cargo test --release --locked -p no --lib --features bench revision_cost -- --ignored --nocapture
```

## Terms, types and quantities

An LF name begins with an ASCII letter or `_`. Later characters may also
be digits or apostrophes. New constants start with a lowercase letter.
The syntax words `type`, `not`, `case`, `cases`, `inl`, `inr`, `fst`,
`snd`, `counter`, `unpack`, `cut`, `decide`, `let`, `in` and `where` are
reserved in terms and binders. You can still use `+in` as a `%mode`
label and `of` as a family name.
The prelude already declares `nat`, `add` and other primitives. A local
binder can shadow a global, so `0 add : nat. vec add A` uses that
index wherever `add` occurs in the body.

The arrows `=>`, `->` and `⊸` each form one token. You can type the linear
arrow as ASCII `-o` or Unicode `⊸` (U+22B8). No prints `⊸` in either case.
For example, `%norm nat -o nat : type` gives `ok %norm = (nat ⊸ nat)`.

Spaces and `#` line comments can separate tokens. The expressions
`x=>x` and `x => x` parse identically.
The binder dot works with or without spaces. `x : A.foo` and `x : A. foo`
have the same meaning. Write `A::foo` to name a member of module `A`,
even when a local type parameter is also called `A`.

Write `x y => body` for `x => (y => body)`. You can prefix a lambda with
`λ`, as in `λx y => body`. In `k x => x`, even `k` is bound.
To pass a lambda to a function, write `k (x => x)`. Within a case arm the
first `=>` separates the pattern from the expression. The name `fn` is
available like any other identifier.

- `type` classifies object types. Kinds may also be dependent products.
  Products range over objects. Quantity zero also permits types and type families.
  The classifier of `type` is private. The checker rejects `type : type`.
- Write `x y : A. B x y` to bind two names with the same domain `A`.
  Separate names with spaces. In `f x -> A`, the domain `f x` is a
  type-family application. Neither name is bound by the arrow.
- Separate typed groups with commas and put one dot before the result.
  No accepts both `0 a : type, x y : a, p : eq a x y. P x y p` and
  `(0 a : type, x y : a, p : eq a x y) -> P x y p`. It prints the open
  form. Each group enters scope after its domain, so later groups and
  the result can refer to earlier names.
- A grade applies to every name in its group and resets at each comma.
  Use `0` for erased arguments, `1` for linear arguments and omit the
  grade for unrestricted arguments. Above, `a` is erased and `x`, `y`
  and `p` are unrestricted. In `w x : nat. T w x`, both `w` and `x` are
  names. Inside typed braces, `w` is now a name too. If older code uses
  `{w x : nat}` for one unrestricted argument, change it to `{x : nat}`.
  The old spelling now binds two names.
- For object arguments `A ⊸ B` and `A -> B` abbreviate linear and
  unrestricted products. Application associates left, arrows associate
  right, and `&` binds tighter than arrows. Lambda terms check against
  expected products.
- `nat` literals share the solver's growable representation. Fully applied
  `add` and `mul` compute on closed numerals during conversion.
- `not A` is a first-class type. `not (not A)` converts to `A`.
  `cut p n` consumes complementary evidence and returns `void`.
  The prefix operations `not`, `fst`, `snd` and the two operands of `cut`
  take atoms. Parenthesize applications used in those positions.
- `<x, y>` offers a choice. Only one projection may consume a linear pair.
  A linear resource used once in each branch has demand one. A resource
  used once on only one side needs unrestricted permission.
- The checker uses de Bruijn indices, capture-avoiding substitution, beta
  reduction, definition unfolding and projection reduction. It has no
  recursive definitions. Conversion compares functions up to eta expansion.
  The LF step budget covers one file. In a file with queries, LF checking uses the default budget and `--steps` applies to each search. Use trusted input. Very deep terms can
  exhaust the native stack.

You can prefix a dotted telescope with `Π`. The dot separates the binders
from the result even inside a `%check`. The first command below checks
a dependent type against `type`. The second checks
a function against a dependent type. Parenthesize a dependent type passed
as an argument, as in `not (1 x : int. lt 0 x)`. Parentheses also clarify
nested domains such as `0 p : (i : nat. type). p 0 -o p 0`.

```no
%check 0 n : nat. lt n 2 : type
%check (λa x => x) : Π 0 a : type, 1 x : a. a
```

[Bidirectional checking](src/core/lf.rs) keeps a lexical telescope and a
residual set of live linear hypotheses. Syntax uses de Bruijn indices.
A variable at index `i` in a context of size `d` has level `d - 1 - i`.
A live linear lookup removes that level from the set. Its entry in the
telescope remains available to types, even under later binders. Checking
returns the residual. Inference returns a type and the residual.

The function passes its residual to a linear argument. An unrestricted
argument starts with no outer linear hypotheses. Erased arguments and
types can mention any in-scope variable without consuming it. Each
additive alternative starts with the same resources and must leave the
same residual. Leaving a lambda requires its linear input to be gone.
The [Lean resource model](formal/Usage.lean) proves that these checks imply
equal consumption along all branches and exactly one use per live linear
binder in its abstract syntax. The [quantitative checker](formal/Quantitative.lean)
computes that flow directly from typed evidence for the impredicative
propositional fragment. It uses separate indices for terms and type
parameters. It does not check the full dependent language.

For editor holes, [the usage tape](src/core/usage.rs) interns applications by
their demand edges and variables by level. Reverse sweeps add demand
along shared paths and scale each argument by its grade. A binder records
and removes its coordinate. An additive pair joins two summaries.
[Hole inference](src/core/elab.rs) compares the demands when the hole uses
each variable zero times and once. Since the operations are coordinatewise,
two traversals cover the whole context. The checker validates the filled
declaration independently.

### Experimental signed integers

The [integer example](examples/integers.no) explores one-way widening.
For `n : nat`, the explicit conversion `of_nat n : int` preserves the
value and usage of `n`. The elaborator can insert this conversion where
an argument of type `int` is expected. A signed result stays signed even
when its value happens to be positive.

```
shift : nat -o int -o int = n i => add n i
%norm shift 3 -4 : int
%check decide : lt (sub 3 8) 0
```

Here `shift 3 -4` computes `-1`. Fully applied `add`, `mul`, `lt` and
`ne` select signed arithmetic when an operand has type `int`. Two
natural operands retain the natural operation. Subtraction with `sub`
returns an integer. The choice of widening rules is experimental.

A supplied carrier can guide widening inside a later argument whose
type depends on it. With `%use lists`, `n : nat` and
`take : {0 a : type} -> list a -o nat`, the call `take {int} [n]`
elaborates like `take {int} [(of_nat n)]`. If the domain is fixed at
`list int` independently of `a`, write `[(of_nat n)]` explicitly.
The expected list type alone leaves `[n]` at `list nat`.

The Rust LF checkers support signed conversion and closed comparisons.
Use parentheses around negative query arguments, as in `%query reading (-3)`.
See [signed search](RELATIONS.md#signed-search) for bounded enumeration.
`%find` still enumerates naturals. A signed LF calculation can check
successfully even when it lies outside the
[bounded natural arithmetic fragment](PROOFS.md#supported-arithmetic).

### Multiplicity variables

The parser accepts concrete grades. The [Lean reference](formal/Multiplicity.lean)
can check families of specializations. In a live expression, `x => x`
works at grades `1` and `w`. Returning an erased input at grade `0` fails.

Let `p` be the grade at which `f` takes its input and `q` the grade for
`g`. The following table gives the demand on `x`.

| Expression | Demand | Conditions for linear `x` |
| --- | --- | --- |
| `g (f x)` | `q * p` | Both grades are `1` |
| `add (f x) (g x)` | `p + q` | One grade is `1` and the other is `0` |
| `<f x, g x>` | `join p q` | Both grades are `1` |

The middle example has two incomparable solutions. Solving for omitted
grades can retain both. Checking a universally quantified grade requires
the same term to work at every permitted assignment.

When variables range over `1` and `w`, [a symbolic check](formal/GradeSets.lean)
reduces each grade expression to `0`, `w` or a product of variables.
The empty product is `1`. A budget of `p*q` always covers a demand of
`p`. The reverse fails at `p = 1`, `q = w`. This test does not
enumerate assignments.

## Conversion and readback

[Conversion](src/core/nbe.rs) follows Edward Kmett’s
[IndicesAndLevels.hs](https://gist.github.com/ekmett/2082a22e16a4f9b16e301784fb4de0d5).
A lambda or product closes over a persistent skew binary environment.
Extending it takes constant time. Looking up an index takes logarithmic
time in the worst case. Applications of a rigid head retain a spine of
suspended arguments. Forcing an argument memoizes its value.

Conversion compares values directly. To compare two functions it supplies
both with a fresh variable at level `d` and continues at depth `d + 1`.
Level identity survives entry into a deeper scope. The evaluator has no
linear budget. Quantities are checked on the original syntax.

Run `no examples/levels.no` to see readback. The directive
`%norm (x => constant x) : nat -> nat -> nat` prints
`(_ => (_ => #1))`. Quotation converts the captured level zero to
index one at depth two. This diagnostic displays explicit core syntax
with a depth limit of 128. It checks the input and the quoted result
at the given type and cross-checks them by substitution. Head reduction
for elaboration and exposing products still uses syntax. See the
[comparison with substitution](PERFORMANCE.md#lf-conversion).

In the substitution check, each side reaches weak-head form independently.
The reducer retains an application only after reducing its function and
finding no contraction. If an application survives, its function and
every earlier function prefix have already been reduced. The checker
charges one step for each distinct pair of these prefixes it compares.
It still checks the arguments from left to right with fresh reductions.
Long calls can therefore fit a smaller `--steps` budget. The [measured
cutoff](PERFORMANCE.md#checking-a-quoted-call) includes both type checks
and the substitution check.

Unfolding can leave a term that needs an expected type where the
surrounding operation needs to infer one. For example, run

```
p : type = nat & nat
choose : p + p -o p = d => cases d (x => x) (y => y)
%norm (d => snd (choose d)) : (p + p) -o nat
```

The result is `(_ => snd (cases #0 (_ => #0) (_ => #0) : (nat & nat)))`.
The displayed type comes from checking the original operand. Readback
evaluates that type in the same environment as the operand, so an index
keeps its binding under substitution. The checker verifies the type
and checks the operand at that type with the current linear resources.
Evaluation and substitution compare the terms without annotations.

These annotations belong to the diagnostic. Source and proof syntax
are unchanged. Writing `snd (cases d ...)` directly still lacks an
expected result type for `cases`. Readback can fail if no unambiguous
type survives for a shared or generated occurrence.

## Data declarations and case analysis

[Examples](examples/data.no) define a bit, a directly recursive tree and
an indexed vector. Each constructor is an LF signature. Its result must
be a saturated application of the declared family. The checker permits a
recursive occurrence as a direct field and rejects nested or negative
occurrences. Start each case arm with its constructor pattern.

The check sees the declaration after implicit arguments are inserted,
including erased indices. It tests that syntax without reducing it.
Even a field `not (not d)` is rejected in the declaration of `d`, although it reduces
to `d`. An older transparent definition cannot mention a family introduced
later. The [forward reduction law](formal/Positivity.lean) shows why
unfolding those definitions preserves the recursive field positions.

A later application can supply the family as a type argument. For
example, `pack : 0 a : type. (a -> nat) -o d` has no recursive
field. Applying `pack d` specializes its input to `d -> nat`. This
creates no induction hypothesis for the input.

```
%data expr : type where
  lit : nat -o expr
  plus : expr -o expr -o expr

mirror : expr -o expr = e => case e of
  lit n => lit n
  plus l r => plus r l
```

The generated `expr_case` takes an implicit result type, a linear scrutinee
and one additive tuple of handlers. Its type is
`{0 r : type}. expr -o ((nat -o r) & (expr -o expr -o r)) -o r`.
The body of `mirror` elaborates to
`expr_case {expr} e <n => lit n, l r => plus r l>`.
Reducing a saturated eliminator on a known constructor selects the
appropriate handler and passes the original fields in order. This is
one layer of Scott-style elimination. No recursive calls are inserted.
Both conversion and the substitution reducer implement this computation.

```
%data vec : nat -> type -> type where
  nil : vec 0 A
  cons : A -o vec N A -o vec (add N 1) A

rebuild : vec N A -o vec N A = xs =>
  case xs return (n a original => vec n a) of
    nil => nil
    cons x rest => cons x rest
```

The `return` form calls `vec_caseDep` with a motive over the family indices
and the scrutinee. Each branch gets the motive instantiated at its
constructor result. The branch pattern can name erased implicit fields,
for example `cons {T} {K} x rest`. Every field keeps its declared grade.
Each branch receives the same residual after consuming the scrutinee.
A case must cover every constructor exactly once, including at a
specialized index. Parenthesize compound scrutinees and motives.

### Structural induction

Each family also gets a structural eliminator. The [compiler example](examples/induction.no)
uses these signatures, with the following generated type for `expr_ind`.

```
%data expr : type where
  num : nat -> expr
  sum : expr -o expr -o expr

expr_ind : 0 p : (0 x : expr. type), 1 e : expr.
  ((n : nat. p (num n)) &
   (0 x y : expr. p x -o p y -o p (sum x y))) -> p e
```

The signature for `expr_ind` is shown for reference. The declaration
block installs it automatically. For each recursive field, the original
child is available at quantity zero in the handler. Its induction
hypothesis has the field's original quantity. The hypotheses follow the
constructor fields in declaration order. For indexed families the motive
receives the indices of each particular child. The last check in
[data.no](examples/data.no) rebuilds a vector this way.

The algebra is unrestricted because the evaluator may invoke it many
times. It can introduce fresh linear arguments on each call. It cannot
capture an outside linear value. In contrast, one-layer `case` uses its
handler tuple once. Substitution and NbE both recurse only on direct
constructor children. NbE suspends each recursive application until its
result is demanded.

The [Lean reconstruction](formal/Eliminators.lean) checks the direct
recursion criterion on explicit constructor signatures. It tracks the
grade and indices of each hypothesis and proves that the motive ends
in `type`. [Closure](formal/EliminatorScope.lean) follows from the
family kind and constructor checks.

For one [constructor reduction](formal/EliminatorStep.lean), the selected
branch has the same instantiated result as the original call. A child
can change the indices and the subject. The handler tuple's type depends
only on the motive, so it still applies. The [resource proof](formal/EliminatorUsage.lean)
preserves the residual after the step for arbitrary argument and handler
flows. The [comparison](tests/eliminators.py) checks open applications
against both Rust entry points, including well-typed false equations.
Deriving these premises from general LF typing and conversion remains open.

```
eval : expr -o nat = e =>
  expr_ind (t => nat) e
    <n => n, x y left right => add left right>
```

With a constant motive this is a fold. With `correct` as the motive it
proves the compiler law for all expressions and linear continuations.
The example then lifts compilation through a quotient by evaluation and
checks `executeOK`. Compare the earlier [Church encoding](examples/reflection.no),
which carries a separate construction witness. The target here is a
continuation language. General recursive definitions and elimination of
impossible indexed branches are still open.

## Inferred LF parameters

[Free uppercase identifiers](examples/generalize.no) in an LF signature
or synthesis target stand for erased implicit parameters. Explicit local
binders take precedence. The elaborator infers the types from
use, orders dependencies before dependents and otherwise uses first occurrence.

```
vec : nat -> type -> type
nil : vec 0 A
cons : A -o vec N A -o vec (add N 1) A
id : A -o A = x => x
```

The implicit parameters of `cons` are `{0 A : type, 0 N : nat}`. The body of
`id` receives an implicit outer lambda for `A`. Explicit braced arguments
use this order. Write a binder explicitly for a different quantity.
Lowercase free names require declarations. In a standalone `%check` the
checker uses the existing signature. To inspect the elaborated parameters,
hover over a declaration or one of its uses in the editor.

An uppercase head can also stand for a function. For example, given
`indexed : 0 x : tm. of x -> type`, the declaration
`applyAt : 0 x : tm. indexed x (H x)` infers the outer argument
`{0 H : (y : tm. of y)}`. The argument names are abstracted at
their original depths. An inferred function uses ordinary arrows by
default, with erased arguments for type parameters. Declare its type
explicitly to specify linear arrows. A result type cannot capture a
younger local that is missing from the function's argument list.

## Polymorphic families

[Vectors](examples/vectors.no) are a user-defined family indexed first
by a length, then by an element type.

```
vec : nat -> type -> type
nil : 0 a : type. vec 0 a
cons : 0 n : nat, 0 a : type. a -o vec n a -o vec (add n 1) a
singleton : 0 a : type. a -o vec 1 a =
  a x => cons 0 a x (nil a)

row_type = vec 9 nat
board = vec 9 row_type
%check singleton nat 42 : vec 1 nat
%check board : type
```

This extends LF with erased type parameters. The arrow `type -> B` means
`0 a : type. B` for a fresh, unused `a`. Named type parameters also
require quantity zero. A product with an object type as its body is an
object type even when it quantifies over types (impredicative polymorphism).
A family such as `vec 9` must be fully applied to serve as an element type.
Use a brace binder to infer a type argument at a call site. Type parameters can range over
abstract types, indexed types, products, linear functions and refutations.

[Vector Sudoku](examples/vector-sudoku.no) uses one polymorphic
nine-element constructor for both rows and the board. The search engine
matches constructor syntax, so the pattern and query both use `digits`
and `board`. The checker can unfold definitions during conversion.

## Eliminator result sorts

An object type `C` satisfies `C : type`. The sort `type` itself has kind
`kind`. The latter has no classifier. A product inherits its body's sort.
Quantifying over a kinded domain requires quantity zero. For example,
`0 a : type. a -o a` is an object type and `nat -> type` is a
family kind. A family must be applied before it can be used as an object type.

| Elimination | Result | Where the restriction comes from |
| --- | --- | --- |
| Ordinary application `f x` | The instantiated codomain, possibly kinded | Check the function's product and the argument at its declared quantity. This is how a family computes a type. |
| `fst`, `snd` | Selected object type | Both components of `&` must be object types, including when the checker infers a pair. |
| `cases`, `unpack` | Expected `C : type` | Classify the expected type before checking handlers, even during erased checking. |
| `cut` | `void : type` | The positive operand must have an object type and the negative operand its refutation. The result can be instantiated at any object type. |
| `absurd`, `contradict`, `runBot` | `R : type` | The inferred erased result argument instantiates the universal quantifier of `void`. |
| `case`, `*_case` | `C : type` | The generated implicit result parameter has domain `type`. |
| `case … return`, `*_caseDep`, `*_ind` | `P indices subject : type` | The generated motive returns an object type for each set of indices and scrutinee. |
| `refine` continuation and quotient `lift` | `b : type` | A checked erased parameter selects the result type. |
| Leibniz transport | `p y : type` | The predicate has kind `a -> type`. |

In particular, a motive `x => nat` can select the object type `nat`.
The motive `x => type` fails because its body would require `type : type`.
The same check prevents a handler from projecting the hidden type in
`not (0 a : type. not nat)`. The [Hurkens regression](tests/reject/hurkens.no)
shows what that projection would imply.

Compare the [kernel](src/core/lf.rs), [generated products](src/core/data.rs) and
[foundation](src/core/foundation.no) with the [Lean sort model](formal/Kernel.lean).
The model starts with classified shapes after substitution and conversion.

## List judgments

`%use lists` checks [an ordinary data declaration](src/core/lists.no).
`[a,b]` expands to `cons a (cons b nil)`. A pattern such as `[X|Xs]`
uses the same constructor, with an explicit tail. The expected type
can supply the element type of an empty list.

```
%use lists
head : list nat -> nat -> type
first : head [X|Xs] X
%query head [20,22] _
```

`--proof` reconstructs a term headed by `first`. Query replay compares
the original list pattern to the checked constructor applications,
including the tail and repeated variables. The [Sudoku example](examples/list-sudoku.no)
uses nested lists, with `board` taking five derivations.

Use lowercase names for constants. An uppercase initial introduces an
inferred parameter in a signature and a logic variable in a search goal.
In `%query pair X X` both arguments must agree in type and value
up to LF conversion. Earlier arguments can determine the type of a later
field. For example, `decide` can prove both `lt 0 1` and `ne 0 1`, but
a single `X` cannot stand for proofs at those two different types.
In `%query pair _ _` the two arguments are independent. A qualified name such as `arithmetic::square` names a
module member. Ordinary LF relations
called `column`, `boxes` or `permutation` select their own constructors
before native solver operations of the same name.

### Polymorphic list relations

`%use relations` opens lists and checks the [relation declarations](src/core/relations.no).
`append` concatenates two lists. `concat` flattens a list of lists.
`each` requires a proof of the supplied predicate for every element.
`map` relates lists of equal length by applying its binary relation
to corresponding elements. The two element types can differ.

```no
%use relations
plus : nat -> nat -> nat -> type
addTo : 0 k x : nat. plus k x (add k x)
shift : list nat -> list nat -> type
byTwo : map Xs (plus 2) Ys -o shift Xs Ys
%query shift [3,4] _
%query all append {nat} _ _ [1,2]
```

The first query gives `shift [3, 4] [5, 6]`. Checking `byTwo`
infers both element types from the declared callback and the lists.
In a direct query, omitted implicit arguments are fresh search
variables. Supply `{nat}` for `append`, `concat` or `each` and two
type arguments for `map` when no other head determines them.
The second query enumerates all three splits in order.
Use `--proof` on a single-answer query to inspect the constructors.

Open the library in every file that uses these names. Without this
directive the legacy search prelude remains available. A declared
LF family takes precedence over a prelude rule with the same name.

The relation `element {a} I Xs X` picks position `I` of a list of
elements of type `a`. Positions start at one, as in the search
primitive `nth`. A lookup on a finite list fails for zero or an
index beyond the end. The proof counts up from one and never passes
a supplied index, even when the rest of the list is unknown.

```no
%use relations
%query all element {nat} _ [5,7,5] 5
```

The two answers have indices 1 and 3. The [crew dispatch example](examples/dispatch.no)
uses this distinction to keep equal bids from different crews.
Each index selects one quote. Checking each shift as soon as its
three assignments are known avoids exploring later bids for an
already conflicting shift. The cheapest assignment costs 23.

## Named inferred parameters

At the beginning of a declaration signature use `{X Y} ->` to specify
the order of implicit parameters while letting No infer their types.
Every listed name is bound at quantity zero. Lowercase names work too,
even if a global name is in scope. Unlike explicit typed products,
the parameters are inserted around a definition body automatically,
just like free uppercase parameters.

```
p : nat -> nat -> type
r : {Y X} -> p X Y
%check r {2} {3} : p 3 2
id : {a} -> a -o a = x => x
%check id 5 : nat
```

The order in `r` is intentional. Without the telescope, first occurrence
would put X before Y. Other free variables still generalize, and required
dependencies may precede a listed parameter. No rejects duplicate names,
ambiguous domains and a listed order that conflicts with dependencies.
The [list Sudoku board](examples/list-sudoku.no) gives a longer example.
Hover shows the fully inferred type and the editor can expand the telescope.

## Implicit arguments

An implicit argument can sit between two explicit arguments. The braces
let the caller omit `b`, and quantity `0` restricts its use to erased
positions such as types. The lambda binds all three arguments in order.
The additive product `nat & b` offers the projections `fst` and `snd`.

```no
pairWith : nat -> {0 b : type}. b -> nat & b = n b x => <n, x>

%norm fst (pairWith 5 3) : nat
%norm snd (pairWith 5 {nat} 3) : nat
```

End the telescope with a dot, even for one implicit parameter.
Group consecutive implicit parameters inside one pair of braces.
Separate typed groups with commas. Each group defaults to unrestricted
use. Write `{0 x : T}` for an erased argument or `{1 x : T}` for a linear one.
A later group can refer to an earlier one, as in
`{0 n : nat, 0 xs : vec n nat}. nat`. Keep explicit parameters outside
the braces, as in `n : nat, {0 a : type}. a -> vec n a` in
[transpose](examples/transpose.no).

In the [vector example](examples/implicit.no), both the length and the
element type can be implicit.

```
vec : nat -> type -> type
nil : {0 a : type}. vec 0 a
cons : {0 n : nat, 0 a : type}. a -o vec n a -o vec (add n 1) a

two = cons 17 (cons 42 nil)
%check two : vec 2 nat
%check nil : vec 0 nat
one = cons {0} {nat} 17 (nil {nat})
```

The [push example](examples/push.no) uses this same constructor. No also
accepts `{0 n : nat} -> {0 a : type} ->` and
`{0 n : nat}, {0 a : type}.` for the same parameters. At a call site,
supply each argument in its own braces, in order, as in
`cons {0} {nat}` above. The
[untyped form](#named-inferred-parameters) `{x} ->` asks No to infer the
type of `x` and binds it at grade zero.

The [elaborator](src/core/elab.rs) inserts fresh holes at omitted positions
and matches argument types and the expected result against dependent
products and applications. It rejects cyclic substitutions and dependencies
on younger locals. Each declaration must elaborate to an explicit term
before the ordinary checker validates its typing and usage.

A local variable already in scope is rigid during inference. The
[kernel](src/core/lf.rs) records how many binders a term needs and marks
paths to temporary symbols as open. Two fixed terms cannot determine
an implicit argument, so the elaborator leaves their conversion to the
checker. A clash test can also stop at a shared fixed subterm. These
rules keep an unrelated hole from forcing repeated expansion of a
[shared definition](tests/lf.py).

A bare `empty = nil` leaves the element type unknown. Write
`empty = nil {nat}` or `empty : vec 0 nat = nil` to supply it.
The elaborator uses structural matching, higher-order patterns and
exact inverses for natural indices. For example, matching `vec (add n 1) a`
against `vec 1 a` determines `n = 0`. The same rule lets synthesis
specialize a constructor before searching for a tail of length zero.

Given a natural numeral, search can undo addition by a known natural or
multiplication by a known positive factor. Each step requires a natural
difference or an exact quotient. Either operand can be the known one.
If a later constraint fixes an operand, the elaborator retries the
equation. Multiplication by zero cannot determine its other operand.
Signed operations and general higher-order equations still require
independent constraints or explicit arguments. See also
[implicit arguments in typed queries](RELATIONS.md#implicit-arguments-in-typed-queries).

### Passing a function with implicit parameters

The expected type can tell No to leave an implicit parameter for
the receiving function. Here `pack` needs a family with one parameter.
Inserting an argument for `tag` would leave only its result, `type`.

```no
r : type
idx : type
tag : {0 x : idx} -> type
pack : (0 f : (0 x : idx) -> type) -> int -o r
%check pack tag 4 : r
%check pack (i => tag {i}) 4 : r
```

Both checks succeed. In the second call the lambda takes the argument
and supplies it in braces. The [relative LF planner](formal/README.md#plans-for-relative-lf-proofs)
keeps these two callers distinct.

After consuming the written arguments, No counts how many parameters
the expected function still needs. If the actual result cannot become
another function by substitution, No inserts at most the surplus
implicit arguments. An earlier local type can fix the result too.
For example, `k` below returns the surrounding `a` for every `n`.

```no
r : type
use : (0 a : type) -> ((0 n : nat) -> a) -> r
%check a k => use a k : (0 a : type, k : {0 n : nat} -> a) -> r
```

In `any : {0 a : type} -> a`, the result is the very parameter
No is trying to infer. It can itself be a function type. When an
explicit function type is expected, No can supply that type as the
implicit argument to `any`.

## Type classes

A barrier toggles between two positions. A signal cycles through three
colors. Both have a starting state and a way to take one step. A class
lets us write the programs that use these operations once.

```no
%class action a where
  start : a
  step : a ⊸ a

advance : [action A]. A = step start

twice : [action A]. A ⊸ A
twice x = step (step x)
```

`[action A]` requires an instance of `action` for the state type `A`.
No [generalizes the uppercase name](#inferred-lf-parameters) and supplies
the same instance to both calls of `step`. The inner call consumes the
linear state `x`. The outer call consumes the result.

To bind the type yourself, use an explicit type parameter.

```no
twice : {0 a : type}, [action a]. a ⊸ a
twice a x = step (step x)
```

The equation now binds `a` as well as `x`. The bracketed constraint
introduces no name. You cannot supply an implementation at a call site.
No resolves the methods from the constraints in scope and the available
instances.

For several constraints, write `{0 a : type}, [action a, show a]. T`.
Each constraint must follow the parameters it uses.

```no
%data color : type where
  red : color
  green : color
  amber : color

%instance action color where
  start = red
  step c = case c of
    red => green
    green => amber
    amber => red

%norm advance : color
%norm twice red : color
```

The expected type `color` supplies the missing state type in `advance`.
The signal starts at `red`, so the first result is `green`. In `twice red`,
the argument already determines the state type. Both `twice red` and
`twice {color} red` give `amber`. The braces supply the type. They cannot
select an instance.

A bare definition `next = advance` leaves the state type unknown. Write
`next : color = advance` to fix it. No resolves method calls during
elaboration and checks the resulting LF term with the usual type and
usage rules.

A constraint can also follow an ordinary argument. Here `move color`
still expects a linear state before it needs the `action color` instance.

```no
move : 0 a : type, 1 x : a, [action a]. a
move a x = step x
fromRed : (color ⊸ color) ⊸ color
fromRed f = f red

%norm fromRed (move color) : color
```

`fromRed` expects a `color ⊸ color` function. No checks `move color` here
as `x => move color x`, so the result is `green`. This η-expansion preserves
the order, grades and visibility of ordinary arguments. The instance
must be in scope. If the expected type is already
`1 x : color, [action color]. color`, No passes `move color` through
unchanged and leaves instance resolution to the caller.

Declare one method signature per line. The method names enter scope
like other LF declarations. An instance supplies exactly one equation
per method, in any order. Give the class and a closed, named type in
the instance head. Instances themselves have no names.

Suppose `methods.no` declares the two methods of `action`, `colors.no` declares
`color : type` and `red : color`, and `paint.no` supplies the instance
with `start = colors::red` and `step x = x`. In `main.no`, write

```no
%import colors
%import methods
%open methods
%import paint
%synth swatch : colors::color
```

`no --proof main.no` returns `swatch = methods::start`. Opening `methods`
makes `start` a search candidate. With just the import you can still
write `methods::start` explicitly. Both uses require a direct import
of `paint` for its instance. You can leave `paint` unopened.

Each class has at most one instance per type across the entire import graph.
Two definitions conflict even if both arrive through indirect imports.

A type alias shares the original instance. To give the same data a
different behavior, wrap it in a distinct single-constructor type.

```no
lamp : type = color
%norm advance : lamp

%data beacon : type where
  steady : color -o beacon

%instance action beacon where
  start = steady red
  step b = b

%norm advance : beacon
```

The lamp advances to `green`. A separate instance for `action lamp`
would duplicate `action color`. The beacon stays at `steady red`.

Run `no examples/action.no` for the [full example](examples/action.no).
There `%norm advance : barrier` gives `raised`. The proof `barrierLaw`
checks both starting positions and shows that two steps always restore
the barrier. The class signature alone cannot guarantee this law.
The final `%synth` produces a [replayable proof](#replaying-compiled-lf-evidence)
that two steps from `red` end at `amber`.

## Higher-order patterns

In [the HOAS example](examples/patterns.no), the argument `body` is
implicit. Its value can be recovered from an equation under a binder.

```
tm : type
lam : (tm -o tm) -o tm
of : tm -> type
intro : {0 body : tm -o tm}.
  (0 x : tm. of x -o of (body x)) -o of (lam body)

typedId = intro (x h => h)
%check typedId : of (lam (x => x))
```

The assumption `h` has type `of x`. Using it where `of (body x)` is
expected constrains `body x` to be `x`. Abstraction yields the identity.
The same operation handles a permutation of distinct local parameters.
It preserves variables in scope when the hole was allocated and rejects
capture of any later local missing from the parameter list.

The elaborator solves a function applied to distinct younger variables
against a rigid term. Two unknown heads share only the dependencies
available to both. For example, with distinct locals `x`, `y`, `z`,
the equation `F x y = G y z` factors through a fresh `H y`. A later
equation `F (join t t) t = t` then asks for `H t = t`, which determines
both functions. When the head is the same, only positions with matching
variables survive. Thus `F x y = F y x` leaves neither parameter available.

This pruning also works inside a rigid term. In `F x = join x (G x y)`,
the right side must be independent of `y`, so `G` must ignore its second
argument. The kernel still checks the inferred lambdas against their
declared quantities. A live argument cannot discard a linear parameter.

For an application outside the pattern fragment the elaborator can
defer the equation with its lexical depth. For example, the result type of
`eachCons` can determine the predicate `P` after seeing a premise of type
`P X`. Once `P` is `permutation 9`, the elaborator can recover the omitted
digits of `perm9_intro decide` from the row `X`. Each new solution retries
pending equations in order until a round solves no new holes. If every
equation is blocked on a particular unsolved head, solving an unrelated
hole costs one step for the queue check. Solving any of those heads
resumes the ordered pass. Backtracking restores the queue and its
dependencies together. In
[deferred inference](examples/deferred.no) the last premise fixes
`f`. Earlier premises then determine `g` and `h`. The equations may have
different binder depths. Readback of an inferred type uses the original
scope, including when substituting a lambda creates a beta redex.

Repeated arguments, expressions in argument position and equations that
never acquire a rigid side can still require explicit implicit arguments.

## Term synthesis

[Transpose](examples/transpose.no) declares the vector constructors,
an indexed right fold, replication and a pointwise binary map. Its final
command supplies only a name and type.

```
%synth transpose : 0 n : nat, m : nat, 0 a : type.
  vec n (vec m a) -o vec m (vec n a)
```

Run `no --proof examples/transpose.no` to see the term found by the
[search procedure](src/synth.rs).

```
n m a x =>
  fold x (i => vec m (vec i a))
    (replicate m nil)
    (k => zipWith cons)
```

Try `no --synth-depth 1 --bit-depth 3 examples/transpose.no`.
With one backward step, the fold's premises use short applications.
Search also finds a step with one more explicit argument,
`k x' => zipWith cons x'`. Both derivations remain available for replay.
Other intervals report `unresolved`. A larger synthesis depth admits
further applications in the premises. Exploring these choices can
exhaust the step budget even when no solution has been found.

The result family describes the accumulated columns after processing
`i` rows. The base produces `m` empty columns. The step prepends each
cell to its corresponding column. A zero-row input still needs its width
`m` to construct the empty columns. The input matrix is consumed once.

Search uses previously declared objects, local assumptions and the usage
checker. It introduces products, tries additive pairs and tests applications
of a head to at most two atomic arguments. It follows projections of
additive offers in the context and signature. For example,
[swap](examples/swap.no) synthesizes `x => <snd (x), fst (x)>`.
Using both projections as arguments of one application would consume
the offer twice.

Natural literals in the types of earlier visible facts can supply
atomic arguments or a `nat` result. Here the fact supplies `37`
before the query runs.

```no
p : nat -> type
known : p 37
%synth n : nat
%query p n
```

`n = 37` lets `known` prove `p n`. The
[Gold walkthrough](proof/lean/README.md#choosing-a-natural-index)
checks this kind of binding from the source alone.

Search reads application trees in types of local and explicitly
opened objects. It visits declarations in order and arguments from
left to right. It skips private names and binders, leaves definition
bodies closed and collects just the numbers in those types.
Each value contributes one literal choice. Two different proofs at
that value still have separate paths. A new literal can subdivide a
previously forced address.

For requests of type `nat` or `int`, the Rust solver can also
[propose values from later obligations](src/solver/offer.rs).

```no
%synth n : nat
%synth offset : int
%query lt 36 n
%query lt n 38
%query lt (-4) offset
%query int_lt offset (-2)
```

Run `no --proof` to get `n = 37`, `offset = -3` and the four checked
answers. A trial temporarily treats the requested names as opaque.
Each direct comparison with a literal constrains one name. The solver
then restores the original declarations and checks the whole continuation
with the proposed values. A direct strict comparison between two
requested names of the same numeric type can pass a bound along a
chain. For example, natural numbers start at zero, so these two
queries give `x = 0` and `y = 1`.

```no
%synth x : nat
%synth y : nat
%query lt x y
%query lt y 2
```

The solver passes lower bounds forward and upper bounds backward,
skipping excluded endpoints. A direct disequality can exclude a value
fixed by the other request's literal bounds. Cycles may block these
suggestions. The solver retains earlier choices because a named proof
can establish a comparison even when `decide` would fail.

For integer requests linked by comparisons, a missing value or a
clash between two suggested endpoints can trigger a trial of consecutive
integers in an order that respects the strict comparisons. The solver
shifts the group together to fit the bounds and skip excluded values.
If no single shift fits, it moves each outlying value to the nearest
allowed endpoint of its interval. This can make two values equal, so
the concrete checks still matter. The trial only supplies proposals.

The trial uses the resolved types of `lt` and `ne`, including their
signed forms `int_lt` and `int_ne`. It stops at a different request type
or a failed check. A failing `%check` can itself supply a bound through
`decide`, or an exact index through a named fact at the same opaque
family. A later request can try again once the actual earlier bindings
are available. These trials cost steps even when they add no choices.

For example, the first check below suggests values for `n` and `m`.
Once both are assigned, the next trial can check that assertion, read
the actual value of `m`, and suggest a value for `k`.

```no
%synth n : nat
%synth m : nat
%synth k : nat
%check decide : lt n m
%check decide : lt m k
```

The same rule applies to a later direct query. Where a comparison
already has arithmetic proposals, the solver can add a point using
the earlier value without removing a choice backed by a named proof.

For an interval spanning at most 100,000 increments, the solver offers
the remaining literal values in increasing order, omitting excluded
points and literals already offered at that request. A wider or
unbounded interval can supply one candidate near a known endpoint,
or starting at zero if only exclusions are known. Additional values
from a narrower interval follow the original candidate. Named alternatives
remain distinct.

At a `%synth` binding whose result reduces to `nat` or `int`, the Rust
solver offers one final alternative for all remaining literals. This
includes a type alias for either result. It adds no new operands under
a function or inside a premise. Each previous alternative keeps its
position and weight. The new alternative has unit weight, so earlier
addresses and draw probabilities can change. Even a formerly forced
binding may now require a bit.

The [literal branch](src/synth/literals.rs) skips the literal values
already offered at this binding, including whole intervals. A named
definition equal to a numeral keeps its own proof. Ranks start at zero
among the remaining magnitudes. A stop selects rank zero. Continuing
with digit 0 or 1 and then selecting rank `n` gives `2n + 1` or
`2n + 2`. These are ordinary binary choices in the same decoder. For
`%synth n : nat` alone, `--bits 0` selects 0, `--bits 100` selects 1
and `--bits 110` selects 2. An `int` first chooses a sign. Bare `0`
widens from `nat`, while `-0` is an integer literal with a different
proof graph. Every finite literal has a finite address. Finding and
checking its proof still costs steps.

A reached query or the next proof request can expose a literal from
a later [checked fact](src/core/scalar_facts.rs). For example, run
`no --proof` on this source.

```no
%synth n : nat
mark : nat -> type
later : mark 37
%query mark n
```

Search tries `n = 37` and checks `later` at `mark n`. Replacing the query
with `%synth proof : mark n` also works. The trial matches direct facts
at the same opaque family and keeps their literal choices alongside
existing proposals. For `%query p n X X`, the repeated `X` must have
one value. Two `_` positions are independent. Matching can leave
possible aliases for the checker to resolve. Numbers suggested for
several bindings still have to work together in the original calls.
For `--certify`, the recipient uses its own visible declarations.

An application can also take a natural literal written in the current
`%synth` goal. Search visits applications and function types from left
to right and appends new values below `2^256` after the earlier facts.
This contribution comes from the written goal before inference or
reduction. It can supply an operand but cannot fill an entire numeral
binding. For example, both short applications here are possible.

```no
p : nat -> type
q : nat -> type
k : (0 n : nat) -> p 3 -o q 0
%synth use : p 3 -o q 0
```

`--bit-depth 4` reaches `k 3`, `k 0` and their lambda expansions.
Each has its own proof graph. An independent numeric input like
`n` also permits values outside this inventory, so enumeration
reports `unresolved` alongside the checked results.

An indexed eliminator can also supply a premise. Search applies a
visible constant to an available local input and an erased family.
It forms the family by abstracting a local index from a first-order
goal. The checked prefix passes its remaining resources to the
nondependent premises. For example, the transpose term above also
checks when both the width `m` and the length argument of `replicate`
have quantity `1`. The fold consumes the matrix and the base case
consumes the width.

[Hypothetical search](examples/hypothetical.no) demonstrates a separate
backward-chaining step. It matches the conclusion of a candidate against
the goal and infers implicit parameters before exposing its premises.
Each linear premise passes its residual to the next. A later premise can
force search to revisit an earlier choice. Two proofs that leave the
same inputs available can still behave differently in a later equation.
Unrestricted premises can use unrestricted assumptions. Additive
alternatives start with identical contexts and must agree on the residual.
The checker validates the assembled term again.

Before trying one or two arguments, ordinary search checks whether a
head can accept that many arguments and return the required type. For
example, a method with type `[action A]. A ⊸ A`
returns a named carrier or a local type parameter, so search can skip
all two-argument calls to it. An unconstrained `A` might itself be a
function. Search still probes those calls in order. Inspecting a
telescope costs steps, so the minimum `--steps` budget can change.

Ordinary search can prefer a rule whose declared result names the
requested family when an earlier rule returns a type parameter.
For instance, a direct producer of `b` can run before a polymorphic
identity function that would ask for `b` again. Explicit addresses
and weights still select among the same heads.

### Retrying linear premises

For independent linear premises, ordinary search can ask whether the
remaining arguments could consume all the unused inputs. The
[ledger](examples/ledger.lno) gives a useful example. A short call
can pair one adjustment with one amount and widen the result to an
integer. Under that restriction the three arguments of `subtotal` cannot
cover all four pairs. The four arguments of `post` can.

The check forgets indices and gives each argument separate roles for
a function and an input. Where every candidate fits these roles, a
failed matching rules out the branch. With more depth, a sum or
product can combine several natural inputs in one argument, even if
the result is widened to `int`. In that case the shallow matching only
guides the first choice. Explicit addresses can still reach either
head.

The check spends `--steps` and can change the minimum budget in either
direction. Its own allowance comes from work already spent on ordinary
search. Running out of that allowance skips the check. Addressed search
with `--bits` never runs it, so the same choices keep their addresses.

[The formal statement](formal/README.md#a-necessary-condition-for-ordinary-search)
covers the modeled search steps and explains the assumptions about Rust.
Run `python3 benchmarks/synthesis.py --case pairs` to measure synthesis
through independent graph verification.

### Natural arithmetic in a synthesized body

For a `nat` or `int` goal the [search](src/synth/driver.rs) can choose
`add` or `mul` and solve the two natural premises in order. It can
also widen the result to an integer. Both operands share the current
path and the second receives the linear inputs left by the first.
Each operation spends a level of backward depth.

```no
p : nat -> type
zero : p 0
%synth f : nat -o nat
%query p (f 1)
```

Here the identity fails the query. Both `i => mul i 0` and
`i => mul 0 i` work. The zero comes from the earlier type of `zero`.
Arithmetic needs an available natural local and a possible partner.
Another local, a visible natural declaration or a literal available
to application operands can supply it. A reusable local can supply
both positions. An erased input is visible only during erased checking.

The search also bounds nesting by the live linear naturals available
when each operation starts. With a single linear input or only
reusable inputs, it offers one operation along a branch. With three
linear naturals it can build both `add x (mul y z)` and
`mul (add x y) z`. This limits the search even when LF would permit
more operations. An unsuccessful search leaves that question open.

### Choosing a synthesis depth

`no --synth-depth N` allows up to `N` backward steps per path in each
`%synth` request. Use an integer from 0 through 256. An explicit depth
fixes the same tree for ordinary and [addressed search](#addressing-synthesis-choices).

Without this option, the kind of search determines the bound.

* Ordinary search for a first answer can reach depth 256. It gives
  shallower paths an early turn and keeps deeper paths available.
  The same policy applies to publication and to checking complete
  editor entries. An editor check need not run the queries.
* `--bits`, `--draw`, `--luby`, `--bit-depth` and `--draw-answers`
  default to depth 4. Asking for all answers with `%query all` also
  defaults to 4. With `--draw-answers`, an explicit depth requires a
  `%synth` request and the [whole census](RELATIONS.md#drawing-distinct-scalar-answers)
  must still finish before a draw.

Applying a backward rule costs one level along each path through its
premises. Introducing a lambda or pair costs no levels.
At zero, search can still try a head alone or
applied to one or two atomic arguments. A nested premise inherits
the remaining depth. An indexed elimination spends one level and
passes the remainder to its premises. At depth zero the outer goal
can still use an indexed prefix with short premises. A nested goal
needs a level to introduce another indexed elimination.

The same inherited bound applies when another rule for the same
goal uses [higher-order LF resolution](#shared-unknowns-in-higher-order-judgments).

A short application can determine a different implicit type from
backward matching. Suppose `x : a`, `f : token (a -o b)` and
`read : {0 t : type}. token t -o t`. Matching the result against
`b` asks for `token b`. The short call `read f x` instead infers
`t = a -o b` from `f`, then applies the returned function to `x`.
It remains available when the depth increases. Both routes share
the weight of `read`, and a shared proof graph counts only once.

To reach `slot 6` from `slot 0`, apply `next` six times.

```sh
d=$(mktemp -d)
cat > "$d/route.no" <<'NO'
slot : nat -> type
start : slot 0
next : {0 n : nat}. slot n -o slot (add n 1)
%synth route : slot 6
NO
no --proof "$d/route.no"
no --synth-depth 5 --proof "$d/route.no"
no --synth-depth 5 --bits - "$d/route.no"
no --synth-depth 5 --bit-depth 0 --proof-graph "$d/route.no" > "$d/route.dag"
no-check --verify-proof "$d/route.dag" "$d/route.no"
```

The ordinary command follows this forced chain in one attempt.
Depth 4 falls short. At depth 5 both searches can finish with the
short application `next start`. Every choice is forced, so `--bits -`
needs no further bits and `--bit-depth 0` suffices.

To explore the tree used by ordinary first-answer search with no
depth argument, give the addressed command `--synth-depth 256`.
For example, `no --synth-depth 256 --range --bits - "$d/route.no"`
finds the same chain. The traversal order can differ. Save the proof
text or graph to keep an exact result independently of search.

`--bit-depth` bounds address length. `--steps` limits work. Raising
either leaves the backward depth unchanged. Keep the same synthesis
depth when repeating an address, since a prefix can select different
choices at another depth. Omit `--synth-depth` when checking supplied
proofs. Replay and graph export keep their own limits.

### Element order in transpose

The LF type records shape and usage. The operations are opaque. For
example, implementing `cons` by appending the element would reverse each
column while preserving every length.

[The Lean proof](formal/VectorLaw.lean) gives the five operations a list
interpretation. It assumes an empty vector, prepending, replication,
pointwise application on equal lengths and a right fold. Under these
laws, for every element type and every matrix `x` with `n` rows and `m`
columns, the result satisfies `result[j][i] = x[i][j]`. The proof equates
the entire result to the list of input columns. This includes `m` empty columns
for zero rows and an empty result for zero width.

`No.VectorLaw.opened` takes an accepted `--link-events` judgment for
the source, graph, plan and full or compact opening. The [indexed
program theorem](formal/OpenedProgram.lean) recovers typing and linear
usage for the exact program projected from that graph. This route needs
no separate event trace. `No.VectorLaw.checked` retains the trace-based
route. Both require the same projection and the same library laws.

The projection identifies each operation by its complete
indexed type at the vector family in the goal. Ambiguous roles fail. The
list model forgets lengths but retains the nesting of vector types in
each type argument and fold motive. For example, the step that builds a
column prepends one cell. A step that copies a matrix prepends a whole row.
The operation laws must hold at each of these types.

The generated `cons` in [data.no](examples/data.no) takes its erased
element type before the length. [transpose.no](examples/transpose.no)
takes the length first. LF replay checks the declared order in each
graph. Only the comparison of vector operations can look past leading
erased type binders to find the length. `No.VectorLaw.lengthBody_exact`
shows that this leaves the type binders in order and the body unchanged.

In this model, `fold ys nil cons = ys` at every vector nesting depth.
Lean proves by induction that removing these folds anywhere in the
application tree preserves evaluation. It checks whether the simplified
tree is `fold x (replicate m nil) (zipWith cons)`. The coordinate equation
then holds for the **original** projected program. This is a sufficient
test for transpose. Other ways to compute it can remain unrecognized.

[The cross-check](tests/vector_law.py) generates the graph from synthesis
and repeats the check after renaming and reordering declarations and with
a linear width. It also checks supplied programs that rebuild the input,
the result or the empty columns. In the full suite a separate invocation
receives only the graph, source, plan and opening. Two well-typed programs
that normalize to the same expression still require their own plans and
records. [The surface test](tests/lf.py) separately
interprets the printed suggestion on 64 shapes.

### Shared unknowns in higher-order judgments

For a family with higher-order parameters or premises, `%synth` can use
[LF resolution](src/relational.rs). The premises share the unknowns in
a constructor instance. After filling them, the checker validates the
whole term and its linear usage. A failed branch restores the previous
substitution.

Only a shared resolution step selected at the root of a `%synth`
request can use the independent LF reconstruction limit. A rule
whose premises can be planned directly still spends backward depth.
So does a nested call to the resolver. All these choices contribute
to the same address and share the step budget.

In a file without synthesis, ordinary search can try LF resolution
before first-order search for a single-answer typed query. It can
deepen after cutting off a matching rule or binder, doubling the
depth allowance up to the reconstruction limit. At the first cutoff,
it can keep the work so far if every choice was forced.
It checks pending alternatives for rigid mismatches and charges these
inspections to the same budget. If another rule might
apply, it gets its turn before search tries a deeper proof.

Even without `%synth`, an address can select either LF resolution or
first-order search. Ordinary `%query all` uses the same tree when
the query or one of its premises calls for LF resolution. This works
for both ground and open goals. For example, the second rule here
needs a function.

```no
u : type
token : type
lift : (u -o u) -> token
p : nat -> type
one : p 1
two : token -> p 2
%query all p _
```

Run `no --witness` on this file to see both `one` and
`two (lift (i => i))`. For a single proof of the second answer,
replace the last line with `%query p 2` and use `--proof`.

Each checked derivation counts separately. If two rules prove the
same answer, `--witness` shows which one supplied each proof. A direct
fact already handled by the first-order projection need not be tried
again at the root of the LF search. It remains available as a premise.

A trailing `unresolved` means some alternatives remain open, even
when the run printed checked answers. Purely first-order queries and
calls that need arithmetic setup still use the first-order solver.
`--draw-answers` requires complete coverage even when a missing
proof could yield a value already found.

A transparent predicate can need a concrete input before it reduces.
For example, with `test : (a -> a) -> type = f => p (f x)` and a
checked definition of `h`, LF resolution can use a proof of `p (h x)`
to answer `%query test h`. This also works when an earlier `%synth`
supplies `h`. A failed query leaves other choices of `h` available.

A direct predicate can also need LF resolution through its premises.
For example, if `lift : (u -o u) -> token` and
`join : lt 1 2 -> token -> win`, then `%query win` can use
`join decide (lift (i => i))`. Search follows checked premise calls
from the queries, including through aliases and shared subgoals.
It visits each reachable family once when finding these dependencies.

A function premise can use a local hypothesis, a visible function or
a partial application. For example, given `f : u -o v`, `make : w -> u -o v`
and `item : w`, a rule `lift : (u -o v) -> token` admits `lift f` and
`lift (make item)`. The expanded proofs `lift (x => f x)` and
`lift (x => make item x)` have distinct checked graphs. Use
`--witness` with `%query all token` to see the terms. Additional
choices can subdivide an address and use more of the shared
`--steps` budget, especially for nested callbacks.

A callback can return a fixed type without a named family head.
For example, `lift : ((u -o (u & v)) -> u -o (u & v)) -> token`
admits `lift (f x => f x)`. A visible `make : u -o (u & v)` also
admits `lift (f x => make x)`. Search compares the result types in
the scope of the callback and checks the usage of each binder.
A result that still depends on an unknown argument can leave the
search unresolved.

Naming an independent argument can still leave a proof to find.
For example, `lift : (r : u -o u) -> token` admits the same identity
argument. The declared quantity still governs usage. Search checks
that no later argument type or result mentions this particular binder,
even inside another binder.

An independent implicit object can also be a premise. With
`lift : {0 r : u -o u} -> token`, the answer to `%query token`
can use `lift {x => x}`. A hidden parameter used by a later
domain or result still relies on inference. Earlier user arguments
in the same run of braces keep their positions. Class dictionaries
remain automatic.

A scalar constraint can determine an index before LF fills a
callback. For example, try `--witness` on this file.

```no
u : type
x : u
token : nat -> type
lift : {0 f : u -o u}. lt I 3 -> token I
%query all token _
```

The comparison supplies `0`, `1` and `2`. Each index admits both
`i => i` and `i => x` because the callback is erased. At index `2`
one proof is `lift {2} {i => x} decide`. Each callback uses the
same search budget and takes its own part of the address.
The same search can fill independent explicit arguments such as
`(f : u -o u)` or `(u -o u)` at their declared grades.

A fixed index need not bound the callback body. Even a linear
`nat -o nat` argument admits both `i => i` and `i => add i 129`.
Each uses the input once. Search can report a checked answer and
`unresolved` together when more arithmetic terms are possible,
so `--draw-answers` declines a complete census in that case.

For a free scalar argument such as `{0 i : nat}`, both `%synth` and
typed queries can try visible names and natural literals from the
types of visible facts. For example, `key : mark 10` can supply the
`10` in `lift {10}`. A finite list of proposals cannot exhaust all
possible numerals. An enumeration can report `unresolved` alongside
checked witnesses, and `--draw-answers` requires complete coverage.
Explicit scalar and list inputs keep their first-order rules.

For an explicit erased type such as `(0 a : type)`, LF resolution
first tries to infer `a` from the result and other premises. A later
fact can fix the type of an earlier callback. If the type remains
free, a single-answer query can use the same
[type choices](#choosing-an-implicit-type) as synthesis.
With `lift : (0 a : type) -> (a -o a) -> token`, for example,
`%query token` can return `lift nat (x => x)` as evidence.
The type choice uses the current address and remaining budget.
Larger types can leave a bounded search incomplete.

These routes apply to fully supplied LF calls without delayed argument
alignment or arithmetic setup. When the written predicate also has
clauses, the two routes share the address space. Search replays a
projected proof through LF resolution and counts it once if both the
checked goal and proof graphs match. This can change addresses.
A visible proof such as `key : tag (not u)` can have no first-order
clause. When the two routes share a query, a checked premise calling
that family at its declared arity can then remain unresolved on the
first-order path. The LF path can still use `key`.
A successful proof does not establish exhaustive coverage for an
open query or for `--draw-answers`.

For a higher-order answer, `--witness` prints the answer and its checked
`%check` derivation. The checker can reject an answer or exhaust its own
budget independently of discovery. In either case the error is reported.
See [higher-order query modes](TWELF.md#what-runs-today) for the
first-order fallback and incomplete searches.

In [the STLC example](examples/stlc.no) the first premise of `evApp`
determines the lambda body `F`, and the second supplies the argument
value `V`. The last evaluates `F V`. See [the semantics target](TWELF.md)
for the scope of the preservation example and the extra checks required
for a metatheorem over all contexts.

The short [mode declaration](TWELF.md#modes) checks the order in which
an LF rule can determine its parameters. `%mode eval +M -V` requires
a known term `M` and a determined output value `V`. The argument names
must be distinct. A star means the mode imposes no requirement on
that argument. Modes and grades are separate. A successful check leaves
coverage, context and termination obligations open.

[Graded blocks](TWELF.md#graded-context-blocks) describe the local
hypotheses that a premise may introduce. Write `%worlds () (p _)` for
the empty world or `%worlds (a | b) (p _)` for repeated blocks chosen
from `a` and `b`. Fields have quantity `w` by default. A `some`
parameter belongs to the context preceding its block.

[A termination order](TWELF.md#descent-on-derivations) selects one
explicit input, as in `%terminates E (pres E _ _)`. In the supported
fragment each recursive call must take a strict constructor subterm in
the selected position. [Mutual calls](TWELF.md#mutually-recursive-rule-trees)
share one directive, as in `%terminates N (even N _) (odd N _)`.
A terminating relation can still fail to produce an answer.

No can export the unsplit [input coverage matrix](TWELF.md#input-coverage)
with `no --coverage pres examples/stlc.no`. The Lean command
`no-lean --coverage MATRIX` verifies the resulting first-order problem. Use `--output-coverage`
on both commands to check [recursive results](TWELF.md#output-coverage).

### Dependent premises

A named parameter can be determined by the conclusion.
[An indexed rule](examples/dependent.no) has the following type.

```
build : 1 n : nat. P n -o Q n -o R n
```

Given the goal `R n`, search supplies the explicit argument `n` and
consumes it. The remaining goals are `P n` and `Q n`. Both types still
refer to the same level. The resulting term is `build n p q`.

Unfolding an imported goal can reveal an index from a private dependency.
If the answer must name that index, search needs a visible spelling
such as a public alias or a name from a direct import.

When a named parameter affects only later domains, search keeps distinct
witnesses even when they leave the same residual.
[An example](examples/choose.no) requires `P x` and `Q x` for the same
erased `x`. Both `a` and `b` are available, but only `b` leads to a proof.
Try `no --bits 0 examples/choose.no` and
`no --proof --bits 1 examples/choose.no`. The former fails and the
latter returns `example = mk b pb qb`. The checker validates the entire
application after substitution.

Witnesses can be local assumptions, declared objects, projections of
either and applications of those heads. For example, given a proof of
`P (wrap (pack b a b))`, search can supply `wrap (pack b a b)` to a rule
requiring `P x`. Even if `pack` takes ordinary arrow arguments, each
choice of argument can change the index used in the next premise.

Search matches the result of a head against the witness type before
choosing its arguments. An argument fixed by the result needs no further
choice. Otherwise the [same search](src/synth/driver.rs) that proves
ordinary premises supplies the witness. It passes the checked term to
each later domain that depends on it. This also works when the term is
arithmetic evidence or an injection into a sum.

Save this example as `evidence.no`.

```no
out : type
other : lt 1 2
p : (lt 1 2) -> type
yes : p decide
use : (0 e : lt 1 2) -> p e -o out
%synth chosen : out
```

Both `other` and `decide` prove `lt 1 2`. At `--bits 0`, the next goal
is `p other`. The opaque constant `other` does not convert to `decide`,
so this branch fails. At `--bits 1`, the next goal is `p decide` and
`yes` supplies the proof.

```sh
no --bits 0 evidence.no
no --proof --bits 1 evidence.no
no --proof evidence.no
```

Both proof commands return `chosen = use decide yes`. The witness
inherits the remaining [synthesis depth](#choosing-a-synthesis-depth).
Lambda and pair introductions follow their types without consuming
a level. All attempts spend LF fuel. A stuck comparison supplies no
`decide` evidence.

In [the fold package](examples/fold-package.no) the consumer accepts
an erased family `p`, a base of type `p 0` and a step from `p 0` to
`p 1`. The supplied base has type `family (index 0)`. Both `family`
and `i => family (index i)` leave the same resources. Only the latter
makes the base and step match the two endpoints.

[The decimal fold](examples/fold-algebra.no) chooses an unrestricted
algebra. The two arms provide the value at the empty list and the step
for a digit. The synthesized pair is

```
<zero, digit rest => append rest digit>
```

The direct step `append` gives 24 on arguments 2 and 4. The lambda gives
42, as required by the observations. The example checks three observations
and runs the chosen algebra on a two-digit input. These finite checks
leave correctness on arbitrary inputs open.

Both arms of a linear pair start with the same available resources and
must return the same residual. An unrestricted witness may bind fresh
linear inputs but cannot capture an outer linear assumption. Erasure
extends under every binder of an erased witness. Search still uses
saturated applications and can miss a partial application.

## Addressing synthesis choices

In a file with synthesis requests, one path supplies all the requested
bindings and answers the queries. A term can have the right type and
still fail a later equation or leave a query with no answer. Ordinary
and addressed search use the same tree of choices.

Ordinary search can revisit any earlier choice. By default it starts
at the shortest active bit prefix, breaking ties from the left.
Once that prefix runs out, [linear resource checks](#retrying-linear-premises)
can guide the next choice within the remaining interval. For single-answer
requests, search stops at the first complete success.
The [arithmetic decoder](RELATIONS.md#arithmetic-decoding-of-search-paths)
lets you select a path or explore alternatives.

```sh
no --bits - examples/exchange.no
no --bit-depth 3 examples/exchange.no
no --proof --bits 111 examples/exchange.no
```

The first command asks for a bit. The second finds four derivations,
shown here in address order.

```
0 [0b0, 0b0.1) exchange = f => f
10 [0b0.1, 0b0.11) exchange = f x => f x
110 [0b0.11, 0b0.111) exchange = f x y => f y x
111 [0b0.111, 0b1) exchange = f x y => f x y
```

The caller can return `f`, supply one argument, or supply both.
The first two terms and the last differ only in how far they expand
the function with lambdas (eta expansion). The third swaps the inputs.
The last command exports the fully expanded caller at `111` for LF replay.

Each step with alternatives subdivides the current interval. Forced
steps take no bits. A rule is chosen before its premises, and each
linear argument passes its unused inputs to the next argument.

### Two bindings and a query

Here the first binding determines the type of the second through
`alias`. Either `x` or `y` works locally. Each of `p x` and `p y` has two proofs.
Only `y` with `uy` lets the final query succeed. Even then there are
two ways to prove the same answer.

```sh
d=$(mktemp -d)
cat > "$d/query.no" <<'NO'
%use foundation
a : type
x : a
y : a
p : a -> type
px : p x
ux : p x
py : p y
uy : p y
%synth first : a
alias : a = first
%synth second : p alias
q : (0 u : a) -> p u -> type
left : q y uy
right : q y uy
%query q alias second
NO
no --proof "$d/query.no"
no --bit-depth 3 "$d/query.no"
no --draw --proof-graph "$d/query.no" > "$d/query.dag"
no-check --verify-proof "$d/query.dag" "$d/query.no"
```

For this source, `--bit-depth 3` reaches these two derivations. Their
display order can vary.

```
110 [0b0.11, 0b0.111) first = y
second = uy
q alias second
111 [0b0.111, 0b1) first = y
second = uy
q alias second
```

The interval on the first line covers the whole derivation. Try
`no --bits 11 "$d/query.no"`. Both bindings are fixed, but the query
still needs a choice. Compare the proofs at the two addresses.

```sh
no --bits 110 --proof "$d/query.no"
no --bits 111 --proof "$d/query.no"
```

Each prints `first = y` and `second = uy`. The final `%check` uses
`left` in one proof and `right` in the other. With no output option,
`no "$d/query.no"` prints the query answer alone. Both `--proof` and
`--proof-graph` export one complete derivation without intervals.
The independent checker verifies three LF obligations in the graph.
Proof output requires a single answer per query. Graph output also
requires typed queries. Diagnostics such as `--anf` show the query
plan without searching for answers.

`--proof-graph` checks that the selected proof can be represented and
replayed. When the source contains synthesis requests, each candidate
includes all earlier bindings and later queries. Graph construction
and canonical replay each start at the verifier's checked source prefix
with its remaining LF allowance. A successful export can finish outside
the search watchdog slice.

In a query-only file, each answer extends a shared graph. If an answer
exceeds a graph limit, search discards just that extension and keeps
the earlier queries intact. The finished graph must replay as a whole.

First-answer search charges rejected verifier work to the remaining
`--steps` budget before trying another candidate. Graph depth and
visibility limits can reject a candidate. A disagreement during
canonical replay stops the run.

An explicit `--bits` address reports its own outcome. A distinct-answer
draw keeps the exact witness selected by `--draw-answers`. If its graph
cannot be exported, the command reports that failure.

### Following a path

Each `%synth` can use the declarations available at that point. The
checker installs each proposed binding, checks intervening declarations
including unused ones, then continues to the next request. `%find`
and `%contra` also belong to the path. Queries use the completed
signature. A failed attempt leaves no bindings behind. All attempts,
including later checks and query work, share the walk's `--steps` budget.
When synthesis and queries share a walk, the default LF allowance
checks the prefix up to the first request. The walk then starts with
the full search allowance. Increasing `--steps` can fund more retries
without raising the limits for proof replay.

After a dependent `%synth` request or typed query fails, ordinary
first-answer search can [suggest earlier choices](src/discovery/hints.rs)
on a retry. The default command, `--proof`, `--proof-graph` and
`--witness` can use these hints for a run of `%synth` requests with
no intervening object declarations or registered classes. Search
matches the goals it reached against direct facts in the original local
and opened declarations. For queries it considers only calls through
the failed one. A call can contribute direct hints when its operands
are names and it has no setup constraints or pending alternatives.
A qualified name in a type can identify a family.
Only local objects and objects from explicitly opened modules can
be suggested. Two objects with the same short name in different
modules remain distinct. For example, knowing which van carries an
instrument can suggest a technician licensed for that van.

Hints cost at most one eighth of the other work already done and at
most one thirty-second of the walk's initial budget. They can change
which witness wins after a failure. They preserve every alternative
and its address, and the checker still validates the whole path.
Explicit addresses, draws and exhaustive search skip these hints.

A supplied prefix can force a different choice from the one suggested.
After a completed rejection, search can favor the first such missed
choice on a later attempt. It looks up the actual ordinal in the
checked menu and retains its arithmetic interval. A deeper miss can
replace the suggestion. Each replacement needs new funding from work
on active paths. The scheduler checks for a live address again before
use. New evidence, retirement of any part of the interval, a parked
retry or a round restart discards the pending suggestion.

This preference never reopens a parked branch or skips checking a
binding. A watchdog can still park a useful prefix before the next
choice. Its normal retry may come too late for the remaining budget.

After the first genuine choice, ordinary search gives each path a
limited share of that budget. If a fill leads to a recursive query
that keeps asking for the same premise, the path can yield and a
different fill can answer the query. Yielding preserves the interval.
A retry can spend more steps on it without changing any choice's
address or the `--synth-depth` bound.

After a fork, ordinary first-answer search with no explicit depth
can also yield when an application would pass five backward levels.
This leaves room for four levels and a final short application that
can also be reached through a backward rule. Search can try structural
evidence before another unfinished application. All choices keep
their intervals in the depth-256 tree.

Once the active paths finish or yield, a round with a depth yield
doubles that allowance up to 256. A step limit on a path can also
grow between rounds. Only unfinished intervals return. Work spent
on siblings can earn an earlier retry while the round continues.
Such a retry may explore deeper immediately, within its earned
step allowance. This gives an expensive proof another chance even
if its sibling has many alternatives.

For an ordinary first answer, a retry can resume just before LF
resolution in the first binding. This [checkpoint](src/synth/driver/continuation.rs)
belongs to that declaration and can be reused only when the live
address already determines every saved choice. A resumed proof still
has to pass all later declarations and queries. The walk charges for
restoring the checkpoint and keeps the original work in the path's
step allowance. If there is no usable checkpoint, it retries from
the declaration boundary.

The limit is cooperative. Work before the first choice can use the
whole budget. Projection and individual operations can run until their
next step check. Separate limits on memory, reconstruction and replay
still apply. Every retry pays for repeated work. Exhausting `--steps`
leaves the search inconclusive, including after partial output from
`%query all`.

`--bits` follows only the supplied address. A failed premise can give
`no_answer`, a missing decision gives `need_bit`, and a rejected LF
declaration can report the address and the checking error. A detected
depth cutoff can give `unresolved`. None of these rules out a proof at
another address or depth.

`--draw` samples paths until one succeeds or the search stops.
`--bit-depth` lists the successes it reaches within the address bound
and can report `unresolved` for other branches in the same run.
With `%query all`, `--draw` continues after each success. Distinct
derivations keep separate intervals even when they print the same
query answer. [`--draw-answers`](RELATIONS.md#drawing-distinct-scalar-answers)
groups complete paths by the values of one direct typed scalar query.
The same key can arise under different bindings. A proof contains the
selected path's bindings, query claim and any private inputs.

All numeric bindings on a trial share one allowance for continuing
a literal. Ordinary search starts with one continuation and doubles
the allowance with the round's step slice. A paused continuation
retains its interval for a later round. Explicit addresses and
`--bit-depth` use their own bit limits. A partial code needs another
bit. A bounded listing with live prefixes ends in `depth_exhausted`.

For `%query all`, ordinary and sampled listings stop after a complete
round at the requested width, or earlier if they exhaust their steps.
The width is one at the default million steps and doubles at two,
four, eight million and so on. A remaining literal branch gives
`unresolved` after any answers. Running out of work can instead give
`budget_exhausted`. A distinct-answer draw declines a census reaching
an open numeric binding, even if all observed values were equal.

If a later declaration or `%check` requires two terms to convert and
the kernel decides they differ, the census rejects that assignment
and continues. The same rule applies when `decide` computes false.
For example, `%check decide : lt 1 n` rejects an assignment of 1 to
`n` and accepts 2. An opaque `n` can leave the comparison stuck,
which prevents a draw. A blocked branch or a
detected depth cutoff also prevents a draw.

### Repeating an address

To follow a printed draw, use `--range --bits` with the same weights.
An address that once ended at a successful choice can become a prefix.
For example, adding another request can split the interval of the first
binding. Search also considers short applications at the depth boundary
and can choose among indexed eliminator premises of different lengths.
These alternatives can subdivide earlier terminal intervals even for
unchanged sources. If replaying an address asks for another bit, inspect
the new choices. To keep a particular proof across changes to the search
strategy or declaration order, save its checked text or graph.

A hidden type or index can depend on an operand alone. For example,
`read : {0 a : type}. token a -o nat` learns `a` from a supplied token.
When a premise needs that information, search checks applications of
the head to one or two atoms in the current context. A head with no
matching application contributes no choice. Otherwise the decoder
charges its weight once, then chooses uniformly among that head’s
distinct checked applications. With `--range`, the [rounded interval
widths](formal/RangeRefinement.lean) can differ by one cell at this
second choice. An implicit `%apply` projection and the same explicit
projection count once. Checking pairs can take quadratic work in the
number of available atoms and uses the LF step budget.

For an implicit object that occurs in no later domain or result,
`%synth` can search for an argument just as it would for an explicit
premise. For example,

```no
u : type
token : type
lift : {0 r : u -o u} -> token
%synth t : token
```

At depth one this gives `t = lift {x => x}`. The brace records the
argument and the declared quantity governs its use. Earlier user
arguments in the same implicit group must also be supplied in order.
An earlier argument fixed by the result is written without another
choice. Class constraints still use automatic evidence. A parameter
referenced by a later argument or by the result remains subject to
inference.

A later proof can determine an earlier brace. For example, given
`key : p x` and `lift : {0 i : u}, {0 f : u -o u}. p i -> token`,
search can build `lift {x} {v => v} key`. Matching `key` against
`p i` fixes `i` to `x`. Each different matching proof keeps its own
choice, even if it gives the same index. When the available proofs
leave an index undetermined, that branch can remain unresolved.

Search also follows `fst` and `snd` when a pair appears after implicit
arguments. For example, save this as `controls.no`.

```no
%class controls t where
  buttons : t & t

%synth select : {0 t : type}, [controls t]. t
```

`no --bit-depth 2 controls.no` finds both `t => fst buttons` and
`t => snd buttons`, up to binder names. The expected result fixes
the type of each button. The local constraint supplies the instance.
An ordinary argument before the pair still needs a value.

Use [weighted draws and Luby restarts](RELATIONS.md#weighted-choices-and-restarts)
to change the search distribution. In `exchange`, `--weight y=3` gives
`f y x` three quarters of the interval for the fully expanded callers.
The two shorter callers keep their original intervals.

### Choosing an implicit type

A result type, an operand or a class constraint can determine an
implicit argument. When that leaves a leading erased type parameter
open, search can also choose a type explicitly. The printed braces
record the choice for replay. If a later parameter needs braces,
the term also supplies earlier implicit arguments in order.

```sh
d=$(mktemp -d)
cat > "$d/implicit.no" <<'NO'
out : type
rule : {0 t : type}. (t -o t) -o out
%synth chosen : out
requires : out -> type
ok : requires (rule {int} (x => x))
later : requires chosen = ok
NO
no --synth-depth 1 --proof "$d/implicit.no"
no --synth-depth 1 --bit-depth 9 "$d/implicit.no"
```

The identity function works at many types. Without the last three
declarations, the first command chooses `rule {nat} (x => x)`.
The check of `later` rejects that choice. Search continues and returns
`chosen = rule {int} (x => x)`.

An explicit erased argument can also ask for a type. For
`lift : (0 a : type) -> (a -o a) -> out`, synthesis can choose
`lift int (x => x)`. It checks the chosen type and substitutes it
into all later argument types before searching for their proofs.
A type fixed by the result needs no extra choice. Local types and
local family applications remain available alongside constructed types.

Inference determines a type up to conversion. Search does not try
every equivalent spelling of a determined type. A fixed operand
`x : tag nat` supplies the type in `read x` when
`read : {0 t : type}. tag t -o out`. An operand
`w : {0 s : type}. tag s` leaves both parameters open, so search
can choose `read {nat} w` or `read {int} w`. When the two routes
produce the same checked graph, the inferred spelling owns that proof.

Applying `rule` spends one backward step. At size zero, type choices
include `nat`, `int`, visible type names that take no arguments, and
local type parameters. Each `not`, `&`, linear arrow or unrestricted
arrow costs one more step. The remaining depth is shared across the
type arguments and the parts of each compound type.

Search can also choose a visible type family with explicit operands,
including one bound locally. With `x : a`, `y : a` and `pair : a -> a -> type`,
for example, `rule {pair x y} (z => z)` spends one step on the rule and
one per application. The first application is an alternative to the
size-one connectives. Further arguments draw on the remaining depth.
Where a family is available, addresses in this layer can change.
Size-zero choices keep their intervals.

The arguments are chosen in order. They can be local variables, object
names available to search, or nullary types at a `type` parameter.
An object index can also apply a visible function to such arguments.
For example, `tag (f x)` spends an extra step for `f x`. Calls can
nest, so `tag (f (g x))` spends three steps in all. A function may
take several explicit arguments, each costing a step. Search
follows this branch only after choosing to build an application.
Introducing it can change the addresses of the atomic alternatives.
In `family : (0 i : a) -> p i -> type`, selecting `x` for `i` makes the
next argument require `p x`. Occurrences in a type are erased, so an
index does not consume a linear input.

A family can begin with erased implicit parameters that its explicit
operands determine. With `tag : {0 t : type}. t -> type` and `x : a`,
search can write `tag x`. This gives the same graph as `tag {a} x`.
Both applications cost depth, but the inferred argument adds no
choice to the address.

Search can try the current size or move to the next. Going beyond
the remaining depth leaves an `unresolved` branch, even if another
branch succeeded. Dependent products can still be inferred or
supplied by hand.

#### Choosing a class carrier

When a leading erased type parameter is the carrier of one or more
[type classes](#type-classes), search can try visible types that have
evidence for every constraint. A local type parameter can use the
givens in scope. Visible aliases share the same instance but can give
distinct proof graphs. Braces supply only the type. The checker still requires
unique evidence for each anonymous dictionary.

For example, save this as `panel.no`.

```no
%class panel a where
  start : a
  show : a -> nat
%instance panel nat where
  start = 0
  show x = x
%instance panel int where
  start = 1
  show x = 7
%synth display : nat
requires : nat -> type
ok : requires 7
later : requires display = ok
```

Writing `display = show start` leaves the carrier unknown. The result
of `show` is always `nat`. Running `no --synth-depth 1 --proof panel.no`
returns `display = show {int} start`. The type argument also fixes the
type of `start`. The later declaration requires 7, so it rules out both
`start` at type `nat` and `show {nat} start`, which each give 0.

## Refutations

[Evidence synthesis](examples/evidence.no) constructs refutations
directly. It can choose a side of a refuted pair, eliminate a linear sum
by cases, cut complementary assumptions and decide closed arithmetic.
To refute a product, it uses the same [witness search](#dependent-premises)
at the declared grade, substitutes the witness into the result type and
searches for an inhabitant of the resulting refutation type.

```
five = 5
fifteen = 15
%synth large : not (n : nat. lt n 10)
```

Choosing `five` leaves the uninhabited arithmetic goal `not (lt 5 10)`.
Choosing `fifteen` succeeds with `counter (fifteen) (decide)`. With
`--weight fifteen=3 --bits 1 --proof` the decoder takes the latter branch.
The LF verifier checks both the witness and its evidence. Use `%find` to
enumerate naturals through a supplied bound. An unsuccessful search for
an inhabitant of `A` never supplies a term of `not A`.

[An example](examples/refute.no) finds, checks and consumes a counterexample.

```
small : type = n : nat. lt n 10
%find bad through 20 : not small
exclude : small -o void = all => cut all bad
```

For a single explicit product, the independent [Lean verifier](formal/README.md#natural-quantification)
can check the certificate against the original query. Try
[the square-bound example](examples/counterexample.no).

The returned term for `small` is `counter 10 decide`. Replace the find command with
`bad : not small = counter 10 decide` to replay it without search.
The checker instantiates the body at 10 and checks negative evidence for
`lt 10 10`. The witness field inherits the product's quantity. `decide`
checks closed `lt` and `ne` comparisons, their conjunctions and their refutations
over exact naturals and integers.
`%find` scans natural literals in increasing order from zero through the
inclusive machine-sized bound. At each counterexample below the bound,
one branch uses it and the other continues the scan. If the candidate
fails a later requirement, search can still try the rest. A counterexample
at the bound needs no choice.

In [the example](examples/refute.no), ordinary search accepts the first
counterexample, 10. Try `no --bits 0 examples/refute.no` to select it or
`no --bits 10 examples/refute.no` to continue once and select 11.
If the scan finds no counterexample, the goal remains unresolved.
The [Lean search proof](formal/Find.lean)
distinguishes the least counterexample found by the producer from the
single false instance required for replay. Its [indexed fragment](formal/README.md#natural-quantification)
keeps type-level occurrences separate from live uses of a natural.

### Consuming a counterexample

For `p : not (1 x : A. B x)`, the expression `unpack p h` checks
against `C` when `h` checks against `1 x : A. not (B x) -o C`.
The result must be an object type, so `C : type`. The same restriction
applies to `cases`. Returning `type` itself would allow a type to be
projected from an impredicative existential. The verifier enforces this
boundary even for a nested erased argument. See the [certificate
regressions](tests/replay.py).

The handler receives the witness at its declared quantity and the refutation
linearly. The result type is in the surrounding context. Reduction sends
`unpack (counter x n) h` to `h x n`. The argument of `unpack` must
synthesize its type, so a bare counterexample needs a typed binding.

[Tensor](examples/tensor.no) defines the multiplicative pair in No.

```
tensor_type : type -> type -> type = a b => not (a -o not b)
tensor : {0 a b : type}. a -o b -o tensor_type a b =
  a b x y => counter x y
fold : tensor_type nat nat -o nat = p => unpack p add
%norm fold (tensor 20 22) : nat
```

The result is 42. Both components are consumed once. For a dependent
example, the same file uses `%find` to refute `small` and passes both
the discovered 10 and evidence of `not (lt 10 10)` to an observer.
The eliminator is a primitive rule of the LF kernel. The STARK term
checker currently handles arrows and additive products.

### Reindexing a dependent challenge

Suppose `t` supplies a proof of `b i` at every natural `i`. A
counterexample to the family `x => b (f x)` supplies a witness `x`
and a refutation `n` at `f x`. Move the witness through `f` and keep
that same refutation. The [tensor example](examples/tensor.no) checks
this operation and its cut equation at two grades.

```no
cut t (reindexOne b f (counter x n))  ≡  cut (t (f x)) n
```

With a linear witness, `reindexOne` consumes `f : nat -o nat`
once and applies it to `x` once. With an erased witness, `reindexZero`
can use a map such as `i => add i i`. Both operations spend the
refutation exactly once. The [replay tests](tests/explicit.py) reject
duplication in the linear case and substitution of a different fiber.
These equations concern constructed challenges. A neutral package
still needs a constructor view for direct observation.

The [Lean model](formal/ChuCounter.lean) covers unary index expressions
built from natural literals, the input, addition and multiplication.
It checks the actual counter evidence and preserves the remaining
linear slots even if evaluating the witness uses several slots.
Every observation of the transported challenge sees the new index
and the original refutation. Specializing a product normalizes the
resulting fiber. For example, a refutation declared at `not (at (add 20 1))`
may now be needed at `not (at 21)`. The [indexed checker](formal/Indexed.lean)
checks the evidence at its original type and compares both normal
forms. This conversion preserves the grade and consumes no additional
resources. It cannot exchange `add i 1` with `add 1 i` at a neutral
`i`. The direct cut and the cut after specialization now give identical
verification results.

## Refutation and the four units

The built-in family `not` is involutive. These [definitions](src/core/units.no) use the
ordinary object rules.

| Unit | Definition | Operation |
| --- | --- | --- |
| `void` | `0 r : type. r` | `absurd : void -o R` |
| `top` | `not void` | `toTop : A -o top` |
| `()` | `0 r : type. r -o r` | `unit : ()` |
| `bot` | `not ()` | `runBot : bot -o top -o R` |

`()` denotes the multiplicative unit type. Where an object value is
expected, `()` also writes its inhabitant `unit`. A value of `top`
can hold a linear input. For example, `x => <x, toTop x>`
checks at `A -o A & top`. Both branches consume `x` exactly once.

```
absurd : void -o R = v => v R
contradict : A -o not A -o R = x n => absurd (cut x n)
```

These definitions take implicit erased type arguments. The second gives
the result-polymorphic [exclusion operation](https://github.com/ekmett/linear-logic/blob/3894864db6695a996385d4fdbfe4dbd303f5ba3c/src/Linear/Logic/Prop.hs).
The [examples](examples/units.no) check the dualities and both directions
of `not A ~ not B` iff `A ~ B`. Applying `not` to both sides of the
first equality gives the second by double negation.

For an arbitrary family `f`, congruence goes from `A ~ B` to
`f A ~ f B`. The converse fails for `ignore = a => nat`.
The elaborator can cancel matching rigid constructors and `not`.
It also solves `not A ~ T` by setting `A` to `not T`.
A family parameter supplies no such rule. Other constraints must fix
the index or the caller must write it explicitly. Natural addition
permits cancellation of a common summand.

## Exponentials and par

[modal.no](examples/modal.no) follows the representations in
[linear-logic](https://github.com/ekmett/linear-logic/blob/3894864db6695a996385d4fdbfe4dbd303f5ba3c/src/Linear/Logic/Internal.hs#L376-L400).
Run `no examples/modalities.no` to check the [examples](examples/modalities.no).

```
%data bang : type -> type where
  ur : A -> bang A
whyNot : type -> type = a => 0 r : type. not a -> r
par : type -> type -> type = a b => (not b -o a) & (not a -o b)
```

`ur` requires a reusable input. Opening the box consumes it once and makes
the payload available at quantity `w`. Conversely, `because a r q n`
consumes `q : whyNot a` once and can reuse the refutation `n : not a`.
The result parameter ranges over object types. The two projections of
[par](https://github.com/ekmett/linear-logic/blob/3894864db6695a996385d4fdbfe4dbd303f5ba3c/src/Linear/Logic/Internal.hs#L207-L270)
share a linear budget. Choosing one consumes the offer. Thus `par (not a) b`
offers the backward map and the forward map of a linear implication.

The ordinary unit `returnWhyNot : A -o whyNot A` uses `contradict`.
For a different choice of refutation type, `propBy a na` packages an
exclusion function `0 r : type. a -o na -o r`. The forms
`whyNotBy na` and `parBy a na b nb` name these duals explicitly.
For example, `whyNotProp (not a)` pairs `whyNot a` with `bang (not a)`.
Joining a nested why-not uses `q r (ur n)`. These are library operations.
The kernel does not reduce `not (bang a)` to `whyNot (not a)`.

An additive pair alone carries no proof that the branches agree under
cut. In `dualDup` the tensor exclusion uses the left projection while
contraction uses the right. The lemma takes exactly the equality needed
for those cuts on the duplicated input.

### Currying a map out of a tensor

Run `no examples/adjunction.no` to check [the three actions of a
curried map](examples/adjunction.no). The kernel's `not (tensor a b)`
converts to `a -o not b`. The chosen dual `par (not a) (not b)` offers
both `b -o not a` and `a -o not b`. In `exchange_cut`, the two actions
`g` and `f` come from a checked `%contra g = f`. For open `x` and `y`,
the order of the two cuts matters.

```
cut f (tensorI x y)  ≡  cut (f x) y  ≡  cut x (g y)  ≡  cut (tensorI y x) g
```

An uncurried map `f` offers a proof map from the tensor to `c` and a
refutation map from `not c` to that chosen dual. A curried map `g`
offers a proof map from `a` to `lol b c` and a refutation map from
`tensor b (not c)` to `not a`. This last choice supplies both fields
directly. The built-in `not (lol b c)` also records which projection
of the additive offer was challenged.

| Linear inputs | Result | Uncurried action | Curried action |
| --- | --- | --- | --- |
| `x : a`, `y : b` | `c` | `snd f (tensorI x y)` | `snd (snd g x) y` |
| `x : a`, `n : not c` | `not b` | `snd (fst f n) x` | `fst (snd g x) n` |
| `y : b`, `n : not c` | `not a` | `fst (fst f n) y` | `fst g (tensorI y n)` |

Both round trips recover all three actions by conversion. Each action
can cut its result against the remaining input. `curry_cuts` and
`uncurry_cuts` preserve those three cuts separately. Agreement between
the cuts needs a further argument. For example, `unit_cuts` checks
that all three reduce to `cut y n` at the Church constructor `unit`.
The challenge to the unit is `counter a (counter y n)`, with an
erased type and two linear fields.

The [Chu model](formal/Chu.lean) requires agreement as part of each
map. It proves the natural tensor–hom adjunction for an arbitrary cut
result.

### Neutral tensor inputs

A variable `p : tensor a b` does not expose its fields. For any linear
consumer `f`, define

```
through a b c f p = unpack p (x y => f (tensorI x y))
```

Opening the package first makes a second opening redundant. In
[adjunction.no](examples/adjunction.no), `tensorContext` and
`homContext` prove the two round trips at **every** input observed this
way. A direct application can distinguish a neutral package from
its reconstruction. In particular, conversion leaves
`unpack p (x y => counter x y)` stuck.

For a direct application the caller can instead supply a constructor
view for this one value. The second field can depend on the first.

```
indexed a b = not (1 x : a. not (b x))
view a b p = 0 pred : indexed a b -> type.
  (0 x : a, 0 y : b x. pred (counter x y)) -o pred p
```

A view proves any predicate at `p` given a proof at every constructor.
`known` builds it for `counter x y`. To transport it along `mapped`,
the first field goes through `f : a -o c`. The map on the second
field reads `x` at grade zero and sends `b x` to `d (f x)`.
`mapCertified` does this for a [refinement](#refinement-and-behavioral-quotients)
with the view erased. The example increments 42 and transports its
equality proof, yielding 43. Given the view as a proof,
`applyRound` identifies the result of opening first with direct
application. Repacking and both direct adjunction laws follow by
specialization. The exchange of the two fields still requires independent
linear types.

The same view lets us compare the two ways of cutting a par offer
against a tensor. `coherent` extends agreement on constructor fields
to all viewed packages. `requireFields` proves the converse. Equality
of the whole handlers suffices even without a view, by `sameHandlers`.
Using a natural number as the cut result exposes a distinction that
`void` can hide. The offer `fault` adds on one branch and multiplies
on the other. At (1, 2) its answers are 3 and 2. `faultDiffers`
separates them using the predicate `n => lt 2 n`.

In the [Chu model](formal/Chu.lean), the two cut equations on fields
are necessary and sufficient for a unique map realizing all three
actions on viewed packages. `Package.direct_iff` characterizes those
packages by agreement with every package-valued consumer after opening
first. The proof needs only two such consumers for the converse.
`outside` gives a carrier with an extra
point where even a coherent offer can distinguish opening first from
direct application. This is a semantic counterexample under the
constructor rule alone.

### Checking arithmetic reader offers

For a natural reader, cutting `x` against a challenge `k` computes
`k x`. The two actions in [adjunction.no](examples/adjunction.no)
therefore have to satisfy `fst p y x = snd p x y` at every pair of
naturals. The [Lean checker](formal/ChuReader.lean) decides this for
closed offers of two linear functions whose bodies use their two
variables, natural literals, addition and multiplication.

```sh
d=$(mktemp -d)
for offer in sum mixed fault; do
  target/release/no --core "$offer" examples/adjunction.no > "$d/$offer"
done
formal/.lake/build/bin/no-lean --chu "$d/sum"
formal/.lake/build/bin/no-lean --chu "$d/mixed"
# Expected rejection with two different observations at one input pair.
formal/.lake/build/bin/no-lean --chu "$d/fault"
```

Both actions of `mixed` compute `(x+2)(y+5)+7`. They commute operands
in different orders, so reflexivity on the open LF terms fails.
The type of `fault` still checks in LF, but its two cuts differ.

The checker reads the original graph and verifies that each branch
spends both arguments exactly once. Each variable can occur in only
one factor of a product. Holding either input fixed makes the result
affine in the other, so equality at zero and one in each coordinate
decides equality everywhere. Without the usage check, `x*x*y` and
`x*y` would pass all four tests. The [graph tests](tests/core.py)
reject that forged linear example and independently compute the
reported disagreements in No. The decision concerns the supplied
graph. It does not construct an LF equality proof.

## Applying a linear implication or an isomorphism

[modal.no](examples/modal.no) represents the two choices in
[linear-logic](https://github.com/ekmett/linear-logic/blob/3894864db6695a996385d4fdbfe4dbd303f5ba3c/src/Linear/Logic/Internal.hs#L307-L368)
as ordinary additive products.

```
lol : type -> type -> type = a b => par (not a) b
%apply lol = snd
iso : type -> type -> type = a b => lol b a & lol a b
%apply iso = snd snd
```

`%apply` gives a local type family one path through additive projections.
The path runs left to right and must end at a function for arbitrary
parameters. Application follows the path to the function. When an
argument position expects a named callable family on the path, the
elaborator stops at that family. An expected arrow takes the whole
path. With no expected type a bare value keeps its full type. The
explicit checker sees ordinary projections and applications.

For example, `inv` is itself an isomorphism. All three checks below
use the same declaration in [modal.no](examples/modal.no).

```
inv : iso (iso A B) (iso B A) = swap_with {lol B A} {lol A B}
%check inv : iso (iso nat ()) (iso () nat)
%check inv : lol (iso nat ()) (iso () nat)
%check inv : iso nat () -o iso () nat
```

The corresponding [higher-order calls](examples/modalities.no) pass
`inv` unchanged, as `snd inv`, or as `snd (snd inv)`. This rule only
projects the supplied value. It never supplies a missing inverse,
guesses a direction, or rewrites the result type underneath an arrow.
Use a lambda when the result needs another projection.

| Expression | Selected operation |
| --- | --- |
| `f x` for `f : lol a b` | `(snd f) x` |
| `contra f n` | `(fst f) n` |
| `i x` for `i : iso a b` | `(snd (snd i)) x` |
| `inv i y` | `(snd (fst i)) y` |
| `contra (snd i) n` | Transport a refutation of `b` to one of `a` |
| `contra (fst i) n` | Transport a refutation of `a` to one of `b` |

The caller chooses one operation per linear offer. A single `i` suffices
for `<x => i x, y => inv i y>` since only one branch runs. Evaluating
`inv i (i x)` needs two uses. [The example](examples/isomorphism.no)
opens a reusable `bang (iso a b)` in `run_reusable`, or accepts a
`tensor (lol a b) (lol b a)` in `run_both`. Each tensor field is spent
once. A tensor alone supplies no inverse laws.

The library dual `apart b a` challenges one direction with a proof and
a refutation. `iso_prop` eliminates the conflict. The kernel's
`not (iso a b)` also records which side of a `lol` was challenged.
`collapse` forgets that choice and `challenge` selects a proof map.
[Both constructor cases](examples/modalities.no) check that collapsing
a chosen challenge recovers the original apartness witness.

### Proving the inverse laws

`is_iso a b i` asks for identity on proofs and refutations at both
endpoints. At `a` this means the following two pointwise equalities.
At `b` use the same requirements for `inv i`.

```
(0 x : a. eq a (inv i (i x)) x) &
(0 n : not a. eq (not a) (contra (snd i) (contra (fst i) n)) n)
```

Both endpoints of `eq` have quantity zero. The nested applications
still have to typecheck, but their use of `i` costs zero. In `remember`
the binder `i` itself has quantity one. The payload `i x` spends it once
and the refinement mentions the round trip in its erased indices.

`checked_iso` packages the offer with erased evidence of these laws.
`checked_id`, `checked_inv` and `checked_compose` construct certified
offers. `forget` projects the computational offer. The example includes
a refutation of invertibility even when both proof round trips hold.

There are two distinct checks for Chu compatibility. Inside No, `chu`
proves equality of the two cuts by eliminating one result of type
`void`. The `%contra` directive below requires the two open cut terms
to agree by conversion. The [Lean model](formal/Chu.lean) relates the
four pointwise laws to equality of both composite Chu maps.

### Swapping a par offer

`par a b` converts to `lol (not a) b`. The two actions answer the same
challenge. A refutation of each input lets either action produce a
contradiction. `par_chu` proves equality of those results. The [Lean
model](formal/Chu.lean) proves the cut equation and involution for
transposition. In No, `swap_laws` checks both projections of a neutral
offer after two swaps.

Transposition can be involutive even when a map loses information.
In [the example](examples/isomorphism.no), transposing first projection
twice recovers first projection. A left inverse would send 1 to both
`<1,1>` and `<1,2>`. The contradiction in `no_inverse` instantiates the
proposed left-inverse law twice, so the hypothesis is unrestricted.

## Structural contraposition

In LF types, `A + B` abbreviates `not (not A & not B)`. The injections
`inl` and `inr` choose a side. `cases s f g` consumes `s` once and checks
each arm against the same outer linear budget. In search constraints,
`+` retains its arithmetic meaning.

```
alpha : type
beta : type
select : alpha & beta -o alpha = x => fst x
%contra reject = select
%check reject : not alpha -o not alpha + not beta
```

The result is `negative => inl negative`. Given a closed transparent
`f : A -o B`, the [transformation](src/discovery.rs) constructs a candidate
`g : not B -o not A`. The [checker](src/core/contra.rs) validates the
candidate's type and usage. Conversion then compares
`cut (f x) n` with `cut x (g n)` under fresh `x` and `n`. The two
terms must agree using the implemented cut reductions. They include
projection, injection, additive pairing, cases, and applying a function
to a counterexample.

Supply a candidate explicitly with `%contra g = f by n => ...`.
For `fst : A & A -o A`, both injections have the right type, but only
the left injection passes the cut check. See [examples](examples/contra.no)
for swaps, case elimination and evaluation at a fixed argument.

### Dependent inputs

The first linear input determines the direction of the map. Earlier
erased and reusable parameters keep their types, grades and visibility.
For each choice of those parameters, the rule is

```
f : 1 x : A. B x
g : 0 x : A. not (B x) -o not A

cut (f x) n  ≡  cut x (g x n)
```

The checker compares the cuts with the parameters, `x` and `n` all fresh.
The right side consumes `x` once. Its use in `g x n` is erased, so `g` can
use it to select an index but cannot spend it. If the codomain contains
no occurrence of `x`, the checker omits that parameter of `g` and uses
the ordinary arrow rule. The test is syntactic, so an occurrence inside
an application of a constant family still counts.

```
at : nat -> type
table : type = 0 i : nat. at i
lookup : 0 chooseAt : table -> nat, 1 t : table. at (chooseAt t) =
  chooseAt t => t (chooseAt t)
%contra challenge = lookup
```

The resulting term is `chooseAt t n => counter (chooseAt t) n`.
Both cuts reduce to `cut (t (chooseAt t)) n`. Even if `at` always returns
`nat`, a counter at `0` can fail the open cut equation. The
[Lean model](formal/Chu.lean) proves the lookup law for any cut result
and gives a two-index example where neither fixed index works.

### Cutting a projected function

The [second lookup](examples/contra.no) chooses a table from a pair.
For `t : (table & table) & nat` and `n : not (at (snd t))`, the open
cut equation is

```
cut t (inl (inr (counter (snd t) n)))  ≡  cut (snd (fst t) (snd t)) n
```

Each injection selects the matching projection. The chosen table takes
its index at grade zero, so `snd t` costs no second live use of `t`.
Changing the inner injection still typechecks but chooses the other table.
The [Lean model](formal/Chu.lean) proves this equation for any path of
projections and any index chosen from the offer.

Both [substitution](src/core/lf.rs) and [NbE](src/core/nbe.rs) leave
ordinary injections on a neutral cut. When the path exposes a counter,
the reducers consume it in the same step. This puts the projections
under an application, where the projection rule cannot undo the step.
The argument moves unchanged between `counter` and application, keeping
its grade and the instantiated type of its refutation.

Substitution can expose a stuck `cases` at the head of a series of
applications and projections. Inside a cut, the reducers collect the
matching counters and injections and immediately distribute the cut
into both arms. Each arm binds a fresh argument and gets the same
outer linear resources. This rule works in either cut direction.

[Readback](#conversion-and-readback) needs the first operand of `cut`
to synthesize a type. An injection introduced by cut reduction has no
source occurrence to annotate. When its payload has no cut step,
readback can print the matching projections on the right.

## Publishing an implementation

Mark a top-level object definition or a synthesis request with
`public`. For a separate signature and equation, put the marker on
either one. The recipient supplies a signature with a `%synth` slot
for each implementation, in the same order.

```sh
d=$(mktemp -d)
cat > "$d/signature.no" <<'EOF'
%synth square : nat -> nat
%synth fourth : nat -> nat
%synth apply : (nat -o nat) -o nat -o nat
EOF
cat > "$d/entry.no" <<'EOF'
square : nat -> nat
public square x = mul x x
private = square 1234567
public fourth : nat -> nat = x => square (square x)
public %synth apply : (nat -o nat) -o nat -o nat
EOF
target/release/no --publish "$d/signature.no" "$d/entry.no" > "$d/implementations.dag"
target/release/no-check --verify-proof "$d/implementations.dag" "$d/signature.no"
```

The [publisher](src/core/publication.rs) exports the checked LF bodies,
including the term found for `apply`. The graph contains the calls to
`square` written inside `fourth`. The separate call with argument
`1234567` stays out. The publisher never runs a query or an unmarked
search. Skipped requests supply no terms for later declarations.

The entire graph must replay against the recipient's signature before
the publisher prints it. A global dependency must already be present
there, with the same definition if transparent, or be an earlier
published binding. Local `let` and `where` expressions inside the
implementation elaborate as usual. A term can itself disclose data.
The marker leaves module lookup and ordinary proof export unchanged.

## Replaying compiled LF evidence

The [application example](examples/apply.no) asks for a term that uses
both a function and its argument exactly once. The candidate can come
from [`no --proof`](PROOFS.md#replaying-a-synthesis-result) or from a
person. Align assignments (`name = term`), `%check` commands and any
[`%inputs` lines](RELATIONS.md#checking-computed-arguments) in a text
certificate. Compiled graphs keep their own wire format. Try a handwritten
proof with the standalone Rust checker.

```sh
cargo build --release --locked --bin no-check
d=$(mktemp -d)
src=examples/apply.no
printf '%s\n' 'apply = f x => f x' > "$d/apply.proof"
target/release/no-check --compile-proof "$d/apply.proof" "$src" > "$d/apply.dag"
target/release/no-check --verify-proof "$d/apply.dag" "$src"
```

The last command prints `verified 1 LF obligation`. Compilation elaborates
and checks the supplied proof, then writes a `NO-LF-1` graph with explicit
arguments. Replay checks the source and its [imports](#modules) afresh.
It checks the decoded terms directly in the kernel, without searching or
elaborating the proof again. Both `no` and `no-check` accept these commands.
`--verify-proof` also accepts the original text.

To ask the solver for an explicit graph in one command, run

```sh
cargo build --release --locked --bin no --bin no-check
d=$(mktemp -d)
target/release/no --proof-graph examples/list-sudoku.no > "$d/grid.dag"
target/release/no-check --verify-proof "$d/grid.dag" examples/list-sudoku.no
```

For typed queries, `--proof-graph` records checked terms while their
shared subexpressions are still available. All queries use one graph.
If earlier synthesized bindings affect later declarations, the solver
compiles the complete textual evidence in source order. In both cases
it independently replays the graph against the source and its imports
before writing any output. The replay allowance covers the whole file.
`--proof` continues to produce text. A large derivation can fit the
replay budget in graph form even when its expanded text exceeds it.

The decoder accepts either proof format for one completed derivation.
For example, the [signed square](examples/signed-square.no) has two
roots for each displayed value.

```sh
d=$(mktemp -d)
p=examples/signed-square.no
target/release/no --draw-answers --seed 7 --proof-graph "$p" > "$d/root.dag"
target/release/no-check --verify-proof "$d/root.dag" "$p"
```

The graph records the exact ordered `%inputs` of the selected proof.
The solver checks that claim without repeating the search. The graph
proves the answer for the source. It makes no claim about sampling
probabilities, the seed or exhaustive enumeration.

For a closed first-order answer, the solver can propose applications
directly to the checker. Constants must be visible in the query's scope.
For known `nat` and `int` domains, including nested lists, the solver
chooses casts per occurrence. The same value can appear as `3` in a
natural list and `of_nat 3` in an integer list. Signed literals cross
by value. The checker allocates negative numbers in its own pool.

The direct path accepts magnitudes that fit in both 64 bits and the
host's `usize`. Larger literals, computed query inputs and unsupported
spines use the ordinary text reader with the remaining answer budget.
Both paths check the goal, match it against the original query and
check the proof. A failed check ends the attempt.

Binder names disappear into de Bruijn indices. Renaming `f` and `x` in
the assignment leaves the graph unchanged. Changing the grade of `x`
from `1` to `w` in the source invalidates the old graph, even though the
same text still checks. The graph records the goal, the term and their
transitive dependencies, including qualified names, types of assumptions
and bodies of definitions. Changing a used definition can invalidate the
certificate even when its type stays the same. Recording a dependency
does not make a private import visible to the proof.

An erased implicit argument may be forced by a public declaration.
Suppose `lib` imports `base` and exports
`accept : {0 a : type}. a -o nat` and `foo : base::secret`.
Then `lib::accept lib::foo` determines `a` from the checked type of
`lib::foo`. The graph can retain this occurrence of `base::secret`
without giving other terms access to the private import. Replay looks
for that exact binder in the domain of a later explicit argument,
matching the type of a visible global through rigid applications.
It checks the projected syntax itself. A convertible replacement, an
unrelated index, or an arbitrary reference to a private value cannot
use that permission. More general inference through local variables or
reducible families may require direct imports for graph compilation.

The domain of a visible global's explicit argument can also force a
private type in the result of another visible global. For example, given
`lib::pack : {0 a : type}. lib::tag a` and
`lib::read : lib::tag base::secret -> nat`, the caller can write
`lib::read lib::pack`. Each hidden argument of the inner call must be a
bare rigid type constant in an erased implicit type position. Replay
compares the declared result with the enclosing argument's declared
domain. It follows matching rigid heads of equal arity. Each hidden
binder needs at least one occurrence where the domain names that exact
constant. Unfolding a type alias or substituting an earlier argument
cannot supply a missing occurrence. The permission ends at this use.

When one implicit type occurs repeatedly in a result such as
`pair a a`, the expected type can supply more than one spelling.
If the first is a private abbreviation, No can use a public alias at
another occurrence of the same parameter. Both must resolve to the
same declaration. An already visible or literally forced type stays
unchanged. Another parameter cannot supply the alias.

This choice also applies inside definitions. If an older graph records
a definition that inferred the private spelling instead, regenerate
it with `no-check --compile-proof` from the text evidence and the
original source. The new graph records the inferred public alias
and its dependencies.

Identical syntax shares a node. The kernel checks each occurrence in
context. In `x => <x,x>` the two alternatives start with the same linear
input. In `x => add x x` the first argument consumes it, so the second
use fails even if both arguments refer to the same node.

When proposing a proof, the solver can reuse a previously built value
at a deeper occurrence if the remaining traversal allowance covers its
graph height in edges. This is a conservative bound because a single
source field can require several applications. If the bound does not
fit, the solver traverses the value again. Small integer literals share
by exact value and whether an explicit widening to `int` is required.
All of this sharing is local to the current proposal.

Within one query proof, the kernel can reuse a successful check of a
closed application in the same live or erased phase. For a constant
domain it records the exact constant and only shares erased or
unrestricted arguments. For a domain application such as `list nat`,
it records the exact function and argument. Substitution can rebuild
that application without changing either child. All recorded addresses,
including the term, must predate the judgment.

This also permits reuse of a linear argument at an applied type. Both
checks must start with an empty context and no available linear inputs.
The first must leave no residual resources and keep the number pool
unchanged. A callback checked in an erased position still needs a live
check when used computationally. Each hit consumes a step and checks
for cancellation. The kernel drops the table after each judgment.
This rule applies to explicit evidence graphs and in-memory graph
proposals. Textual proofs still pay per application occurrence.

Higher-order derivations can repeat a closed lambda at a closed product
type. Within one judgment the kernel can reuse a successful check at the
same term, type and live or erased phase. Both terms must predate the
check. The argument must be erased or unrestricted, with no available
linear resources and no growth of either arena. With no class declarations,
reuse also works under binders because neither term refers to the surrounding
context. With classes the context must be empty, since checking dictionary
coherence can inspect surrounding givens.

For both text and graph proofs each additional reference to a checked
erased lambda costs one step, including a cancellation check. This can
reduce the fuel needed when elaboration shares an inferred function.
A live lambda still pays its full check cost. The kernel records that
cost only when the check adds no erased lambda to the table, so a
nested erased argument cannot make the next traversal cheaper than
the recorded cost. With insufficient fuel the kernel repeats the live
check to preserve the failure point. Instrumented traces still observe
every visit.

The [reader](src/core/evidence.rs) requires references to earlier nodes.
The syntax depth limit is 256, counting global references as leaves.
Chains of declarations can be longer. Goals and named bindings always
use this bound because other operations can reuse them.

A terminal query proof can nest independently checked arguments more
deeply. This applies only to variables, lambdas, inert constants and
applications headed by inert constants. A variable or lambda cannot
head such an application. Starting at the root and again at each
argument, count lambda bodies and function positions down to the head,
including the leaf. Each of these paths must fit 256 nodes. Keeping
application prefixes bounded limits the work of testing for an eliminator.

The [kernel](src/core/checking.rs) suspends a pending application on
the heap while it checks a compound operand. Each argument still pays
for a check or a cache hit, including each repeated use of a shared
node. Definitions, generated constructors, quotient classes, arithmetic,
widening and eliminators require the ordinary syntax bound. Reusing a
proof as a goal or named binding also requires its full ordinary depth
to fit. These checks bound submitted syntax. Dependent conversion can
still perform computations from the checked signature.

The `--steps` budget applies separately. Replay regenerates the graph
from the checked terms and requires a [byte-for-byte match](tests/explicit.py),
including binder forms (anonymous, named or implicit), grades and the
final newline. Both spellings of a named binder produce the same graph.
The graph still records an unrestricted implicit binder as `implicit w`.
In source, omit its grade.

The graph also records the bound for `%find`, the forward map for
`%contra` and the pattern and ground answer for each `%query`. A single
answer cannot establish `%query all`. For [computed arguments](RELATIONS.md#checking-computed-arguments),
the graph records the source calculations and the supplied integer inputs.
Replay checks these against the original query.

## Checking an explicit declaration in Lean

`no --core NAME FILE` exports the graph of the chosen closed definition
and its type, retaining the original resource uses. The independent
command `no-lean --core GRAPH` reconstructs and checks evidence for
the [supported core fragment](formal/README.md#explicit-lf-graphs).
The scope includes the linear units and excludes arbitrary indexed
families and opaque object assumptions.
For an exported pair of linear arithmetic readers, `no-lean --chu GRAPH`
checks the [cut equation](#checking-arithmetic-reader-offers).

### Checking a proof relative to declarations

Use `no-lean --verify-relative SOURCE DAG` when the source **assumes**
the operations used by a proof. Lean checks the supplied term against
the named `%synth` goal, including its linear use of arguments. It checks
each declaration's type. A declaration without a body remains an
assumption.

In [purchase.no](examples/purchase.no), `pay` consumes one ticket and an
integer and returns a receipt for the same station. The station `s` has
grade `0`. It is erased but still determines which ticket and receipt
types must match. Run from
the repository root after [building the checker](formal/README.md#checked-specifications).

```sh
d=$(mktemp -d)
s=examples/purchase.no
lean=formal/.lake/build/bin/no-lean
target/release/no --proof-graph "$s" > "$d/ordinary"
"$lean" --verify-relative "$s" "$d/ordinary"
for bit in 0 1; do
  target/release/no --proof-graph --bits "$bit" "$s" > "$d/$bit"
  "$lean" --verify-relative "$s" "$d/$bit"
  grep -E '^const (coins|credit|of_nat) ' "$d/$bit"
done
```

Expect `accept relative LF graph` for the ordinary proof and both
[addressed choices](#addressing-synthesis-choices). One uses `credit`
directly. The other widens `coins` with `of_nat : nat -o int`.
The graph records this application even when `--proof` prints just
`coins` at that position. Lean needs no search address.

These graphs omit `pass`. Try changing its declaration in a separate file.
Expect rejection even though the proof never uses it. The argument of
`ticket` must be a station such as `home`, while `station` is the type itself.

```sh
bad="$d/ill-typed.no"
sed 's/^pass : ticket home$/pass : ticket station/' "$s" > "$bad"
"$lean" --verify-relative "$bad" "$d/ordinary"
```

[`--verify-closed`](#checking-a-closed-chain-of-definitions) rejects
the original purchase example because `pay` and the values are opaque.
The [relative checker](formal/README.md#lf-proofs-relative-to-declarations)
accepts a single file of explicit declarations with `%synth` goals,
typed `%query` requests or both. Imports, data blocks and classes
are outside this fragment.

Before the first `%synth`, you can define a natural using a canonical
decimal below `2^256` or the name of an earlier natural. For example,
`oldSize : nat = 4` in [packing.lno](examples/packing.lno) still needs
checking when the proof chooses seven. If you write
`copy : nat = oldSize`, a graph that uses `copy` must preserve that
reference. Other definition forms are outside this fragment.
A source-only sequence plan checks these bodies before choosing any
bindings. It can use them in a file with a query, a fixed `%check` or
multiple `%synth` requests. A single `%synth` with definitions keeps
its earlier module route. The arithmetic planner distinguishes an
earlier name from its value. For example, a record choosing `4` cannot
open a graph choosing `oldSize`, even if both pass relative checking.

A supplied proof can apply `add` and `mul`, both of type
`nat -o nat -o nat`. For example, `f = x => mul x 0` checks at
`%synth f : nat -o nat` because the proof uses `x` once. In a later
`%query p (f 1)`, the checker can use a proof of `p 0` by unfolding
`f` and computing `mul 1 0`.

A ground query can also write `%query p (mul 1 0)` directly. Use
a fully applied declared family with explicit arguments. A whole
argument can be a tree of `add` and `mul` on natural literals and
names that resolve to natural literals. Both inputs and every
intermediate result must be below `2^256`, even under multiplication
by zero. The graph records the operations in left-to-right postorder.
Lean checks the proof at `p 0`. Other arguments keep their original
names or literals.

The [source-only planner](proof/lean/README.md#computing-two-indices-from-one-binding)
can work backwards from a named fact through addition by a literal
or multiplication by a positive literal. Each computed argument must
lead to one natural binding. A supplied graph can also check
`%query p (add n n)` when `n` has a known value.

Bindings see only preceding declarations. Queries see the completed
signature, even when they occur earlier in the file. The graph must
answer every query in encounter order, including repetitions.
Apply the outer query head in full. A query argument can be a named
function or a partial application. For example, if `p : (a -> a) -> type`
and `f : a -> a -> a`, then `%query p (f x)` passes a function when
`x : a`. If `f : a -> a`, write `%query p f`.

Write every supplied hidden argument in braces. A function value can
still have hidden parameters, but the explicit checker cannot fill in
a missing index to make the operand fit. The remaining type must match
the expected domain, including its grades.

A query argument can also be an uppercase variable or `_`.
For instance, `%query edge X X` requires both arguments to agree in
type and value up to conversion. In `%query edge _ _` the positions
are independent. Names start fresh in the next query.

The graph supplies the actual goal and its proof. A variable can
match a declared name, a natural literal or an application of these
terms. In a sequence, write natural indices as unsigned decimal
integers below `2^256`. Only zero starts with `0`. This request fixes
the first index and leaves the second open.

```no
p : nat -> nat -> type
fact : p 1 2
%query p 1 X
```

The answer `%check fact : (p 1 2)` keeps the written `1` and supplies
`2` for `X`. This reader does not insert conversions from `nat` to
`int`. Open patterns cannot include arithmetic. Variable heads, signed
literals, `public` and `%query all` are outside this fragment.
An unsupported query
cannot be dropped to verify just the bindings. See
[checking two claims together](#checking-two-claims-together).

A supplied sequence graph can use `lt m n` or `ne m n` in a
declaration type or as an explicit type argument. An operand can be
a literal in the range above, a declared name of type `nat` or a
parameter bound by an enclosing product with domain `nat`.
To check `decide`, the reader substitutes the supplied arguments
and follows earlier checked bindings to literals. It does not evaluate
function applications. If `n` has no known value, a hypothesis
`given : lt 1 n` can still supply evidence relative to that declaration.

The parameter `a` below occurs both in the comparison and in the
result of `accept`. The types of `one` and `two` offer the planner
two candidates for `n`.

```no
mark : nat -> type
one : mark 1
two : mark 2
q : nat -> type
accept : (0 a : nat) -> lt 1 a -> q a
%synth n : nat
%query q n
```

Save this as `guard.no` and run `no-lean --spine-proof guard.no`.
With `n = 2`, both `%check (accept n decide) : (q n)` and
`%check (accept 2 decide) : (q n)` work. The argument has grade zero,
but the [graph keeps the argument you supplied](BACKEND.md#event-rows-for-several-bindings).
Change the binding to `n = 1` and the two calls fail for different
reasons. The first asks `decide` to prove `lt 1 1`. In the second,
`decide` proves `lt 1 2`, but `accept` returns `q 2` where the query
requires `q 1`.

A proof of `win` can combine a comparison with a linear function.

```no
u : type
token : type
lift : (u -o u) -> token
win : type
join : lt 1 2 -> token -> win
%query win
```

The answer `%check join decide (lift (i => i)) : win` uses `decide`
at the expected type `lt 1 2`. Every occurrence must prove its own
comparison. A named hypothesis instead relies on its declaration.
The [public event reader](BACKEND.md#event-rows-for-several-bindings)
checks these comparisons on the graph. The
[Gold walkthrough](proof/lean/README.md#a-comparison-and-a-function-argument)
checks this example both as a public graph and from the source alone.

A query can also ask for the comparison directly. Supply both operands
in prefix form, using literals or names of type `nat`. These positions
cannot be query variables. For example, try `no-lean --spine-proof`
on this file.

```no
mark : nat -> type
one : mark 1
two : mark 2
%synth n : nat
%query lt 1 n
%query mark n
%query ne n 1
```

The plan chooses `n = 2` and uses `decide`, `two` and `decide`
in that order. Both comparison goals keep the name `n`. A declared
proof of the exact comparison can also answer a query. For example,
given `assume : lt 3 1`, the reader accepts `%check assume : (lt 3 1)`
relative to that assumption. It rejects `decide` at the same goal.

A file can also contain several `%synth` goals. Lean checks every
binding of the same graph in source order. Each earlier result has
its actual checked body when a later goal refers to it.

```sh
cat > "$d/pick.no" <<'NO'
a : type
x : a
y : a
p : a -> type
py : p y
%synth first : a
%synth second : p first
NO
target/release/no --proof-graph "$d/pick.no" > "$d/pick.graph"
"$lean" --verify-relative "$d/pick.no" "$d/pick.graph"
```

Here `py` works for the second goal because the first result is `y`.
A declaration between goals may also depend on an earlier answer.

Suppose instead that the first two goals both have type `a`, and the
graph binds `first = y` and `second = first`. A third goal `p second`
can use `py`. Lean unfolds both earlier results to compare `p second`
with `p y`. If the first result were `x`, the same proof would fail.

For a goal that depends on two earlier choices, try
[an adapter for the talk](examples/projector.lno). The
[walkthrough](proof/lean/README.md#an-adapter-for-the-talk)
projects both working setups onto a single public plan.

For source-only proofs, the [sequence planner](formal/LFSequenceRows.lean)
requires the `%synth` bindings to occupy consecutive declaration slots.
Queries and fixed checks can appear between them. A file without
queries ends in a binding or a fixed check. A file with queries
can omit bindings or include opaque declarations after the binding
block. See the
[ground example](proof/lean/README.md#terminal-ground-queries) and
[open query patterns](proof/lean/README.md#open-query-patterns).

A single final `%synth` with no queries keeps its existing plan when
one is available. Otherwise the sequence planner can offer one row.
An invalid graph, an invalid record or a failed search never changes
the selected plan.

For example, replace the two goals in `pick.no` above with these lines.

```no
%synth pick : a
%query p pick
also : p pick
```

The query sees `also`, even though the binding cannot. One checked
caller is `pick = x` followed by `%check also : (p pick)`. Another is
`pick = y` followed by `%check py : (p pick)`. The caller prints all
bindings first, then one `%check` per query in source order. A check
introduces no new name.

For an open query the plan selects both a concrete goal and its proof.
For example, replace the two goals in the original `pick.no` with
`px : p x` and `%query p X`. Both `%check px : (p x)` and
`%check py : (p y)` are possible. A supplied graph must match both
operands of the selected check exactly, even when a different name
would unfold to the same value.

The planner fills open positions from the result types of visible
names and their applications. For `%synth n : nat`, the sequence
planner can also offer numerals from earlier visible fact types.
A named proof of `p 1` can satisfy `%query p n` when the selected
binding makes `n` unfold to `1`. The written goal remains `p n`.
A later fact alone or a literal in an unrelated query cannot supply
a new number for that binding.

A fixed `%check` in the source states which proof must work. Try
`no-lean --spine-proof` on either file.

```no
%synth n : nat
%check decide : lt 36 n
```

```no
%synth n : nat
mark : nat -> type
later : mark 37
%check later : mark n
```

Both give `n = 37` and the same binding graph. The first proposes
the least value above 36. The second takes the exact index from the
type of `later`. The public plans differ. Each checks the written
proof at its own source position. Moving `later` past its use fails.

A check can constrain an earlier choice through intervening bindings.
Here the ticket records which index was chosen for `n`.

```no
mark : nat -> type
one : mark 1
two : mark 2
%synth n : nat
%synth ticket : mark n
%synth m : nat
%check decide : lt n m
```

The planner selects `n = 1`, `ticket = one`, `m = 2`. The check
adds no query answer. A check between bindings can use only the
preceding declarations and chosen terms. The planner bounds the
product of choices visible to the last check before replaying them.

If the choices are too numerous for joint replay and no smaller
plan fits, the planner can try one binding at a time. For example,
a late `%check px : p u` may need only the value of `u`. A choice
that passes while all other bindings are opaque leaves their
choices open, subject to the other obligations. This fallback has
partial coverage. If no single binding suffices, it supplies no plan
and leaves the existence of a solution open.

With a fixed `%check decide : lt n m` on two natural bindings, the
planner can offer one more literal for each name. It starts at the
propagated lower bound and skips values supplied by earlier facts.
For example, try `no-lean --spine-proof` on this source.

```no
%synth n : nat
%synth m : nat
%check decide : lt n m
```

The result is `n = 0` and `m = 1`. If earlier facts supply `1` and
`2`, the first gaps are `0` for `n` and `3` for `m`. All six ordered
pairs from those four numbers can then have distinct records. A fact
declared after a binding cannot fill a gap in its earlier inventory.
Every proposed pair still has to pass the original check.

For a direct strict comparison against a literal, the planner can
propose the least satisfying natural below `2^256`. Existing
candidates remain available for checking. A valid graph may still
lie outside the finite proposal list. If the checker runs out of work or
cannot resolve a candidate, the plan can still keep the candidates
that passed. For example, adding `opaque : nat` before the first
binding still permits `n = 37`. If no proof succeeds while a check
remains unresolved, search reports an incomplete result.

A direct comparison query can bound the binding it names. Here
the public goals leave one natural number between the bounds.

```no
%synth n : nat
%query lt 36 n
%query lt n 38
```

The sequence planner can offer `n = 37`. Each query still needs a
proof. A [chain of strict comparisons](formal/LFSequencePropagation.lean)
can also supply an upper bound. For example, `%query lt x y` and
`%query lt y 2` together suggest `x = 0` and `y = 1` when both are
natural synthesis slots. The planner checks the width and work
limits before listing values. It retains the old choices even when
a bound would exclude them, since a named hypothesis can discharge
a comparison. A cycle stops propagation through the affected slots.
Independent acyclic chains remain available.

A later proof can [constrain an earlier choice](proof/lean/README.md#a-comparison-can-constrain-an-earlier-choice).
For instance, `accept : lt 1 n -> q n` needs `n` above `1` when
the selected proof is `accept decide`. A separate `direct : q n`
has no such condition. The planner can check `lt` and `ne` with one
earlier `nat` binding and one literal, in either order. The chosen
binding must resolve to a bounded numeral.

A terminal query can suggest a new value even without an upper bound.
With earlier facts for `1` and `2`, both `%query lt 1 n` and the call
`accept decide` can add `3` alongside `2`. The planner tries the
first gap above `1`, skipping earlier facts and explicit exclusions.
For `%query lt n m` it can offer `0` and `1` with no earlier facts.
These offers do not cover all possible proofs.

An application can also use a numeral written in its own goal.
For example, `mk : (0 i : nat) -> p i` can prove `%query p 37` with
`mk 37` even when no earlier fact mentions `37`. That query still
cannot supply `37` for a preceding `%synth n : nat`.

A strict upper bound can supply a finite set of arguments to the
function that declares it. Here the planner can try `0`, `1` and `2`
for `j`. Both callbacks `z => z` and `z => x` are legal because `f`
is erased.

```no
u : type
x : u
token : nat -> type
lift : {0 j : nat}, {0 f : u -o u}. lt j 3 -> token j
%query token N
```

Only comparisons applied in this call count. Direct lower and upper
bounds on the same argument narrow the interval. A disequality by
itself supplies no finite range. The planner keeps prior alternatives
if the extra choices exceed its work or plan limits. A named proof
can still discharge a comparison outside the interval when the
argument is available independently.

A name of type `nat` can be an index in its own right. Here `send`
preserves that name in both positions.

```no
n : nat
p : nat -> type
q : nat -> nat -> type
one : p n
send : p n -o q n n
%query q X X
```

The answer `%check (send one) : (q n n)` uses `n` in both positions.
The planner does not need a numeric value for `n`.

Suppose `%synth pick : a` precedes `fact : p pick y`. Then
`%query p X X` can use `fact` if the choice of `pick` makes it agree
with `y`. When the wider table fits, it can retain two answers for
that proof, `%check fact : (p pick y)` and `%check fact : (p pick pick)`.
Their records are distinct.

For bindings, ground queries and open queries, the planner can apply a
visible function to names and natural literals. An earlier argument can fix
the type required for a later one. In the [dependent rule example](proof/lean/README.md#applying-a-dependent-rule),
`send {x} px` uses `x` for a hidden index and `px` for the resulting
premise `p x`.
A binding can stop at `send {x}` if the remaining function type matches
its goal. When the remaining fields are nondependent, the sequence
planner can also offer `y => send {x} y`. With more fields it can
introduce any initial segment of them, keeping their grades and order.
Each form has its own record and proof graph. If the extra forms
exceed the work or layout limits, the original choices remain.

A ground query can constrain a function by applying it to a natural
literal. For example, both `i => mul i 0` and `i => mul 0 i` pass
the observation here. Their graphs and records remain distinct.

```no
p : nat -> type
zero : p 0
%synth f : nat -o nat
%query p (f 1)
```

The [sequence planner](formal/LFSequenceScalar.lean) can offer the
identity or one addition or multiplication using the argument once
and a numeral from an earlier fact, in either order. A reusable
argument also permits `i => add i i` and `i => mul i i`, which need
no earlier numeral. A reusable or erased argument permits a constant
body. An erased argument cannot be read.
Each [observation](formal/LFSequenceObserve.lean)
belongs to the selected proof and uses the original function position.
An alternative proof of the same goal can impose different conditions.
The planner retains the earlier menu if the extra offers do not fit.

A function argument can itself bind local names. For example, given
`adapt : a -o b` and `lift : (a -o b) -> t`, the calls `lift adapt` and
`lift (x => adapt x)` have distinct records when both fit. The planner
can also propose bodies that use only the bound names. The
[callback example](proof/lean/README.md#passing-a-function) shows how a
hidden type argument affects that choice.

A function argument can itself be hidden. Save this example as
`lift.no` and run `no-lean --spine-proof lift.no`.

```no
u : type
x : u
token : type
lift : {0 f : u -o u}. token
%synth result : token
```

Both `result = lift {i => i}` and `result = lift {i => x}` are
available. The outer grade zero permits the second callback to ignore
its parameter. Their graphs and records remain distinct.

A later fact can constrain several earlier choices. For example, `hallPort`
requires both `venue = hall` and `plug = hdmi`. A graph can pass
`--verify-relative` yet use a term outside these finite lists.

For [several bindings](formal/README.md#several-bindings-in-one-graph),
Lean can follow earlier definitions and reduce applications while
comparing types under binders. The comparison descends at most 256
levels through the terms. Formation, unfolding and substitution share
a budget of 32,768 × 256 work units across the file. When that budget
runs out, the checker can reject a valid proof.

In a sequence of bindings a source index can contain a lambda argument.
For example, the following goals admit `step = x => x` and `done = ok`.

```no
a : type
observe : (a -o a) -> a
p : a -> type
ok : p (observe (x => x))
%synth step : a -o a
%synth done : p (observe (v => step v))
```

Lean compares the two arguments to `observe` by reducing `step v` to
`v` under the lambda. Write an ordinary lambda argument in parentheses
and a hidden one in braces. The reader requires every hidden argument
explicitly. A lambda parameter has no written type here, so it can be
passed as a value but cannot head an application. For a single
binding, `--verify-relative` keeps the original source and graph
readers whenever that source grammar applies. A lambda in a source
type selects the sequence reader even for one binding.

In a submitted proof, `i => fst <i,i>` checks at `a -o a`. Both arms
of the pair must account for the linear input, so `i => fst <i,x>`
fails at that type even when `x : a` is available. The checker infers
the types of both arms. This adds no pair types to the source grammar.

#### One plan for both receipt proofs

Continue with `examples/purchase.no` in `$s` from the
[preceding example](#checking-a-proof-relative-to-declarations).
Lean can choose an argument for `pay` directly from this source.
Print one solution as LF text, then save its arithmetic record
and check it against the public plan.

```sh
"$lean" --spine-proof "$s"
"$lean" --spine-plan "$s" > "$d/plan"
"$lean" --spine-values "$s" > "$d/values"
"$lean" --link-spine "$s" "$d/plan" "$d/values"
```

Both `credit` and `of_nat coins` work. To see which one a particular
record uses, give the record to `--spine-proof`. Try the two graphs
from the addressed search.

```sh
for bit in 0 1; do
  "$lean" --spine-values "$d/$bit" "$s" > "$d/values-$bit"
  "$lean" --spine-proof "$d/values-$bit" "$s"
  "$lean" --link-spine "$s" "$d/plan" "$d/values-$bit" "$d/$bit"
done
```

Each link prints `accept spine link`. In `pay {X0} X1 (of_nat coins)`,
`{X0}` supplies the erased station explicitly and `X1` is the linear
ticket. The other caller ends in `credit`. Pairing `"$d/1"` with
`"$d/values-0"` fails because the last argument differs.

After [building the projection tool](proof/lean/README.md#checking-integer-openings-and-native-projections-in-lean),
give the writer the source alone. It searches the same plan in memory.

```sh
k=proof/lean/.lake/build/bin/no-lean-projection
"$k" --prove-gold-spine plain "$s" "$d/receipt.gold"
"$k" --verify-gold-spine plain "$s" "$d/receipt.gold"
```

To use a particular caller, insert its graph between the source and a
fresh output path. Under the [Gold assumptions](SOUNDNESS.md#lf-inhabitation-from-the-source-alone),
verification establishes that some term has the requested type
relative to the declarations. It leaves the choice of argument open.
**Proofs can disclose witness data**, even in `padded` mode.
The [search](formal/README.md#searching-a-relative-lf-plan) covers
only the alternatives in the compiled plan.

For two padded proofs and a separate ideal-model simulation, see
[a receipt and five seating blocks](proof/lean/README.md#a-receipt-and-five-seating-blocks).

Even an erased choice can distinguish two records. Give `redeem` an
explicit family argument in a new source.

```sh
redeem="$d/redeem.no"
sed 's/^pay :.*/redeem : 0 p : station -> type. p home -o receipt home/
     s/^%synth .*/%synth use : receipt home/' "$s" > "$redeem"
```

Both `redeem ticket pass` and `redeem (i => ticket i) pass` work because
either family applied to `home` gives `ticket home`. The records preserve
the two expressions.

#### Applying a proof of void

A dependent result can itself be a function. In this example
`choose void` has type `void`. Its definition `(0 t : type. t)`
lets the caller supply one more argument, the result type `answer`.

```sh
a=$(mktemp -d)
cat > "$a/apply.no" <<'NO'
answer : type
choose : (0 result : type) -> result
%synth use : answer
NO
echo 'use = choose void answer' > "$a/caller"
target/release/no-check --compile-proof "$a/caller" "$a/apply.no" > "$a/graph"
formal/.lake/build/bin/no-lean --verify-relative "$a/apply.no" "$a/graph"
```

Expect `accept relative LF graph`. The declaration of `choose`
**assumes** a value of every type, including `void`. Replacing that
declaration with `hit : void` and the caller with `use = hit answer`
makes the same assumption directly. Neither example supplies a closed
proof. The [checker](formal/README.md#lf-proofs-relative-to-declarations)
checks every erased argument and the resulting type.

Try `use = choose ((0 t : type) -> t) answer` in the original
caller file. Recompile and check it again. Here the graph passes
the product itself as an erased type argument. The checker verifies
the product's domain, binder grade and result type before applying
it to `answer`. The [record formats](formal/README.md#lf-proofs-relative-to-declarations)
do not encode these caller-supplied product binders.

#### Recovering a nested caller

Here the baseline of an audit is erased. The two reading positions
can still be filled independently, even when both use the same name.
Save the record for a particular caller and recover its LF text.

```sh
d=$(mktemp -d)
lean=formal/.lake/build/bin/no-lean
cat > "$d/archive.no" <<'NO'
reading : type
report : type
archive : type
east : reading
west : reading
audit : (0 baseline : reading) -> reading -o report
store : report -o archive
%synth log : archive
NO
s="$d/archive.no"
"$lean" --spine-proof "$s"
echo 'log = store (audit east west)' > "$d/caller"
target/release/no --compile-proof "$d/caller" "$s" > "$d/graph"
"$lean" --spine-plan "$s" > "$d/plan"
"$lean" --spine-values "$d/graph" "$s" > "$d/record"
"$lean" --link-spine "$s" "$d/plan" "$d/record" "$d/graph"
"$lean" --spine-proof "$d/record" "$s"
```

The source alone gives `log = store (audit east east)`. The link
prints `accept spine link` and the last command recovers
`log = store (audit east west)`. Change the first `east` in the
caller to `west` and recompile the graph. The old record fails to link.

For these [closed rule trees](formal/README.md#closed-rule-trees),
producing a plan already establishes that a caller exists relative
to the declarations. A Gold proof adds nothing to that existence
claim. Use the linked record to identify the actual caller. The plan
covers only trees up to the least possible height, subject to the
public size and work limits.

#### Requiring both readings

Suppose the audit consumes two readings supplied by the caller.
The archive operation takes a fixed erased format. There are two legal
orders for the readings. Recover both from their records.

```sh
d=$(mktemp -d)
lean=formal/.lake/build/bin/no-lean
s="$d/log.no"
cat > "$s" <<'NO'
reading : type
report : type
archive : type
format : type
daily : format
audit : reading -o reading -o report
store : (0 style : format) -> report -o archive
%synth log : reading -o reading -o archive
NO
"$lean" --spine-plan "$s" > "$d/plan"
for order in "a b" "b a"; do
  echo "log = a b => store daily (audit $order)" > "$d/caller"
  target/release/no --compile-proof "$d/caller" "$s" > "$d/graph"
  "$lean" --spine-values "$d/graph" "$s" > "$d/record"
  "$lean" --link-spine "$s" "$d/plan" "$d/record" "$d/graph"
  "$lean" --spine-proof "$d/record" "$s"
done
```

The two proofs contain `audit X0 X1` and `audit X1 X0`. Each input
must occur once in a live position. Now offer just one reading.

```sh
sed 's/reading -o reading -o archive/reading -o archive/' "$s" > "$d/one.no"
"$lean" --spine-plan "$d/one.no" > "$d/one.plan"
"$lean" --spine-proof "$d/one.no"
```

Planning succeeds. The last command fails because `audit` would
consume the same input twice. The [height in the diagnostic](formal/README.md#linear-inputs-in-rule-trees)
bounds the trees the plan covers. A deeper proof can fall outside a
plan, and search budget exhaustion leaves even this plan undecided.

#### Reusing an ordinary application plan

Drop the format argument from the archive example. The ordinary planner
already handles this goal. Lean can still propose a caller from the
source alone and project it onto that same plan.

```sh
d=$(mktemp -d)
s="$d/readings.no"
lean=formal/.lake/build/bin/no-lean
cat > "$s" <<'NO'
reading : type
report : type
archive : type
audit : reading -o reading -o report
store : report -o archive
%synth log : reading -o reading -o archive
NO
"$lean" --spine-plan "$s" > "$d/plan"
"$lean" --spine-values "$s" > "$d/values"
"$lean" --spine-proof "$d/values" "$s" > "$d/caller"
target/release/no-check --compile-proof "$d/caller" "$s" > "$d/graph"
"$lean" --spine-values "$d/graph" "$s" > "$d/projected"
cmp "$d/values" "$d/projected"
"$lean" --link-spine "$s" "$d/plan" "$d/values" "$d/graph"
```

The two records compare equal and the last command prints
`accept spine link`. The [producer](formal/LFProducerBridge.lean)
keeps a successful rule-tree proposal. If that proposal is missing or
cannot project, it can search the ordinary plan's own variables,
lambdas and applications. The same projector checks either result.

For example, joining six readings one at a time can put a call deeper
than this plan allows. A different grouping can use all six readings
exactly once within the same plan.

```sh
cat > "$d/fold.no" <<'NO'
reading : type
join : reading -o reading -o reading
%synth fold : reading -o reading -o reading -o reading -o reading -o reading -o reading
NO
"$lean" --spine-proof "$d/fold.no"
```

Ordinary plans can also use additive pairs and projections. In
[swap](examples/swap.no) the caller offers two alternatives. Each
consumes the same linear input once.

```sh
s=examples/swap.no
"$lean" --spine-proof "$s"
"$lean" --spine-values "$s" > "$d/swap.values"
"$lean" --spine-proof "$d/swap.values" "$s"
```

Both commands that print a caller give `swap = X0 => <snd X0, fst X0>`.
With an explicit full or compact record, the caller keeps the selected
projection even if both components have the same type. This path uses
the original declaration-only Core signature with visible arrows,
linear arrows and additive products. An opaque declaration remains an
assumption.

Search has a work budget. A miss leaves other callers open. Supply a graph with
`--spine-values DAG SOURCE` to check that caller. A supplied graph or
record never triggers a search for a replacement.

An indexed caller preserves the number of leading lambdas and the
arguments already applied, including erased ones. The [push example](examples/push.no)
admits five distinct callers under one plan. Identify each by its
search address, open that graph and verify its spelling.

```sh
s=examples/push.no
"$lean" --spine-plan "$s" > "$d/push.plan"
for bits in 0 10 110 1110 1111; do
  target/release/no --synth-depth 0 --bits "$bits" --proof-graph "$s" > "$d/$bits.graph"
  "$lean" --spine-values "$d/$bits.graph" "$s" > "$d/$bits.values"
  "$lean" --link-spine "$s" "$d/push.plan" "$d/$bits.values" "$d/$bits.graph"
  "$lean" --spine-proof "$d/$bits.values" "$s" | tee "$d/$bits.term"
  target/release/no-check --compile-proof "$d/$bits.term" "$s" | cmp - "$d/$bits.graph"
done
```

The first caller is `push = cons`. The second is `push = X0 => cons {X0}`.
The fully applied caller writes `cons {X0} {X1} X2 X3`. Its first two arguments supply
the length and element type. Braces follow the declaration of `cons`.
An explicit argument of grade zero stays visible. A type argument can
be a local type variable, `nat`, `int` or a declared type name. For
example, given `fruit : type` and a function `h : {0 b : type}. b -o b`,
the caller writes `h {fruit} x`. With `h : 0 b : type. b -o b`, it writes
`h fruit x`.

This extension covers ordinary indexed signatures without data blocks.
A declaration must have the same complete normalized type as the goal.
Each shorter caller forwards the leading binders in order. The plan
also retains the earlier fully introduced callers, including any other
permitted argument orders. If the combined choices exceed one 256-bit
ordinal or the [prefix checks](formal/PlanPrefix.lean) exceed their work
allowance, the earlier layout remains available.

Rebuild a plan and its records together. A plan with new alternatives
can encode the old callers differently. Numeric words alone can have
different meanings in two plans. A link checks the selected plan and,
when supplied, the exact graph.

Natural indices can also contain numerals, `add` and `mul`. The printer follows the expression
in the chosen plan. If the plan stored `2` for a closed subexpression
`add 1 1`, the caller spells that part as `2`. An equivalent calculation
can give a different graph that the same record does not open.

You can also start from the source alone. In [route](examples/route.no)
each half of the pair uses the same three inputs in its own order.

```sh
s=examples/route.no
"$lean" --spine-values "$s" > "$d/route.values"
"$lean" --spine-proof "$s"
"$lean" --spine-proof "$d/route.values" "$s"
```

The two displays use the same assignment. A mixed plan retains a
checked assignment even when its caller uses an index the printer
cannot spell. The values and proof writer remain available subject
to their own limits.

#### Calling a linear function

In [exchange](examples/exchange.no), the caller receives a function
`f` and two arguments `x` and `y`. Each of the three inputs must be
used once. The ordinary application plan permits both `f x y` and
`f y x`. The plan expects three leading lambdas. Use the
[fully expanded callers](#addressing-synthesis-choices) at `110` and
`111` when supplying graphs. The shorter callers pass LF replay but
fall outside this plan.

```sh
d=$(mktemp -d)
lean=formal/.lake/build/bin/no-lean
s=examples/exchange.no
"$lean" --spine-plan "$s" > "$d/plan"
"$lean" --spine-values "$s" > "$d/chosen"
"$lean" --spine-proof "$d/chosen" "$s"
"$lean" --link-spine "$s" "$d/plan" "$d/chosen"
for bits in 110 111; do
  target/release/no --proof-graph --bits "$bits" "$s" > "$d/g$bits"
  "$lean" --spine-values "$d/g$bits" "$s" > "$d/v$bits"
  "$lean" --spine-proof "$d/v$bits" "$s"
  "$lean" --link-spine "$s" "$d/plan" "$d/v$bits" "$d/g$bits"
done
```

The two supplied graphs give `X0 X2 X1` and `X0 X1 X2` under the
same three lambdas. Both records link to the plan. Try replacing
`"$d/g110"` with `"$d/g111"` when linking `"$d/v110"`. That link fails
because the graph fixes the exact argument order.

The [rule-tree planner](formal/README.md#linear-inputs-in-rule-trees)
can also call a local function when the ordinary and symbolic planners
both decline. In the [two-reading example](#requiring-both-readings),
remove the declaration of `audit` and replace the goal with

```no
%synth log : (reading -o reading -o report) -o reading -o reading -o archive
```

Now the caller supplies the audit function. One solution is
`log = X0 X1 X2 => store daily (X0 X2 X1)`. The plan checks the use
of `X0` as well as the two readings.

### Checking a closed chain of definitions

For an ordinary definition chain, `no-lean --verify-closed SOURCE DAG`
checks one final `%synth` goal and
every definition in the source. For example, compile a proof
that returns a flag through two names.

```sh
d=$(mktemp -d)
cat > "$d/flag.no" <<'NO'
%data flag : type where
  high : flag
  low : flag
first : flag = high
relay : flag = first
%synth use : flag
NO
printf '%s\n' 'use = relay' > "$d/proof"
target/release/no-check --compile-proof "$d/proof" "$d/flag.no" > "$d/flag.dag"
formal/.lake/build/bin/no-lean --verify-closed "$d/flag.no" "$d/flag.dag"
```

This example uses a single source file and one `bind` for the goal.
The [source](#literate-source-files) can be literate. The graph always
uses raw `NO-LF-1` syntax. Generated constructors and case operators
must precede any defined objects. Each definition needs a declared
type. Each definition the proof reaches, even through another body,
needs its own matching `def` node.
The body reader accepts names, numerals and applications with an
optional lambda prefix. Supply hidden arguments explicitly in braces.
Changing `high` to `low` in `first` invalidates this graph even though
both have type `flag`. An unused object postulate also prevents acceptance.

After Lean loads the source and graph, the
[closed checker](formal/README.md#what-closed-acceptance-proves)
derives the caller’s type with no linear resources left over.
This also holds for modules and classes. For a
[class refinement](#refinement-and-behavioral-quotients) the caller is
the packaged function. Lean checks the whole package and the function’s
behavior on each requested input.

The [indexed model](formal/CaseModel.lean) interprets positive data
families by least fixed points. The caller’s normalized goal holds
for every interpretation of the remaining type and family symbols.
In particular, `(0 a : type) -> a` cannot be the goal or the type of a
declared object. The definition-chain reader does not accept the global spelling
`void` or user-defined type aliases. It checks each object definition,
including `relay : flag = first`, against the earlier declarations.

### Checking equations after synthesis

[One ticket, two choices](examples/ticket.lno) asks for a linear
function and then checks how each projection behaves. Generate the
graph once and check it against the whole file.

```sh
d=$(mktemp -d)
s=examples/ticket.lno
target/release/no --proof-graph "$s" > "$d/ticket.dag"
formal/.lake/build/bin/no-lean --verify-closed "$s" "$d/ticket.dag"
```

The graph binds only `redeem`. Lean checks that binding, installs the
supplied body, and checks both `board` and `cancel` in order. Under the
erased binders, `fst (redeem trip d t)` reduces to `fst d t`. No
concrete trip, desk or ticket is needed. The second projection must
also agree with its written witness. Changing either equation can
invalidate the same graph.

The two sides can also call the same function on different arguments.
For example, `fst (report f x y)` and `snd (report f y x)` agree when
`report = f x y => <f x y, f y x>`. The proof in the source can use either
side as the argument of `refl`. Lean checks that both sides and the
written witness reduce to the same expression, here `f x y`.

This single-file check starts with `%use foundation`. It accepts type
names and natural-indexed families with optional nonrecursive aliases,
one `%synth`, and one or more explicit `eq` declarations proved by
`refl`. An alias equation follows its declaration immediately. Use
explicit binders, natural variables or numerals for indices, and
applications and projections for the open equations. The caller may
also use pairs and lambdas. Every declaration must check, even if
the graph omits it. Imports, object postulates and arbitrary proof
definitions are outside this fragment.

When each equation fixes a result component on the original arguments,
Lean can also assemble a caller from the source. Try the two examples.

```sh
lean=formal/.lake/build/bin/no-lean
"$lean" --spine-proof examples/ticket.lno
s=examples/drift.lno
"$lean" --spine-plan "$s" > "$d/meter.plan"
"$lean" --spine-values "$s" > "$d/meter.values"
"$lean" --spine-proof "$d/meter.values" "$s"
```

Both ticket components are fixed, so Lean prints a public caller and
declines to issue a private choice record. In [the meter](examples/drift.lno)
the equation fixes the log order. Two orders remain for the difference.
Supply either graph with `--spine-values DAG SOURCE` to select its exact
caller. A record for the other order fails `--link-spine` with that graph.

For these independent choices, compilation already constructs an
inhabitant. For each free component, bounded search tries local
variables, projections and applications under the original binders.
Each component must use every linear input exactly
once. The search can miss other legal callers, including ones needing
a fresh lambda as an operand. A failed search leaves the question open.

In [Which lead is positive?](examples/polarity.lno), both displays
must use the same convention. Either lead can come first, but a
caller that swaps the leads on just one display fails the equation.
List both answers, then check one exact wiring.

```sh
d=$(mktemp -d)
s=examples/polarity.lno
lean=formal/.lake/build/bin/no-lean
target/release/no --bit-depth 2 "$s"
target/release/no --proof-graph "$s" > "$d/meter.dag"
"$lean" --spine-plan "$s" > "$d/meter.plan"
"$lean" --spine-values "$d/meter.dag" "$s" > "$d/meter.values"
"$lean" --link-spine "$s" "$d/meter.plan" "$d/meter.values" "$d/meter.dag"
"$lean" --spine-proof "$d/meter.values" "$s"
```

A comparison can call the service on a permutation of its original
binders, provided the call still typechecks and pays for each live
input. Each side selects one result leaf or gives a checked expression
over the binders. At least one side must select a leaf. Write `refl`
with either side. Every comparison constrains the same caller.

The comparison plan can exist even when no caller in its finite
catalogs satisfies all the equations. It must fit 4,096 slots including
the source and 16,384 gates. Run `"$lean" --spine-proof "$s"` to ask
for a caller without a graph. Only an explicit conflict rules out every
choice in this plan. If search runs out of work or cannot propagate a
comparison, you can still supply a graph.

For larger comparisons, Lean can describe a caller by the positions
of its linear inputs. Seven interchangeable samples already give 5,040
orders at a single output. If the public slot count for those orders
exceeds the limit, Lean can represent the order directly. This applies
when each free output has one checked expression up to those exchanges.
The same commands work for nested calls and projected functions.

Only inputs with exactly the same type in the original scope can
exchange places. Erased arguments stay fixed. An argument that changes
the result type of its application cannot vary. If several projection
paths remain possible, this larger representation can decline the source.
An equation fixing one output can determine all the linked outputs.
When the plan has no private inputs left, use `--spine-proof SOURCE`.

For an emitted permutation plan, the solver behind
`--spine-values SOURCE` finds a checked record or establishes that
no order in the represented family works.
This guarantee begins after plan construction. It does not cover every
LF caller, and printing a term still requires a supported spelling.

### Checking a closed proof across modules

Pass the entry file to both checkers. Lean follows its [imports](#modules)
in the same directory, including literate siblings. This check supports
a closed chain of typed definitions or [class methods](#checking-class-methods-in-a-closed-proof).
For definitions, put data declarations first in dependency order. Only
the entry file has a final `%synth` goal.
Lean accepts up to 4,096 imported files and 256 KiB of UTF-8 source
in total, counting the entry, each distinct sibling and all prose.

```sh
d=$(mktemp -d)
printf '%s\n' '%data flag : type where' '  high : flag' '  low : flag' > "$d/flags.no"
printf '%s\n' 'The private choice' '' '> %import flags' '> %open flags' \
  '> chosen : flag = high' '> spare : flag = low' > "$d/secret.lno"
printf '%s\n' '%import flags' '%import secret' \
  'relay : flags::flag = secret::chosen' > "$d/bridge.no"
printf '%s\n' '%import flags' '%open flags' '%import bridge' \
  '%synth use : flag' > "$d/main.no"
printf '%s\n' 'use = bridge::relay' > "$d/proof"
target/release/no-check --compile-proof "$d/proof" "$d/main.no" > "$d/graph"
formal/.lake/build/bin/no-lean --verify-closed "$d/main.no" "$d/graph"
```

The graph records `secret::chosen` in the body of `bridge::relay`.
Changing the choice to `low` invalidates that graph. The graph omits
`spare`, so changing its body to `high` preserves the proof. Lean still
checks its type and resource use against earlier declarations visible
in `secret`. The caller needs its own `%import secret` to use either
definition directly.

### Checking class methods in a closed proof

In [the theme example](examples/theme.lno), both `foreground` and
`background` return ink. The goal `ink & ink` also admits
`<black, black>`. Supply a proof that uses the two methods so the
graph records which instance and definitions it needs.

```sh
d=$(mktemp -d)
s=examples/theme.lno
printf '%s\n' 'swatch = <foreground, background>' > "$d/proof"
target/release/no-check --compile-proof "$d/proof" "$s" > "$d/theme.dag"
target/release/no-check --verify-proof "$d/theme.dag" "$s"
formal/.lake/build/bin/no-lean --verify-closed "$s" "$d/theme.dag"
```

Lean prints `accept closed LF graph`. The [class reader](formal/ClassCheck.lean)
checks the implicit arguments and method definitions against the source.
Exchanging the two instance equations preserves the graph. Changing
`foreground = black` to `foreground = white` invalidates it, even though
the proof text still checks.

Each class has one type parameter. Instances on parameterless data
types can live in separate [modules](#modules). A class can precede its
concrete data types. Declare each type before its instance and each
constructor before any method body that uses it. For example, after
defining `action` you can declare `color` and its instance, then
`flag` and its instance.

Suppose `colors.no` declares `color`, `action.lno` declares the class and
helpers below, and `provide.no` defines the instance for `color`. To prove
`%synth use : colors::color` with `action::twice action::start`, import
`colors`, `action` and `provide` directly. A module that imports `provide`
cannot pass the instance on to its callers. Add `%open action` to use
`twice start` in the proof.

An argument can determine a [private type](formal/ModuleClassForced.lean).
Suppose `ops` imports `shades` and defines a class with `start : a` and
`emit : shades::hue -> a`. To prove a goal of type `flags::flag`,
`ops::emit ops::start` uses the flag instance for `emit` and the hue
instance for `start`. Import each provider directly. The input of
`emit` fixes the erased carrier of this use of `start`, so the caller
can omit the import of `shades`. Naming `shades::hue` or one of its
constructors still requires that import.

The proof must refer to at least one class method, directly or through
a helper. This is a syntactic check. A helper can pass a method call
to a function that ignores its argument. Lean checks all helpers and
instances, including those omitted from the graph. For each instance
the proof uses, the graph must match all its methods.

For a class `action a` with methods `start : a` and `step : a ⊸ a`, these
helpers can appear between the class and its instances.

```no
twice : [action A]. A ⊸ A
twice x = step (step x)
advance : {0 a : type}, [action a]. a = a => twice start
```

The explicitly bound `a` appears in the lambda. With `red : color` and
an instance for `color`, a proof can use `twice red` or `x => twice x`.

Each of these helpers has one implicit type and one constraint.
A call to a method or an earlier helper can infer the carrier from the
expected result, as in `twice start`. An argument whose type is already
known can also determine the carrier. For example, add the method
`sink : a -> color ⊸ color` to `action` and define this helper.

```no
relay : {0 a : type}, [action a]. a -> color ⊸ color = a x => sink x
```

Here `x : a` determines the carrier of `sink`. With `high : flag` and
instances for both types, `relay high red` uses the `flag` instance and
produces the same graph as `relay {flag} high red`. Replacing `sink x`
with `sink start` leaves the carrier unresolved because `start` itself
needs an expected type.

An instance equation can end in a `case` on a named argument, as in
[`step c = case c of`](#type-classes). The argument and result must
have parameterless data types. Put each arm on a new line, indented
and aligned with the other arms. Match every constructor exactly once
in any order. Name each field and use each linear field exactly once.
Constructor names resolve in the module that defines the instance.

A helper can require distinct classes on one carrier. Declare those
classes first. The helper can come before, between or after the
concrete instances. Its body can use earlier helpers. Put the final
`%synth` after the declarations. For example,
given `step : a ⊸ a` in `action`, `display : a ⊸ text` in `show`
and instances for `color`, [this proof](tests/closed_classes.py)
uses both instances.

```no
next : {0 a : type}, [action a, show a]. a ⊸ text
next a x = display (step x)
%synth use : text
```

Supply `use = next red` as the proof. The order inside the brackets
fixes the order of the implicit arguments. Changing it requires a
new graph even when the proof text stays the same.
[The last ticket](examples/dispenser.lno)
compares a direct panel reading with a helper that first feeds a ticket.

In [the imported example](tests/classes.py), `colors` defines the data,
`ops` defines the classes and `next`, and `moves` and `labels` provide
the two instances. To use `ops::next colors::red`, import all four
directly. Importing `catalog`, which imports both providers, gives
access to neither instance.

With one class and `%use foundation`, the final goal can also check
a specific call.

```no
%synth signalLaw : eq color (twice red) amber
```

For a three-color cycle, Lean checks that the supplied graph uses
`twice red` and that the call evaluates to the declared constructor
`amber`. The witness can be `refl color amber` or `p x => x`. Replacing
`twice red` with `step (step red)` requires a graph for that expression.
This [direct equality check](formal/README.md#checking-a-closed-class-equality)
uses `--verify-closed`. [A trip from the roof](examples/elevator.lno)
shows the complete check on a lift where pressing Up then Down can
change floors.

For this equality check, the entry file can include requests such
as `%norm twice red : color` before or after the goal. Lean evaluates
each request using the declarations available at that point. A later
instance cannot supply an earlier request. The command reports the
graph verdict only.

The equality reader allows data declarations after the class and
between instances. Declare each carrier before its instance. A
normalization request can use only earlier instances.

In [the full example](examples/action.no), the graph proves
`signalLaw` about the colors. Lean also checks the separate
`barrierLaw` in the source. It verifies that `twice` returns each
barrier state to itself and checks the corresponding case proof.

```sh
s=examples/action.no
d=$(mktemp -d)
target/release/no "$s" --proof-graph > "$d/signal.dag"
formal/.lake/build/bin/no-lean --verify-closed "$s" "$d/signal.dag"
```

For this [dependent case](formal/README.md#checking-a-closed-class-equality),
put the erased predicate and its linear proof together after the class
declarations and instances, before the goal. Match every constructor
of a finite enumeration once, in any order. Each arm can use
reflexivity at its own constructor, such as `refl barrier lowered`,
or an identity proof such as `p x => x`. Local `let` bindings and
nested cases remain outside this check.

### Proving that a class call exists

The [experimental Gold commands](proof/lean/README.md#checked-class-dispatch)
also work with the theme graph above. Under the
[Gold assumptions](SOUNDNESS.md#lf-inhabitation-from-the-source-alone),
a verifier with just the public source and proof can check that some
well-typed swatch refers to the instance. Both `<foreground, background>`
and `<background, foreground>` qualify. Use `--verify-closed` with the
graph to check a particular choice. Proofs can disclose witness data.

This claim follows references in the term and helper bodies. To check
a computed result as well, use a [refinement](#refinement-and-behavioral-quotients)
on a linear function.

For [the ticket dispenser](examples/dispenser.lno), both
`inspect = x => readLamp x` and `inspect = x => afterFeed x`
fit the same plan. The second caller supplies the feeder and panel
dictionaries in that order. Give the [writer](proof/lean/README.md#checked-class-dispatch)
a graph to use a particular caller. Without one, it selects a caller
with the fewest LF term nodes in that plan, counting implicit arguments.
Here the bare `readLamp` uses one dictionary and `afterFeed` uses two,
so the default is `inspect = readLamp {dispenser}`.
`--spine-values SOURCE` prints that assignment. Verification establishes that a permitted caller
exists. It leaves open whether the panel measures the supply before or
after feeding a ticket.

To see the assignment as LF, run `--spine-proof SOURCE` or pass a
full or compact record before the source. For the second caller above,
Lean prints `inspect = X0 => afterFeed {dispenser} X0`. The braces
supply the carrier. The two instances remain implicit. A record from
the bare `afterFeed` instead prints `inspect = afterFeed {dispenser}`.

For a source handled by the single-class reader, `--spine-plan` first
tries calls whose carrier is visible and fixed by their final result. If this
produces a plan, every caller uses it. A graph can pass
`--verify-closed` and still fall outside that plan.

If the first attempt fails, an explicit operand of a visible call can
also fix a private carrier. For example, give `emit` an extra linear
argument and add a method `echo` in `ops`.

```no
%class action a where
  start : a
  echo : flags::flag -> a
  emit : flags::flag -o shades::hue -> a
```

At `flags::flag -o flags::flag`, the caller can use
`x => ops::emit x ops::start` or `x => ops::emit x (ops::echo flags::high)`.
Both consume `x` at the first argument. The second argument fixes the
hue instance for `start` or `echo`. With both providers imported directly,
the two callers can give different records on one plan even when the
caller has no `%import shades`. Use `--spine-values GRAPH SOURCE` to
project a particular caller.

A call that needs this permission cannot itself grant it to another
operand. Both searches require the final result of each call to
determine its carrier.

If neither search builds a candidate, the planner can also try visible
carriers with directly available instances. This works with one class.
For example, given `display : a ⊸ text` in `show a`, an instance
for `color`, and `red : color`, the goal `text` can use `display red`.
At `color ⊸ text`, the bare method and `x => display x` are distinct
callers. The dispenser plan likewise distinguishes the two bare
methods or helpers from their explicit lambdas.

The extra search has its own 16,384 work units. A bad declaration,
failure to publish a candidate plan, or a rejected caller cannot
trigger it. A refusal leaves inhabitation open.

## Producing certificates

Use the relational solver to produce an LF term and its expected type.
The final two arguments of each query are the goal and evidence. Pin the
parts of the goal you care about in the query. The output displays the
entire claim, including any slots the solver filled.

```sh
d=$(mktemp -d)
cp examples/caller.no "$d/"
no --certify examples/compiler.no examples/certify.no > "$d/claims.no"
cat examples/compiler.no - > "$d/expected.no" <<'EOF'
%query compiled (bin (num 20) (num 22)) C N
%query compiled (bin (bin (num 1) (num 2)) (num 3)) C N
%query certified (bin (var 1) (var 3)) C F H
EOF
no-check --verify-proof "$d/claims.no" "$d/expected.no"
```

Each producer query needs a ground answer that the independent
checker accepts. If a candidate cannot be printed or fails checking,
search continues with the remaining choices. Only a complete success
produces output.

The trusted signature can also supply the expected queries, as in
`expected.no` above. The claims must then match those queries in
order, using the same rules as `no-check --verify-proof`. A single
proof cannot establish `%query all`. If the signature contains no
queries, replay the result against that signature extended with the
queries you intend to verify.

If the signature contains a request such as `%synth pick : a`, the
output includes its assignment before the claims. They must all
agree on [the same binding](#checking-two-claims-together).
The recipient uses its own imports and declarations. Its fixed
`%check` statements and expected queries can
[propose values for numeric bindings](src/solver/offer.rs).
For example, a recipient with `%synth n : int` can use
`%query lt (-4) n` and `%query lt n (-2)` to try `n = -3`.
Each proposed claim still has to check under that same assignment.
Producer declarations supply no numbers to this search, and bindings
private to the producer do not appear in the result.

When the producer only asks queries and the recipient has no requests,
`--steps N` gives each query its own search allowance. The independent
checker has a separate allowance of `N` steps for preparing the
signature and checking all proposals, including rejected ones.

A producer binding, a recipient binding or an expected query in the
signature puts the complete sequence on one search path. The walk then
shares a step budget across the producer's choices, recipient bindings,
checks and retries. A path can yield before finishing, so a different
proposal can supply a checked answer. Exhausting the budget leaves
the search inconclusive.

The solver checks that the whole search call is ground, including any
arguments before the goal and evidence. Only the last two arguments
enter each `%check`. Each has its own depth limit of 128, counting the term root at
zero. If search finishes without a checked answer, the command reports
the first rejection, such as `certificate too deep`, or
`no ground certificate found` if there was no proposal.

[The proof producer](examples/certify.no) defines local syntax for
trees, instructions, values and read histories. Running `no --proof`
on it proves that its own `compile` relation produced a goal and a
proposed proof. Even a producer that reverses the history can prove
this local judgment.

`--certify` takes the two ground applications and checks them in a
fresh kernel against the supplied [compiler signature](examples/compiler.no)
and its imports. No producer declarations or local proofs enter that
kernel. For example, the local `certificate` builds syntax, while the
external `certificate` must prove the proposed claim. The translation
accepts numeric literals and applications, with `offer x y` denoting
an additive pair. The first claim is

```
%check (certificate (bin (num 20) (num 22))) :
  (compiled (bin (num 20) (num 22)) (push_op 20 (push_op 22 (add_op halt))) 42)
```

`certificate` instantiates a [compiler theorem](#compiler-experiment)
at the input alone. The open claim `certified e c f t` pairs exact equality
of `c` with `compile e halt` and the behavioral claim `agreesWith e c f t`.
The latter checks the source value function `f` and history transformation
`t` and states that the machine pushes the value and applies the same
transformation on every starting stack. The third query gives
`total (fetch 1) (fetch 3)` and `sequence (record 1) (record 3)`.
The source syntax is ground even though the values at addresses 1 and 3
are supplied at execution.

`compiled e c n` specializes the open claim to the constant value `n` and
an unchanged history. Swapping the pushes in the first claim satisfies
the corresponding behavioral property `agrees` but fails `compiled`.

### Checking two claims together

Suppose the recipient asks twice for evidence at `p pick`. The first
proposal can use either `px` or `py`. The second requires `py`, so
both claims need `pick = y`. The producer can use open queries to
generate proposals. The recipient fixes the judgments to check.

```sh
d=$(mktemp -d)
no=target/release/no
check=target/release/no-check
lean=formal/.lake/build/bin/no-lean
cat > "$d/receiver.no" <<'NO'
a : type
x : a
y : a
p : a -> type
px : p x
py : p y
%synth pick : a
%query p pick
%query p pick
NO
cat > "$d/both.no" <<'NO'
%rule left : first (p pick) px
%rule right : first (p pick) py
%rule second : final (p pick) py
%query first _ _
%query final _ _
NO
"$no" --certify "$d/receiver.no" "$d/both.no" > "$d/claims"
cat "$d/claims"
```

Search can revisit the first proposal and the binding to produce

```
pick = y
%check py : (p pick)
%check py : (p pick)
```

Compile the claims against the recipient. The graph shares the syntax
of the two answers, but each occurrence needs its own check.

```sh
s="$d/receiver.no"
"$check" --compile-proof "$d/claims" "$s" > "$d/graph"
"$check" --verify-proof "$d/graph" "$s"
"$lean" --verify-relative "$s" "$d/graph"
"$check" --events "$d/graph" "$s" > "$d/rows"
"$lean" --verify-events "$d/rows" "$d/graph" "$s"
```

Direct search with `"$no" --proof-graph "$s"` can choose either `x` or
`y`, since it has no producer fixing the second answer. To attest to
the particular public graph above, use the
[Gold event verifier](proof/lean/README.md#checking-a-public-lf-graph)
under the [Gold assumptions](SOUNDNESS.md#lf-typing-for-a-public-graph).

```sh
k=proof/lean/.lake/build/bin/no-lean-projection
"$k" --prove-gold-events plain "$d/graph" "$s" "$d/rows" "$d/proof"
"$k" --verify-gold-events plain "$d/graph" "$s" "$d/proof"
```

## Refinement and behavioral quotients

`%use foundation` checks the bundled [foundation](src/core/foundation.no).
`eq` is Leibniz equality with linear transport. `refine` packages a value
with an erased obligation by quantifying over result types. [Digits](examples/refinement.no)
demonstrates construction and consumption.

To ask for a linear function that sends one constructor to another,
write a goal such as

```no
%synth findAction : refine (color -o color) (f => eq color (f red) amber)
```

The [Gold example](proof/lean/README.md#checking-a-class-function-on-one-input)
uses a class method that cycles through `red`, `green` and `amber`.
The helper `twice` sends `red` to `amber`, so `refl color amber`
discharges the erased equality by conversion. The predicate says
nothing about other inputs.

A single call can appear as `twice` or `x => twice x`. The graph
checker accepts the explicit package
`pack (color -o color) (f => eq color (f red) amber) twice (refl color amber)`
and its Church encoding `b k => k twice (refl color amber)`.
In either form the erased equality proof can also be written `p z => z`.

After [building `no-lean`](formal/README.md#checked-specifications),
check the supplied function directly with the source and graph from
that example.

```sh
formal/.lake/build/bin/no-lean --verify-closed "$d/find.no" "$d/find.dag"
```

In the manually written proof in that example, replace `twice x`
with `twice (twice (twice (twice x)))` and recompile the graph.
Run `--verify-closed` on `$d/written.dag`. Four calls to `twice` move eight
steps around the cycle, ending at `amber` again. The [direct checker](formal/RefineClosed.lean)
accepts this longer chain. The Gold plan for three colors has room
for only three calls.

### Reading the panel after feeding

The input and output can have different types. In a copy of
[the dispenser](examples/dispenser.lno), add `%use foundation` before
the first declaration and replace the final goal with this one.
Keep the leading `>` on code lines in a literate file.

```no
%synth inspect : refine (dispenser ⊸ lamp) (f => eq lamp (f last) red & eq lamp (f spare) amber)
```

Feeding the last ticket leaves the dispenser empty, so the lamp
should be red. With a spare ticket, feeding leaves one ticket and
the lamp should be amber. The helper `afterFeed` needs both the
`feeder` and `panel` instances. Here is a proof for the goal.

```no
inspect = pack (dispenser ⊸ lamp) (f => eq lamp (f last) red & eq lamp (f spare) amber) afterFeed <refl lamp red, refl lamp amber>
```

Replace `afterFeed` in the proof with `(x => readLamp (feed x))` for
another caller. Both pass `--verify-closed` after compilation with
`no-check --compile-proof`. Using `readLamp` alone measures the
supply too early and fails both comparisons.

The [public plan](proof/lean/README.md#checking-a-reversing-relay)
accepts both the helper and the composition. They give distinct
records. Changing just the erased evidence from reflexivity to its
expanded proof leaves the record unchanged. The verdict says that
one linear function meets both observations. It leaves the choice
of caller open and specifies no result on `empty`.

To see a shortest solution, use `--spine-proof SOURCE`. Here the
single call to `afterFeed` suffices. To recover the longer caller,
pass its full or compact record before the source. The printed package
keeps the chosen function and uses the Church form of the erased
evidence.

### One function for both barrier positions

Suppose a diagnostic must exercise a barrier and leave it as it found
it. Choose one routine before learning the starting position. Bind
`f` once and put both equalities under that binder.

```no
%synth restore : refine (barrier -o barrier)
  (f => eq barrier (f lowered) lowered & eq barrier (f raised) raised)
```

The package contains one live function. It consumes its argument once.
Both mentions of `f` are in the erased predicate. Each side of `&` checks
the same function on a different input. If `step` toggles the barrier,
both `twice` and `x => step (step x)` work. The
[Lean search](proof/lean/README.md#checking-one-function-on-several-inputs)
chooses `twice`. It minimizes the number of calls in a nonempty chain,
counting each helper once per use.

Why insist on the same function? Imagine a controller with just two
commands. `close` always lowers the barrier and `release` always raises it.
Each equality has a solution on its own. In any nonempty chain of these
commands, the last one forces the same final position for both inputs.
The identity function solves the ordinary LF goal, but it makes no class
call and so falls outside the class-function checker.

Suppose instead the controller offers `close` and `hold`, with
`hold x = x`. Keep only `eq barrier (f lowered) lowered`. Both
`b k => k close (p z => z)` and `b k => k hold (p z => z)` satisfy
that goal. On `raised`, the first function returns `lowered` and the
second returns `raised`. Restoring the second equation rules out
`close`. The [Lean model](formal/README.md#what-a-decoded-function-does-on-other-inputs)
assigns each decoded witness a unique table of outputs.

You can nest `&` to list more observations. The original equations
cover every constructor of `barrier`. The equations impose no direct
requirement on unlisted inputs, but the available methods can still
force their outputs. With only `close`, every nonempty chain lowers
the barrier. The [`barrierLaw` example](examples/action.no) instead
proves a dependent statement about the named function `twice` by
case analysis on a variable.

### Restoring four headings

In the [compass example](tests/spine.py), the only method on `dial` is
`turn`. It rotates a pointer one quarter turn clockwise.

```no
%synth restore : refine (dial -o dial)
  (f => eq dial (f north) north & eq dial (f east) east &
        eq dial (f south) south & eq dial (f west) west)
```

The routine `x => turn (turn (turn (turn x)))` restores all four
headings. Two different starting headings must stay distinct after
every call. If they ever coincide, the remaining calls give them
the same final heading.

The [Gold planner](proof/lean/README.md#checking-one-function-on-several-inputs)
cannot fit a plan for `4^4 = 256` calls here. Distinct headings give at
most `4 × 3 × 2 × 1 = 24` simultaneous arrangements. A plan allowing up
to 24 calls fits and covers the four-turn routine.

### Erased evidence

The entire quantity-zero argument is checked with usage tracking disabled.
It may mention an outer linear variable zero or many times, even after a
live use. A linear binder introduced inside that argument can also be
dropped or repeated. The argument still has to typecheck, including its
sorts. Its occurrences leave the caller's residual environment unchanged.

```
%use foundation
copy : nat -o refine nat (y => nat) =
  x => pack nat (y => nat) x (add x x)
drop : nat -o refine nat (y => nat -o nat) =
  x => pack nat (y => nat -o nat) x (z => 0)
```

Here `pack` consumes the first `x` as its live payload. The two references
inside `add` are erased. In `drop`, the erased function may ignore `z`.
Replacing the payload by `0` and the erased function by `z => x` leaves
`x` unconsumed and fails. A refinement establishes that the obligation
checks in this erased judgment. To require a resource to be consumed in
the proof, give that evidence a live linear binder instead.

### Quotients

The trusted quotient interface adds `quot`, `classOf`, `sound` and `lift`.
Given a generating relation `r`, `sound` turns a proof of `r x y` into
an equality of the corresponding classes. `lift` requires a proof that
the proposed map sends related inputs to equal outputs. This obligation
is erased. The kernel reduces a lifted function applied to a class by
applying the underlying function to the representative. The reduction
is keyed by the installed declaration IDs. It does not decide arbitrary
quotient equalities.

[The representative law](formal/Quotient.lean) checks the product
types from [the installed declarations](src/core/foundation.no). For
`lift a r b f h (classOf a' r' x)`, the [application checker](formal/RawSpine.lean)
recovers all eight operand checks from the exposed redex. It checks
that the class parameters agree up to transparent aliases and that
`h` transports between the images under `f`. Only `f` and `x` are live.
The reduct `f x` checks at the same goal and leaves the same residual
for every starting budget, including under outer lambdas. An inline
map gets its product from the type of `lift`. The proof retains this
product for the immediate application and shows that the map consumes
its argument exactly once on every live path.

In the separate interpretation by Lean classes, a transport for every
generating witness exists exactly when `f` factors through a unique map
on classes. The proof leaves the general consistency of the extended
kernel open.

[Reflection](examples/reflection.no) defines expressions by their fold
over natural literals and addition. Evaluation induces the relation `same`.
A map on the quotient can constant-fold its representative, since the
result has the same evaluation. Counting literals can distinguish
`20 + 22` from `42`, and the same proof fails for this observer.
The example checks both round trips on values and represented classes.

### Compiling once for all continuations

In the same example, `code` is a continuation encoding. `correct e` says
that for every result type `r` and linear continuation `k`, running the
compiled code with `k` agrees with passing `eval e` to `k`. `literalOK`
and `additionOK` prove the constructor cases. `built e` supplies structural
induction for expressions made from the two constructors. `compilerOK`
uses it to prove `correct e`. The proof applies uniformly to that fragment.

The source quotient uses `step_relation`, which supplies induction evidence for
both representatives and equality of evaluations. The target quotient
uses equality of observable executions. `preserves` composes the
compiler theorem twice with source equality. This justifies lifting
the compiler to `jit : source -o target`. The entry point
`executeProgram` consumes a refined expression. `executeOK` checks its
agreement with evaluation for each packed program.

The checker relies on the quotient primitives, the current conversion
rules and the declared representation of expressions. The example uses
pure total arithmetic and a continuation target inside No. It does
not establish native code execution, arbitrary program reification,
or a metatheorem for the extended kernel.

## Compiler experiment

[The stack compiler](examples/caller.no) accepts literals, variables
and binary addition. The environment `rho : nat -> nat` gives a value at
every address. Two folds define the observations. `denote e rho` computes
the value and `reads e h` appends the addresses read, left to right, to an
incoming history `h`. A repeated read contributes another event.

`compile` emits a block that prepends instructions to a caller's code.
The machine folds over that code. A successful `load_op i` pushes
`rho i` and appends `i` to the history. Literal pushes and additions
leave the history alone. Execution ends in `ready` with the whole stack
and history, or in `underflow` with the history at the fault.

The calling convention returns one natural on the caller's stack.
[`compilerOK`](examples/compiler.no) proves the following equality for every expression `e`,
environment `rho`, continuation `k`, initial stack `s` and history `h`.

```
run rho (compile e k) s h  =  run rho k (push (denote e rho) s) (reads e h)
```

The induction step runs the left subtree with the right subtree and
`add_op k` as its continuation. The right subtree starts with the left
result on the stack and the updated history. Each hypothesis is used
once. The evaluator reduces the final addition by conversion. Setting
`k` to `halt` gives `finish`. For a successful result, `simulation`
transports evidence between the two executions in either direction.

For example, evaluating `(1 + 2) + 3` above the caller's 99 leaves 6 on
top. A continuation that pushes 4 and adds returns the stack `[10, 99]`.
A continuation that immediately adds returns `[105]`. The same immediate
addition underflows if the caller started with an empty stack.
`stuck` proves by induction that no later instruction can clear the fault
or change its history. Thus `faultAfter` shows that running any expression
on an empty stack followed by an addition and arbitrary code returns
`underflow (reads e h)`.

Two blocks are `equivalent` when all callers observe equal resulting
states. `preserves` proves this for trees with equal values and histories
at every environment and prior history. Conversely, `reflects` uses
`halt` and `empty` to recover both observations from the returned singleton
stack and history. These proofs use pointwise equality. `preserves`
justifies lifting compilation through both quotients. The resulting
`executeOK` proves the same calling convention for
`observe rho k s h (jit (seal e))`.

`swapReads` proves that exchanging the two reads in `var i + var j`
preserves all caller observations exactly when `i` and `j` coincide.
Even if both addresses contain 21, reading 1 then 3 returns 42 with
history `[1, 3]`, while reading 3 then 1 returns 42 with history `[3, 1]`.
The observer sees addresses, including their order and multiplicity.
Other instruction traces and costs are outside the observation relation.

The [relational compiler](examples/machine.no) uses the closed fragment
of [caller](examples/caller.no) without variables or loads. Its `commute`
relation checks two successful executions for one tree, suffix and
initial stack. An addition that underflows has no derivation.
[The tests](tests/lf.py) supply each tree and an independent sum,
then send the complete `compiled` answer to the [proof producer](examples/certify.no).
Each answer needs its own certificate because the universal theorem
covers the compiler in `caller`, while the relation computes its instructions
separately. [Standalone replay](tests/explicit.py) checks both text
and compiled proof graphs.

The continuation law follows [Bahr and Hutton](https://people.cs.nott.ac.uk/pszgmh/ccc.pdf).
For compilation through behavioral quotients see
[Elkins's talk](https://www.youtube.com/watch?v=ljpE7NOb2Qg&t=1596s).

### Finite observations of a continuation

A caller can supply code indefinitely. In the [same development](examples/compiler.no),
a function `emit : a -> command a` takes a cursor. A productive caller
returns `stop` or supplies a finite code segment and the next cursor.
The original machine executes each segment up to its `halt`. Control
then returns to the caller. An unanswered request yields `await`,
which leaves the current stack and history in place.

`probe` folds over a finite depth. A tick requests one command. At zero
depth a live machine exposes `pending` with its stack and read history.
A stop or fault exposes `settled` with the final state. `probeFault`
preserves the history at underflow, and `settledStable` proves that an
additional tick leaves every settled outcome unchanged.

`watch` first runs the compiled block and its finite suffix `k`, then
starts probing. `watchOK` holds for every cursor type `a`, generator,
depth `d`, initial cursor `p` and choice of the original caller inputs.

```
watch a emit rho d p k s h (jit (seal e))
  = probe a emit rho d p (run rho k (push (denote e rho) s) (reads e h))
```

`allViews` proves that agreement at every such probe is equivalent to
the original block relation. Equal states feed the same probes. In the
other direction, one request to a generator that stops exposes the
whole state. The observer sees segment boundaries. It cannot count
individual instructions within a segment or the compiled expression.

For example, let address 1 hold 21 and address 3 hold 23. Compiling
`var 1 + 7` from an empty stack and history leaves 28 and records 1.
The [test](tests/lf.py) compares a caller that keeps reading 3 with
one that reads 3 twice and then stops.

| Requests | `repeatRead` | `readFor 3` with two reads remaining |
| --- | --- | --- |
| 0 | pending, history `[1]` | pending, history `[1]` |
| 2 | pending, history `[1, 3, 3]` | pending, history `[1, 3, 3]` |
| 3 | pending, history `[1, 3, 3, 3]` | settled, history `[1, 3, 3]` |

`diverges` requires a pending observation at **every** finite depth.
`repeatOK` proves by induction that the repeating caller adds exactly
one stack cell and one read per request from any ready state. This gives
`repeatDiverges`. `divergenceOK` transports divergence in both directions
across compilation. A single pending result cannot establish divergence.
For any finite number of reads, `separate` proves agreement through that
many requests and refutes agreement at the next one. Exhausting the
checker's step budget supplies no observation.

### Waiting inside a compiled expression

A finite segment can also wait forever at a load. In
[the same machine](examples/caller.no), each tick of `survey` reveals
another set of available requests. A request consists of the successful read
history and the next address. `seen` accumulates these sets, so a response
stays available even if later ticks are silent. The environment fixes the
returned value. A waiting load leaves its address out of the history and
freezes the current operand stack. A fault settles immediately, even if
the next instruction would wait.

For example, compile `var 1 + var 3` above a caller's 99 and follow it with
a load of 5. Let address `i` contain `20 + i`. The [test](tests/lf.py)
starts by answering requests with empty histories. One provider keeps
that policy. The other answers requests with nonempty histories on the
second tick and stays silent thereafter. Stacks are shown top first.

| Ticks | First read only | Delayed response |
| --- | --- | --- |
| 0 | pending `[99]`, reads `[]` | pending `[99]`, reads `[]` |
| 1 | pending `[21, 99]`, reads `[1]` | pending `[21, 99]`, reads `[1]` |
| 2 | pending `[21, 99]`, reads `[1]` | settled `[25, 44, 99]`, reads `[1, 3, 5]` |

`compilerAt` equates direct expression evaluation followed by any suffix
with running the compiled code at the same availability. `internalOK`
transports a proof of waiting at every finite depth in both directions.
`waitSecond` proves this for the first provider and any suffix.
[Text and graph replay](tests/explicit.py) reject its proof when the second
request can eventually succeed.

`inspectOK` preserves settled results under any increase in availability.
This gives `surveyStable` for consecutive ticks. Supplying every request
recovers the original machine by `completeRun`. Hence `settledCompiler`
recovers the original calling convention as soon as any observation settles.
The partial observations can expose intermediate stack values. These
theorems concern the actual expression and its emitted code. The earlier
quotient compares final states.

### Waiting across caller segments

The shared `drive` fold runs each requested segment with a supplied
executor. The original `probe` uses `machine`, where every load responds.
`stream` uses the partial executor on both the initial code and every
segment. It takes two independent bounds. The **read horizon** determines
which responses are available throughout the run. The **command budget**
limits requests to the caller after the initial code. Increasing the
horizon replays the same program from its starting state.

A completed segment passes its state to the next request. An underflow
settles the observation. A waiting load freezes the operand stack and
read history, even when many commands remain. `streamOK` checks the
following equality for every caller and every pair of
bounds. `sourceStream` evaluates the expression directly before running
the suffix and caller.

```
stream a emit send rho time d p (compile e k) u
  = sourceStream a emit send rho time d p e k u
```

Consider the [caller test](tests/lf.py). The initial code pushes 7
above a caller's 99. Its first request computes `var 1 + var 3`, its
second loads 5, and its third stops. The first pulse answers only
requests with empty histories. The second enables the remaining reads.

| Read horizon | Commands | Observation | Stack | History |
| --- | --- | --- | --- | --- |
| 1 | 3 | waiting for address 3 | `[21, 7, 99]` | `[1]` |
| 2 | 1 | command budget reached | `[44, 7, 99]` | `[1, 3]` |
| 2 | 3 | settled | `[25, 44, 7, 99]` | `[1, 3, 5]` |

Both of the first two observations have tag `pending`. At the first
horizon, `freeze` gives the same observation for every positive
command budget. `streamStable` preserves settled results whenever the
set of available responses and the command budget both stay fixed or
grow. With every read supplied, `sessionReady` recovers the original
probe exactly, including the state at budget exhaustion.

`unsettled` requires a pending result at **every** pair of bounds.
`internal` handles a blocked prefix. `waitingSegment` handles a caller
segment whose second read never responds. [Evidence replay](tests/explicit.py)
rejects the latter proof after replacing that segment by `halt`.
Conversely, `external` transports divergence of an always-responsive
execution to any pulse schedule. For example, with all reads supplied,
`repeatRead` completes one load per command and keeps growing the stack
and history.

### Waiting for a command

A [generator](examples/caller.no) of type `depth -> a -> command a`
can produce a reply later. A **response horizon** of `r` makes the
first `r` pulses visible. For each cursor, `poll` takes the earliest
`stop` or `segment` among them. If none has arrived, `drive` observes
`await`. A live state stays pending with exactly its current stack and
history. An earlier fault stays settled.

Each cursor identifies a request. `keepReply` proves that the first
answer stays fixed at every greater response horizon, including the
next cursor of a segment whose own loads are still waiting. Revisiting
the cursor runs that segment again, including its loads. To request
different commands at the same address, the caller can include an
occurrence number in the cursor.
The reference observer `dispatch` starts from the initial state at each
horizon. The [resuming machine](#resuming-an-interrupted-caller) below
retains the unfinished work.

```
dispatch a gen send rho r t d p c u
  = stream a (poll a gen r) send rho t d p c u
```

In the [test](tests/lf.py), the initial code pushes 7 above 99.
The first response pulse supplies a load of 1 at cursor two and a stop
at cursor zero. The second supplies a push of 5 and a load of address
5 at cursor one. Its attempt to replace the answer at cursor two is
ignored. The independent load pulses make the first read available,
then all reads. Stacks are shown top first.

| Response horizon | Read horizon | Commands | Observation | Stack | History |
| --- | --- | --- | --- | --- | --- |
| 1 | 2 | 3 | waiting at cursor one | `[21, 7, 99]` | `[1]` |
| 2 | 1 | 3 | waiting for address 5 | `[5, 21, 7, 99]` | `[1]` |
| 2 | 2 | 2 | command budget reached | `[25, 5, 21, 7, 99]` | `[1, 5]` |
| 2 | 2 | 3 | settled | `[25, 5, 21, 7, 99]` | `[1, 5]` |

The first three observations all have tag `pending`. Their causes
explain which bound must grow. `waitingCaller` proves that a cursor
silent at every pulse freezes the completed prefix at every response
horizon and command budget. [Independent replay](tests/explicit.py)
rejects that proof when the generator changes to stop on its second
pulse.

`stableBounds` uses three independent `budget` proofs to show that
increasing any bounds preserves every settled observation. With a
constant generator and all loads available on the first pulse,
`dispatchReady` recovers `probe` for every budget. The calling
convention `dispatchOK` specializes the quotient theorem below to
the caller supplied by `poll` at any horizon.

### Resuming an interrupted caller

[The resuming machine](examples/resumption.no) runs the same code and
generator. `beginAt` takes the arguments of `dispatch` and returns a
`checkpoint` identifying the continuation.

| Checkpoint | Work remaining |
| --- | --- |
| `finished u` | The caller stopped or the machine faulted. |
| `atCaller d p s h` | Poll cursor `p` from stack `s` and history `h`. A zero `d` means the budget ran out. A positive `d` includes the unanswered request. |
| `atLoad d p i k s h` | Retry address `i`. On success append `i` to `h`, push its value on `s`, run suffix `k`, then poll `p` with `d` commands left. |

Each suffix offers either its code or an executor through an additive
pair. A waiting load saves the code. A successful load uses the executor.
Neither path needs an earlier instruction. The caller spends one request
when it issues a segment, even if a load in that segment waits.

In the [example above](#waiting-for-a-command), start with horizons
`(1, 1, 3)` for replies, loads and commands. Two requests remain at
cursor one. Raising the reply horizon to two supplies the push of 5 and
the load of address 5. That load waits with one command left at cursor
zero. Raising the read horizon to two completes the load and spends the
last request on `stop`. The resumed machine never polls cursor two again.

`resumeAt` consumes a checkpoint, the new reply and read horizons and
the **additional** command budget. Let `r ≤ s`, `t ≤ v` and `d ≤ e` be
three `budget` proofs. With the same generator, pulse provider and
environment, `resumeBounds` proves

```
resumeAt a gen send rho s v (leftover d e commands)
  (beginAt a gen send rho r t d p c u)
  = beginAt a gen send rho s v e p c u
```

Here `commands` witnesses `d ≤ e`. Equality of whole checkpoints lets a
later resumption use either side. The underlying `restartOK` also works
with changed providers when every supplied read stays available and
each issued command keeps its code and next cursor. The environment
that assigns values to addresses stays fixed.

`replayAt` projects the saved checkpoint to the original `dispatch`
observation. `resumeView` gives that observation at the larger bounds.
For a compiled expression and any suffix, `resumeCompiled` equates it
to direct source execution by `sourceStream`. These laws concern the
No definitions. They make no timing claim about evaluation or polling.

The [replay test](tests/explicit.py) inserts a push of zero and an
addition into the saved suffix. The frozen view and eventual result
agree. Both text and graph replay reject the altered checkpoint.

### Resuming at a program counter

[The counter machine](examples/counter_machine.no) represents a segment
by an immutable instruction store, an absolute address and a remaining
instruction count. Zero remaining instructions hand control back to the
caller without a fetch. Reading a missing cell yields `invalidFetch`.
A blocked load saves its own address, the number of instructions *after*
it, the stack and the read history. `resumePC` retries that address.

[`alignBlock`](examples/program_counter.no) proves that any code placed
between an arbitrary prefix and suffix occupies the slice beginning at
the length of the prefix.
`sliceOK` works for any store with the same cells in that slice.
It relates execution to the original `runSuffix` for any caller
continuation. At a wait, the saved address contains the requested load,
the following cells hold exactly the pending code, and stack and history
agree. At segment completion, the caller receives the same state.

`runBound` and `resumeBound` track how each instruction advances the
address and spends one cell. `replayPC` relates a resumed segment and
its caller to a fresh `beginAt` under the three horizon comparisons.

The [native test](tests/resumption.rs) enters a borrowed slice at
address 2 and waits at address 4. Entering at zero would fault.
Continuing past the end would read address 99. The checker compares
the Rust state at the wait and after resumption and rejects a stale
program counter with the same stack and history. The general proofs
cover the No definitions. The Rust implementation has concrete checks.

### Scanning only new pulses

An unanswered request remembers the first pulse it has yet to try.
[The interval law](examples/pulse.no) compares a chronological scan from
that offset with the complete timeline. If the caller at cursor `p` was
still waiting after `r` pulses, `repliesSince` says that scanning pulses
`r` through `s−1` gives exactly `poll a gen s p`. For a load, `readsSince`
requires the same successful history and address. All supplied reads of
that address return the fixed value `rho i`. At unchanged horizons
`sameHorizon` reduces the scan to an empty interval.

[The resumption proof](examples/pulse_resume.no) derives those waiting
conditions from the earlier execution. Only the outstanding command or
load uses the offset. Its continuation sees the complete timelines,
including when a segment returns to the same cursor. A caller that ran
out of commands has yet to poll, so it starts at pulse zero.

For comparisons `replies : budget r s`, `reads : budget t v` and
`commands : budget d e`, the `scanBounds` theorem gives

```
retryWindow a (beginAt a gen send rho r t d p c u) gen send rho
  r s t v replies reads (leftover d e commands)
  = beginAt a gen send rho s v e p c u
```

For any instruction store, `scanPC` proves that retrying only the
unread interval at a saved program counter yields the same pause as
`resumePC`. The slice bounds and replay law therefore still apply.

In the [Rust test](tests/resumption.rs) pulse zero is silent, pulse one
issues a load of 3 and returns to the same cursor, and pulse two tries
to stop. The earlier command wins on every visit. The first load waits
for read pulse one. With history `[3]`, the second load succeeds at
read pulse zero.

### Running a native session

The [runnable example](runtime/examples/resume.rs) uses a shared
operand `x + 2` twice and appends a caller instruction pair to add 3.

```sh
cargo run --release --locked -p no_runtime --example resume
```

The first read of `x` returns 7. The second waits with 9 on the stack
and five instructions still to execute after the load. Raising the
read limit from one to two makes the next pulse available. The same
session resumes to 21. Both the prepared expression and the materialized
program use the same provider and check the same observations.

The [`no_runtime` library](runtime/src/lib.rs) compiles and executes
the expressions of [caller](examples/caller.no). Its borrowed
[`Expr` tree](runtime/src/expr.rs) has literals, variables and binary
addition. `compile_into` appends instructions to an existing vector
and returns their exact range. Negative literals and addresses fail
without changing the original instructions. The compiler visits the
left operand first and emits each occurrence of a shared subtree.
It uses an explicit work stack, so a deep tree needs no recursive
compiler calls.

A `Session` borrows a slice of instructions, a pulse provider implementing
`Client`, and the number pool. It owns the stack and the chronological
history of successful reads. Keep all words valid in that same pool.

Rust words can represent signed integers. The checked `caller` laws
apply to natural numbers. For agreement, use nonnegative values in the
initial stack, history, literals, load addresses and read results.
`compile_into` checks the expression and `prepare` checks the expression
and initial suffix. The session trusts the supplied stack and history,
raw code passed to `Session::new`, segments issued later by the client
and the values returned by `Client::read`.

Pass absolute reply, read and command limits to `advance_to`. Lowering
any one of them returns `LimitDecrease` without changing the session or
calling the provider. On success the returned `Pause` borrows the stack,
history and pool. Its `Reason` distinguishes a fresh caller out of budget,
an unanswered caller, a blocked load, a stop and an underflow. A blocked
load exposes its address and a borrowed `Instructions` cursor over the
work after the load. Use the same session to resume. `into_parts`
returns the stack and history when execution is over.

`Session::paused()` borrows the current pause without executing code or
calling the provider. It returns `None` before the first advance. Even
an advance at all-zero limits executes silent instructions up to the
first request or terminal boundary. After a rejected update the previous
pause is immediately available.

The reason for pausing determines where to resume. A blocked load has
exhausted the previous read horizon and an unanswered caller has
exhausted the previous reply horizon. A caller waiting for command
budget has yet to poll. It starts at pulse zero, as does each new
request reached during the same advance.

The [compiler tests](tests/resumption/compiler.rs) quote the expression
tree independently, then compare the Rust instructions and ordered loads
with `compile` and `reads`. They replay `certificate` from
[compiler.no](examples/compiler.no) and compare interrupted runs with
`sourceStream`. For example, `(x + 7) + z` and `x + (7 + z)` give the same
total and read the same addresses. When the load for `z` waits, the
first program has already added 7 to the value of `x`. The second has
both operands still on its stack. Text and graph replay reject exchanging
these suspended views.

### Bounding a shared expression

Use `Expr::prepare(&pool, tail, max_ops)` when the expanded program
may be large. It checks every distinct node and the borrowed tail.
Both compilation paths reject cycles and negative literals or addresses.
Direct emission tracks active ancestors and rolls back the appended
code on error. It requires enough space for the finite expanded program.

Preparation computes exact instruction counts and peak stack use. Each
leaf needs one instruction and one extra stack word. For a binary node
the count is the sum of both counts plus one. The peak is
`max(left_peak, 1 + right_peak)` because the left value stays on the
stack during the right operand. Sharing saves validation work. Every
occurrence still contributes to the count and evaluates independently.

The limit includes the entire initial suffix. A count above the limit
or outside `usize` fails before any provider call. The stack peak covers
the expression alone. Later segments supplied by the caller still use
the ordinary command budget.

`Session::from_prepared` executes this program with the same loop as
`Session::new`. Once validation finishes, the session retains a path
through the tree instead of the full expanded code. A blocked load
keeps its address separate, so retries do not advance the path twice.
The remaining length is available in constant time. Clone the cursor
to inspect its operations without consuming the session. Once the
expression is exhausted, `as_slice()` returns the exact remaining slice
of the original tail or the current caller segment.

The [source metrics](examples/expression_cost.no) have two independent
checks against compiled code. [`compileCount`](examples/compile_size.no)
uses the program counter's `extent`. For any continuation `k` it proves

```
extent (compile e k) = plusDepth (occurrences e) (extent k)
```

For a shared tree, the unary result can be exponentially larger than
the input. [Binary labels](examples/shared_count.no) let each parent
cite checked child counts. [Addition with carry](examples/count_bits.no)
agrees with `plusDepth`. A binary node supplies a carry of one for the
addition instruction. Appending the caller's suffix supplies zero.
The same label carries a stack peak bounded by the tree height.
`readLabel` recovers both source metrics. `programBounds` gives the
compiled extent including the caller's tail, the exact peak for the
expression alone and the stack budget for a blocked load. The labels
can be checked without unfolding the tree.

The [word-limit test](tests/resumption/shared.rs) asks Rust for each
node's metrics and checks the count including the caller's tail at
`usize::MAX`. Swapping the root operands saves one stack slot and leaves
the count unchanged. For the original tree, the first load succeeds
and the second waits. The cursor proof compares the callback order,
stack, history and remaining path for any deferred operand. Both proof
formats reject a missing high bit, the other tree's peak, a reassociated
expression and a fetch before its availability test.

[The stack meter](examples/compile_peak.no) updates a running maximum
after each push, load and addition using the original machine steps.
`meterState` recovers `machine` when the consumer asks for the final
state. `meterCompiler` lets any consumer observe the updated state and
peak before continuing with arbitrary code. In particular, `compilePeak`
gives the exact maximum for a complete expression on any incoming stack
`s`, history `h` and environment `rho`.

```
peakCode rho (compile e halt) s h = plusDepth (height s) (peak e)
```

`compileBound` bounds the stack visible through `serve` by that same
maximum for any availability signal, including a wait at an internal
load. `withinBudget` and `budgetWithin` convert between this maximum
comparison and the caller's `budget` relation. `compileBudget` supplies
the bound directly in that form.

The [Rust comparisons](tests/resumption/compiler.rs) execute
every instruction prefix on small examples and replay these laws
against the actual prepared counts. Both text and graph replay reject
an off-by-one claim in either direction. These are general proofs for
the No compiler and concrete checks of the Rust implementation.

[Time to first load](runtime/tests/first_load.rs) measures compilation
or preparation, session creation and execution through the first
unanswered availability test. It excludes constructing the syntax,
recording events and checking the proof. The modes alternate. Each run
takes four warmups and reports the median of 23 trials.

```sh
cargo test --release --locked -p no_runtime --test first_load -- --ignored --nocapture
```

On x86-64 Linux with Rust 1.87, the median of three runs gave the
following times in microseconds. The stack column is the expression's
peak in words over a full evaluation. The code column measures the eager
instruction vector's capacity. It excludes the input, validation tables
and allocator overhead. The prepared session keeps no such vector.

| Expression | Operations | Stack | Eager code | Eager µs | Prepared µs |
| --- | ---: | ---: | ---: | ---: | ---: |
| Distinct nodes | 8,191 | 13 | 320 KiB | 86.9 | 384 |
| Shared read at depth 18 | 524,287 | 19 | 20 MiB | 4,958 | 2.38 |
| Shared arithmetic before a read | 262,145 | 18 | 20 MiB | 3,992 | 1,430 |

The distinct tree pays for a temporary table with an entry per node.
The shared read needs only 19 entries. The late load still has to wait
for 262,143 arithmetic instructions. Both eager and prepared times
include cycle detection. In a separate emission-only comparison on the
distinct tree, tracking active ancestors raised the time from about
30 to 84 microseconds. These measurements are observations on this
host, with no timing thresholds in the tests.

### Resuming a partially emitted expression

`Instructions::visit_blocks` presents a borrowed expression, addition
or slice at a time, in execution order. A pending subtree appears once
as a block regardless of its expanded size. The final block is always
the original remaining slice. At a held load, a left operand still
has its right sibling and addition pending. A right operand has only
the addition pending for that parent.

[cursor_code](examples/cursor_code.no) models these blocks directly.
`compileCursor` proves that running to the first request and expanding
the saved path gives the same checkpoint as compiling the whole
expression first. `preparePathOK` covers either saving the path or
executing it with the supplied state.

[`remainingSize`](examples/cursor_count.no) proves that the count on a
saved path is the extent of its flattened code. A pending operand
contributes its checked instruction count, an addition contributes one
and the last slice contributes its length. A held load is already
outside the path. [The Rust test](tests/resumption/shared.rs) stops at
each load across a shared tree, a suffix and an issued segment. It
checks each remaining length against separately emitted instructions.
At the word limit it checks the count directly from the retained blocks
and rejects charging the held load twice.

[cursor_window](examples/cursor_window.no) drives that representation.
A waiting load keeps the same path. On supply, the driver fetches one
value, records the address and continues after the load. `pulseOK`
proves that expanding after a single pulse agrees with taking the pulse
on expanded code. `cursorWindow` transfers a checked deferred window to
the ordinary `traceAt` relation. For any common sequence of increasing
or unchanged horizons under fixed providers, `compileAgreement` gives
equal reports for the two checked runs. Each report includes the
complete ordered callback log, unread offset and checkpoint.

The [paired test](tests/resumption/coherence.rs) quotes the actual blocks
retained by the Rust session. It observes blocked loads inside the
expression, the original caller tail and a later client segment. Text
and graph replay both reject inserting a duplicate read probe during
an unchanged window or dropping a remaining tail instruction, even
with the final state held fixed. These general laws cover No's two
drivers. Applying them to Rust requires checking the observed runs.

### Constructing the common run

[`compileSchedule`](examples/cursor_schedule.no) starts with one
expression, its suffix, the initial state and caller, fixed providers,
and a monotone schedule. A schedule specifies just the reply and read
horizons and the additional command allowances. The construction
returns both final checkpoints, the ordered reports for all advances,
the concatenated log and its length bounds.

At each advance, `traceTotal` constructs an ordinary trace.
[`liftTrace`](examples/cursor_lift.no) runs the deferred cursor for the
resulting pulse count. It recovers the same events and offset and
proves that the cursor itself is stable at that boundary. Distinct
pending paths may expand to identical code. Running the cursor selects
the actual path.

`wholeTrace` merges all windows into one trace at the final horizons.
`allCalls` bounds the total number of callbacks by twice the single
[window allowance](#bounding-the-number-of-provider-calls). An empty
schedule leaves the initial checkpoint intact, with no events or
reports. An unchanged window still contributes one report.

The [extraction test](tests/resumption/coherence.rs) compares the
constructed reports with a prepared Rust run and the concatenated log
with a one-shot run on emitted instructions. Text and graph replay
reject a limit one below the observed callback count and removal of
the unchanged window. Removing that window preserves both the complete
event stream and the final state.

### Checking absolute session updates

[`advanceSession`](examples/session_step.no) takes old and requested
absolute limits, a saved cursor and the first unread pulse. A successful
step grants just the difference between the two command limits. It
returns the ordered callback log, the new offset and the cursor. The
reference driver uses a finite bound computed with the pure provider
functions. After reaching a fixed point, any extra iterations leave
the receipt unchanged.

The [session law](examples/session_law.no) compares every update with
fresh execution for an arbitrary fixed provider. `startCurrent` reaches
the first request from a source expression and its suffix at zero
horizons. This accounts for silent instructions before the first pause.
`advanceCurrent` classifies each request and supplies one of two results.

- Any decrease returns the old limits, cursor and offset, with an empty
  log. `rejects` gives this identity independently of prior execution.
- For a legal update, appending its callbacks to the earlier log gives
  the exact fresh trace at the requested limits, including repeated
  addresses. The result restores the invariant for the next request.
  At unchanged limits `unchanged` preserves the entire deferred path
  and emits no callbacks.

### Recovering a session from a borrowed pause

[cursor_frames](examples/cursor_frames.no) starts at the borrowed slice
after an emitted instruction. [`Instructions::visit_parents`](runtime/src/expr.rs)
reports the outstanding additions from outermost to innermost. For a
left child, the right operand still runs before its addition. For a right
child only the addition remains. Folding in that order puts the innermost
work first. The visitor borrows each pending operand without expanding it.
Before the first expression instruction it returns `None`.

`frameOK` identifies the expanded path with the remaining program.
`stepFrames` descends into a pending right operand, pops an addition
or takes an instruction from the slice. `stepOK` proves that putting
the next instruction back in front of the resulting code recovers the
whole remainder. `stepSize` accounts for exactly one instruction on
success and zero at exhaustion. A load already held by the session is
outside that count.

[session_boundary](examples/session_boundary.no) takes a reason, stack,
history and the fields carried by that reason. `advanceBoundary` needs
neither a logical cursor nor a proposed offset. A blocked load keeps its
address separate from the parent chain and starts at the old read limit.
A waiting caller has a positive command balance and starts at the old
reply limit. A caller out of commands starts at pulse zero even after a
grant. `fundOK` checks the restored receipt with any added allowance.
A segment blocked on a load has already spent its command.

`recoverOK` connects the cursor to the checkpoint read back from the
iterator. Given the previous fresh-run invariant and nondecreasing
limits, `nextObserved` needs just the local log and the two boundaries.
The local check compares the entire deferred receipt. The boundary
itself supplies the stopping and reopening laws. `advanceObserved`
applies the absolute update law to arbitrary requests. A fresh-run
invariant alone identifies only the expanded checkpoint, so it cannot
distinguish two parent chains with identical code.

[Text and graph replay](tests/resumption/attempts.rs) compare actual
iterator steps and borrowed pauses with these laws. The tests reject
swapped parents, an equivalent flat slice, a lost load and the first
history at a second visit to the same address. Another run spends its
last command, blocks after a push and finishes without another command.
The visitor and replay add no work to ordinary session advances.

The [independent Rust model](tests/resumption/fresh.rs) recursively
evaluates small expressions from the beginning at each legal update.
It reconstructs the pending operands on a blocked read and checks the
borrowed operand and tail pointers in both traversal orders, stack,
history, remaining length, command budget and offset. It compares the
full call sequence with both the provider's own record and the session
observer. The optional sweep checks every ordered
pair of requests with all three horizons in `0..=3` across 24 fixtures.

```sh
cargo test --release --locked --test resumption fresh::all_horizon_pairs -- --ignored
```

These concrete comparisons exercise the Rust implementation. The
general proof covers the checked No transition with fixed providers.
It assumes a faithful observation of the native pause and natural
values for all words.

### Checking native probe logs

`advance_observed` runs the same transition and reports each provider
call through a borrowed event. The [replay harness](tests/resumption.rs)
records the pulse and cursor for every command request, including the
actual reply. A read test records the pulse, successful history,
address and availability. A successful test also records the value fetch.
Only observers that need an owned record have to copy these data.

[probe_trace](examples/probe_trace.no) checks an advance with `traceAt`.
The checkpoint stays linear. The log is reusable evidence, so the proof
can inspect its length and the final checkpoint separately.
Starting from the preceding checkpoint, `openWindow` restores the read
or reply offset and adds the new command budget. A fresh request starts
at zero. Each `probe` takes one pulse. It uses `issuedAt` or `issueLoad`
with silent continuations so that the existing machine runs local
instructions up to the next request. The checker compares the complete
record after as many pulses as the log claims, then checks that one more
step would leave it unchanged. Omitting a silent pulse can preserve the
checkpoint and yield a valid shorter prefix. The stopping check rejects
it. Reopening the reported checkpoint at the new horizons with zero
extra commands must also recover the reported unread offset.

Given one previous checkpoint, fixed providers and bounds,
`traceUnique` proves equality of any two accepted logs, offsets and
checkpoints. Even if the proposed pulse counts differ, both iterations
give the same result at their sum.

[probe_window](examples/probe_window.no) derives agreement with
`retryWindow` from the log. The function `finish` scans the unread
interval for the pending request, then uses both full timelines for the
continuation. `singlePulse` proves that taking one pulse preserves this
result. Silence shortens the interval by one. A conclusive response
starts a fresh request, even if the same cursor is visited again.

By induction, `finishRun` preserves the result over the entire log.
Finishing the initial sample gives `retryWindow`. Finishing the reopened
terminal sample gives its saved checkpoint. Combining these two laws
gives `traceWindow` for any previous checkpoint. Given its `beginAt`
equality, `traceBounds` uses `scanBounds` to recover that equality at
the new bounds.

### Sharing read histories across advances

The session owns one address vector. Every availability test receives
the whole current slice. The replay observer records its length.
A value fetch appends its address to the vector. Each old slice is
therefore a prefix of the final vector, even if the vector was reallocated.
The No input gives each prefix a shared name. Recording a test takes
constant space for the history reference and requires no prefix scan.

[probe_history](examples/probe_history.no) proves a corresponding law for
accepted logs. The `traceOrder` induction rule tracks the current history
and the next read pulse. A failed test advances the pulse by one at the
same history. A successful test records the corresponding fetch, appends
its address and resets the read pulse to zero. Thus the pairs of history
length and pulse number increase strictly across read tests. The
`traceHistory` theorem erases every embedded history and recovers the
exact log from the initial history and the preceding fetches.

The generator, availability function and value environment must stay
fixed. A Rust client can use interior mutability to give a different
response on the next visit to the same key. The observer retains those
calls too. The [differential tests](tests/resumption/callbacks.rs) compare
them with independently copied slices. Replay against the original
provider rejects a changed command or a changed value.

[probe_grow](examples/probe_grow.no) lifts a pulse to a larger window.
[probe_partition](examples/probe_partition.no) proves that concatenating
two accepted logs yields the same ordered callbacks, checkpoint and
unread offset as one direct advance. Reply and read horizons can increase
independently and the extra command allowances add. The Rust test
compares a direct run to a split run interrupted at both a caller and a
load. It also inserts an unchanged window before a fresh command.

### Bounding the number of provider calls

[probe_total](examples/probe_total.no) constructs a finite accepted log
for every checkpoint and every increase of the horizons. The witness
from `traceTotal` includes the offset, checkpoint, log, and a proof
that its pulse count fits [`windowCost`](examples/probe_cost.no).

The bound uses the code and command generator. Only a pending request
pays for the unread interval. A fresh caller pays up to the full reply
horizon. If its first answer issues a segment, each load in that segment
pays up to the full read horizon. The calculation continues at the
segment's successor with one fewer command. It terminates even when the
successor is the current cursor. It needs neither the log nor a bound
on the length of an arbitrary segment.

By uniqueness, `traceBound` applies the same bound to the measured
pulse count of **any** accepted log. A successful read test also calls
the value provider. `fetchBound` bounds the number of value fetches by
the pulse count. The `splitCount` law counts every log entry exactly
once, so `callbackBound` gives twice the pulse allowance as an upper
bound on the total number of callbacks.

Run `cargo test --release --test resumption` to check these observations.
The constructed witness reproduces the exact Rust log after an
interrupted load and a return to the same cursor. Both text and graph
replay reject altered histories, replies, offsets, probe order and
fetch values with the final checkpoint held fixed. They also reject a
zero allowance for a real one-pulse log with every entry unchanged.

The log and cost calculations check at the default budget. The larger
proof checks include their imports.

```
no --steps 1500000 examples/shared_count.no
no --steps 1800000 examples/cursor_count.no
no --steps 1800000 examples/cursor_frames.no
no --steps 1500000 examples/cursor_window.no
no --steps 1700000 examples/cursor_lift.no
no --steps 5000000 examples/cursor_schedule.no
no --steps 1500000 examples/session_step.no
no --steps 5500000 examples/session_law.no
no --steps 6500000 examples/session_boundary.no
no --steps 1600000 examples/probe_window.no
no --steps 1600000 examples/probe_history.no
no --steps 2400000 examples/probe_total.no
no --steps 2800000 examples/probe_grow.no
no --steps 3200000 examples/probe_partition.no
```

### Quotients for interrupted execution

The [partial compiler](examples/compiler.no) has two observational
relations. `readsAt` compares direct evaluations on every initial state,
environment, pulse schedule and read horizon. `streams` compares blocks
under every finite caller observation, including arbitrary suffixes,
cursors and command budgets. Both compare the stack and read history
even when a load is waiting.

`preservesAt` transports equal direct evaluations through the suffix
and caller using `streamOK`. Conversely, `reflectsAt` chooses `halt`
and a single request that stops immediately. This recovers the whole
direct observation. The [constant folding test](tests/lf.py) checks
both directions for the replacement of `3 + 4` by `7`.

`sourceAt` and `targetAt` quotient expressions and blocks by these
relations. `compileAt` lifts the compiler and `inspectTarget` lifts
the stream observer. The resulting `checkedAt` theorem states

```
inspectTarget a emit send rho time d p k u (compileAt (classAt e))
  = sourceStream a emit send rho time d p e k u
```

One pulse that answers every request and a single immediate stop recover
the terminal state by `sessionReady`. Hence `forgetTarget` and
`forgetSource` map to the original quotients. On every representative,
`forgetOK` proves that forgetting before or after compilation gives the
same final-state class.

For a counterexample in the other direction, start with an empty stack
and history. Let address 3 hold 23. At completion both `0 + var 3` and
`var 3` leave 23 on the stack and record the read of 3. Before the first
pulse, the former is waiting with a zero on the stack and the latter is
waiting with an empty stack. The [replay check](tests/explicit.py)
rejects the old observation proof after that rewrite.

`differentSources` separates the interrupted classes at **every** address.
For the universal terminal equality, `oldZero` takes the arithmetic law
`add 0 n = n` as an explicit premise. It is immediate on closed numerals.
The kernel does not reduce addition on an unknown natural.

## Remaining work

- Extend [checked counter transport](formal/ChuCounter.lean) beyond
  arithmetic index maps. Relate LF proofs of coherence to the semantic
  cut equations for arbitrary checked terms.
- Prove that every Rust advance produces an
  [accepted log](#checking-native-probe-logs). The No law covers every
  accepted log. Relating Rust's mutable state, slice lifetimes and
  iterator order to that law remains open. The native session uses
  an interpreter. A JIT remains future work.
- Arithmetize certificate checking for a general STARK backend. The current
  [backends](PROOFS.md) cover bounded natural arithmetic, arrow and additive
  inhabitation and ordered short synthesis.
  The [checked specifications](formal/README.md) cover individual algebraic
  and replay properties. A refinement proof for the implementation remains open.
