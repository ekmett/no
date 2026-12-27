# No language server

Configure the client for language ID `no`, file patterns `*.no` and `*.lno`, command
`no` and arguments `["--lsp"]`. Both builds serve the same stdio protocol.
The server uses the editor's text for open documents and can read imported
siblings from disk for local files. Exit using the LSP shutdown request
and exit notification.

For example, a Neovim client with the built-in LSP client can start No
on the current buffer with the following Lua configuration.

```lua
vim.filetype.add({ extension = { no = "no", lno = "no" } })
vim.api.nvim_create_autocmd("FileType", {
  pattern = "no",
  callback = function()
    vim.lsp.start({
      name = "no",
      cmd = { "no", "--lsp" },
      root_dir = vim.fn.getcwd(),
    })
  end,
})
```

## Literate buffers

In a `.lno` buffer, put `>` in the first column of each Bird code line.
It counts as one space for layout. Separate Bird code from prose with
a blank line. Alternatively, put ordinary No code between
`\begin{code}` and `\end{code}` lines starting in column one.

Diagnostics and navigation use the original UTF-16 positions. The
server offers completion only in code, including immediately after
a Bird marker. Formatting, renames and checked edits preserve prose,
markers and LaTeX delimiters, even across a multiline signature.

## Working across modules

Open the entry file. For a local `file:` URI, `%import lib` looks for
`lib.no` and `lib.lno` beside the importing file. You can leave imported
files closed. The server follows transitive imports the same way and
does no workspace scan. Non-file buffers and remote URIs use only
documents supplied by the editor. Use **Go to Definition** on `lib` in
`%import lib` or `%open lib` to jump to the start of the selected file.

The server uses unsaved edits from an open buffer in place of its
disk contents. Closing the buffer restores the disk version if another
open document still imports it. Having both `lib.no` and `lib.lno` is
ambiguous even if only one is open. Remove or rename the extra file
and close any buffer still using its old name.

Saving an open local document or receiving a watched-file notification
for a closed sibling refreshes imports. The server also checks for
changes on the next editor request or edit, including creation of a
missing file or the alternative extension. It does no background
polling. For diagnostics while the editor is idle, the client must
send a notification. Saving the entry file forces a refresh even if
file timestamps did not change.

Navigation, references, workspace symbols and rename cover open
documents and their loaded dependencies. For a closed file, the server
can reuse navigation data from the import check. It checks the file
independently when you open it or request a checked edit.

A multi-file rename rechecks the proposed edits and all affected
importers, including indirect ones, to preserve local shadowing.
The server returns edits for the client to apply and never writes to disk.

## Inferred parameters

Hover over a declaration or its uses to see the implicit parameters
inferred from free uppercase names. Hover over a parameter to see its
type and grade. Its first occurrence serves as the definition site for
references, highlighting and rename. The action **Make inferred parameters
explicit** inserts the corresponding products and any outer lambdas.
Formatting preserves the choice of implicit or explicit syntax.

For example, consider this definition.

```
%class action a where
  step : a ⊸ a

twice : [action A]. A ⊸ A
twice x = step (step x)
```

Hovering over `twice` shows `twice : {0 A : type}. [action A]. A ⊸ A`.
Making the inferred parameter explicit changes the equation to
`twice A x = step (step x)`. The class evidence stays anonymous. You
can navigate to `action` and `step` and rename their written uses.
Several classes can share a group, as in
`{0 a : type}, [action a, show a]. a ⊸ nat`. A term such as
`[step x, step x]` still denotes a list when `%use lists` is in scope.

In typed braces, `{d : T}` binds an unrestricted parameter. Writing
`{w d : T}` binds two unrestricted parameters named `w` and `d`.
Use `{0 d : T}` for an erased parameter and `{1 d : T}` for a linear one.

The server accepts both `-o` and `⊸` for a linear arrow. Hovers and
generated signatures use `⊸`. Formatting preserves the spelling you wrote.
The optional `Π` and `λ` prefixes are separate keywords even when they
touch a name. In `relay : Πx : A. A = λx => x`, renaming the argument
of the lambda leaves the product binder alone.

## Checked edits

Try [transpose](examples/transpose.no). Request a code action on
`%synth transpose` to replace the command with a definition. The server
elaborates the printed term again in the context preceding the command.
Later declarations can constrain the choice. In this example the
definition offered for `pick` uses `y`. Change both occurrences of `y`
in `needs` to `x` and the offered definition changes with the law.

```
%use foundation
a : type
x : a
y : a
%synth pick : a
needs : eq a pick y = refl a y
```

The editor checks later declarations and parses queries. It leaves
query execution to the CLI, so a query can lead the CLI to choose a
different definition.

Alternatively, put the following in a new buffer.

```
alpha : type
identity : alpha ⊸ alpha = _
```

The underscore here marks an unfinished definition. A quick fix there
asks bounded term search to fill the entire body. The generated edit
replaces just the underscore with `x => x`. The checker requires a term
before it can accept the definition. An unresolved goal has no quick fix.

A quick fix can insert a qualified method such as `methods::start`.
It follows the same [import and opening rules](LF.md#type-classes) as `%synth`.

A hole may also sit under binders or in an application. For example,

```
sum : nat ⊸ nat ⊸ nat = x y => add x _
both : nat ⊸ nat & nat = x => <x, _>
```

The first edit proposes `y`. The other branch in `both` uses `x`, so the
second edit proposes `x`. The server measures each local variable's
demand with the hole using it zero times and once. This determines which
resources the replacement must use. It searches in that local context
and checks the entire edited declaration again.

For several holes in a single typed definition, request the quick fix at
the first underscore. The server proposes all replacements together.

```
plus : nat ⊸ nat ⊸ nat = x y => add _ _
both : nat ⊸ nat & nat = x => <_, _>
```

Here the two arguments of `add` must be different and each alternative
in the pair must use `x`. The server tracks the maximum usage on a path
while holes remain, then requires exact agreement between alternatives.
Each replacement can also refine the expected types of subsequent holes.
All holes in the declaration share one [search path](LF.md#addressing-synthesis-choices).
If a later hole fails, the search can try another earlier replacement
within the remaining step budget. The server checks the combined term
and reparses the proposed text before returning the edits. Each hole
needs a checkable position. Missing suggestions are inconclusive.

## Protocol coverage

- Initialization, shutdown, exit and UTF-8 JSON-RPC framing over stdio.
- Open, incremental or full text changes, save and close. Changes within
  a batch use consecutive UTF-16 coordinates. A stale document version
  is ignored. Diagnostics include the version for open documents.
- `textDocument/didSave` and `workspace/didChangeWatchedFiles` trigger
  refreshes. The server does not register directory watchers. It uses
  `didOpen` and `didChange` for editor text, ignoring optional save text.
- Hover, completion, definition, references, document highlights, folding,
  document symbols and workspace symbol search.
- Rename preparation and rename. The server parses the proposed result
  and compares binding identities to guard against accidental capture.
- Full and range semantic tokens, whole-document and range formatting.
  Formatting adjusts spaces between tokens and checks that tokenization
  is unchanged. It preserves comments, line breaks and indentation.
- Code actions for contextual holes, `%synth` and `%find`. Versioned edits
  are used when the client advertises `documentChanges`. A rename uses
  `null` for the version of a closed file. Other clients receive a
  `changes` map.

### Progress and cancellation

For code actions, rename and workspace symbol search, supply a string or
integer `workDoneToken` in the request parameters. The server sends
`$/progress` with that token, first `begin` and then `end`, before the
request's single final response. Cancel with `$/cancelRequest` and the
**request ID** in `params.id`. A cancellation received before completion
yields `RequestCancelled` (`-32800`). Cancellation after completion is ignored.

The input reader can accept edits during a check. An accepted edit or
refresh notification invalidates outstanding workspace-dependent
requests, which return `ContentModified` (`-32801`). Retry against the
new workspace. A stale version or invalid edit leaves in-flight work
unchanged. Checking stops cooperatively at declaration or kernel step
boundaries. Superseded analyses publish no results. Every
accepted edit still contributes to subsequent UTF-16 positions, including
when several changes arrive before the first check completes.

### Incremental checking

The server lexes the buffer and reuses complete declarations whose
inputs are unchanged. Each boundary records the LF arena, available
synthesis constants, number pool and remaining step budget. A change to
the syntax after a `%synth` or `%find` can affect every earlier choice.
The server reopens the first such request and retains the unchanged
declarations before it. A whitespace or comment edit that preserves
the syntax can reuse the whole checked entry. The server rebuilds name
links and UTF-16 ranges for the current text.

An edited workspace should give the same answers as a fresh check of
the open documents and their current disk dependencies. The server
tracks both candidate paths for each import, including transitive
imports and missing files. A change to a private dependency can
affect checking even if its exported names and types stay the same.
Moving a definition updates navigation through its source file. If an
import failed, moving its declarations also refreshes diagnostic line
numbers.

When an import changes, the server resolves the current sources again
and discards local declarations. It can still reuse the [unchanged
module prefix](LF.md#revising-imports) in dependency order. It restores
the current opened objects and remaining checking budget, and attaches
the new request's cancellation token. A cancelled check cannot replace
the published revision. Only the editor uses its speculative snapshots.

The same boundaries serve a range of [checked edits](#checked-edits).
A request gets a private copy of the signature through the last boundary
it needs. It visits candidates in reverse order, rewinding to the start of
each declaration, and returns the edits in source order. Each candidate
sees the original imports, available synthesis constants, reserved rule
names and remaining fuel at its own site. Neither a rejected candidate
nor an accepted one changes what another can use. Editing a constructor
checks its entire data block. Filling a hole checks the proposed text
again at the same boundary.

If no exact boundary is available the server checks the edited prefix
from source. Cancellation discards the request's trials. Renaming still
checks all affected documents together. Editor trials cannot supply
a signature to [standalone proof replay](LF.md#replaying-one-statement-repeatedly).

The [range benchmark](tests/bench/bench_previews.rs) compares both paths
on one snapshot and requires byte-identical replies. On an i9-12900K with
Rust 1.91.0, 128 parameter rewrites after 500 definitions took 99.8 ms
from source and 0.52 ms from the checked prefix. A single rewrite before
5,000 later definitions took 80 and 41 µs respectively. These are medians
of nine alternating trials, excluding initial analysis and transport.

```sh
cargo test --release --locked -p no --bin no --features bench preview_cost -- --ignored --nocapture
```

After a declaration fails the server rolls back its state and scans for
the next declaration boundary. Independent definitions still support
navigation. Diagnostics omit unknown names caused by rejected declarations.
The editor records at most 64 errors per buffer, and stops on a lexer error
or exhausted checking budget. Only declarations before the first error
are reused on the next edit. Search clauses are parsed but relational
queries are left to the CLI. Use trusted source, particularly for large
arithmetic and search.

The [protocol tests](tests/lsp.py) use a subprocess with a private working
directory, exercise both raw and escaped Unicode and apply edits returned
by the server. Run `python3 tests/lsp.py /path/to/no`.
