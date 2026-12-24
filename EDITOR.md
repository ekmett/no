# Clank language server

Configure the client for language ID `clank`, file pattern `*.clank`, command
`clank` and arguments `["--lsp"]`. Both builds serve the same stdio protocol.
The process reads unsaved buffers from the editor. It never opens a URI as a
filesystem path. Exit using the LSP shutdown request and exit notification.

For example, a Neovim client with the built-in LSP client can start Clank
on the current buffer with the following Lua configuration.

```lua
vim.filetype.add({ extension = { clank = "clank" } })
vim.api.nvim_create_autocmd("FileType", {
  pattern = "clank",
  callback = function()
    vim.lsp.start({
      name = "clank",
      cmd = { "clank", "--lsp" },
      root_dir = vim.fn.getcwd(),
    })
  end,
})
```

## Checked edits

Try [transpose](examples/transpose.clank). Request a code action on
`%synth transpose` to replace the command with a definition. The server
elaborates the printed term again in the context preceding the command.

Alternatively, put the following in a new buffer.

```
A : type.
identity : A -o A = _.
```

The underscore here marks an unfinished definition. A quick fix there
asks bounded term search to fill the entire body. The generated edit
replaces just the underscore with `fn x => x`. The checker requires a term
before it can accept the definition. An unresolved goal has no quick fix.

## Protocol coverage

- Initialization, shutdown, exit and UTF-8 JSON-RPC framing over stdio.
- Open, incremental or full text changes, versioned diagnostics and close.
  Changes within a batch use consecutive UTF-16 coordinates. A stale
  document version is ignored.
- Hover, completion, definition, references, document highlights, folding,
  document symbols and workspace symbol search over open documents.
- Rename preparation and rename. The server parses the proposed result
  and compares binding identities to guard against accidental capture.
- Full and range semantic tokens, whole-document and range formatting.
  Formatting adjusts spaces between tokens and checks that tokenization
  is unchanged. It preserves comments, line breaks and indentation.
- Code actions for whole-body holes, `%synth` and `%find`. Versioned edits
  are used when the client advertises `documentChanges`.

The server analyzes the current buffer from the beginning and reports
the first error. Imports and cross-file binding are outside the current
language. Search clauses are parsed but relational queries are left to
the CLI. Use trusted source, particularly for large arithmetic and search.

The [protocol tests](tests/lsp.py) use a subprocess with a private working
directory, exercise both raw and escaped Unicode and apply edits returned
by the server. Run `python3 tests/lsp.py /path/to/clank`.
