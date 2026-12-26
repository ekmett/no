"""Graph mutations shared by the class evidence checks."""


def inline_body(graph, name):
    header, *rows, final = graph.splitlines()
    assert header == "NO-LF-1" and final.startswith("bind ")
    # The sample uses one binding. Rebuild its dependency closure in
    # canonical postorder, replacing exactly one definition by its body.
    out, seen = [], {}
    def visit(n):
        if n in seen:
            return seen[n]
        words = rows[int(n)].split()
        op = words[0]
        if op == "def" and words[1] == name:
            return visit(words[3])
        edges = {"const": [2], "def": [2, 3], "type": [], "var": [],
                 "lam": [1], "fst": [1], "snd": [1], "app": [1, 2], "pair": [1, 2],
                 "with": [1, 2], "pi": [2, 3], "arrow": [2, 3], "implicit": [2, 3]}
        for i in edges[op]:
            words[i] = visit(words[i])
        seen[n] = str(len(out))
        out.append(" ".join(words))
        return seen[n]
    kind, label, ty, body = final.split()
    binding = " ".join((kind, label, visit(ty), visit(body)))
    return "\n".join([header, *out, binding, ""])
