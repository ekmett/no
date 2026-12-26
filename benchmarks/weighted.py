"""Ordered rectangular blocks with one specified total area."""


def weighted(n, target):
    if n < 1:
        raise ValueError("at least one block is required")
    pairs = [(f"r{i}", f"w{i}") for i in range(n)]
    args = " ".join(v for pair in pairs for v in pair)
    bounds = [f"lt 7 {r} & lt 9 {w} & lt {r} 13 & lt {w} 15" for r, w in pairs]

    def sum_tree(terms):
        if len(terms) == 1:
            return terms[0]
        m = len(terms)//2
        return f"(add {sum_tree(terms[:m])} {sum_tree(terms[m:])})"

    value = sum_tree([f"(mul {r} {w})" for r, w in pairs])
    return ("cost : " + "nat -> " * (2*n+1) + f"type = {args} total => " +
            " & ".join(bounds + [f"not (ne {value} total)"]) +
            f"\n%query cost {args.upper()} {target}\n")


def rectangles(n):
    from cases import Case

    target = n * 10 * 12
    rows = {str(i) for i in range(8, 13)}
    widths = {str(i) for i in range(10, 15)}
    program, query = weighted(n, target).split("%query")

    def validate(line):
        fields = line.split(" ")
        if len(fields) != 2*n+2 or fields[0] != "cost" or fields[-1] != str(target):
            return False
        # Check the original pairs directly, independent of the LF sum tree.
        total = 0
        for r, w in zip(fields[1:-1:2], fields[2:-1:2]):
            if r not in rows or w not in widths:
                return False
            total += int(r) * int(w)
        return total == target

    return Case(program, "%query" + query, (), batch=8, validate=validate)


def cases():
    return {f"weighted{n}": rectangles(n) for n in (5, 6, 8)}
