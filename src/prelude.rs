// Ordinary clauses interpreted by the same solver as the user's source.
pub const SOURCE: &str = r#"
defrel each([], f)
defrel each([x | tail], f) do
    f(x)
    each(tail, f)
end
defrel map([], f, [])
defrel map([x | tail], f, [y | rest]) do
    f(x,y)
    map(tail, f, rest)
end
defrel append([], b, b)
defrel append([x | tail], b, [x | rest]) do
    append(tail, b, rest)
end
defrel concat([], [])
defrel concat([l | ls], out) do
    concat(ls, t)
    append(l, t, out)
end
defrel split(0, xs, [], xs)
defrel split(n, [x | xs], [x | ys], rest) do
    n > 0
    split(n - 1, xs, ys, rest)
end
defrel chunk(n, [], [])
defrel chunk(n, [h | t], [part | parts]) do
    n > 0
    split(n, [h | t], part, rest)
    chunk(n, rest, parts)
end
defrel absent(v, [])
defrel absent(v,[x | xs]) do
    v != x
    absent(v,xs)
end
"#;
