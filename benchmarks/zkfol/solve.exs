# Run in the private working directory supplied by the Python adapter.
alias Examples.{ESudoku, EUser}
alias Zkfol.Query

defmodule Workers do
  use Zkfol

  defrel assign([], _a, _b, [])
  defrel assign([[t, _u, d] | jobs], a, b, [1 | tail]) do
    x = a + t
    x < d + 1
    assign(jobs, x, b, tail)
  end
  defrel assign([[_t, u, d] | jobs], a, b, [2 | tail]) do
    y = b + u
    y < d + 1
    assign(jobs, a, y, tail)
  end
end

defmodule Dispatch do
  alias Zkfol.{Lang.Rel, Prims}

  defp cells(xs), do: List.foldr(xs, nil, &{:cons, &1, &2})
  defp total([fee]), do: fee
  defp total(fees) do
    {l, r} = Enum.split(fees, div(length(fees), 2))
    {:add, total(l), total(r)}
  end

  # Construct the same unrolled clause as No using zkFOL's relation data.
  def input([quotes, budget, early]) when length(quotes) in [9, 15] do
    ids = 0..(length(quotes)-1)
    crew = for i <- ids, do: {:var, :"w#{i}"}
    fees = for i <- ids, do: {:var, :"c#{i}"}
    lookups = for {index, row, fee} <- Enum.zip([crew, quotes, fees]),
      do: {:call, &Prims.nth/0, [index, cells(row), fee]}
    groups = for group <- Enum.chunk_every(crew, 3, 2, :discard),
      do: {:call, &Prims.all_distinct/0, [cells(group)]}

    checks =
      if early do
        groups ++ lookups
      else
        [first | rest] = lookups
        shifts = Enum.zip(Enum.chunk_every(rest, 2), groups)
        [first | Enum.flat_map(shifts, fn {[a, b], group} -> [a, b, group] end)]
      end

    cap = {:var, :budget}
    cost = {:var, :cost}
    body = checks ++ [{:eq, cost, total(fees)}, {:call, &Prims.lte/0, [cost, cap]}]
    rel = %Rel{name: :dispatch, arity: 3, clauses: [{[cap, cells(crew), cost], body}]}
    {rel, [budget, :_, :_]}
  end
end

defmodule FirstAnswer do
  def input("sudoku17"), do: {ESudoku.solved(), [:_]}

  def input("sudoku80") do
    [grid] = ESudoku.act()
    # The query API interprets :_ only at the top level.
    partial = List.update_at(grid, 0, &List.replace_at(&1, 0, AL.Var.var("Gap")))
    {ESudoku.solved(), [partial]}
  end

  def input("sudoku81"), do: {ESudoku.solved(), ESudoku.act()}
  def input("fib12"), do: {EUser.fib(), [12, :_]}
  def input("total32"), do: {EUser.total(), [Enum.to_list(1..32), :_]}

  def input(name) do
    jobs = File.read!("jobs.json") |> Jason.decode!() |> Map.fetch!(name)
    {Workers.assign(), [jobs, 0, 0, :_]}
  end

  def measure({relation, args}) do
    start = System.monotonic_time(:nanosecond)
    {:ok, query} = Query.open(relation, args, heap: 32_000_000)
    opened = System.monotonic_time(:nanosecond)

    try do
      reply = Query.next(query)
      stop = System.monotonic_time(:nanosecond)
      result =
        case reply do
          {:ok, answer} -> %{answer: answer}
          :exhausted -> %{answer: nil}
          {:error, {reason, _}} -> %{error: reason}
        end

      Map.merge(result, %{setup_ns: opened - start, first_ns: stop - start, warm_ns: stop - opened})
    after
      :ok = Query.close(query)
    end
  end
end

System.fetch_env!("ZKFOL_ROOT")
|> Path.join("config/config.exs")
|> Config.Reader.read!(env: :test)
|> Application.put_all_env(persistent: true)

{:ok, _} = Application.ensure_all_started(:al)
:ok = Application.load(:zkfol)

[count | names] = System.argv()
metadata = %{
  zkfol: to_string(Application.spec(:zkfol, :vsn)),
  al: to_string(Application.spec(:al, :vsn)),
  elixir: System.version(),
  otp: System.otp_release(),
  schedulers: System.schedulers_online()
}

bids = File.read!("bids.json") |> Jason.decode!()
cases =
  Map.new(names, fn name ->
    input = if bids[name], do: Dispatch.input(bids[name]), else: FirstAnswer.input(name)
    control =
      if String.starts_with?(name, "overbid") do
        {rel, [cap, :_, :_]} = input
        [FirstAnswer.measure({rel, [cap + 1, :_, :_]})]
      else
        []
      end
    {name, control ++ for(_ <- 1..String.to_integer(count), do: FirstAnswer.measure(input))}
  end)

File.write!("answers.json", Jason.encode!(%{metadata: metadata, cases: cases}))
