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

cases =
  Map.new(names, fn name ->
    input = FirstAnswer.input(name)
    {name, for(_ <- 1..String.to_integer(count), do: FirstAnswer.measure(input))}
  end)

File.write!("answers.json", Jason.encode!(%{metadata: metadata, cases: cases}))
