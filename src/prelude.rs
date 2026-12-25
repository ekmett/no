// Loaded into the search index, kept outside user signatures.
pub const SOURCE: &str = r#"
%rule eachNil  : each [] F.
%rule eachCons : F H -> each T F -> each [H | T] F.
%rule mapNil   : map [] F [].
%rule mapCons  : F X Y -> map T F R -> map [X | T] F [Y | R].
%rule appNil   : append [] B B.
%rule appCons  : append A B C -> append [X | A] B [X | C].
%rule catNil   : concat [] [].
%rule catCons  : concat Ls T -> append L T Out -> concat [L | Ls] Out.
%rule splitZ   : split 0 Xs [] Xs.
%rule splitS   : N > 0 -> split (N - 1) Xs Ys R -> split N [X | Xs] [X | Ys] R.
%rule chunkNil : chunk N [] [].
%rule chunkCons : N > 0 -> split N [X | Xs] Part R -> chunk N R Parts ->
                 chunk N [X | Xs] [Part | Parts].
%rule absentNil : absent V [].
%rule absentCons : V != H -> absent V T -> absent V [H | T].
"#;
