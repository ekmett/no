// Loaded into the search index, kept outside user signatures.
pub const SOURCE: &str = r#"
%rule eachNil  : each [] ?f.
%rule eachCons : ?f ?h -> each ?t ?f -> each [?h | ?t] ?f.
%rule mapNil   : map [] ?f [].
%rule mapCons  : ?f ?x ?y -> map ?t ?f ?r -> map [?x | ?t] ?f [?y | ?r].
%rule appNil   : append [] ?b ?b.
%rule appCons  : append ?a ?b ?c -> append [?x | ?a] ?b [?x | ?c].
%rule catNil   : concat [] [].
%rule catCons  : concat ?ls ?t -> append ?l ?t ?out -> concat [?l | ?ls] ?out.
%rule splitZ   : split 0 ?xs [] ?xs.
%rule splitS   : ?n > 0 -> split (?n - 1) ?xs ?ys ?r -> split ?n [?x | ?xs] [?x | ?ys] ?r.
%rule chunkNil : chunk ?n [] [].
%rule chunkCons : ?n > 0 -> split ?n [?x | ?xs] ?part ?r -> chunk ?n ?r ?parts ->
                 chunk ?n [?x | ?xs] [?part | ?parts].
%rule absentNil : absent ?v [].
%rule absentCons : ?v != ?h -> absent ?v ?t -> absent ?v [?h | ?t].
"#;
