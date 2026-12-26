import Utf8
import RevisionText

/- Literate No, following Haskell 98 §9.6. Only the caller designates a
   source path. All line breaks stay in place, including the CR of a
   CRLF pair. Masking occupies one ASCII space per prose byte. -/
namespace No.Literate

private inductive State where
  | blank
  | prose
  | bird
  | block (opened : Nat)

private inductive Action where
  | mask
  | bird
  | copy

private def classify (state : State) (n : Nat) (line : List Char) : Except String (State × Action) :=
  if "\\begin{code}".data.isPrefixOf line then
    match state with
    | .block _ => .error s!"line {n}: nested code block"
    | _ => .ok (.block n,.mask)
  else if "\\end{code}".data.isPrefixOf line then
    match state with
    | .block _ => .ok (.blank,.mask)
    | _ => .error s!"line {n}: unmatched end of code block"
  else match state, line with
    | .block _, _ => .ok (state,.copy)
    | .prose, '>'::_ => .error s!"line {n}: expected a blank line before Bird code"
    | _, '>'::_ => .ok (.bird,.bird)
    | _, _ =>
      if line.all TapeRevision.RecordText.space then .ok (.blank,.mask)
      else match state with
        | .bird => .error s!"line {n}: expected a blank line after Bird code"
        | _ => .ok (.prose,.mask)

private def render : Action → List Char → List Char
  | .mask, line => line.flatMap fun c => if c = '\r' then ['\r'] else List.replicate c.utf8Size ' '
  | .bird, '>'::cs => ' '::cs
  | _, line => line

private def body (c : Char) := c != '\n'

private def scan (cs : List Char) (n : Nat) (state : State) (out : String) :
    Except String String :=
  let line := cs.takeWhile body
  match classify state n line with
  | .error e => .error e
  | .ok (next,action) =>
    let acc := out ++ String.mk (render action line)
    match _break : cs.dropWhile body with
    | [] =>
      match next with
      | .block opened => .error s!"line {opened}: unclosed code block"
      | _ => .ok acc
    | lf::rest => scan rest (n+1) next (acc.push lf)
termination_by cs.length
decreasing_by
  have tail := (List.dropWhile_sublist (l:=cs) body).length_le
  rw [_break,List.length_cons] at tail
  exact tail

def unlit (text : String) := scan text.data 1 .blank ""

def source (path text : String) : Except String String :=
  if path.endsWith ".lno" then unlit text else .ok text

def bytes (path : String) (input : ByteArray) : Except String ByteArray :=
  if path.endsWith ".lno" then
    match String.fromUTF8? input with
    | some text =>
      if text.utf8ByteSize = input.size then (unlit text).map String.toUTF8
      else .error "invalid UTF-8 source"
    | none => .error "invalid UTF-8 source"
  else .ok input

theorem bytes_utf8 (path text : String) :
    bytes path text.toUTF8 = (source path text).map String.toUTF8 := by
  simp only [bytes,source,Utf8.roundtrip,String.size_toUTF8,if_true]
  split <;> rfl

private abbrev size := String.utf8ByteSize.go

private theorem size_cons (c : Char) (cs : List Char) : size (c :: cs) = size cs + c.utf8Size := rfl

private theorem append_size (xs ys : List Char) :
    size (xs ++ ys) = size xs + size ys := by
  induction xs with
  | nil => simp [size,String.utf8ByteSize.go]
  | cons c cs ih =>
    rw [List.cons_append,size_cons,size_cons,ih]
    omega

private theorem spaces (k : Nat) : size (List.replicate k ' ') = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,size_cons,ih]
    rfl

private theorem rendered (action : Action) (cs : List Char) :
    size (render action cs) = size cs := by
  cases action with
  | copy => rfl
  | bird =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      by_cases h : c = '>'
      · subst c; rfl
      · simp [render,h]
  | mask =>
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [render] at *
      rw [List.flatMap_cons,append_size,ih]
      simp only [size_cons]
      split
      · subst c
        exact Nat.add_comm ..
      · rw [spaces,Nat.add_comm]

private theorem scan_size {cs : List Char} {n : Nat} {state : State} {out code : String}
    (hit : scan cs n state out = .ok code) :
    code.utf8ByteSize = out.utf8ByteSize + size cs := by
  induction cs,n,state,out using scan.induct with
  | case1 _ _ _ _ _ _ failed => rw [scan,failed] at hit; contradiction
  | case2 _ _ _ _ _ _ last _ openBlock =>
    rw [scan,openBlock,last] at hit
    contradiction
  | case3 cs n s out line next action flag stop closed =>
    have all : line = cs := by
      simpa [stop] using (List.takeWhile_append_dropWhile (l:=cs) (p:=body))
    have emitted : out ++ String.mk (render action line) = code := by
      rw [scan,flag,stop] at hit
      cases next <;> first | exact Except.ok.inj hit | exact (closed _ rfl).elim
    rw [←emitted]
    change size (out.data ++ render action line) = size out.data + size cs
    rw [append_size,rendered,all]
  | case4 cs n s out line next action flag acc lf tail stop ih =>
    rw [scan,flag,stop] at hit
    have total := congrArg size (List.takeWhile_append_dropWhile (l:=cs) (p:=body))
    rw [append_size,stop,size_cons] at total
    rw [ih hit]
    change size ((out.data ++ render action (cs.takeWhile body)) ++ [lf]) + size tail =
      size out.data + size cs
    rw [append_size,append_size,rendered]
    have single : size [lf] = lf.utf8Size := Nat.zero_add _
    omega

theorem unlit_size {text code : String} (h : unlit text = .ok code) :
    code.utf8ByteSize = text.utf8ByteSize :=
  (scan_size h).trans (Nat.zero_add _)

theorem source_size {path input code : String} (h : source path input = .ok code) :
    code.utf8ByteSize = input.utf8ByteSize := by
  unfold source at h
  split at h
  · exact unlit_size h
  · cases h; rfl

theorem bytes_size {path : String} {input code : ByteArray} (h : bytes path input = .ok code) :
    code.size = input.size := by
  unfold bytes at h
  split at h
  · split at h
    · rename_i text _
      split at h
      · rename_i exactSize
        cases found : unlit text with
        | error => rw [found] at h; cases h
        | ok s =>
          rw [found] at h
          cases h
          rw [String.size_toUTF8,unlit_size found,exactSize]
      · cases h
    · cases h
  · cases h; rfl

-- A nonbreaking space is blank. A tab after a Bird marker is code.
#guard (unlit "π\r\n\u00a0\r\n>\tx\r\n>λ").toOption == some "  \r\n  \r\n \tx\r\n λ"
#guard (unlit " >x\n\n>x\n>").toOption == some "   \n\n x\n "
#guard (unlit "A\n\\begin{code}%\n>t\n\\end{code}!\nB").toOption ==
  some " \n             \n>t\n           \n "
#guard ["a\n>b",">b\na","a\n>",">\na","\\begin{code}","\\end{code}",
  "\\begin{code}\n\\begin{code}\n\\end{code}"].all fun s => (unlit s).toOption.isNone
#guard (source "file.lno" ">λ").toOption == some " λ"
#guard (source "file.lno.no" ">λ").toOption == some ">λ"

#print axioms source_size
#print axioms bytes_utf8
#print axioms bytes_size
end No.Literate
