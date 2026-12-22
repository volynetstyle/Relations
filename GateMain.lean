import Relations.Coverage
import Lean.Data.Json
import Lean.Elab.Deriving.FromToJson

open Lean Relations

namespace Protocol

structure ProbeSpec where
  name : String
  cost : List Nat
  deriving FromJson

structure Row where
  name : String
  allowed : List String
  answers : Array (Option Bool)
  deriving FromJson, DecidableEq

structure Request where
  actions : List String
  probes : Array ProbeSpec
  worlds : List Row
  horizon : Nat
  deriving FromJson

def Request.check (r : Request) : Except String Unit := do
  if r.worlds.isEmpty then throw "empty belief"
  for names in [r.actions, r.probes.toList.map (·.name), r.worlds.map (·.name)] do
    if names.any String.isEmpty || names.eraseDups.length != names.length then
      throw "names must be nonempty and unique within each list"
  for q in r.probes do
    if q.cost.length != 3 then throw s!"{q.name}: expected three costs"
  for s in r.worlds do
    if s.answers.size != r.probes.size then throw s!"{s.name}: expected one answer per probe"
    if !s.allowed.all r.actions.contains then throw s!"{s.name}: unknown action"

structure Cursor where
  row : Row
  seen : List Nat := []
  deriving DecidableEq

/-- A null answer forbids a probe. Each deterministic table column is queried
    at most once per path. Its previous result is already known on that path. -/
def Request.gate (r : Request) : Gate Cursor String (Fin r.probes.size) where
  actions := r.actions
  probes := List.finRange r.probes.size
  ok s a := s.row.allowed.contains a
  permitted s q := !s.seen.contains q.val && (s.row.answers[q.val]?.join).isSome
  step s q := { s with seen := q.val :: s.seen }
  read s q := s.row.answers[q.val]?.join.getD false
  price q := match r.probes[q].cost with
    | [a,b,c] => ⟨a,b,c⟩
    | _ => .zero

def Request.render (r : Request) (B : List Cursor) : Plan String (Fin r.probes.size) → Json
  | .blocked => Json.mkObj [("blocked", toJson true)]
  | .commit a => Json.mkObj [("commit", toJson a), ("support", toJson (B.map (·.row.name)))]
  | .probe q l t => Json.mkObj [
    ("probe", toJson r.probes[q].name),
    ("false", render r (r.gate.update B q false) l),
    ("true", render r (r.gate.update B q true) t)]

def solve (r : Request) : Except String Json := do
  r.check
  let g := r.gate
  let B : List Cursor := r.worlds.map fun row => { row }
  let plans := g.frontier B r.horizon
  let choices := plans.map fun p =>
    let c := g.cost B p
    Json.mkObj [("budget", toJson [c.a,c.b,c.future]), ("plan", r.render B p)]
  let status := if choices.isEmpty then "blocked"
    else if (g.common B).isEmpty then "observe" else "commit"
  return Json.mkObj [("status", toJson status), ("frontier", toJson choices)]

def reviewRequest (j : Json) : Except String Json := do
  let r : Request ← fromJson? j
  let challengers ← j.getObjValAs? (List Row) "challengers"
  r.check
  { r with worlds := r.worlds ++ challengers : Request }.check
  let B : List Cursor := r.worlds.map fun row => { row }
  let C : List Cursor := challengers.map fun row => { row }
  let g := r.gate
  let audit := g.review B C r.horizon
  let mut current := B
  let mut rejected := #[]
  for (s,p) in audit.rejected do
    rejected := rejected.push (Json.mkObj [
      ("witness", toJson s.row.name), ("rejected", r.render current p)])
    current := current ++ [s]
  let report := [("counterexamples", toJson rejected), ("checked", toJson (B.length + C.length))]
  match audit.plan with
  | none => return Json.mkObj (("status", toJson "blocked") :: report)
  | some p =>
    let status := match p with | .commit _ => "commit" | .probe .. => "observe" | .blocked => "blocked"
    let c := g.cost (B ++ C) p
    return Json.mkObj ([("status", toJson status), ("budget", toJson [c.a,c.b,c.future]),
      ("plan", r.render (B ++ C) p)] ++ report)

def process (input : String) (review : Bool) : Except String Json := do
  let j ← Json.parse input
  let run := fun (row : Json) => do
    if (row.getObjVal? "observed").isOk || (row.getObjVal? "strategy").isOk then
      throw "Use synth for observed probes and strategy checks"
    if review then return ← reviewRequest row
    if (row.getObjVal? "challengers").isOk then
      throw "Use gate --review to include challengers"
    fromJson? row >>= solve
  match j with
  | .arr rows => return .arr (← rows.mapM run)
  | _ => run j

end Protocol

def main (args : List String) : IO UInt32 := do
  if args != [] && args != ["--review"] then
    IO.eprintln "Usage: gate [--review]"
    return 1
  match Protocol.process (← (← IO.getStdin).readToEnd) (args == ["--review"]) with
  | .ok j => IO.println j.compress; return 0
  | .error msg => IO.eprintln msg; return 1
