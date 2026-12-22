import Relations.Synthesis
import Lean.Data.Json
import Lean.Elab.Deriving.FromToJson

open Lean Relations Relations.Basis

namespace Synth

structure Probe where
  name : String
  cost : List Nat
  deriving FromJson

structure World where
  name : String
  allowed : List String
  answers : Array Bool
  deriving FromJson, DecidableEq

structure Rule where
  on : List Bool
  action : String
  deriving FromJson

structure Request where
  actions : List String
  probes : Array Probe
  worlds : List World
  observed : List String
  strategy : Option (List Rule)
  deriving FromJson

def Request.check (r : Request) : Except String Unit := do
  if r.worlds.isEmpty || r.actions.isEmpty then throw "Expected worlds and actions"
  let names := r.probes.toList.map (·.name)
  for xs in [r.actions, names, r.worlds.map (·.name), r.observed] do
    if xs.any String.isEmpty || xs.eraseDups.length != xs.length then
      throw "Use nonempty, distinct names in each list"
  if !r.observed.all names.contains then throw "Unknown observed probe"
  for q in r.probes do
    if q.cost.length != 3 then throw s!"{q.name}: expected three costs"
  for w in r.worlds do
    if w.answers.size != r.probes.size then throw s!"{w.name}: expected one bit per probe"
    if !w.allowed.all r.actions.contains then throw s!"{w.name}: unknown action"
  if let some rules := r.strategy then
    if (rules.map (·.on)).eraseDups.length != rules.length then throw "Duplicate rule"
    for rule in rules do
      if rule.on.length != r.observed.length then throw "Wrong strategy signature length"
      if !r.actions.contains rule.action then throw "Unknown strategy action"

abbrev Id (r : Request) := Fin r.probes.size

def Request.problem (r : Request) : Problem World String (Id r) where
  states := r.worlds
  actions := r.actions
  ok s a := s.allowed.contains a
  read s q := s.answers[q.val]?.getD false
  price q := match r.probes[q].cost with
    | [x,y,z] => ⟨x,y,z⟩
    | _ => ⟨0,0,0⟩

def price (x : Loss) := toJson [x.a,x.b,x.future]

def Request.names (r : Request) (qs : List (Id r)) := toJson (qs.map (r.probes[·].name))

def Request.cells (r : Request) (qs : List (Id r)) : Json :=
  let g := r.problem
  toJson <| (g.cells qs).filterMap fun e => e.head?.map fun w =>
    Json.mkObj [("on", toJson (g.signature qs w)), ("support", toJson (e.map (·.name))),
      ("allowed",toJson (g.common e)), ("action",toJson (g.policy qs (g.signature qs w)))]

def Request.obstruction (r : Request) (qs pool : List (Id r)) (e : List World) : Json :=
  let g := r.problem
  let witnesses := (g.witnesses e pool).map fun q =>
    Json.mkObj [("probe",toJson r.probes[q].name), ("cost", price (g.price q)),
      ("answers",toJson (e.map (g.read · q)))]
  let members := e.map fun w => Json.mkObj [("name",toJson w.name),
    ("allowed",toJson w.allowed), ("on",toJson (g.signature qs w))]
  Json.mkObj [("worlds", toJson members), ("witnesses",toJson witnesses)]

/-- Refine until there is no conflict or no separating test. Running this
    with a whole pool is greedy. Restricting the pool to an exact solution
    explains the role of each selected test. -/
def Request.trace (r : Request) (active pool : List (Id r)) : List (Id r) × Array Json := _root_.Id.run do
  let mut steps := #[]
  let mut added := []
  let mut remaining := pool
  for _ in pool do
    let some e := r.problem.obstruction (active ++ added) | break
    let some q := (r.problem.witnesses e remaining).head? | break
    steps := steps.push (Json.mkObj [
      ("conflict",toJson (e.map (·.name))), ("add",toJson r.probes[q].name)])
    added := added ++ [q]
    remaining := remaining.erase q
  return (added, steps)

def Request.solutions (r : Request) (active pool : List (Id r)) : Json :=
  let g := r.problem
  toJson <| (g.frontier active pool).map fun add =>
    let qs := active ++ add
    Json.mkObj [("probes", r.names add), ("cost",price (g.cost add)),
      ("steps",toJson (r.trace active add).2), ("policy", r.cells qs)]

def solve (r : Request) : Except String Json := do
  r.check
  let g := r.problem
  let all := List.finRange r.probes.size
  let active := r.observed.filterMap fun name => all.find? (fun q => r.probes[q].name == name)
  let pool := all.filter fun q => !active.contains q
  let conflict := (g.obstruction active).map (r.obstruction active pool)
  let residual := (g.obstruction (active ++ pool)).map (r.obstruction (active ++ pool) [])
  let status := if conflict.isNone then "complete" else if residual.isSome then "blocked" else "refine"
  let violations := r.strategy.map fun rules =>
    r.worlds.filterMap fun w =>
      let obs := g.signature active w
      let a := (rules.find? (·.on == obs)).map (·.action)
      if a.any w.allowed.contains then none else
        some (Json.mkObj [("world",toJson w.name), ("on",toJson obs),
          ("action",toJson a), ("allowed",toJson w.allowed)])
  let extensions := r.solutions active pool
  let bases := if active.isEmpty then extensions else r.solutions [] all
  let (chosen,steps) := r.trace active pool
  let greedy := Json.mkObj [("probes",r.names chosen), ("steps",toJson steps),
    ("cost",price (g.cost chosen)), ("complete",toJson (g.complete (active ++ chosen)))]
  return Json.mkObj [("status",toJson status), ("observed",r.names active),
    ("strategyViolations",toJson violations), ("counterexample",toJson conflict),
    ("unresolved",toJson residual), ("greedy",greedy), ("extensions",extensions), ("bases",bases)]

def process (input : String) : Except String Json := do
  let j ← Json.parse input
  let run := fun (row : Json) => do
    if (row.getObjVal? "challengers").isOk then
      throw "Use gate --review to include challengers"
    if (row.getObjVal? "horizon").isOk then
      throw "Use gate for a bounded horizon"
    fromJson? row >>= solve
  match j with
  | .arr rows => return .arr (← rows.mapM run)
  | _ => run j

end Synth

def main (args : List String) : IO UInt32 := do
  if !args.isEmpty then
    IO.eprintln "Usage: synth < request.json"
    return 1
  match Synth.process (← (← IO.getStdin).readToEnd) with
  | .ok j => IO.println j.compress; return 0
  | .error msg => IO.eprintln msg; return 1
