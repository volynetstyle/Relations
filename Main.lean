import Relations

open Relations Relations.Cases

def mark (v : Bool) : String := if v then "+" else "-"

def showLoss (x : Loss) : String := s!"({x.a},{x.b},{x.future})"

def showSet (xs : List Loss) : String :=
  if xs.isEmpty then "—" else String.intercalate " " (xs.map showLoss)

def scenarios : List (String × State) := [
  ("1. Перша зустріч", first), ("1. Через місяць", reunion),
  ("2. Змінилися почуття", changed),
  ("3. Поїздка", travel), ("3. Ввели в оману", misled),
  ("3. Попередили завчасно", warned), ("3. Відшкодування", insured),
  ("4. Самопримус", sacrifice), ("4. Вільна поступка", freeGift),
  ("5. Взаємна поступка", exchange giver), ("5. Самопримус B", exchange forced),
  ("6. Покарання", punishment), ("6. Недовіра", distrust), ("6. Страх", afraid),
  ("6. Страх і помста", mixed), ("7. Останній шанс", once), ("7. Запізно", tooLate),
  ("8. Переїзд", highStakes 1000), ("Відкликання згоди", withdrawn),
  ("Понаднормова робота", overtime), ("Позика", loan), ("Чергування", care)]

def report (label : String) (s : State) : IO Unit := do
  let v := s.answers .full
  let x := s.now.b.expect
  let done := s.joint v
  let votes := mark v.a ++ mark v.b
  let test := mark (s.answers .blind).b ++ mark (s.answers .causal).b ++ mark v.b
  IO.println s!"{label} | {votes} | {mark (s.allowed v)} | {mark done} | {test} | {showLoss (s.loss v)} | {showSet s.frontier} | {showSet (s.improvements v)}"
  if x.induced || x.covered then
    IO.println s!"   Очікування B, шкода {x.harm done}, підстава від A {mark x.induced}, обман з боку A {mark x.fault}, відшкодування {x.reimbursement done}"

def actionName : Hidden.Action → String
  | .serve => "послуга"
  | .bill => "відшкодування"
  | .wait => "очікування"

def research : IO Unit := do
  IO.println "Незмінний стан і меню. Фронти за кількістю кроків"
  for n in [1,2,3] do
    IO.println s!"n={n}  {showSet (Loss.frontier (Stationary.game.totals () n))}"
  IO.println "Невідомий перехід. Втрати за два кроки залежно від першої дії"
  for parameter in [false,true] do
    let g := Unknown.game parameter
    for a in g.menu none do
      let costs := (g.totals (g.next none a) 1).map (g.cost none a).plus
      IO.println s!"параметр={parameter}  дія={a}  {showSet (Loss.frontier costs)}"
  IO.println "Приховані стани. Однакові публічні відповіді, різні допустимі оптимуми"
  let test : Hidden.Experiment := .ask 2 fun _ => .ask 1 fun _ => .stop
  for s in [Hidden.free, Hidden.pressured, Hidden.neither, ⟨true, true, 0⟩] do
    let trace := (Hidden.observe test s).map fun (_, o) => mark o.1 ++ showLoss o.2
    let menu := Hidden.decision.menu s
    let front := Loss.frontier (Hidden.decision.totals s 1)
    let good := menu.filter fun a => front.contains (Hidden.loss a)
    IO.println s!"готовність {mark s.willing}  покриття {mark s.covered}  {trace}  {good.map actionName}"

def main (args : List String) : IO UInt32 := do
  if args == ["--research"] then
    research
    return 0
  if !args.isEmpty then
    IO.eprintln "Usage: relations [--research]"
    return 1
  IO.println "Втрати (A,B,можливість). + так, - ні. Тест B без пам'яті / без помсти / повний."
  IO.println "Ситуація | AB | допустимо | відбулося | тест B | втрати | фронт | можлива економія"
  for (label, s) in scenarios do report label s
  IO.println s!"Два раунди поступок, сума втрат {showLoss (total giver)}, добровільні {mark (voluntary giver)}"
  IO.println s!"Два раунди самопримусу, сума втрат {showLoss (total forced)}, добровільні {mark (voluntary forced)}"
  IO.println s!"Чергування, фронт за два дні {showSet (care.horizon shifts 2)}"
  IO.println s!"Тест пам'яті охоплює {memoryGrid.length} комбінацій. У {switches.length} відповідь змінилася з так на ні, у {decisive.length} з них вирішальною була помста."
  return 0
