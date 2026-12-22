import Relations

open Relations Relations.Cases

def mark (v : Bool) : String := if v then "+" else "-"

def showLoss (x : Loss) : String := s!"({x.a},{x.b},{x.future})"

def showSet (xs : List Loss) : String :=
  if xs.isEmpty then "—" else String.intercalate " " (xs.map showLoss)

def scenarios : List (String × State) := [
  ("1. Первая встреча", first), ("1. Через месяц", reunion),
  ("2. Изменились чувства", changed),
  ("3. Поездка", travel), ("3. Ввели в заблуждение", misled),
  ("3. Предупредили заранее", warned), ("3. Возмещение", insured),
  ("4. Самопринуждение", sacrifice), ("4. Свободная уступка", freeGift),
  ("5. Ответная уступка", exchange giver), ("5. Самопринуждение B", exchange forced),
  ("6. Наказание", punishment), ("6. Недоверие", distrust), ("6. Страх", afraid),
  ("6. Страх и месть", mixed), ("7. Последний шанс", once), ("7. Слишком поздно", tooLate),
  ("8. Переезд", highStakes 1000), ("Отзыв согласия", withdrawn),
  ("Сверхурочные", overtime), ("Заём", loan), ("Дежурство", care)]

def report (label : String) (s : State) : IO Unit := do
  let v := s.answers .full
  let x := s.now.b.expect
  let done := s.joint v
  let votes := mark v.a ++ mark v.b
  let test := mark (s.answers .blind).b ++ mark (s.answers .causal).b ++ mark v.b
  IO.println s!"{label} | {votes} | {mark (s.allowed v)} | {mark done} | {test} | {showLoss (s.loss v)} | {showSet s.frontier} | {showSet (s.improvements v)}"
  if x.induced || x.covered then
    IO.println s!"   Ожидание B, ущерб {x.harm done}, основание от A {mark x.induced}, заблуждение по вине A {mark x.fault}, возмещение {x.reimbursement done}"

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

def main (args : List String) : IO Unit := do
  if args == ["--research"] then return ← research
  IO.println "Потери (A,B,возможность). + да, - нет. Тест B без памяти / без мести / полный."
  IO.println "Ситуация | AB | допустимо | состоялось | тест B | потери | фронт | возможная экономия"
  for (label, s) in scenarios do report label s
  IO.println s!"Два раунда уступок, сумма потерь {showLoss (total giver)}, добровольны {mark (voluntary giver)}"
  IO.println s!"Два раунда самопринуждения, сумма потерь {showLoss (total forced)}, добровольны {mark (voluntary forced)}"
  IO.println s!"Дежурства, фронт за два дня {showSet (care.horizon shifts 2)}"
  IO.println s!"Тест памяти, комбинаций {memoryGrid.length}, смен ответа с да на нет {switches.length}, месть определила ответ в {decisive.length} случаях."
