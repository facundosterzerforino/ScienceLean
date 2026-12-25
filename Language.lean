import Network
namespace ScienceLean.Language
open ScienceLean.Network

structure Q where
  n : Int
  u : String

def units := ["V", "A", "s", "W", "J", "m", "m/s", "N", "kg", "m/s²", "individuals"]

def products := [("V", "A", "W"), ("W", "s", "J"), ("m/s", "s", "m"),
  ("N", "m", "J"), ("kg", "m/s²", "N"), ("m/s²", "s", "m/s")]

def quantity (x u : String) : Except String Q := do
  unless units.contains u do throw s!"unknown unit: {u}"
  let some n := x.toInt? | throw s!"expected integer: {x}"
  return ⟨n,u⟩

def combineQ (op : String) (a b : Q) : Except String Q := do
  if op == "*" then
    for (x,y,z) in products do
      if (a.u == x && b.u == y) || (a.u == y && b.u == x) then
        return ⟨a.n*b.n,z⟩
  if a.u == b.u then
    if op == "+" then return ⟨a.n+b.n,a.u⟩
    if op == "-" then return ⟨a.n-b.n,a.u⟩
  throw s!"unsupported: {a.u} {op} {b.u}"

def formula (name a op b : String) : Formula Q := ⟨name,[a,b],fun
  | [x,y] => combineQ op x y
  | _ => .error "binary operation required"⟩

def tokens (s : String) := (s.trim.splitOn " ").filter (· != "")

def run (text : String) : Except String (List String) := do
  let header :: rows := (text.splitOn "\n").map tokens | throw "empty"
  let ["science",_,"where"] := header | throw "expected science NAME where"
  let mut extras : List (String × String × Q × Int) := []
  let mut xs := []
  let mut fs := []
  let mut obs : List (String × Q × Int) := []
  for row in rows do
    match row with
    | [] => pure ()
    | ["input",k,":=",x,u] => xs := (k, ← quantity x u) :: xs
    | ["derive",k,":=",a,op,b] => fs := formula k a op b :: fs
    | ["observe",k,":=",x,u,"±",d,w] =>
      let q ← quantity x u
      let t ← quantity d w
      if t.n < 0 || u != w then throw "invalid tolerance"
      obs := (k,q,t.n) :: obs
    | [kind,k,":=",x,u,mark,d,w] =>
      let q ← quantity x u
      let t ← quantity d w
      unless (kind == "seek" && mark == "±" && t.n >= 0 ||
              kind == "normal" && mark == "sigma" && t.n > 0) && u == w do
        throw "invalid search or sigma"
      extras := (kind,k,q,t.n) :: extras
    | _ => throw s!"invalid declaration: {row}"
  if xs.isEmpty then throw "no inputs"
  let g ← build xs.reverse fs.reverse
  let mut report := []
  for k in g.steps do
    let some q := lookup g k | throw "missing value"
    report := s!"{k} = {q.n} {q.u}" :: report
  for (k,q,t) in obs.reverse do
    let some v := lookup g k | throw s!"unknown target: {k}"
    if v.u != q.u then throw "observation unit mismatch"
    let status := if q.n-t <= v.n && v.n <= q.n+t then "within" else "outside"
    report := s!"{k}: {status}" :: report
  for k in g.steps ++ g.inputs do
    let readings := obs.filter (fun o => o.1 == k)
    if readings.any (fun (_,a,t) => readings.any (fun (_,b,d) => a.n+t < b.n-d)) then
      report := s!"{k}: disjoint observations" :: report
  for (kind,k,q,t) in extras.reverse do
    if kind == "normal" then
      let some v := lookup g k | throw "unknown normal target"
      if v.u != q.u then throw "sigma unit mismatch"
      let status := if q.n-2*t <= v.n && v.n <= q.n+2*t then "within" else "outside"
      report := s!"{k}: {status} 2 sigma" :: report
    else
      if (lookup g k).isSome then throw "seek requires a new name"
      let mut found := false
      for (a,x) in xs do
        for (b,y) in xs do
          if a < b then
            let .ok v := combineQ "*" x y | continue
            if v.u == q.u && q.n-t <= v.n && v.n <= q.n+t then
              found := true
              report := s!"candidate only: {k} := {a} * {b} ({v.n} {v.u})" :: report
      unless found do report := s!"{k}: no matching product" :: report
  return report.reverse

def review (paper draft : String) : Except String (List String) := do
  let head :: rows := draft.trim.splitOn "\n" | throw "empty draft"
  let mut lines := [head]
  for row in rows do
    let [decl,quote] := row.trim.splitOn " | " | throw "missing quote"
    if quote.trim.isEmpty || (paper.splitOn quote).length < 2 then throw "quote not found"
    lines := decl :: lines
  let data ← run (String.intercalate "\n" lines.reverse)
  return "DRAFT: check meaning and assumptions manually" :: data

end ScienceLean.Language
