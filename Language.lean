import Lean
import Network
import Statistics
import Conservation
import Bounds
import Laws
import Discovery
namespace ScienceLean.Language
open ScienceLean.Network

structure Q where
  n : Lean.Rat
  dim : List Int

-- Exponents of kg, m, s, A, individuals, K, respectively.
def units : List (String × List Int) := [
  ("1",[0,0,0,0,0,0]), ("kg",[1,0,0,0,0,0]), ("m",[0,1,0,0,0,0]),
  ("s",[0,0,1,0,0,0]), ("A",[0,0,0,1,0,0]), ("individuals",[0,0,0,0,1,0]),
  ("m²",[0,2,0,0,0,0]), ("m³",[0,3,0,0,0,0]), ("Hz",[0,0,-1,0,0,0]),
  ("m/s",[0,1,-1,0,0,0]), ("m/s²",[0,1,-2,0,0,0]), ("N",[1,1,-2,0,0,0]),
  ("J",[1,2,-2,0,0,0]), ("W",[1,2,-3,0,0,0]), ("V",[1,2,-3,-1,0,0]),
  ("Pa",[1,-1,-2,0,0,0]), ("Ω",[1,2,-3,-2,0,0]),
  ("K",[0,0,0,0,0,1]), ("J/K",[1,2,-2,0,0,-1]), ("m³/s²",[0,3,-2,0,0,0])]

def Q.u (q : Q) : String := Id.run do
  for (name,d) in units do
    if d == q.dim then return name
  let parts := (["kg","m","s","A","individuals","K"].zip q.dim).filter (·.2 != 0)
  return String.intercalate "·" (parts.map fun (k,e) => s!"{k}^{e}")

def number (x : String) : Option Lean.Rat := do
  match x.splitOn "." with
  | [n] => return Lean.mkRat (← n.toInt?) 1
  | [a,b] =>
    guard (a.toInt?.isSome && b.toNat?.isSome)
    return Lean.mkRat (← (a ++ b).toInt?) (10 ^ b.length)
  | _ => none

def quantity (x u : String) : Except String Q := do
  let some dim := units.lookup u | throw s!"unknown unit: {u}"
  let some n := number x | throw s!"expected decimal: {x}"
  return ⟨n,dim⟩

def combineQ (op : String) (a b : Q) : Except String Q := do
  if op == "*" then return ⟨a.n*b.n, List.zipWith (· + ·) a.dim b.dim⟩
  if op == "/" then
    if b.n == 0 then throw "division by zero"
    return ⟨a.n/b.n, List.zipWith (· - ·) a.dim b.dim⟩
  if a.dim == b.dim then
    if op == "+" then return ⟨a.n+b.n,a.dim⟩
    if op == "-" then return ⟨a.n-b.n,a.dim⟩
  throw s!"unsupported: {a.u} {op} {b.u}"

def formula (name a op b : String) : Formula Q := ⟨name,[a,b],fun
  | [x,y] => combineQ op x y
  | _ => .error "binary operation required"⟩

def tokens (s : String) := (s.trim.splitOn " ").filter (· != "")

/-- Scale exact rationals to common nonnegative integer ticks for the verified rule. -/
def budgetReport (g : Graph Q) (keys : List String) : Except String String := do
  let qs ← keys.mapM fun k => do
    let some x := lookup g k | throw s!"missing balance term: {k}"
    if x.n < 0 then throw "negative balance term"
    pure x
  let first :: _ := qs | throw "empty balance"
  unless qs.all (fun x => x.dim == first.dim) do throw "balance unit mismatch"
  let scale := qs.foldl (fun acc x => acc*x.n.den) 1
  let [a,i,o,b,e] := qs.map (fun x => x.n.num.natAbs * (scale / x.n.den))
    | throw "five balance terms required"
  match ScienceLib.Budget.assess a i o b e with
  | .compatible => return "compatible"
  | .missingSupply n => return s!"missing supply >= {Lean.mkRat n scale} {first.u}"
  | .missingSink n => return s!"missing sink >= {Lean.mkRat n scale} {first.u}"

def compareReport (g : Graph Q) (keys : List String) : Except String String := do
  let qs ← keys.mapM fun k => do
    let some x := lookup g k | throw s!"missing comparison term: {k}"
    return x
  let first :: _ := qs | throw "empty comparison"
  unless qs.all (fun x => x.dim == first.dim) do throw "comparison unit mismatch"
  let scale := qs.foldl (fun acc x => acc*x.n.den) 1
  let [a,r,b,s] := qs.map (fun x => x.n.num * Int.ofNat (scale / x.n.den))
    | throw "expected four comparison terms"
  match ScienceLib.Bounds.classify (a-r) (a+r) (b-s) (b+s) with
  | .invalid => throw "negative comparison radius"
  | .overlap => return "intervals overlap"
  | .below n => return s!"first below by >= {Lean.mkRat n scale} {first.u}"
  | .above n => return s!"first above by >= {Lean.mkRat n scale} {first.u}"

def lawNode (name rule : String) (args : List String) : Formula Q :=
  ⟨name,args,fun qs => do
    let (n,u) ← ScienceLib.Laws.evaluate rule (qs.map fun q => (q.n,q.u))
    let some d := units.lookup u | throw s!"unknown result unit: {u}"
    return ⟨n,d⟩⟩

private def auditReport (mode : String) (xs : List (String × Q)) (goal : String) (q : Q)
    (cap : Lean.Rat) (keys : List String) : Except String (List String) := do
  let some u := ScienceLib.Laws.roles.lookup goal | throw "unknown audit target"
  unless ScienceLib.Laws.catalog.any (·.target == goal) && q.u == u do throw "invalid target or units"
  if keys.isEmpty || keys.eraseDups != keys || keys.contains goal then throw "invalid audit inputs"
  let facts ← keys.mapM fun k => do
    let some x := xs.lookup k | throw s!"expected raw input: {k}"
    unless ScienceLib.Laws.roles.lookup k == some x.u do throw s!"invalid role or units: {k}"
    return (k,(x.n,x.u))
  let paths ← ScienceLib.Laws.search facts goal 2
  if paths.isEmpty then return [s!"{goal}: insufficient inputs"]
  if paths.any (·.value.2 != u) then throw "catalog unit mismatch"
  if mode == "diagnose" then return ScienceLib.Laws.diagnose goal u q.n cap paths
  paths.mapM fun path => do
    let (n,w) := path.value
    let verdict := if n < q.n-cap || q.n+cap < n then "conflict" else "within"
    let assumptions := String.intercalate "; " path.premises
    return s!"{goal}: {verdict} via {path.path} = {n} {w} if {assumptions}"

private structure Sweep where
  lhs : String
  rhs : String
  key : String
  start : Q
  stop : Q
  stride : Q
  bound : Option Q

private def sweepReport (g : Graph Q) (s : Sweep) : Except String String := do
  let some orig := lookup g s.key | throw "unknown sweep input"
  unless g.inputs.contains s.key && orig.dim == s.start.dim do throw "invalid sweep input or unit"
  let lo := s.start.n
  let hi := s.stop.n
  let step := s.stride.n
  if step <= 0 || hi < lo then throw "invalid sweep range"
  if lo + 1000*step <= hi then throw "sweep exceeds 1000 points"
  let mut largest : Lean.Rat := -1
  let mut best := ""
  let mut x := lo
  let mut count := 0
  for _ in [:1000] do
    if x > hi then break
    let trial ← revise g s.key {orig with n := x}
    let some a := lookup trial s.lhs | throw "unknown first model"
    let some b := lookup trial s.rhs | throw "unknown second model"
    if a.dim != b.dim then throw "incompatible model units"
    if let some err := s.bound then
      if err.dim != a.dim || err.n < 0 then throw "invalid measurement error"
      let delta := if a.n > b.n then a.n-b.n else b.n-a.n
      if delta > largest then
        largest := delta
        let band := fun (q : Q) => s!"[{q.n-err.n},{q.n+err.n}]"
        best := s!"{s.key} = {x} {orig.u}; {s.lhs} {band a} vs {s.rhs} {band b} {a.u}"
    else if a.n != b.n then
      return s!"counterexample at {s.key} = {x} {orig.u}: {s.lhs} = {a.n} {a.u} vs {s.rhs} = {b.n} {b.u}"
    count := count + 1
    x := x + step
  if let some err := s.bound then
    if largest == 0 then return s!"identical predictions in {count} points"
    let gap := largest - 2*err.n
    if gap <= 0 then return s!"no disjoint readings in {count} points; need error < {largest/2} {err.u}"
    return s!"best of {count}: {best}; gap {gap} {err.u}"
  return s!"no counterexample in {count} sampled points (not a proof)"

private def discover (spec : List String) (rows : List (List String)) : Except String (List String) := do
  let ["discover",y,yu,"from",x,xu,"error",d,du,"budget",n] := spec | throw "invalid discover header"
  let some budget := n.toNat? | throw "invalid discovery budget"
  let err ← quantity d du
  let xUnit ← quantity "1" xu
  if x == y || du != yu || err.n < 0 || budget > 64 then throw "invalid discovery settings"
  let mut prior : Option Q := none
  let mut seen : List Lean.Rat := []
  let mut train : List Discovery.Point := []
  let mut pool := []
  let mut holdout : Option Discovery.Point := none
  for row in rows do
    if row.isEmpty then continue
    if let ["coefficient",unit] := row then
      if prior.isSome then throw "duplicate coefficient constraint"
      prior := some (← quantity "1" unit)
      continue
    let [kind,a,u,b,w] := row | throw "expected discovery point"
    let input ← quantity a u
    let output ← quantity b w
    if u != xu || w != yu then throw "discovery unit mismatch"
    if input.n <= 0 || seen.contains input.n then throw "expected distinct positive settings"
    if seen.length >= 64 then throw "discovery exceeds 64 points"
    seen := input.n :: seen
    let pt : Discovery.Point := ⟨input.n,output.n⟩
    match kind with
    | "fit" => train := pt :: train
    | "pool" => pool := pt :: pool
    | "holdout" =>
      if holdout.isSome then throw "expected one holdout"
      holdout := some pt
    | _ => throw "unknown discovery role"
  let first :: rest := train.reverse | throw "missing fit data"
  let coefficientDim := fun (m : Discovery.Model) =>
    List.zipWith (fun a b => a - m.power * b) err.dim xUnit.dim
  let models := (Discovery.fit first rest err.n).filter fun m =>
    !prior.any (fun q => q.dim != coefficientDim m)
  let mut report := [s!"fit: {models.length} of {Discovery.powers.length} powers"]
  let (survivors,log,reason) := Discovery.explore models err.n pool.reverse budget
  for trial in log do
    report := s!"probe {x} = {trial.point.x} {xu}: separated pairs = {trial.score}; read {trial.point.y} {yu}; {trial.remaining} remain" :: report
  if reason != "" then report := reason :: report
  for m in survivors do
    let unit := Q.u ⟨1,coefficientDim m⟩
    report := s!"candidate: {y} = k * {x}^{m.power}; k = [{m.lo},{m.hi}] {unit}" :: report
  let some check := holdout | return report.reverse ++ ["holdout: untested"]
  if survivors.isEmpty then return report.reverse ++ ["holdout: no candidate to test"]
  let hits := (Discovery.refineModels survivors err.n check).length
  let status := if hits == 0 then "conflict" else "compatible"
  return report.reverse ++ [s!"holdout: {status} ({hits} of {survivors.length}); no refit"]

def run (text : String) : Except String (List String) := do
  let header :: rows := (text.splitOn "\n").map tokens | throw "empty"
  let ["science",_,"where"] := header | throw "expected science NAME where"
  if let ("discover" :: args) :: data := rows.filter (fun r => !r.isEmpty) then
    return ← discover ("discover" :: args) data
  let mut sweeps : List Sweep := []
  let mut audits : List (String × String × Q × Lean.Rat × List String) := []
  let mut groups : List (String × String) := []
  let mut extras : List (String × String × Q × Lean.Rat) := []
  let mut comparisons : List (String × List String) := []
  let mut budgets : List (String × List String) := []
  let mut xs := []
  let mut fs := []
  let mut obs : List (String × Q × Lean.Rat) := []
  for row in rows do
    match row with
    | [] => pure ()
    | "law" :: k :: "for" :: target :: ":=" :: rule :: args =>
      groups := (target,k) :: groups
      fs := lawNode k rule args :: fs
    | "law" :: k :: ":=" :: rule :: args => fs := lawNode k rule args :: fs
    | mode :: goal :: ":=" :: x :: u :: "±" :: d :: w :: "using" :: keys =>
      unless mode == "audit" || mode == "diagnose" do throw "unknown audit mode"
      let cap ← quantity d w
      if u != w || cap.n < 0 then throw "invalid audit tolerance"
      audits := (mode,goal,← quantity x u,cap.n,keys) :: audits
    | ["counterexample",a,"vs",b,"varying",k,"from",lo,"to",hi,"step",d,u] =>
      sweeps := ⟨a,b,k,← quantity lo u,← quantity hi u,← quantity d u,none⟩ :: sweeps
    | ["design",a,"vs",b,"varying",k,"from",lo,"to",hi,"step",d,u,"error",e,w] =>
      sweeps := ⟨a,b,k,← quantity lo u,← quantity hi u,← quantity d u,some (← quantity e w)⟩ :: sweeps
    | ["compare",label,":=",a,"±",r,"vs",b,"±",s] =>
      comparisons := (label,[a,r,b,s]) :: comparisons
    | ["balance",label,":=",a,"+",i,"-",o,"=",b,"within",cap] =>
      budgets := (label,[a,i,o,b,cap]) :: budgets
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
      unless ((kind == "seek" || kind == "claim") && mark == "±" && t.n >= 0 ||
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
    if kind == "claim" then
      unless g.steps.contains k do throw "claim requires a derived target"
      let some v := lookup g k | throw "missing result"
      if v.dim != q.dim then throw "claim unit mismatch"
      let status := if q.n-t <= v.n && v.n <= q.n+t then
        "consistent under stated premises"
      else s!"contradiction under stated premises (computed {v.n} {v.u}, claimed {q.n} ± {t} {q.u})"
      report := s!"{k}: {status}" :: report
    else if kind == "normal" then
      let some v := lookup g k | throw "unknown normal target"
      if v.u != q.u then throw "sigma unit mismatch"
      let status := if q.n-2*t <= v.n && v.n <= q.n+2*t then "within" else "outside"
      report := s!"{k}: {status} 2 sigma" :: report
    else
      if (lookup g k).isSome then throw "seek requires a new name"
      let mut found := false
      for (a,x) in xs do
        for (b,y) in xs do
          if a == b then continue
          for op in ["*", "/", "+", "-"] do
            if a > b && (op == "*" || op == "+") then continue
            let .ok v := combineQ op x y | continue
            if v.dim == q.dim && q.n-t <= v.n && v.n <= q.n+t then
              found := true
              report := s!"candidate only: {k} := {a} {op} {b} ({v.n} {v.u})" :: report
      unless found do report := s!"{k}: no matching expression" :: report
  for k in g.inputs ++ g.steps do
    let samples := extras.filterMap fun (kind,name,x,s) =>
      if kind == "normal" && name == k then some (x.n,s) else none
    let some v := lookup g k | throw "missing prediction"
    if let some (mean,chi) := Statistics.summary v.n samples then
      report := s!"{k}: n={samples.length} weighted mean={mean} {v.u}; chi-square={chi}" :: report
  for (label,keys) in budgets.reverse do
    let result ← budgetReport g keys
    report := s!"{label}: {result}" :: report
  for (label,keys) in comparisons.reverse do
    let result ← compareReport g keys
    report := s!"{label}: {result}" :: report
  let mut previous : List (String × String × Q) := []
  for (target,k) in groups.reverse do
    let some q := lookup g k | throw "missing prediction"
    for (label,name,x) in previous do
      if target != label then continue
      if q.dim != x.dim then throw s!"{target}: incompatible prediction units"
      let line := if q.n == x.n then s!"agree {name} vs {k}"
        else s!"conflict {name} vs {k} ({x.n} vs {q.n} {q.u})"
      report := s!"{target}: {line}" :: report
    previous := (target,k,q) :: previous
  for (mode,goal,q,cap,keys) in audits.reverse do
    for line in ← auditReport mode xs goal q cap keys do
      report := line :: report
  for s in sweeps.reverse do report := (← sweepReport g s) :: report
  return report.reverse

def review (paper draft : String) : Except String (List String) := do
  let head :: rows := draft.trim.splitOn "\n" | throw "empty draft"
  let mut lines := [head]
  for row in rows do
    let [decl,quote] := row.trim.splitOn " | " | throw "missing quote"
    if quote.trim.isEmpty || (paper.splitOn quote).length < 2 then throw "quote not found"
    let words := tokens (quote.map fun c => if ",;:()".toList.contains c then ' ' else c)
    let cited := fun (n u : String) => (words.zip (words.drop 1)).any fun (v,w) =>
      v == n && (w == u || w == u ++ ".")
    match tokens decl with
    | "discover" :: _ => throw "run discovery outside source review"
    | "design" :: _ | "counterexample" :: _ => throw "run hypothetical sweeps outside source review"
    | ["input",_,_,n,u] => unless cited n u do throw s!"uncited quantity: {n} {u}"
    | mode :: _ :: ":=" :: n :: u :: "±" :: d :: w :: "using" :: _ =>
      unless mode == "audit" || mode == "diagnose" do throw "unknown audit mode"
      unless cited n u && cited d w do throw "uncited audit claim or tolerance"
    | [_,_,_,n,u,_,d,w] => unless cited n u && cited d w do throw "uncited measurement or uncertainty"
    | _ => pure ()
    lines := decl :: lines
  let data ← run (String.intercalate "\n" lines.reverse)
  return "DRAFT: check meaning and assumptions manually" :: data

end ScienceLean.Language
