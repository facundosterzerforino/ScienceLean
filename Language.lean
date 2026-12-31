import Lean
import Network
import Statistics
import Conservation
import Bounds
import Laws
import Discovery
import Symbolic
import Elementary
import Paper
namespace ScienceLean.Language
open ScienceLean.Network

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

private structure Trial where
  xs : List Q
  predictions : List Lean.Rat
  pairs : Nat
  gap : Lean.Rat

private def lexEarlier : List Q → List Q → Bool
  | x::xs,y::ys => if x.n == y.n then lexEarlier xs ys else x.n < y.n
  | _,_ => false

-- The scorer receives settings only. A missing prediction invalidates the
-- whole trial; dropping a model would change the denominator of the score.
private def scoreTrial (terms : List Symbolic.Term) (e : Lean.Rat) (xs : List Q) : Option Trial := do
  let mut prior : List Lean.Rat := []
  let mut count := 0
  let mut gap : Lean.Rat := 0
  for t in terms do
    let y := (← t.value xs).n
    for z in prior do
      let g := (if y > z then y-z else z-y) - 2*e
      if g > 0 then
        if count == 0 || g < gap then gap := g
        count := count + 1
    prior := y :: prior
  return ⟨xs,prior.reverse,count,gap⟩

private def Trial.better (a b : Trial) : Bool :=
  if a.pairs != b.pairs then a.pairs > b.pairs
  else if a.gap != b.gap then a.gap > b.gap
  else lexEarlier a.xs b.xs

private def losses (t : Symbolic.Term) (rows : List Symbolic.Row) :
    Except String (Lean.Rat × Lean.Rat) := do
  if rows.isEmpty then throw "empty score set"
  let mut squared : Lean.Rat := 0
  let mut absolute : Lean.Rat := 0
  for r in rows do
    let some q := t.value r.inputs | throw s!"undefined prediction: {t.text}"
    let residual := q.n - r.y
    squared := squared + residual * residual
    absolute := absolute + (if residual < 0 then -residual else residual)
  let n := Lean.mkRat rows.length 1
  return (squared / n, absolute / n)

/-- All minimum-cost fits face the same selection rows. Test outcomes never
    participate in fitting or tie breaking. -/
def scoreStudy (text : String) : Except String (List String) := do
  let rows := ((text.splitOn "\n").map tokens).filter (fun r => !r.isEmpty)
  let ["science",_,"where"] :: ("symbolic" :: args) :: body := rows | throw "expected symbolic study"
  let (held,raw) := body.partition (fun r => ["select","test"].contains (r.headD ""))
  let s ← Symbolic.parse args raw
  if s.holdout.isSome then throw "use select and test instead of holdout"
  let (validation,testing) := held.partition (fun r => r.head? == some "select")
  if validation.isEmpty || testing.isEmpty || validation.length > 32 || testing.length > 32 then
    throw "expected 1 to 32 rows per split"
  let terms ← s.solve
  if terms.isEmpty then return ["no compatible expression"]
  let parseRows := fun (rs : List (List String)) => rs.mapM (fun row =>
    Symbolic.point s.vars (row.drop 1) s.unit)
  let selection ← parseRows validation
  let test ← parseRows testing
  let keys := (s.train ++ selection ++ test).map (fun r => r.inputs.map Q.n)
  if keys.eraseDups.length != keys.length then throw "duplicate or overlapping inputs"
  let mut report := [s!"selection n={selection.length}; MSE in {s.unit}^2"]
  let mut best : Option Lean.Rat := none
  let mut winners := []
  for t in terms do
    let (mse,_) ← losses t selection
    report := s!"{t.text}: {mse}" :: report
    if best.isNone || best.any (fun b => mse < b) then
      best := some mse
      winners := [t]
    else if best == some mse then winners := t :: winners
  let [winner] := winners | return report.reverse ++ ["selection tie; test not scored"]
  let some score := best | throw "missing selection score"
  let (fit,_) ← losses winner s.train
  let (mse,mae) ← losses winner test
  let gap := mse - score
  report := s!"selected: {winner.text}; fit MSE {fit}" :: report
  report := s!"test n={test.length}; MSE {mse}; MAE {mae} {s.unit}; test minus selection MSE {gap}" :: report
  if gap > 0 then report := "warning: test error increased; possible overfit or shift" :: report
  return report.reverse

def planExperiments (text : String) : Except String (List String) := do
  let rows := ((text.splitOn "\n").map tokens).filter (fun r => !r.isEmpty)
  let ["science",_,"where"] :: ("symbolic" :: args) :: body := rows | throw "expected symbolic study"
  if body.any (fun r => r.head? == some "holdout") then throw "keep holdout outside planning"
  let (trials,data) := body.partition (fun r => r.head? == some "try")
  if trials.isEmpty || trials.length > 64 then throw "expected 1 to 64 settings"
  let s ← Symbolic.parse args data
  let mut seen := s.train.map (fun r => r.inputs.map Q.n)
  let settings ← trials.mapM fun row => do
    let fields := row.drop 1
    if fields.length != s.vars.length then throw "expected inputs only"
    (fields.zip s.vars).mapM fun (v,_,u) => quantity v u
  for xs in settings do
    if seen.contains (xs.map Q.n) then throw "duplicate or fitted setting"
    seen := (xs.map Q.n) :: seen
  let terms ← s.solve
  let n := terms.length
  if n == 0 then return ["no compatible expression"]
  if n == 1 then return ["only one minimum-cost candidate"]
  if n > 64 then throw "more than 64 tied expressions"
  let mut best : Option Trial := none
  let mut invalid := 0
  for xs in settings do
    if let some trial := scoreTrial terms s.err.n xs then
      match best with
      | none => best := some trial
      | some b => if trial.better b then best := some trial
    else invalid := invalid + 1
  let some win := best | return ["undefined: no common setting"]
  let notes := if invalid == 0 then [] else [s!"skipped undefined settings: {invalid}"]
  if win.pairs == 0 then return ["ambiguous: no disjoint reading bands"] ++ notes
  let names := (s.vars.zip win.xs).map fun ((k,u),x) => s!"{k} = {x.n} {u}"
  let label := String.intercalate ", " names
  let e := s.err.n
  let bands := (terms.zip win.predictions).map fun (t,y) => s!"{t.text}: [{y-e},{y+e}] {s.unit}"
  let summary := s!"best: {label}; separated {win.pairs}/{n*(n-1)/2} pairs; minimum positive gap {win.gap} {s.unit}"
  return [summary] ++ bands ++ notes

private def memoryStudy (text : String) : Except String (String × Symbolic.Study) := do
  let lines := ((text.splitOn "\n").map tokens).filter (fun r => !r.isEmpty)
  let ["science",scope,"where"] :: ("symbolic" :: args) :: data := lines
    | throw "expected a symbolic science model"
  return (scope,← Symbolic.parse args data)

private def certify (scope : String) (s : Symbolic.Study) : Except String (String × Symbolic.Term) := do
  let [t] ← s.solve | throw "memory requires exactly one minimum-cost candidate"
  let some h := s.holdout | throw "memory requires a holdout"
  unless Symbolic.matchesRow t s.err h do throw "memory holdout conflict or undefined"
  return (s!"memory-v1 {scope} {s.target} {s.unit} := {t.text}",t)

/-- The source is the evidence. Never execute or parse the printed formula. -/
def remember (text : String) : Except String String := do
  let (scope,s) ← memoryStudy text
  let (header,_) ← certify scope s
  return header ++ "\n" ++ text.trim

private def replay (archive : String) : Except String (String × Symbolic.Study × Symbolic.Term) := do
  let label :: evidence := archive.splitOn "\n" | throw "empty memory"
  let (scope,source) ← memoryStudy (String.intercalate "\n" evidence)
  let (header,t) ← certify scope source
  if label.trim != header then throw "memory does not match replay"
  return (scope,source,t)

def reuse (archive model : String) : Except String (List String) := do
  let (scope,source,t) ← replay archive
  let rows := ((model.splitOn "\n").map tokens).filter (fun r => !r.isEmpty)
  let ["science",_,"where"] :: ("symbolic" :: args) :: ["assume",required] :: data := rows
    | throw "expected symbolic model with explicit scope assumption"
  if required != scope then throw "memory scope mismatch"
  let study ← Symbolic.parse args data
  let winners ← study.withMemory source t
  let info := s!"assumed {scope}: @{source.target} = {t.text} {source.unit}; " ++
    s!"{source.train.length} fit, 1 holdout; error {source.err.n} {source.unit}"
  return info :: study.report winners

namespace Blind

private def fit (text : String) : Except String (String × Symbolic.Study × Symbolic.Term) := do
  let (scope,s) ← memoryStudy text
  if s.holdout.isSome then throw "freeze requires training data only"
  let [t] ← s.solve | throw "freeze requires exactly one minimum-cost candidate"
  return (s!"blind-v1 {scope} {s.target} {s.unit} := {t.text}",s,t)

def freeze (text : String) : Except String String := do
  let (label,_,_) ← fit text
  return label ++ "\n" ++ text.trim

private structure Forecast where
  id : String
  line : String
  value : Option Lean.Rat

private def rows (text : String) := ((text.splitOn "\n").map tokens).filter (fun r => !r.isEmpty)

private def forecast (archive queries : String) : Except String (Symbolic.Study × List Forecast) := do
  let label :: source := archive.splitOn "\n" | throw "empty freeze"
  let (expected,s,t) ← fit (String.intercalate "\n" source)
  if label.trim != expected then throw "frozen formula differs from training replay"
  let ("inputs" :: schema) :: data := rows queries | throw "expected inputs header"
  if schema != s.vars.bind (fun (k,u) => [k,u]) then throw "input schema mismatch"
  if data.isEmpty || data.length > 64 then throw "expected 1 to 64 queries"
  let mut seen := s.train.map (fun r => r.inputs.map Q.n)
  let mut result : List Forecast := []
  for row in data do
    let id :: fields := row | throw "missing id"
    unless id.toList.all (fun c => c.isAlphanum || c == '_') do throw "invalid id"
    if result.any (fun r => r.id == id) then throw "duplicate query id"
    if fields.length != s.vars.length then throw "expected inputs only"
    let xs ← (fields.zip s.vars).mapM fun (x,_,u) => quantity x u
    let key := xs.map Q.n
    if seen.contains key then throw "repeated or training input"
    seen := key :: seen
    let value := (t.value xs).map Q.n
    let out := (value.map toString).getD "undefined"
    result := ⟨id,String.intercalate " " row ++ " -> " ++ out,value⟩ :: result
  return (s,result.reverse)

private def render (fs : List Forecast) := String.intercalate "\n" (fs.map Forecast.line)

def predict (archive queries : String) : Except String String := do
  return render (← forecast archive queries).2

private def compareKey (s : Symbolic.Study) (fs : List Forecast) (key : String) :
    Except String (List String) := do
  let ["target",name,u] :: data := rows key | throw "expected target header"
  if name != s.target || u != s.unit then throw "target schema mismatch"
  if data.length != fs.length then throw "incomplete or extra key rows"
  let mut observations : List (String × Lean.Rat) := []
  for row in data do
    let [id,v] := row | throw "expected id and observation"
    if (observations.lookup id).isSome then throw "duplicate key id"
    observations := (id,(← quantity v u).n) :: observations
  let mut ok := 0
  let mut bad := 0
  let mut report := []
  for f in fs do
    let some y := observations.lookup f.id | throw s!"missing key: {f.id}"
    let some pred := f.value | do
      report := s!"{f.id}: undefined" :: report
      continue
    if y-s.err.n <= pred && pred <= y+s.err.n then
      ok := ok + 1
      report := s!"{f.id}: compatible" :: report
    else
      bad := bad + 1
      report := s!"{f.id}: conflict" :: report
  return report.reverse ++ [s!"total {fs.length}; compatible {ok}; conflicts {bad}; undefined {fs.length-ok-bad}; no refit"]

-- The CLI must complete this step before opening the answer file.
def prepare (archive queries predictions : String) :
    Except String (String → Except String (List String)) := do
  let (s,fs) ← forecast archive queries
  if (predictions.replace "\r\n" "\n").trim != render fs then throw "prediction replay mismatch"
  return compareKey s fs

end Blind

namespace Certificate

private def literal (x : Lean.Rat) := s!"(mkRat ({x.num}) {x.den})"

-- Only fixed operators, generated indices and normalized integers enter Lean code.
private def render : Symbolic.Recipe → Except String String
  | .input i => .ok s!"x{i}"
  | .external _ => .error "cannot export an external term"
  | .scale k body => do return s!"({literal k} * {← render body})"
  | .binary op a b => do
    let x ← render a
    let y ← render b
    if op == "/" then return s!"(← divide {x} {y})"
    unless ["+","-","*"].contains op do throw "unknown proof operator"
    return s!"({x} {op} {y})"

-- Unfold every partial division into a total expression and a list of
-- zero tests. Inner divisors are checked before any expression using them.
private def expand : Symbolic.Recipe → Except String (String × List String)
  | .input i => .ok (s!"x{i}",[])
  | .external _ => .error "cannot expand external memory"
  | .scale k body => do
    let (x,ds) ← expand body
    return (s!"({literal k} * {x})",ds)
  | .binary op a b => do
    let (x,ds) ← expand a
    let (y,es) ← expand b
    unless ["+","-","*","/"].contains op do throw "invalid operator"
    return (s!"({x} {op} {y})",ds ++ es ++ (if op == "/" then [y] else []))

private def specification (args : String) (recipe : Symbolic.Recipe) : Except String String := do
  let (value,denoms) ← expand recipe
  let guards := denoms.eraseDups
  let rhs := guards.foldr (fun d e => s!"if ({d} == 0) then none else {e}") ("some " ++ value)
  let cases := guards.enum.map (fun (i,d) => s!"by_cases h{i} : ({d} == 0) = true")
  let hs := guards.enum.map (fun (i,_) => s!"h{i}")
  let solve := "simp [model, divide, " ++ String.intercalate ", " hs ++ "]"
  let tactic := if guards.isEmpty then "rfl" else String.intercalate " <;> " (cases ++ [solve])
  return s!"theorem model_spec ({args} : Rat) :
    model {args} = ({rhs}) := by
  {tactic}
#print axioms model_spec"

-- A separate fraction interpretation: input i is _xᵢ / _dᵢ. Never cancel
-- factors: the executable domain above remains authoritative at poles.
private structure FractionForm where
  top : String
  bottom : String
  topDegree : Nat
  bottomDegree : Nat

private def fraction : Symbolic.Recipe → Option FractionForm
  | .input i => some ⟨s!"_x{i}",s!"_d{i}",1,0⟩
  | .external _ => none
  | .scale k r => do
    let a ← fraction r
    return { a with top := s!"(({k.num} : Int) * {a.top})", bottom := s!"(({k.den} : Int) * {a.bottom})" }
  | .binary op l r => do
    let a ← fraction l
    let b ← fraction r
    if op == "*" then
      return ⟨s!"({a.top} * {b.top})",s!"({a.bottom} * {b.bottom})",
        a.topDegree+b.topDegree,a.bottomDegree+b.bottomDegree⟩
    if op == "/" then
      return ⟨s!"({a.top} * {b.bottom})",s!"({a.bottom} * {b.top})",
        a.topDegree+b.bottomDegree,a.bottomDegree+b.topDegree⟩
    guard ((op == "+" || op == "-") && a.topDegree+b.bottomDegree == a.bottomDegree+b.topDegree)
    return ⟨s!"(({a.top} * {b.bottom}) {op} ({a.bottom} * {b.top}))",
      s!"({a.bottom} * {b.bottom})",a.topDegree+b.bottomDegree,a.bottomDegree+b.bottomDegree⟩

private def scaleLemma (count : Nat) (label expr : String) (degree : Nat) : String := Id.run do
  let ids := List.range count
  let args := String.intercalate " " (ids.map (fun i => s!"_x{i} _d{i}"))
  let scaled := String.intercalate " " (ids.map (fun i => s!"(k * _x{i}) _d{i}"))
  let rhs := (List.range degree).foldl (fun s _ => s!"(k * {s})") (s!"{label} {args}")
  let law := s!"theorem scale_{label} ({args} k : Int) : {label} {scaled} = {rhs} := by"
  let tactic := if degree == 0 then "rfl" else
    s!"simp only [{label}, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]"
  return s!"def {label} ({args} : Int) : Int := {expr}\n{law}\n  {tactic}\n#print axioms scale_{label}"

private def scaling (n : Nat) (r : Symbolic.Recipe) : List String :=
  match fraction r with
  | none => ["-- Mixed degrees: no uniform scaling claim."]
  | some f => ["-- Integer fractions: scale all input numerators; interpret only where defined.",
    scaleLemma n "num" f.top f.topDegree, scaleLemma n "den" f.bottom f.bottomDegree]

private def statement (label : String) (t : Symbolic.Term) (err : Q) (r : Symbolic.Row) :
    Except String String := do
  let some q := t.value r.inputs | throw "undefined prediction"
  let xs := String.intercalate " " (r.inputs.map (fun x => literal x.n))
  let claim := s!"within (model {xs}) {literal q.n} {literal r.y} {literal err.n}"
  return s!"theorem {label} : {claim} = true := by decide\n#print axioms {label}"

private def preamble := "import Lean\nnamespace ScienceLeanCertificate\nopen Lean (Rat mkRat)\n\ndef divide (a b : Rat) : Option Rat :=\n  if b == 0 then none else some (a / b)\n\ndef within (result : Option Rat) (predicted observed err : Rat) : Bool :=\n  result == some predicted && 0 <= err && observed - err <= predicted && predicted <= observed + err\n"

def emit (text : String) : Except String (List String) := do
  let rows := ((text.splitOn "\n").map tokens).filter (fun r => !r.isEmpty)
  if let ["science",_,"where"] :: ("significance_threshold" :: args) :: data := rows then
    return ← Paper.emit args data
  let (scope,s) ← memoryStudy text
  let (_,t) ← certify scope s
  let some h := s.holdout | throw "missing proof holdout"
  let names := s.vars.enum.map (fun (i,_) => s!"x{i}")
  let args := String.intercalate " " names
  let mut lines := [preamble]
  for (i,(k,u)) in s.vars.enum do
    lines := lines ++ [s!"-- x{i}: {k} ({u})"]
  lines := lines ++ [s!"-- Output unit: {s.unit}",
    s!"def model ({args} : Rat) : Option Rat := do\n  return {← render t.recipe}"]
  lines := lines ++ [← specification args t.recipe] ++ scaling names.length t.recipe
  for (i,r) in s.train.reverse.enum do
    lines := lines ++ [← statement s!"fit_{i+1}_ok" t s.err r]
  return lines ++ [← statement "holdout_ok" t s.err h, "end ScienceLeanCertificate"]

end Certificate

private structure Finding where
  scope : String
  study : Symbolic.Study
  term : Symbolic.Term

private def findingNode (text : String) : Except String (Formula Finding) := do
  let rows := ((text.splitOn "\n").map tokens).filter (fun r => !r.isEmpty)
  if let ("memory-v1" :: _) :: _ := rows then
    let (name,s,t) ← replay text
    return ⟨name,[],fun _ => .ok ⟨name,s,t⟩⟩
  let ["science",scope,"where"] :: ("symbolic" :: args) :: body := rows
    | throw "expected symbolic study"
  let (deps,data) := match body with
    | ("assume" :: names) :: rest => (names,rest)
    | _ => ([],body)
  if deps.length > 3 || deps.eraseDups.length != deps.length then throw "invalid dependencies"
  let s ← Symbolic.parse args data
  let compute := fun (prior : List Finding) => do
    let candidates ← s.withSources (prior.map fun f => (f.scope,f.study,f.term))
    let [t] := candidates | throw s!"{scope}: expected one candidate"
    let some h := s.holdout | throw s!"{scope}: missing holdout"
    unless Symbolic.matchesRow t s.err h do throw s!"{scope}: failed holdout"
    return (⟨scope,s,t⟩ : Finding)
  return ⟨scope,deps,compute⟩

private def enclosure (g : Graph Finding) (name : String) (fields : List String) :
    Except String String := do
  let some target := lookup g name | throw s!"unknown enclosure: {name}"
  let mut args := fields
  let mut xs := []
  for (key,u) in target.study.vars do
    let l :: h :: rest := args | throw "missing endpoints"
    args := rest
    let lo := (← quantity l u).n
    let hi := (← quantity h u).n
    if lo > hi then throw s!"reversed enclosure: {key}"
    xs := (key,(⟨lo,hi⟩ : Symbolic.Band)) :: xs
  -- Restrict the evaluation to selected ancestors. Each node is computed once.
  let mut needed := [name]
  for k in g.steps.reverse do
    if needed.contains k then
      let some node := lookup g k | throw "missing ancestor"
      needed := node.term.uses ++ needed
  -- Model-output disturbances are explicit; fit tolerances are not error bars.
  let mut errors : List (String × Lean.Rat) := []
  if !args.isEmpty then
    let "with" :: rest := args | throw "expected with after interval endpoints"
    if rest.isEmpty || rest.length % 3 != 0 then throw "expected scope radius unit"
    args := rest
    for _ in [:rest.length / 3] do
      let k :: d :: u :: tail := args | throw "incomplete uncertainty"
      args := tail
      let some node := lookup g k | throw s!"unknown uncertainty: {k}"
      let radius := (← quantity d u).n
      if radius < 0 || u != node.study.unit || !needed.contains k || (errors.lookup k).isSome then
        throw s!"invalid uncertainty: {k}"
      errors := (k,radius) :: errors
  let mut values : List (String × Symbolic.Band) := []
  for k in g.steps do
    unless needed.contains k do continue
    let some node := lookup g k | throw "missing finding"
    let inputs ← node.study.vars.mapM fun (key,_) => do
      let some x := xs.lookup key | throw s!"missing interval: {key}"
      pure x
    let band ← node.term.recipe.bounds inputs values
    let d := (errors.lookup k).getD 0
    values := (k,⟨band.lo-d,band.hi+d⟩) :: values
  let some result := values.lookup name | throw "missing result"
  return s!"{name}: enclosure [{result.lo},{result.hi}] {target.study.unit}"

/-- Assess new evidence only after all candidates and their edges are frozen. -/
def knowledge (sources : List String) : Except String (List String) := do
  let mut studies := []
  let mut checks := []
  for text in sources do
    let rows := ((text.splitOn "\n").map tokens).filter (fun r => !r.isEmpty)
    if ["challenge","enclose"].contains ((rows.headD []).headD "") then
      checks := checks ++ rows
    else studies := text :: studies
  if studies.isEmpty || studies.length > 8 || checks.length > 32 then
    throw "expected 1 to 8 studies and up to 32 challenges"
  let g ← build [] (← studies.reverse.mapM findingNode)
  let mut conflicts : List String := []
  let mut undefined : List String := []
  let mut readings := []
  for check in checks do
    if let "enclose" :: name :: fields := check then
      readings := (← enclosure g name fields) :: readings
      continue
    let "challenge" :: name :: fields := check | throw "invalid challenge"
    let some f := lookup g name | throw s!"unknown challenge: {name}"
    let u := f.study.unit
    let r ← Symbolic.point f.study.vars fields u
    if let some q := f.term.value r.inputs then
      let ok := Symbolic.matchesRow f.term f.study.err r
      if !ok then conflicts := name :: conflicts
      let verdict := if ok then "compatible" else "conflict"
      readings := s!"{name}: predicted {q.n} {u}; observed {r.y} {u}; {verdict}" :: readings
    else
      undefined := name :: undefined
      readings := s!"{name}: undefined at challenge" :: readings
  let mut report := []
  let mut flagged : List String := []
  for name in g.steps do
    let some f := lookup g name | throw "missing finding"
    let used := if f.term.uses.isEmpty then "-" else String.intercalate ", " f.term.uses
    let label := s!"{name}: {f.study.target} = {f.term.text} {f.study.unit}; uses [{used}]"
    let affected := f.term.uses.filter flagged.contains
    let status := if conflicts.contains name then "conflict"
      else if undefined.contains name then "undefined"
      else if !affected.isEmpty then "review: " ++ String.intercalate ", " affected
      else "supported"
    if status != "supported" then flagged := name :: flagged
    report := s!"{label}; {status}" :: report
  return report.reverse ++ readings.reverse

def exactPaper (text : String) : Except String (List String) := do
  let rows := ((text.splitOn "\n").map tokens).filter (fun r => !r.isEmpty)
  let ["science",_,"where"] :: ("significance_threshold" :: args) :: data := rows
    | throw "expected significance study"
  Paper.exactReport args data

def seriesPaper (text : String) (evidence : Bool) : Except String (List String) := do
  let rows := ((text.splitOn "\n").map tokens).filter (fun r => !r.isEmpty)
  let ["science",_,"where"] :: ("significance_threshold" :: args) :: data := rows
    | throw "expected significance study"
  Paper.seriesAudit args data evidence

def run (text : String) : Except String (List String) := do
  let header :: rows := (text.splitOn "\n").map tokens | throw "empty"
  let ["science",_,"where"] := header | throw "expected science NAME where"
  let lines := rows.filter (fun r => !r.isEmpty)
  if let ("significance_threshold" :: args) :: data := lines then return ← Paper.run args data
  if let ("bound" :: _) :: _ := lines then return ← Elementary.run lines
  if let ("symbolic" :: args) :: data := lines then return ← Symbolic.run args data
  if let ("discover" :: args) :: data := lines then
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
    | "symbolic" :: _ | "discover" :: _ => throw "run discovery outside source review"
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
