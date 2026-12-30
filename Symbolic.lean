import Quantities

namespace ScienceLean.Language.Symbolic
open Lean (Rat)

structure Row where
  inputs : List Q
  y : Rat

inductive Recipe where
  | input (index : Nat)
  | binary (op : String) (a b : Recipe)
  | scale (k : Rat) (body : Recipe)
  | external (scope : String)
  deriving BEq

/-- Closed rational enclosure, in the units already checked by a frozen study. -/
structure Band where
  lo : Rat
  hi : Rat

def Band.product (a b : Band) : Band := Id.run do
  let mut lo := a.lo * b.lo
  let mut hi := lo
  for p in [a.lo*b.hi, a.hi*b.lo, a.hi*b.hi] do
    if p < lo then lo := p
    if p > hi then hi := p
  return ⟨lo,hi⟩

def Recipe.bounds (xs : List Band) (parents : List (String × Band)) : Recipe → Except String Band
  | .input i => do
    let some a := xs.get? i | throw "missing interval input"
    return a
  | .external scope => do
    let some x := parents.lookup scope | throw s!"missing parent enclosure: {scope}"
    return x
  | .scale k t => do return (Band.mk k k).product (← bounds xs parents t)
  | .binary op a b => do
    let x ← bounds xs parents a
    let y ← bounds xs parents b
    if op == "+" then return ⟨x.lo+y.lo,x.hi+y.hi⟩
    if op == "-" then
      if a == b then return ⟨0,0⟩
      return ⟨x.lo-y.hi,x.hi-y.lo⟩
    if op == "/" then
      if y.lo <= 0 && 0 <= y.hi then throw "divisor interval contains zero"
      if a == b then return ⟨1,1⟩
      return x.product ⟨1/y.hi,1/y.lo⟩
    if op == "*" then
      let p := x.product y
      if a == b && x.lo <= 0 && 0 <= x.hi then return ⟨0,p.hi⟩
      return p
    throw "unsupported enclosure operation"

structure Term where
  text : String
  cost : Nat
  value : List Q → Option Q
  uses : List String := []
  recipe : Recipe := .external ""

private def combineTerm (op : String) (a b : Term) : Term :=
  let compute := fun (xs : List Q) => do
    let x ← a.value xs
    let y ← b.value xs
    (combineQ op x y).toOption
  ⟨s!"({a.text} {op} {b.text})", a.cost + b.cost + 1, compute,
    (a.uses ++ b.uses).eraseDups, .binary op a.recipe b.recipe⟩

private def pairs (left right : List Term) : List Term := Id.run do
  let mut acc := []
  for a in left do
    for b in right do
      for op in ["+","-","*","/"] do
        if (op == "+" || op == "*") && (a.cost > b.cost ||
            (a.cost == b.cost && a.text > b.text)) then continue
        acc := combineTerm op a b :: acc
  return acc.reverse

private def enumerate (names : List String) (ops : Nat) (extra : List Term) : List Term := Id.run do
  let raw : List Term := names.enum.map fun (i,k) => ⟨k,0,(fun xs => xs.get? i),[],.input i⟩
  let leaves := raw ++ extra
  if ops == 0 then return leaves
  let binary := pairs leaves leaves
  if ops == 1 then return leaves ++ binary
  return leaves ++ binary ++ pairs leaves binary ++ pairs binary leaves

def matchesRow (t : Term) (err : Q) (row : Row) : Bool :=
  (t.value row.inputs).any fun q => q.dim == err.dim &&
    row.y - err.n <= q.n && q.n <= row.y + err.n

-- Fit one dimensionless multiplier. Each row restricts k to a closed
-- interval. A zero feature cannot identify k, but can rule out a fit.
private def calibrate (err : Q) (rows : List Row) (t : Term) : Option Term := do
  let mut band : Option (Rat × Rat) := none
  for row in rows do
    let q ← t.value row.inputs
    guard (q.dim == err.dim)
    let lo := row.y - err.n
    let hi := row.y + err.n
    if q.n == 0 then
      guard (lo <= 0 && 0 <= hi)
      continue
    let a := (if q.n < 0 then hi else lo) / q.n
    let b := (if q.n < 0 then lo else hi) / q.n
    let (l,h) := band.getD (a,b)
    guard (l <= b && a <= h)
    band := some (if l > a then l else a, if h < b then h else b)
  let some (l,h) := band | return t
  if l <= 1 && 1 <= h then return t
  let k := (l+h)/2
  let scaled := fun (xs : List Q) => (t.value xs).map fun q => { q with n := k*q.n }
  return ⟨s!"{k} * {t.text}",t.cost+1,scaled,t.uses,.scale k t.recipe⟩

def select (ts : List Term) (err : Q) (rows : List Row) : List Term :=
  let fits := (ts.filterMap (calibrate err rows)).filter fun t => rows.all (matchesRow t err)
  let best := fits.foldl (fun n t => min n t.cost) ((fits.head?.map Term.cost).getD 0)
  fits.filter (fun t => t.cost == best)

/-- Every selected expression passes the executable check on each fit row.
This says nothing about unseen data or the truth of a physical theory. -/
theorem selectedFits {ts : List Term} {err : Q} {rows : List Row} {t : Term}
    (h : t ∈ select ts err rows) {row : Row} (hr : row ∈ rows) :
    matchesRow t err row = true := by
  unfold select at h
  have fits := (List.mem_filter.mp (List.mem_filter.mp h).1).2
  exact List.all_eq_true.mp fits row hr

def point (vars : List (String × String)) (args : List String) (unit : String) :
    Except String Row := do
  let y :: "->" :: rev := args.reverse | throw "expected inputs -> output"
  if rev.length != vars.length then throw "wrong symbolic arity"
  let xs ← (rev.reverse.zip vars).mapM fun (x,_,u) => quantity x u
  return ⟨xs,(← quantity y unit).n⟩

structure Study where
  target : String
  unit : String
  err : Q
  ops : Nat
  vars : List (String × String)
  train : List Row
  holdout : Option Row
  limit : Option Nat := none

def parse (args : List String) (data : List (List String)) : Except String Study := do
  let target :: unit :: "error" :: e :: u :: "ops" :: n :: tail := args | throw "invalid symbolic header"
  let some ops := n.toNat? | throw "invalid operation count"
  let err ← quantity e u
  if err.n < 0 || unit != u then throw "invalid symbolic settings"
  let limit ← match tail with
    | [] => do
      if ops > 2 then throw "deep search requires an explicit limit"
      pure none
    | ["limit",raw] => do
      let some cap := raw.toNat? | throw "invalid search limit"
      if ops < 3 || ops > 4 || cap == 0 || cap > 50000 then throw "expected ops 3..4 and limit 1..50000"
      pure (some cap)
    | _ => throw "invalid symbolic header"
  let mut vars : List (String × String) := []
  let mut train : List Row := []
  let mut holdout : Option Row := none
  for row in data do
    match row with
    | ["var",k,w] =>
      if holdout.isSome || !train.isEmpty || vars.length >= 4 then throw "expected up to four variables before data"
      if k == target || (vars.lookup k).isSome then throw "target or duplicate variable"
      unless k.toList.all (fun c => c.isAlphanum || c == '_') do throw "invalid variable"
      let _ ← quantity "1" w
      vars := vars ++ [(k,w)]
    | "holdout" :: fields =>
      if holdout.isSome || vars.isEmpty then throw "expected one holdout after variables"
      holdout := some (← point vars fields unit)
    | "fit" :: fields =>
      if vars.isEmpty || train.length >= 32 then throw "expected variables and up to 32 rows"
      let pt ← point vars fields unit
      if train.any (fun r => r.inputs.map Q.n == pt.inputs.map Q.n) then throw "duplicate training inputs"
      train := pt :: train
    | _ => throw "unknown symbolic role"
  if train.length < 2 then throw "expected at least two fit rows"
  if let some h := holdout then
    if train.any (fun r => r.inputs.map Q.n == h.inputs.map Q.n) then throw "holdout overlaps training"
  return ⟨target,unit,err,ops,vars,train,holdout,limit⟩

-- For exact + and * store one right-associated chain of sorted factors.
-- Do not cancel a quotient or identify expressions by their sampled values.
private structure Piece where
  term : Term
  head : Option (String × Term) := none

private def canonical (op : String) (a b : Piece) : Bool := Id.run do
  if op != "+" && op != "*" then return true
  if a.head.any (fun h => h.1 == op) then return false
  let rhs := match b.head with
    | some (tag,x) => if tag == op then x else b.term
    | none => b.term
  return a.term.cost < rhs.cost || (a.term.cost == rhs.cost && a.term.text <= rhs.text)

-- Charge each leaf and each attempted operator, even if a symmetry rejects it.
-- Finish a whole layer before exposing any winner: scaling can add one cost.
private def Study.search (s : Study) (extra : List Term) : Except String (List Term × Nat) := do
  let names := s.vars.map Prod.fst
  let some cap := s.limit | return (select (enumerate names s.ops extra) s.err s.train,0)
  let leaves := enumerate names 0 extra
  let mut used := leaves.length
  let exhausted := s!"search truncated at {cap} attempts; minimum not certified"
  if used > cap then throw exhausted
  let mut layers : Array (List Piece) := #[leaves.map fun t => ⟨t,none⟩]
  let mut winners := select leaves s.err s.train
  for k in [:s.ops] do
    if winners.head?.any (fun t => t.cost <= k) then break
    let mut layer : List Piece := []
    for i in [:k+1] do
      for a in layers[i]?.getD [] do
        for b in layers[k-i]?.getD [] do
          for op in ["+","-","*","/"] do
            if used >= cap then throw exhausted
            used := used + 1
            unless canonical op a b do continue
            let t := combineTerm op a.term b.term
            layer := ⟨t,some (op,a.term)⟩ :: layer
    let ordered := layer.reverse
    layers := layers.push ordered
    let next := select (ordered.map Piece.term) s.err s.train
    match winners,next with
    | [],_ => winners := next
    | _,[] => pure ()
    | x :: _, y :: _ =>
      if y.cost < x.cost then winners := next
      else if y.cost == x.cost then winners := winners ++ next
  return (winners,used)

def Study.solve (s : Study) : Except String (List Term) := do
  return (← s.search []).1

/-- Bind a frozen term by input name and unit, not by column position. -/
private def Study.bindMemory (s source : Study) (t : Term) (scope : String) : Except String Term := do
  if s.target == source.target || (s.vars.lookup source.target).isSome then
    throw "memory output collision"
  let indices ← source.vars.mapM fun (key,u) => do
    let some (i,_) := s.vars.enum.find? (fun (_,name,_) => name == key)
      | throw s!"missing memory input: {key}"
    if s.vars.lookup key != some u then throw s!"wrong memory unit: {key}"
    pure i
  let applyTerm := fun (xs : List Q) => do
    let inputs ← indices.mapM (fun i => xs.get? i)
    t.value inputs
  return ⟨"@" ++ source.target,0,applyTerm,[scope],.external scope⟩

def Study.withSources (s : Study) (sources : List (String × Study × Term)) :
    Except String (List Term) := do
  let leaves ← sources.mapM fun (scope,src,t) => s.bindMemory src t scope
  let labels := leaves.map Term.text
  if labels.eraseDups.length != labels.length then throw "duplicate memory output"
  return (← s.search leaves).1

def Study.withMemory (s source : Study) (t : Term) : Except String (List Term) :=
  s.withSources [(source.target,source,t)]

def Study.report (s : Study) (winners : List Term) : List String := Id.run do
  let ⟨target,unit,err,_,_,_,holdout,_⟩ := s
  let first :: _ := winners | return ["no compatible expression"]
  let mut report := [s!"minimum cost {first.cost}; {winners.length} candidate(s)"]
  for t in winners do
    report := s!"{target} = {t.text}" :: report
    if let some h := holdout then
      if let some q := t.value h.inputs then
        let verdict := if matchesRow t err h then "compatible" else "conflict"
        report := s!"holdout: predicted {q.n} {unit}; {verdict}" :: report
      else report := "holdout: undefined" :: report
  return report.reverse

def run (args : List String) (data : List (List String)) : Except String (List String) := do
  let s ← parse args data
  let (winners,used) ← s.search []
  let rows := s.report winners
  let some cap := s.limit | return rows
  return s!"search: {used}/{cap} attempts; ops <= {s.ops}" :: rows

end ScienceLean.Language.Symbolic
