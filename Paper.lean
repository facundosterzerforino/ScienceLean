import PaperStats
namespace ScienceLean.Language.Paper
open ScienceLib.PaperStats

private def natural (s : String) : Except String Nat := do
  unless 0 < s.length && s.length <= 12 && s.toList.all Char.isDigit do throw "invalid natural"
  let some n := s.toNat? | throw "invalid natural"
  return n

private def decimal (raw : String) : Except String Nat := do
  match raw.splitOn "." with
  | [s] => return (← natural s) * scale
  | [a,b] =>
    if b.length > 6 then throw "expected at most six decimal places"
    return (← natural a) * scale + (← natural b) * 10^(6-b.length)
  | _ => throw "invalid decimal"

private def probability (raw : String) : Except String Nat := do
  let v ← decimal raw
  if v > scale then throw "probability outside [0,1]"
  return v

private def nameOK (s : String) :=
  !s.isEmpty && s.length <= 64 && s.toList.all (fun c => c.isAlphanum || c == '_')

private structure Table where
  name : String
  ids : List String := []
  ps : List Nat := []
  claim : Option String := none
  details : List String := []
  facts : List String := []
  tests : List (Nat × Nat × Nat) := []

private structure Report where
  lines : List String := []
  facts : List String := []

private def conclude (alpha : Nat) (t : Table) (r : Report) : Except String Report := do
  if t.ps.isEmpty then throw "empty table"
  let n := count alpha t.ps
  let total := t.ps.length
  let values := String.intercalate "," (t.ps.reverse.map toString)
  let mut fact := s!"hits {alpha} [{values}] = {n} ∧ ([{values}] : List Nat).length = {total}"
  let mut summary := s!"{t.name}: significant {n}/{total}"
  if !t.tests.isEmpty then
    let tests := t.tests.reverse
    let (up,low,undecided) := tally (tests.map fun (w,h,c) => above w h c)
    let rows := String.intercalate "," (tests.map fun (w,h,c) => s!"({w},{h},{c})")
    fact := fact ++ s!" ∧ totals [{rows}] = ({up},{low},{undecided}) ∧ {up}+{low}+{undecided} = {total}"
    summary := s!"{t.name}: reported significant {n}/{total}; Wald above {up}, below {low}, unresolved {undecided}"
  if let some c := t.claim then
    let (ok,prop) ← if c == "majority" then
        pure (majority n total,s!"2 * {n} > {total}")
      else do
        let k ← natural c
        pure (decide (n = k),s!"{n} = {k}")
    let status := if ok then "consistent" else "conflict"
    summary := summary ++ s!"; claimed {c}; {status}"
    fact := fact ++ (if ok then s!" ∧ ({prop})" else s!" ∧ ¬ ({prop})")
  return ⟨r.lines ++ t.details ++ [summary],r.facts ++ t.facts ++ [fact]⟩

private def record (t : Table) (alpha : Nat) (a id s : String) (rest : List String) :
    Except String Table := do
  if !nameOK id || t.ids.contains id then throw "invalid or duplicate row"
  if t.ps.length >= 64 then throw "too many rows in table"
  let p ← probability s
  let mut facts := t.facts ++ [if p <= alpha then s!"{p} ≤ {alpha}" else s!"{p} > {alpha}"]
  let label := t.name ++ "/" ++ id
  let mut info := t.details
  let mut tail := rest
  if let "significant" :: extra := rest then
    tail := extra
    if p > alpha then info := info ++ [s!"{label}: marked significant; p={s} > {a}; conflict"]
  unless tail.isEmpty do
    let ["or",v,"ci",l,h] := tail | throw "expected or VALUE ci LOWER UPPER"
    let lo ← decimal l
    let hi ← decimal h
    let estimate ← decimal v
    if lo > hi then throw "reversed confidence interval"
    if estimate < lo || estimate > hi then throw "OR outside reported interval"
    let prop := s!"{lo} ≤ 1000000 ∧ 1000000 ≤ {hi}"
    let membership := if includesOne lo hi then prop else s!"¬ ({prop})"
    facts := facts ++ [s!"{lo} ≤ {estimate} ∧ {estimate} ≤ {hi} ∧ ({membership})"]
    let verdict := if includesOne lo hi then "includes" else "excludes"
    info := info ++ [s!"{label}: OR {v}; CI [{l},{h}] {verdict} 1"]
  return {t with ids := id :: t.ids, ps := p :: t.ps, details := info, facts := facts}

private def halfTick (s : String) : Nat :=
  let places := ((s.splitOn ".").getD 1 "").length
  halfWidth (10^(6-places))

private def showTail (q : Nat) : String :=
  if q >= 1000 then "1.000" else "0." ++ ((toString (1000+q)).drop 1)

private def wald (diagnostics : Bool) (t : Table) (alpha : Nat) (a id stat dfRaw raw : String)
    (rest : List String) : Except String Table := do
  if alpha != 50000 then throw "Wald requires alpha 0.05"
  unless rest == [] || rest == ["significant"] do throw "invalid Wald suffix"
  let updated ← record t alpha a id raw rest
  let w ← decimal stat
  let p ← probability raw
  let df ← natural dfRaw
  let some cut := critical95 df | throw "Wald requires df 1..10"
  let result := above w (halfTick stat) cut
  let decision := waldDecision w (halfTick stat) cut p (halfTick raw) alpha
  let status := match decision with
    | none => "unresolved"
    | some true => "consistent"
    | some false => "conflict"
  let mut line := s!"{t.name}/{id}: Wald {stat} df={df} p={raw}; threshold {status}"
  if diagnostics then
    if let some q := tailApprox w df then
      line := line ++ s!"; approx p={showTail q}"
      -- A same-side discrepancy need not change the threshold decision.
      -- Use the whole printed Wald rounding band, with 0.0005 extra on
      -- both endpoints for the diagnostic's own three-place rounding.
      if status == "consistent" then
        if let some lower := tailApprox (w+halfTick stat) df then
          if let some upper := tailApprox (w-halfTick stat) df then
            let allowance := halfTick raw + 500
            if p + allowance < lower*1000 || p > upper*1000 + allowance then
              line := line ++ "; numeric mismatch (approx)"
      if status == "conflict" && df != 1 && tailApprox w 1 == some (p/1000) && p % 1000 == 0 then
        line := line ++ "; check df=1"
    else line := line ++ "; approximation unavailable"
  let h := halfTick stat
  let side := match result with
    | some true => s!"{w} > {cut} * 1000 + 500 + {h}"
    | some false => s!"{w} + {h} + 500 < {cut} * 1000"
    | none => s!"{w} ≤ {cut} * 1000 + 500 + {h} ∧ {w} + {h} + 500 ≥ {cut} * 1000"
  let expected := match decision with
    | none => "none"
    | some true => "some true"
    | some false => "some false"
  let fact := s!"cuts.get? ({df} - 1) = some {cut} ∧ {side} ∧ " ++
    s!"verdict {w} {h} {cut} {p} {halfTick raw} {alpha} = {expected}"
  return { updated with
    details := updated.details ++ [line]
    tests := (w,h,cut) :: t.tests
    facts := updated.facts ++ [fact] }

private def parse (diagnostics : Bool) (args : List String) (data : List (List String)) : Except String Report := do
  let [a] := args | throw "expected significance_threshold ALPHA"
  let alpha ← probability a
  if alpha == 0 || alpha == scale then throw "alpha must be strictly between zero and one"
  if data.length > 1024 then throw "too many audit rows"
  let mut tables : List String := []
  let mut current : Table := { name := "" }
  let mut report : Report := {}
  for row in data do
    match row with
    | ["table",name] =>
      if !nameOK name || tables.contains name then throw "invalid or duplicate table"
      unless tables.isEmpty do report ← conclude alpha current report
      current := { name := name }
      tables := name :: tables
    | _ =>
      if tables.isEmpty then throw "expected table"
      if current.claim.isSome then throw "claim must close table"
      match row with
      | "wald" :: id :: stat :: "df" :: d :: "p" :: s :: tail =>
        if current.tests.length != current.ps.length then throw "mixed table types"
        current ← wald diagnostics current alpha a id stat d s tail
      | "p" :: id :: s :: tail =>
        unless current.tests.isEmpty do throw "mixed table types"
        current ← record current alpha a id s tail
      | ["claim","majority"] => current := {current with claim := some "majority"}
      | ["claim","significant_models","=",c] =>
        let _ ← natural c
        current := { current with claim := some c }
      | _ => throw "invalid audit row"
  conclude alpha current report

def run (args : List String) (data : List (List String)) : Except String (List String) := do
  return (← parse true args data).lines

def exactReport (args : List String) (data : List (List String)) : Except String (List String) := do
  return (← parse false args data).lines

-- No input names or raw literals are emitted. Only integer facts, never floats.
def emit (args : List String) (data : List (List String)) : Except String (List String) := do
  let r ← parse false args data
  let header := ["import Lean", "namespace AuditCertificate",
    "-- Millionths for inputs. External chi-square 95% cutoffs in thousandths, df 1..10.",
    "def cuts : List Nat := [3841,5991,7815,9488,11070,12592,14067,15507,16919,18307]",
    "def hits (a : Nat) (xs : List Nat) := (xs.filter (fun p => decide (p ≤ a))).length",
    "def direction (w h c : Nat) : Option Bool :=",
    "  if 1000*c+500+h < w then some true else if w+h+500 < 1000*c then some false else none",
    "def totals (ts : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=",
    "  let xs := ts.map fun (w,h,c) => direction w h c",
    "  ((xs.filter (fun s => decide (s = some true))).length,",
    "   (xs.filter (fun s => decide (s = some false))).length,",
    "   (xs.filter (fun s => decide (s = none))).length)",
    "def reportedSide (p r a : Nat) : Option Bool :=",
    "  if p+r ≤ a then some true else if a+r < p then some false else none",
    "def verdict (w h c p r a : Nat) : Option Bool := do",
    "  let hi ← direction w h c",
    "  let sig ← reportedSide p r a",
    "  return hi == sig"]
  let proofs := r.facts.enum.map fun (i,prop) =>
    s!"theorem audit_{i+1} : {prop} := by decide\n#print axioms audit_{i+1}"
  return header ++ proofs ++ ["end AuditCertificate"]

end ScienceLean.Language.Paper
