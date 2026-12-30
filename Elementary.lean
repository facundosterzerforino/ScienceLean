import Quantities

namespace ScienceLean.Language.Elementary
open Lean (Rat)

-- Fixed ticks, outward rounding, no float or unchecked narrowing.
private def ticks : Int := 1000000000
private def down (x : Rat) : Int := (x.num * ticks) / (Int.ofNat x.den)
private def magnitude (x : Rat) := if x < 0 then -x else x

private def outward (center radius : Rat) : Int × Int :=
  (down (center-radius), -(down (-(center+radius))))

-- Bisection on integer ticks with checked final inequalities.
private def root (x : Rat) : Except String (Int × Int) := do
  if x < 0 || x > 1000000000000 then throw "sqrt requires 0 <= x <= 10^12"
  let n := x.num * ticks * ticks
  let d := Int.ofNat x.den
  let mut lo : Int := 0
  let mut hi : Int := 1000000000000001
  for _ in [:51] do
    if hi-lo <= 1 then break
    let m := (lo+hi)/2
    if m*m*d <= n then lo := m else hi := m
  if lo < 0 || hi != lo+1 || lo*lo*d > n || hi*hi*d <= n then throw "invalid root bracket"
  return (lo,if lo*lo*d == n then lo else hi)

-- 2 atanh(z), |z| <= 1/3. Bound the omitted odd powers geometrically.
private def logarithm (x : Rat) : Except String (Int × Int) := do
  if x < 1/2 || x > 2 then throw "log requires 1/2 <= x <= 2"
  let z := (x-1)/(x+1)
  let mut power := z
  let mut value : Rat := 0
  for i in [:12] do
    value := value + 2*power / (Lean.mkRat (2*i+1) 1)
    power := power*z*z
  return outward value (2*magnitude power/(25*(1-z*z)))

-- Absolute terms of all three tails are bounded by the exponential tail.
-- After degree 16 the ratio is <= 1/18, so twice term 17 suffices.
private def series (op : String) (x : Rat) : Except String (Int × Int) := do
  if magnitude x > 1 then throw "series requires |x| <= 1"
  let mut term : Rat := 1
  let mut value : Rat := 0
  for i in [:17] do
    if op == "exp" then value := value + term
    else if (op == "sin" && i % 2 == 1) || (op == "cos" && i % 2 == 0) then
      value := value + (if i % 4 < 2 then term else -term)
    term := term*x / (Lean.mkRat (i+1) 1)
  return outward value (2*magnitude term)

private def row (fields : List String) : Except String String := do
  let ["bound",op,raw,u,"->",v] := fields | throw "expected bound FUNCTION x UNIT -> UNIT"
  if raw.length > 24 then throw "expected at most 24 numeric characters"
  let x ← quantity raw u
  let y ← quantity "1" v
  let (lo,hi) ← if op == "sqrt" then do
    unless x.dim == y.dim.map (fun e => 2*e) do throw "expected squared input unit"
    root x.n
  else do
    unless u == "1" && v == "1" do throw "expected dimensionless input and output"
    match op with
    | "log" => logarithm x.n
    | "exp" | "sin" | "cos" => series op x.n
    | _ => throw "unknown elementary function"
  if hi < lo || hi-lo > 2 then throw "elementary bound too wide"
  return s!"{op}: enclosure [{lo},{hi}] * 1e-9 {v}"

def run (rows : List (List String)) : Except String (List String) := do
  if rows.isEmpty || rows.length > 64 then throw "expected 1 to 64 bound rows"
  rows.mapM row

end ScienceLean.Language.Elementary
