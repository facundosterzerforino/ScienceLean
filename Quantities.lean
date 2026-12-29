import Lean
namespace ScienceLean.Language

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

end ScienceLean.Language
