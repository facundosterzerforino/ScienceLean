import Lean

namespace ScienceLean.Discovery
open Lean (Rat)

structure Point where
  x : Rat
  y : Rat

structure Model where
  power : Int
  lo : Rat
  hi : Rat

def powers : List Int := [-2,-1,0,1,2,3]

-- The language restricts x to strictly positive values, so the scale
-- is positive for every exponent (including inverse powers).
private def scale (x : Rat) (p : Int) : Rat :=
  let a := (List.replicate p.natAbs x).foldl (· * ·) 1
  if p < 0 then 1 / a else a

private def band (e : Rat) (pt : Point) (p : Int) : Model :=
  let a := scale pt.x p
  ⟨p, (pt.y - e) / a, (pt.y + e) / a⟩

def refineModels (ms : List Model) (e : Rat) (pt : Point) : List Model :=
  ms.filterMap fun m =>
    let b := band e pt m.power
    let lo := if m.lo > b.lo then m.lo else b.lo
    let hi := if m.hi < b.hi then m.hi else b.hi
    if lo <= hi then some ⟨m.power, lo, hi⟩ else none

def fit (first : Point) (rest : List Point) (e : Rat) : List Model :=
  rest.foldl (fun ms pt => refineModels ms e pt) (powers.map (band e first))

private def separated (ms : List Model) (e x : Rat) : Nat := Id.run do
  let mut prior : List (Rat × Rat) := []
  let mut count := 0
  for m in ms do
    let a := scale x m.power
    let lo := m.lo * a - e
    let hi := m.hi * a + e
    for (l,h) in prior do
      if h < lo || hi < l then count := count + 1
    prior := (lo,hi) :: prior
  return count

/-- Planning sees only the settings, never the unrevealed readings. -/
def choose (ms : List Model) (e : Rat) (settings : List Rat) : Option (Rat × Nat) := Id.run do
  let mut best : Option (Rat × Nat) := none
  let mut score := 0
  for x in settings do
    let n := separated ms e x
    if n > score || (n == score && best.any (fun b => x < b.1)) then
      score := n
      best := some (x,n)
  return best

structure Probe where
  point : Point
  score : Nat
  remaining : Nat

def explore (initial : List Model) (e : Rat) (pool : List Point) (budget : Nat) :
    List Model × List Probe × String := Id.run do
  let mut ms := initial
  let mut log : List Probe := []
  let mut pending := pool
  for _ in [:budget] do
    if ms.length < 2 || pending.isEmpty then break
    let some (x,n) := choose ms e (pending.map Point.x) | break
    let some pt := pending.find? (fun pt => pt.x == x) | break
    ms := refineModels ms e pt
    log := ⟨pt,n,ms.length⟩ :: log
    pending := pending.filter (fun p => p.x != x)
  let reason := if ms.isEmpty then "no compatible power" else if ms.length == 1 then ""
    else if pending.isEmpty then "ambiguous: pool exhausted"
    else if log.length == budget then "ambiguous: budget reached"
    else "ambiguous: no separated pairs"
  return (ms,log.reverse,reason)

end ScienceLean.Discovery
