import Quantities

namespace ScienceLean.Language.Elementary
open Lean (Rat)

-- Fixed ticks, outward rounding, no float or unchecked narrowing.
private def ticks : Int := 1000000000
-- Integer floors and ceilings expressed without a floating-point model.
def floorDiv (n d : Int) := n / d
def ceilDiv (n d : Int) := -(floorDiv (-n) d)

theorem floorSound (n d : Int) (hd : 0 < d) :
    d * floorDiv n d ≤ n ∧ n < d * floorDiv n d + d := by
  unfold floorDiv
  have e := Int.emod_add_ediv n d
  have l := Int.emod_nonneg n (show d ≠ 0 by omega)
  have u := Int.emod_lt_of_pos n hd
  omega

theorem ceilSound (n d : Int) (hd : 0 < d) :
    d * ceilDiv n d - d < n ∧ n ≤ d * ceilDiv n d := by
  have := floorSound (-n) d hd
  unfold ceilDiv
  rw [Int.mul_neg]
  omega

private def magnitude (x : Rat) := if x < 0 then -x else x

def outward (center radius : Rat) : Int × Int :=
  let l := center - radius
  let h := center + radius
  (floorDiv (l.num*ticks) (Int.ofNat l.den), ceilDiv (h.num*ticks) (Int.ofNat h.den))

-- Only the rounding stage is certified here, not the series remainder.
theorem outwardSound (center radius : Rat)
    (hl : 0 < (center-radius).den) (hu : 0 < (center+radius).den) :
    Int.ofNat (center-radius).den * (outward center radius).1 ≤
        (center-radius).num * 1000000000 ∧
    (center+radius).num * 1000000000 ≤
        Int.ofNat (center+radius).den * (outward center radius).2 := by
  exact ⟨(floorSound _ _ (Int.ofNat_pos.mpr hl)).1,
         (ceilSound _ _ (Int.ofNat_pos.mpr hu)).2⟩

-- The proposal is untrusted. A successful result must satisfy the exact
-- squared inequalities, even if the bisection is replaced or runs out of fuel.
private def propose (n d : Int) : Int × Int := Id.run do
  let mut lo : Int := 0
  let mut hi : Int := 1000000000000001
  for _ in [:51] do
    if hi-lo <= 1 then break
    let m := (lo+hi)/2
    if m*m*d <= n then lo := m else hi := m
  return (lo, if lo*lo*d == n then lo else hi)

def RootSpec (x : Rat) (b : Int × Int) : Prop :=
  let n := x.num * 1000000000 * 1000000000
  let d := Int.ofNat x.den
  0 < d ∧ 0 ≤ b.1 ∧ b.1 ≤ b.2 ∧ b.2 ≤ b.1+1 ∧
    b.1*b.1*d ≤ n ∧ n ≤ b.2*b.2*d

instance (x : Rat) (b : Int × Int) : Decidable (RootSpec x b) := by
  unfold RootSpec
  infer_instance

def root (x : Rat) : Except String (Int × Int) :=
  if x < 0 || x > 1000000000000 then .error "sqrt requires 0 <= x <= 10^12"
  else
    let b := propose (x.num*ticks*ticks) (Int.ofNat x.den)
    if RootSpec x b then .ok b else .error "invalid root bracket"

theorem rootSound {x : Rat} {b : Int × Int} (h : root x = .ok b) : RootSpec x b := by
  unfold root at h
  split at h
  · contradiction
  · dsimp only at h
    split at h
    · cases h; assumption
    · contradiction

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
