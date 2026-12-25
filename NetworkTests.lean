import Network
open ScienceLean.Network

def twice : Formula Nat := ⟨"double", ["x"], fun
  | [x] => .ok (2*x)
  | _ => .error "expected one number"⟩
def basic := (match build [("x", 4)] [twice] with
  | .ok g => lookup g "double" == some 8
  | .error _ => false)
#guard basic

def fails {α} : Except String α → Bool
  | .error _ => true
  | _ => false
#guard fails (build [("x", 1)] [twice, twice])
#guard fails (build [] [twice])
#guard fails (build [] [twice, {twice with name := "x", parents := ["double"]}])

def power : Formula Nat := ⟨"watts", ["volts", "amps"], fun
  | [v, i] => .ok (v*i)
  | _ => .error "expected voltage and current"⟩
def energy := {power with name := "joules", parents := ["watts", "seconds"]}
def experiment : Except String Bool := do
  let g ← build [("volts", 12), ("amps", 2), ("seconds", 5), ("x", 3)] [energy, twice, power]
  let h ← revise g "amps" 3
  return lookup g "joules" == some 120 && lookup h "joules" == some 180 &&
    h.steps == ["watts", "joules"] && lookup h "double" == some 6 &&
    fails (revise g "watts" 0) && fails (revise g "unknown" 0)
#guard experiment.toOption == some true
