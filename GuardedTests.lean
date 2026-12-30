import Guarded
open ScienceLean.Language.Symbolic

-- Canceling an observed factor must not remove the excluded input.
def cancelled : Recipe := .binary "/" (.binary "*" (.input 0) (.input 1)) (.input 1)
#guard (Guarded.eval [(3,2),(-2,1)] cancelled) == some (-6,-4)
#guard (Guarded.eval [(3,2),(0,1)] cancelled).isNone
def nested : Recipe := .binary "/" (.input 0) (.binary "/" (.input 1) (.input 2))
#guard (Guarded.eval [(1,3),(1,2),(0,7)] nested).isNone
#guard (Guarded.eval [(1,3),(0,2),(5,7)] nested).isNone
#guard (Guarded.eval [(1,3),(1,2),(5,7)] nested) == some (10,21)
#guard (Guarded.eval [(3,0),(1,1)] cancelled).isNone
#guard (Guarded.eval [(1,2)] cancelled).isNone
#guard (Guarded.eval [(1,2)] (.external "unknown")).isNone
#guard (Guarded.eval [(1,2)] (.scale (Lean.mkRat (-2) 3) (.input 0))) == some (-2,6)
#print axioms Guarded.cancelFactor
#print axioms Guarded.divideQuotient
#print axioms Guarded.innerPole
