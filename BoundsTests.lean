import Bounds
open ScienceLib.Bounds
#guard classify 10 15 16 19 == .below 1
#guard classify 10 15 15 19 == .overlap
#guard classify 10 15 11 12 == .overlap
#guard classify (-3) (-1) (-8) (-6) == .above 3
#guard classify 4 2 3 4 == .invalid
#print axioms gapSound
#print axioms overlapWitness

#print axioms reverseGapSound
#print axioms sumBounds
#print axioms differenceBounds
