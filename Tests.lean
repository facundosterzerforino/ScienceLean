import ScienceLean
open ScienceLean
#guard assess cart (some tracker) == .within
#guard assess cart (some corrected) == .outside
#guard assess cart (some {tracker with measured := ⟨1220⟩}) == .within
#guard assess cart (some {tracker with measured := ⟨1221⟩}) == .outside
#guard assess cart (some {tracker with caseId := "B"}) == .wrongCase
#guard assess cart none == .untested
#guard assess island (some census) == .within
#guard assess {island with scope := .unknown} (some census) == .unresolved
#guard assess {island with scope := .rejected} (some census) == .outOfScope
#guard (population 1 0 2).isNone
example : True := by
  fail_if_success have bad := assess cart (some census)
  trivial
#print axioms cartLaw
#print axioms growth
