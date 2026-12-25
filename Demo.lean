import ScienceLean
open ScienceLean

def report {u} (p : Prediction u) (r : Reading u) (unitName : String) : String :=
  s!"{r.source}@{r.revision}: predicted {p.expected.value}, observed {r.measured.value} {unitName}, tolerance {p.tolerance.value}; scope {repr p.scope}; {repr (assess p (some r))}"

#eval report cart tracker "cm"
#eval report cart corrected "cm"
#eval report island census "individuals"
#eval report {island with scope := .rejected} census "individuals"
