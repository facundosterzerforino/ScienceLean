import ScienceLean
open ScienceLean

def correction := replay initial (.position corrected)
def alternative := replay correction.state (.speed ⟨225⟩)
#eval (correction.steps, correction.state.distance.value, correction.state.motionCheck)
#eval (alternative.steps, alternative.state.distance.value, alternative.state.motionCheck)

def report {u} (p : Prediction u) (r : Reading u) (unitName : String) : String :=
  s!"{r.source}@{r.revision}: predicted {p.expected.value}, observed {r.measured.value} {unitName}, tolerance {p.tolerance.value}; scope {repr p.scope}; {repr (assess p (some r))}"

#eval report cart tracker "cm"
#eval report cart corrected "cm"
#eval report island census "individuals"
#eval report {island with scope := .rejected} census "individuals"
