import Lean
namespace ScienceLean.Statistics

-- Measurements with independent, known positive standard deviations.
def summary (prediction : Lean.Rat) (samples : List (Lean.Rat × Lean.Rat)) :
    Option (Lean.Rat × Lean.Rat) := do
  guard (samples.length >= 2)
  let mut weights : Lean.Rat := 0
  let mut total : Lean.Rat := 0
  let mut chi : Lean.Rat := 0
  for (x,s) in samples do
    guard (s > 0)
    let w := 1 / (s*s)
    weights := weights + w
    total := total + w*x
    chi := chi + w*(x-prediction)*(x-prediction)
  return (total/weights, chi)

end ScienceLean.Statistics
