import ScienceLean
open ScienceLean
#print axioms position_preserves_distance
#print axioms speed_preserves_census

def revised := (replay initial (.position corrected)).state
def adjusted := replay revised (.speed ⟨225⟩)
#guard adjusted.steps == [.distance, .motionCheck]
#guard adjusted.state.distance.value == 900
#guard adjusted.state.motionCheck == .within
#guard (replay revised (.position tracker)).state.motionCheck == .within
#guard (replay adjusted.state (.migration .rejected)).steps == [.populationCheck]
#guard (replay adjusted.state (.migration .rejected)).state.populationCheck == .outOfScope
#guard (replay initial (.migration .unknown)).state.populationCheck == .unresolved
#guard (replay initial (.position corrected)).steps == [.motionCheck]
#guard (replay initial (.position corrected)).state.motionCheck == .outside
