import PaperStats
import Evidence

-- Recompile the independently checked certificate as a module. These proofs
-- apply to arbitrary inputs, not just the finite fixture that supplied it.
open ScienceLib.PaperStats AuditCertificate

theorem linkCount (a : Nat) (xs : List Nat) : hits a xs = count a xs := rfl

theorem linkTotals (rows : List (Nat × Nat × Nat)) :
    totals rows = tally (rows.map fun (w,h,c) => above w h c) := rfl

theorem linkDecision (w h c p r a : Nat) :
    verdict w h c p r a = waldDecision w h c p r a := rfl

theorem linkCut (df : Nat) :
    ((cuts.get? (df-1)).filter (fun _ => df != 0)) = critical95 df := rfl

#print axioms linkCount
#print axioms linkTotals
#print axioms linkDecision
#print axioms linkCut
