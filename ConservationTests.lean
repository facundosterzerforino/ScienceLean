import Conservation
open ScienceLib.Budget

-- Each of the following cases uses a common exact tick within the model.
#guard assess 50 0 4 50 0 == .missingSupply 4
#guard assess 50 0 4 46 0 == .compatible
#guard assess 50 0 4 44 1 == .missingSink 1
#guard assess 50 0 4 44 2 == .compatible
#guard assess 50 0 4 48 2 == .compatible
#guard assess 50 0 4 49 2 == .missingSupply 1

-- Any admissible correction needs at least four additional units of supply.
example (supply sink : Nat) (h : fits 50 0 5 50 1 supply sink) : 4 ≤ supply :=
  supplyNecessary 50 0 5 50 1 4 supply sink (by decide) h

-- A machine which ends the cycle unchanged cannot generate net energy.
example (stock work waste : Nat) (h : stock = stock + work + waste) : work = 0 :=
  noFreeOutput stock work waste h
#print axioms supplyNecessary
#print axioms sinkNecessary
#print axioms compatibleIff
#print axioms noFreeOutput
