import Laws
open ScienceLib.Laws
#guard (evaluate "force" [(3,"kg"),(4,"m/s²")]).toOption == some (12,"N")
#guard (evaluate "force" [(3,"s"),(4,"m/s²")]).toOption.isNone
#guard (evaluate "gravity" [(36,"m³/s²"),(3,"m")]).toOption == some (4,"m/s²")
#guard (evaluate "gravity" [(36,"m³/s²"),(0,"m")]).toOption.isNone
#guard (evaluate "ohm" [(2,"A"),(6,"Ω")]).toOption == some (12,"V")
#guard (evaluate "electric" [(12,"V"),(2,"A")]).toOption == some (24,"W")
#guard (evaluate "joule" [(2,"A"),(6,"Ω")]).toOption == some (24,"W")
#guard (evaluate "wave" [(3,"m"),(4,"Hz")]).toOption == some (12,"m/s")
#guard (evaluate "medium" [(2,"1")]).toOption == some (149896229,"m/s")
#guard (evaluate "carnot" [(600,"K"),(300,"K")]).toOption == some (1/2,"1")
#guard (evaluate "carnot" [(300,"K"),(600,"K")]).toOption.isNone
#guard (evaluate "entropy" [(30,"J"),(300,"K")]).toOption == some (1/10,"J/K")
#guard (evaluate "bayes" [(1/10,"1"),(9/10,"1"),(1/10,"1")]).toOption == some (1/2,"1")
#guard (evaluate "bayes" [(2,"1"),(1,"1"),(1,"1")]).toOption.isNone
#guard (evaluate "bayes" [(1/2,"1"),(0,"1"),(0,"1")]).toOption.isNone
#print axioms inconsistent
#print axioms inverseSquare
#print axioms resistivePower
#print axioms entropyBound
#print axioms speedDeterminesFrequency
#print axioms posteriorBound
#guard revisions [["A","B"],["A","C"]] == [["B","C"],["A"]]
#print axioms minimumExpansion
