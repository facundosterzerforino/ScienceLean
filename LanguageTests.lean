import Language
open ScienceLean.Language
def compareCase := "science Timing where\ninput a := -0.2 s\ninput ra := 0.1 s\ninput b := 0.2 s\ninput rb := 0.1 s\ncompare time := a ± ra vs b ± rb"
#guard (run compareCase).toOption == some ["time: first below by >= 1/5 s"]
#guard (run (compareCase.replace "a ± ra vs b ± rb" "b ± rb vs a ± ra")).toOption == some ["time: first above by >= 1/5 s"]
#guard (run (compareCase.replace "0.1 s" "0.2 s")).toOption == some ["time: intervals overlap"]
#guard (run (compareCase.replace "0.1 s" "-0.1 s")).toOption.isNone
#guard (run (compareCase.replace "0.1 s" "0.1 m")).toOption.isNone
def engine := "science Cycle where\ninput stored := 2.5 J\ninput feed := 0 J\ninput work := 1.25 J\ninput cap := 0.05 J\nbalance energy := stored + feed - work = stored within cap"
#guard (run engine).toOption == some ["energy: missing supply >= 6/5 J"]
#guard (run (engine.replace "1.25 J" "0.05 J")).toOption == some ["energy: compatible"]
#guard (run (engine.replace "0.05 J" "0.05 W")).toOption.isNone
#guard (run (engine.replace "1.25 J" "-1 J")).toOption.isNone
def auditCase := "science T where\ninput x := 3 m/s\ninput t := 4 s\nderive d := x * t\nclaim d := 15 m ± 1 m"
#guard (run auditCase).toOption == some ["d = 12 m", "d: contradiction under stated premises (computed 12 m, claimed 15 ± 1 m)"]
#guard (run (auditCase.replace "15 m" "13 m")).toOption == some ["d = 12 m", "d: consistent under stated premises"]
#guard (run (auditCase.replace "claim d" "claim x")).toOption.isNone
#guard (run (auditCase.replace "claim" "observe")).toOption == some ["d = 12 m", "d: outside"]
def series := "science T where\ninput x := 2 m\nnormal x := 1 m sigma 1 m\nnormal x := 5 m sigma 2 m"
#guard (run series).toOption == some ["x: within 2 sigma", "x: within 2 sigma", "x: n=2 weighted mean=9/5 m; chi-square=13/4"]
#guard (review "Speed 3 m/s" "science T where\ninput x := 4 m/s | Speed 3 m/s").toOption.isNone
#guard (review "Speed 13 m/s" "science T where\ninput x := 3 m/s | Speed 13 m/s").toOption.isNone
def ratioCase := "science T where\ninput dt := 2 s\ninput x := 6 m\nseek speed := 3 m/s ± 0 m/s"
#guard (run ratioCase).toOption == some ["candidate only: speed := x / dt (3 m/s)"]
#guard (run (ratioCase.replace "2 s" "0 s")).toOption == some ["speed: no matching expression"]
def motion := "science T where\ninput x := -1.5 m\ninput t := 3 s\nderive speed := x / t\n"
#guard (run motion).toOption == some ["speed = -1/2 m/s"]
#guard (run (motion ++ "derive area := x * x")).toOption == some ["speed = -1/2 m/s", "area = 9/4 m²"]
#guard (run (motion.replace "3 s" "0 s")).toOption.isNone
#guard (run "science T where\ninput x := 0.1 m\ninput y := 0.2 m\nderive z := x + y\nobserve z := 0.3 m ± 0 m").toOption == some ["z = 3/10 m", "z: within"]
#guard (review "Speed 3 m/s" "science T where\ninput x := 3 m/s | Speed 3 m/s").toOption.isSome
#guard (review "Speed 3 m/s" "science T where\ninput x := 3 m/s | invented").toOption.isNone
def sample := "science Cart where\ninput speed := 3 m/s\ninput time := 4 s\nseek distance := 13 m ± 1 m"
#guard (run sample).toOption == some ["candidate only: distance := speed * time (12 m)"]
#guard (run (sample.replace "13 m" "16 m")).toOption == some ["distance: no matching expression"]
#guard (run (sample.replace "seek distance := 13 m ± 1 m" "normal time := 8 s sigma 2 s")).toOption == some ["time: within 2 sigma"]
def trial := "science Test where\ninput a := 2 A\ninput v := 12 V\nderive p := a * v\n"
#guard (run (trial ++ "observe p := 23 W ± 1 W")).toOption == some ["p = 24 W", "p: within"]
#guard (run (trial ++ "observe p := 23 W ± 1 V")).toOption == none
#guard (run (trial ++ "observe p := 23 W ± -1 W")).toOption == none
#guard (run (trial ++ "observe p := 23 W ± 0 W\nobserve p := 24 W ± 0 W")).toOption == some ["p = 24 W", "p: outside", "p: within", "p: disjoint observations"]
#guard (run "science T where\ninput x := 3 m\ninput y := 4 s\nderive z := x + y").toOption == none
#guard (run "science T where\ninput x := 3 m\ninput y := 4 m\nderive z := x + y").toOption == some ["z = 7 m"]
def loadModel := "science Load where\ninput i := 2 A\ninput r := 6 Ω\ninput v := 10 V\nlaw source for heat := electric v i\nlaw resistor for heat := joule i r"
#guard (run loadModel).toOption == some ["source = 20 W", "resistor = 24 W", "heat: conflict source vs resistor (20 vs 24 W)"]
#guard (run (loadModel.replace "10 V" "12 V")).toOption == some ["source = 24 W", "resistor = 24 W", "heat: agree source vs resistor"]
#guard (run (loadModel.replace "joule" "ohm")).toOption.isNone
#guard (run "science Engine where\ninput h := 600 K\ninput c := 300 K\nlaw efficiency := carnot h c").toOption == some ["efficiency = 1/2 1"]
#guard (run "science Earth where\ninput mu := 36 m³/s²\ninput r := 3 m\ninput m := 2 kg\nlaw weight := force m g\nlaw g := gravity mu r").toOption == some ["g = 4 m/s²", "weight = 8 N"]
def probe := "science Load where\naudit power := 20 W ± 0 W using voltage current resistance\ninput current := 2 A\ninput resistance := 6 Ω\ninput voltage := 10 V"
#guard (run probe).toOption == some ["power: within via electric(voltage,current) = 20 W if DC passive sign", "power: conflict via electric(ohm(current,resistance),current) = 24 W if ideal resistor; DC passive sign", "power: conflict via joule(current,resistance) = 24 W if ideal resistor"]
#guard (run (probe.replace "voltage current resistance" "current")).toOption == some ["power: insufficient inputs"]
#guard (run (probe.replace "voltage current resistance" "current resistance voltage power" )).toOption.isNone
#guard (run (probe.replace "10 V" "10 A")).toOption.isNone
#guard (run (probe.replace "20 W" "20 J")).toOption.isNone
#guard (run (probe.replace "6 Ω" "-6 Ω")).toOption.isNone
#guard (run "science Fall where\ninput mu := 36 m³/s²\ninput radius := 3 m\ninput mass := 2 kg\naudit force := 7 N ± 1 N using mass radius mu").toOption == some ["force: within via force(mass,gravity(mu,radius)) = 8 N if point source radial magnitude; constant mass on one axis"]
#guard (run ((probe ++ "\ninput power := 20 W").replace "using voltage" "using power voltage")).toOption.isNone
#guard (run (probe.replace "0 W using" "-1 W using")).toOption.isNone
#guard (run "science Light where\ninput index := 2 1\ninput frequency := 100 Hz\ninput wavelength := 2 m\naudit phaseSpeed := 200 m/s ± 0 m/s using index frequency wavelength").toOption == some ["phaseSpeed: within via wave(wavelength,frequency) = 200 m/s if same wave", "phaseSpeed: conflict via medium(index) = 149896229 m/s if phase index at wave frequency"]
#guard (run "science T where\ninput hot := 600 K\ninput cold := 300 K\naudit idealEfficiency := 0.5 1 ± 0 1 using hot cold").toOption == some ["idealEfficiency: within via carnot(hot,cold) = 1/2 1 if reversible two-reservoir engine"]
#guard (run "science T where\ninput heat := 30 J\ninput temperature := 300 K\naudit entropyChange := 0.1 J/K ± 0 J/K using heat temperature").toOption == some ["entropyChange: within via entropy(heat,temperature) = 1/10 J/K if reversible isothermal transfer"]
#guard (run "science B where\ninput prior := 0.1 1\ninput likelihood := 0.9 1\ninput alternative := 0.1 1\naudit posterior := 0.9 1 ± 0 1 using prior likelihood alternative").toOption == some ["posterior: conflict via bayes(prior,likelihood,alternative) = 1/2 1 if complementary hypotheses"]
def diag := probe.replace "audit" "diagnose"
#guard (run diag).toOption == some ["power: minimum extra tolerance 4 W", "power: prediction spread 4 W; claim changes alone cannot reconcile", "power: reconsider ideal resistor"]
#guard (run (diag.replace "0 W using" "4 W using")).toOption == some ["power: minimum extra tolerance 0 W", "power: prediction spread 4 W; claim changes alone cannot reconcile", "power: reconsider ideal resistor", "power: reconsider DC passive sign"]
#guard (run (diag.replace "voltage current resistance" "current")).toOption == some ["power: insufficient inputs"]
#guard (run (diag.replace "20 W ± 0 W using voltage current resistance" "21 W ± 0.5 W using voltage current")).toOption == some ["power: minimum extra tolerance 1/2 W", "power: reconsider DC passive sign (no prediction remains)"]
#guard (run ((diag.replace "10 V" "12 V").replace "20 W" "24 W")).toOption == some ["power: consistent under stated premises"]
def sweep := "science Fall where\ninput mu := 36 m³/s²\ninput radius := 1 m\ninput scale := 36 m²\ninput time := 1 s\nderive t2 := time * time\nderive factor := scale / t2\nderive proposed := factor / radius\nlaw reference := gravity mu radius\ncounterexample proposed vs reference varying radius from 1 to 3 step 1 m"
#guard (run sweep).toOption.map List.getLast? == some (some "counterexample at radius = 2 m: proposed = 18 m/s² vs reference = 9 m/s²")
#guard (run ((sweep.replace "proposed vs" "reference vs").replace "3 step 1" "1.3 step 0.1")).toOption.map List.getLast? == some (some "no counterexample in 4 sampled points (not a proof)")
#guard (run (sweep.replace "step 1" "step 0")).toOption.isNone
#guard (run (sweep.replace "step 1 m" "step 1 s")).toOption.isNone
#guard (run (sweep.replace "to 3" "to 1001")).toOption.isNone
#guard (run (sweep.replace "from 1" "from 0")).toOption.isNone
#guard (run (sweep.replace "proposed vs" "radius vs")).toOption.isNone
def designCase := ((sweep.replace "counterexample" "design").replace "step 1 m" "step 0.5 m") ++ " error 1 m/s²"
#guard (run designCase).toOption.map List.getLast? == some (some "best of 5: radius = 2 m; proposed [17,19] vs reference [8,10] m/s²; gap 7 m/s²")
#guard (run (designCase.replace "error 1" "error 4.5")).toOption.map List.getLast? == some (some "no disjoint readings in 5 points; need error < 9/2 m/s²")
#guard (run (designCase.replace "error 1" "error -1")).toOption.isNone
#guard (run (designCase.replace "error 1 m/s²" "error 1 m")).toOption.isNone
#guard (run (designCase.replace "proposed vs" "reference vs")).toOption.map List.getLast? == some (some "identical predictions in 5 points")
