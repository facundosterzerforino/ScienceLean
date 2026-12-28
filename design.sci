science Fall where
input mu := 36 m³/s²
input radius := 1 m
input scale := 36 m²
input time := 1 s
derive t2 := time * time
derive factor := scale / t2
derive proposed := factor / radius
law reference := gravity mu radius
design proposed vs reference varying radius from 1 to 3 step 0.5 m error 1 m/s²
