science Motor where
input voltage := 12 V
input current := 2 A
input mass := 3 kg
input acceleration := 2 m/s²
input speed := 5 m/s
law inputPower := electric voltage current
law thrust := force mass acceleration
derive mechanical := thrust * speed
input duration := 1 s
derive supplied := inputPower * duration
derive delivered := mechanical * duration
input zero := 0 J
balance motor := zero + supplied - delivered = zero within zero
