# ScienceLib · two historical challenges

`import ScienceLib` exposes the motion lemmas and imports Kinematics and Statistics. Build with `sh check.sh` from the repository root using Lean 4.10.0. The generic rules have no historical names or fixture values. `GreekTests.lean` applies them; these are manually encoded Lean proofs, not automatic theory selection by the CLI.

### Can a faster runner ever pass?

Aristotle reports and criticizes Zeno’s Achilles argument.[1] With natural-number speeds and a finite lead, the faster runner gains at least one distance unit per tick. After at most `gap + 1` ticks the lead is overcome. At speeds 10 and 1 with lead 90, the runners tie at tick 10 and the faster one leads at tick 11. One such time refutes “never”; this does not explain infinite subdivision or assume time itself is discrete.

### Must greater mass imply greater falling speed?

Aristotle discusses weight, resistance and the hypothetical void together.[2] Our test targets a simplified universal claim, not his full argument. From rest in uniform gravity without drag, take the same positive mass in both force laws. Then `m*a = m*g` implies `a = g`. At any common elapsed time the two modeled speeds `a*t` are equal. This conclusion depends on those premises, not on a measurement. Quantities use exact nonnegative integer units; the test also shows why cancellation at zero mass fails.

## Sources

[1] https://classics.mit.edu/Aristotle/physics.6.vi.html — Physics VI.9

[2] https://classics.mit.edu/Aristotle/physics.4.iv.html — Physics IV.8
