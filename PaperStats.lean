import Lean

namespace ScienceLib.PaperStats

-- Fixed decimal ticks. Preserve the author's inclusive threshold.
def scale : Nat := 1000000

def count (alpha : Nat) (ps : List Nat) : Nat :=
  (ps.filter fun p => decide (p ≤ alpha)).length

def majority (k n : Nat) := decide (2*k > n)

def includesOne (low high : Nat) := decide (low ≤ scale ∧ scale ≤ high)

-- Complement computed independently, including p = alpha only in count.
def misses (a : Nat) (xs : List Nat) : Nat :=
  (xs.filter fun p => decide (a < p)).length

theorem countPartition (a : Nat) (xs : List Nat) :
    count a xs + misses a xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    unfold count misses at *
    by_cases h : p ≤ a
    · simp [List.filter, h, Nat.not_lt.mpr h]; omega
    · simp [List.filter, h, Nat.lt_of_not_ge h]; omega

theorem countMonotone {a b : Nat} (hab : a ≤ b) (xs : List Nat) :
    count a xs ≤ count b xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons p xs ih =>
    unfold count at *
    by_cases ha : p ≤ a
    · simp [List.filter, ha, Nat.le_trans ha hab]; omega
    · by_cases hb : p ≤ b <;> simp [List.filter, ha, hb] <;> omega

theorem majoritySpec (a : Nat) (xs : List Nat) :
    majority (count a xs) xs.length = true ↔ misses a xs < count a xs := by
  have := countPartition a xs
  simp only [majority, decide_eq_true_eq]
  omega

theorem excludesOneSpec (l h : Nat) :
    includesOne l h = false ↔ h < scale ∨ scale < l := by
  simp only [includesOne, decide_eq_false_iff_not]
  omega

-- Independent additive semantics: a hit contributes exactly one.
theorem countSpec (a : Nat) (xs : List Nat) :
    count a xs = xs.foldr (fun p n => (if p ≤ a then 1 else 0) + n) 0 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    unfold count at *
    by_cases h : p ≤ a <;> simp [List.filter, List.foldr, h, ih, Nat.add_comm]

theorem includesOneSpec (l h : Nat) :
    includesOne l h = true ↔ l ≤ scale ∧ scale ≤ h := by
  simp [includesOne]

-- Round a decimal half-unit outwards, including an odd number of ticks.
def halfWidth (unit : Nat) : Nat := (unit + 1) / 2

theorem halfWidthSound (unit : Nat) :
    unit ≤ 2 * halfWidth unit ∧ 2 * halfWidth unit ≤ unit + 1 := by
  unfold halfWidth
  omega

namespace Printed

-- Positions are counted from the right. Evaluation uses a left-to-right
-- accumulator, so the mathematical specification does not repeat its code.
def positional : List Char → Nat
  | [] => 0
  | c :: cs => (c.toNat - 48) * 10^cs.length + positional cs

def digits (cs : List Char) (start : Nat) : Nat :=
  cs.foldl (fun n c => n * 10 + (c.toNat - 48)) start

theorem digitsSound (cs : List Char) (n : Nat) :
    digits cs n = n * 10^cs.length + positional cs := by
  induction cs generalizing n with
  | nil => simp [digits, positional]
  | cons c cs ih =>
    change digits cs (n * 10 + (c.toNat - 48)) = _
    rw [ih, List.length_cons, Nat.pow_succ, positional, Nat.add_mul,
        Nat.mul_assoc, Nat.mul_comm 10 (10^cs.length), Nat.add_assoc]

structure Reading where
  ticks : Nat
  radius : Nat
  deriving Repr, BEq

-- Using splitOn explicitly states the lexical boundary of this proof.
def parts (raw : String) : Option (List Char × List Char) :=
  match raw.splitOn "." with
  | [a] => some (a.toList, [])
  | [a,b] => if b.isEmpty then none else some (a.toList, b.toList)
  | _ => none

def valid (a b : List Char) : Bool :=
  !a.isEmpty && a.length <= 12 && b.length <= 6 &&
    (a ++ b).all (fun c => 48 <= c.toNat && c.toNat <= 57)

def encode (a b : List Char) : Reading :=
  let unit := 10^(6-b.length)
  ⟨digits (a ++ b) 0 * unit, halfWidth unit⟩

def parseDecimal (raw : String) : Option Reading :=
  match parts raw with
  | some (a,b) => if valid a b then some (encode a b) else none
  | none => none

def parseProbability (raw : String) : Option Reading :=
  (parseDecimal raw).filter fun x => decide (x.ticks ≤ scale)

def Represents (raw : String) (x : Reading) : Prop :=
  ∃ a b, parts raw = some (a,b) ∧ valid a b = true ∧
    x.ticks * 10^b.length = positional (a ++ b) * scale ∧
    10^(6-b.length) ≤ 2*x.radius ∧ 2*x.radius ≤ 10^(6-b.length) + 1

theorem parseDecimalSound {raw : String} {x : Reading}
    (ok : parseDecimal raw = some x) : Represents raw x := by
  unfold parseDecimal at ok
  cases hp : parts raw with
  | none => simp [hp] at ok
  | some ab =>
    obtain ⟨a,b⟩ := ab
    rw [hp] at ok
    by_cases hv : valid a b = true
    · simp [hv] at ok
      subst x
      have hb : b.length ≤ 6 := by
        simp [valid] at hv
        exact hv.1.2
      refine ⟨a, b, hp, hv, ?_, halfWidthSound _⟩
      simp only [encode, digitsSound, Nat.zero_mul, Nat.zero_add]
      rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hb]
      rfl
    · simp [hv] at ok

theorem parseProbabilitySound {raw : String} {x : Reading}
    (ok : parseProbability raw = some x) : Represents raw x ∧ x.ticks ≤ scale := by
  unfold parseProbability at ok
  cases hp : parseDecimal raw with
  | none => simp [hp, Option.filter] at ok
  | some y =>
    by_cases hy : y.ticks ≤ scale
    · simp [hp, Option.filter, hy] at ok
      subst x
      exact ⟨parseDecimalSound hp, hy⟩
    · simp [hp, Option.filter, hy] at ok

theorem decimalAccepted (raw : String) :
    (parseDecimal raw).isSome = true ↔ ∃ a b, parts raw = some (a,b) ∧ valid a b = true := by
  cases hp : parts raw with
  | none => simp [parseDecimal, hp]
  | some ab =>
    obtain ⟨a,b⟩ := ab
    cases hv : valid a b <;> simp [parseDecimal, hp, hv]
    exact ⟨a, b, ⟨rfl, rfl⟩, hv⟩

theorem probabilityAccepted (raw : String) :
    (parseProbability raw).isSome = true ↔
    ∃ x, parseDecimal raw = some x ∧ x.ticks ≤ scale := by
  cases hp : parseDecimal raw with
  | none => simp [parseProbability, hp, Option.filter]
  | some x =>
    by_cases hx : x.ticks ≤ scale <;> simp [parseProbability, hp, Option.filter, hx]

end Printed

def tally (xs : List (Option Bool)) : Nat × Nat × Nat :=
  ((xs.filter (fun s => decide (s = some true))).length, (xs.filter (fun s => decide (s = some false))).length,
   (xs.filter (fun s => decide (s = none))).length)

theorem tallyPartition (xs : List (Option Bool)) :
    (tally xs).1 + (tally xs).2.1 + (tally xs).2.2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold tally at *
    cases x with
    | none => simp [List.filter] at *; omega
    | some b => cases b <;> simp [List.filter] at * <;> omega

theorem notMajority {n k : Nat} (h : 2*k ≤ n) : ¬ (2*k > n) := by omega

-- NIST/SEMATECH 1.3.6.7.4, upper-tail 0.05, df 1..10, milliticks.
-- External reference data, not a theorem about the chi-square distribution.
def critical95 (df : Nat) : Option Nat :=
  [3841,5991,7815,9488,11070,12592,14067,15507,16919,18307].get? (df-1) |>.filter (fun _ => df != 0)

-- Return none if the rounded statistic and tabulated critical bands touch.
def above (w half cut : Nat) : Option Bool :=
  if w > 1000*cut + 500 + half then some true
  else if w + half + 500 < 1000*cut then some false else none

theorem belowSound {w half cut : Nat} (h : above w half cut = some false) :
    w + half + 500 < 1000*cut := by
  unfold above at h
  split at h
  · contradiction
  · split at h <;> first | assumption | contradiction

-- x/d is an arbitrary nonnegative rational in the closed rounding band.
-- No subtraction in Nat: lower bounds crossing zero remain meaningful.
def covers (center radius d x : Nat) : Prop :=
  center*d ≤ x + radius*d ∧ x ≤ center*d + radius*d

def pSide (p radius alpha : Nat) : Option Bool :=
  if p + radius ≤ alpha then some true
  else if alpha + radius < p then some false else none

-- some true = agreement, some false = conflict; none = not decided.
def waldDecision (w half cut p radius alpha : Nat) : Option Bool := do
  let hi ← above w half cut
  let sig ← pSide p radius alpha
  return hi == sig

theorem aboveSound {w half cut d x y : Nat} {b : Bool} (hd : 0 < d)
    (hx : covers w half d x) (hy : covers (1000*cut) 500 d y)
    (h : above w half cut = some b) : decide (x > y) = b := by
  unfold covers at hx hy
  unfold above at h
  split at h
  · rename_i hw
    have sep := Nat.mul_lt_mul_of_pos_right hw hd
    simp only [Nat.add_mul] at sep
    cases h
    exact decide_eq_true (by omega)
  · split at h
    · rename_i hw
      have sep := Nat.mul_lt_mul_of_pos_right hw hd
      simp only [Nat.add_mul] at sep
      cases h
      exact decide_eq_false (by omega)
    · contradiction

theorem pSideSound {p radius alpha d z : Nat} {b : Bool} (hd : 0 < d)
    (hz : covers p radius d z) (h : pSide p radius alpha = some b) :
    decide (z ≤ alpha*d) = b := by
  unfold covers at hz
  unfold pSide at h
  split at h
  · rename_i hp
    have sep := Nat.mul_le_mul_right d hp
    rw [Nat.add_mul] at sep
    cases h
    exact decide_eq_true (by omega)
  · split at h
    · rename_i hp
      have sep := Nat.mul_lt_mul_of_pos_right hp hd
      rw [Nat.add_mul] at sep
      cases h
      exact decide_eq_false (by omega)
    · contradiction

-- Compare arbitrary unrounded values, not just the central estimates.
theorem waldSound {w half cut p radius alpha d x y z : Nat} {verdict : Bool}
    (hd : 0 < d) (hx : covers w half d x) (hy : covers (1000*cut) 500 d y)
    (hz : covers p radius d z)
    (h : waldDecision w half cut p radius alpha = some verdict) :
    (decide (x > y) == decide (z ≤ alpha*d)) = verdict := by
  cases hw : above w half cut with
  | none => simp [waldDecision, hw] at h
  | some hi =>
    cases hp : pSide p radius alpha with
    | none => simp [waldDecision, hw, hp] at h
    | some sig =>
      rw [aboveSound hd hx hy hw, pSideSound hd hz hp]
      simpa [waldDecision, hw, hp] using h

namespace Printed

-- Rounding to nearest, with either tie rule. Double both sides so a
-- half-millionth can be represented exactly. Values x/d are in millionths.
def InBand (raw : String) (d x : Nat) : Prop :=
  ∃ a b, parts raw = some (a,b) ∧
    let u := 10^(6-b.length)
    let center := positional (a ++ b) * u
    2 * (center*d) ≤ 2*x + u*d ∧ 2*x ≤ 2 * (center*d) + u*d

theorem printedCovers {raw : String} {r : Reading} {d x : Nat}
    (ok : parseDecimal raw = some r) (h : InBand raw d x) :
    covers r.ticks r.radius d x := by
  obtain ⟨a,b,hp,band⟩ := h
  unfold parseDecimal at ok
  rw [hp] at ok
  by_cases hv : valid a b = true
  · simp [hv] at ok
    subst r
    dsimp only at band
    simp only [covers, encode, digitsSound, Nat.zero_mul, Nat.zero_add]
    have bound := Nat.mul_le_mul_right d (halfWidthSound (10^(6-b.length))).1
    rw [Nat.mul_assoc] at bound
    omega
  · simp [hv] at ok

theorem printedWaldSound {stat raw : String} {w p : Reading}
    {cut alpha d x y z : Nat} {v : Bool}
    (hw : parseDecimal stat = some w) (hp : parseProbability raw = some p)
    (hd : 0 < d) (hx : InBand stat d x) (hy : covers (1000*cut) 500 d y)
    (hz : InBand raw d z)
    (h : waldDecision w.ticks w.radius cut p.ticks p.radius alpha = some v) :
    (decide (x > y) == decide (z ≤ alpha*d)) = v := by
  have hraw : parseDecimal raw = some p := by
    unfold parseProbability at hp
    cases he : parseDecimal raw with
    | none => simp [he, Option.filter] at hp
    | some t =>
      by_cases ht : t.ticks ≤ scale <;> simp [he, Option.filter, ht] at hp
      rw [hp]
  exact waldSound hd (printedCovers hw hx) hy (printedCovers hraw hz) h

end Printed

-- Numerical diagnostic only. Positive lower-gamma series (DLMF 8.7.3).
-- For z <= 20, truncate after 128 updates; never used by the proof path.
def tailApprox (w df : Nat) : Option Nat := Id.run do
  if w > 40 * scale || df == 0 || df > 10 then return none
  let z := w.toUInt64.toFloat / 2000000.0
  let mut twice := if df % 2 == 0 then 0 else 1
  let mut term := (-z).exp
  if twice == 1 then term := term * 2.0 * (z / 3.141592653589793).sqrt
  for _ in [:(df-twice)/2] do
    twice := twice + 2
    term := term * (2.0*z) / twice.toUInt64.toFloat
  let mut accum := term
  for _ in [:128] do
    twice := twice + 2
    term := term * (2.0*z) / twice.toUInt64.toFloat
    accum := accum + term
  let q := max 0.0 (min 1.0 (1.0-accum))
  return some ((q*1000.0+0.5).toUInt64.toNat)

end ScienceLib.PaperStats
