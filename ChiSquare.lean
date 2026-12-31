import Lean

namespace ScienceLib.ChiSquare

-- Nonnegative fractions. Keep denominators rather than normalizing; no
-- division, float, native_decide, imported probability constants or tables.
structure Q where
  n : Nat
  d : Nat
  pos : 0 < d

def whole (a : Nat) : Q := ⟨a,1,by decide⟩
def le (a b : Q) := a.n*b.d ≤ b.n*a.d
local infix:50 " ≼ " => le

def mul (a b : Q) : Q := ⟨a.n*b.n, a.d*b.d, Nat.mul_pos a.pos b.pos⟩
def inc (a : Q) : Q := ⟨a.d+a.n,a.d,a.pos⟩

theorem reflQ (a : Q) : a ≼ a := Nat.le_refl _

theorem transQ {a b c : Q} (ab : a ≼ b) (bc : b ≼ c) : a ≼ c := by
  unfold le at *
  have x := Nat.mul_le_mul_right c.d ab
  have y := Nat.mul_le_mul_right a.d bc
  rw [Nat.mul_right_comm a.n, Nat.mul_right_comm b.n] at x
  rw [Nat.mul_right_comm c.n] at y
  apply Nat.le_of_not_lt
  intro bad
  exact (Nat.not_lt_of_ge (Nat.le_trans x y)) (Nat.mul_lt_mul_of_pos_right bad b.pos)

theorem mulMono {a b c d : Q} (h : a ≼ b) (k : c ≼ d) : mul a c ≼ mul b d := by
  unfold le at *
  simp only [mul]
  rw [Nat.mul_mul_mul_comm a.n, Nat.mul_mul_mul_comm b.n]
  exact Nat.mul_le_mul h k

theorem incMono {a b : Q} (h : a ≼ b) : inc a ≼ inc b := by
  simp only [le, inc, Nat.add_mul, Nat.mul_comm b.d a.d]
  exact Nat.add_le_add_left h _

-- Horner form of 1 + r(k) + r(k)r(k+1) + ... . Terminal 1 gives a
-- partial sum; terminal 2 majorizes all further terms after contraction.
def series (r : Nat → Q) (k : Nat) (last : Q) : Nat → Q
  | 0 => last
  | n+1 => inc (mul (r k) (series r (k+1) last n))

def contracts (r : Nat → Q) (k : Nat) := ∀ j, k ≤ j → (r j).n * 2 ≤ (r j).d

private theorem shortTail (r : Nat → Q) (k n : Nat) (h : contracts r k) :
    whole 1 ≼ series r k (whole 1) n ∧ series r k (whole 1) n ≼ whole 2 := by
  induction n generalizing k with
  | zero => exact ⟨reflQ _, by simp [series, le, whole]⟩
  | succ n ih =>
    have step := (ih (k+1) (fun j hj => h j (by omega))).2
    rw [series]
    refine ⟨?_, transQ (incMono (mulMono (reflQ _) step)) ?_⟩
    · simp [le, inc, whole]; omega
    · have := h k (Nat.le_refl _)
      simp only [le, inc, whole, mul, Nat.mul_one]
      omega

theorem seriesBracket (lo r hi : Nat → Q) (k n m : Nat)
    (lower : ∀ j, lo j ≼ r j) (upper : ∀ j, r j ≼ hi j)
    (small : contracts r (k+n)) :
    series lo k (whole 1) n ≼ series r k (whole 1) (n+m) ∧
    series r k (whole 1) (n+m) ≼ series hi k (whole 2) n := by
  induction n generalizing k with
  | zero => simpa [series] using shortTail r k m (by simpa using small)
  | succ n ih =>
    have step := ih (k+1) (by rw [show k+1+n = k+(n+1) by omega]; exact small)
    rw [Nat.succ_add, series, series, series]
    exact ⟨incMono (mulMono (lower k) step.1), incMono (mulMono (upper k) step.2)⟩

-- x is in millionths of the Wald statistic. See CHISQUARE.md for
-- the power-series specification and its analytic interpretation.
def scale := 1000000
def depth := 72

def step (df : Nat) (x : Q) (j : Nat) : Q :=
  ⟨x.n, x.d * ((df + 2*j + 2) * scale),
    Nat.mul_pos x.pos (Nat.mul_pos (by omega) (by decide))⟩

-- arcsin(1/2) / (1/2); the odd-df normalization uses 3/2 times this series.
def arc (j : Nat) : Q :=
  ⟨(2*j+1)*(2*j+1), 4*(2*j+2)*(2*j+3), by
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)⟩

theorem arcSmall : contracts arc 0 := by
  intro j _
  simp only [arc]
  rw [Nat.mul_comm _ 2, ← Nat.mul_assoc]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem stepMono {x y : Q} (h : x ≼ y) (df j : Nat) : step df x j ≼ step df y j := by
  simp only [le, step, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

theorem stepSmall {x : Q} (h : x ≼ whole 40000000) (df : Nat) :
    contracts (step df x) (0+depth) := by
  intro j hj
  simp only [le, whole, Nat.mul_one] at h
  simp only [step, scale]
  unfold depth at hj
  have t : 80000000 ≤ (df + 2*j + 2) * 1000000 := by omega
  have u := Nat.mul_le_mul_left x.d t
  rw [Nat.mul_comm x.d 80000000] at u
  omega

def sq (x : Q) := mul x x

theorem sqMono {x y : Q} (h : x ≼ y) : sq x ≼ sq y := mulMono h h

def product (x : Q) : Nat → Q
  | 0 => whole 1
  | k+1 => mul x (product x k)

theorem productMono {x y : Q} (h : x ≼ y) (n : Nat) : product x n ≼ product y n := by
  induction n with
  | zero => exact reflQ _
  | succ _ ih => exact mulMono h ih

def doubleFact : Nat → Nat
  | 0 => 1
  | 1 => 1
  | k+2 => (k+2)*doubleFact k

def norm (df : Nat) (s : Q) : Q :=
  if df % 2 = 0 then whole 1 else mul ⟨3,2,by decide⟩ s

def num (df : Nat) (x a : Q) : Q := mul (product x df) (sq a)
def den (df : Nat) (e c : Q) : Q :=
  mul (mul (whole (scale^df * (doubleFact df)^2)) (sq e)) (norm df c)

def truncSum (r : Nat → Q) (n : Nat) := series r 0 (whole 1) n

def pairAt (df : Nat) (x : Q) (n : Nat) : Q × Q :=
  (num df x (truncSum (step df x) n), den df (truncSum (step 0 x) n) (truncSum arc n))

-- N/D is the squared CDF, not the survival probability itself.
structure Box where
  nl : Q
  nu : Q
  dl : Q
  du : Q

def box (l u df : Nat) : Box :=
  let lo := whole l
  let hi := whole u
  ⟨num df lo (truncSum (step df lo) depth),
   num df hi (series (step df hi) 0 (whole 2) depth),
   den df (truncSum (step 0 lo) depth) (truncSum arc depth),
   den df (series (step 0 hi) 0 (whole 2) depth) (series arc 0 (whole 2) depth)⟩

theorem boxSound {x : Q} {l u : Nat} (hl : whole l ≼ x) (hu : x ≼ whole u)
    (bound : x ≼ whole 40000000) (df m : Nat) :
    let b := box l u df
    let a := pairAt df x (depth+m)
    b.nl ≼ a.1 ∧ a.1 ≼ b.nu ∧ b.dl ≼ a.2 ∧ a.2 ≼ b.du := by
  have bracket := fun d => seriesBracket _ _ _ 0 depth m (stepMono hl d) (stepMono hu d) (stepSmall bound d)
  have piB := seriesBracket arc arc arc 0 depth m (fun _ => reflQ _) (fun _ => reflQ _)
    (fun j _ => arcSmall j (Nat.zero_le _))
  have mn : ∀ {e f c a : Q}, e ≼ f → c ≼ a → den df e c ≼ den df f a := by
    intro e f c a he hc
    apply mulMono (mulMono (reflQ _) (sqMono he))
    unfold norm
    split
    · exact reflQ _
    · exact mulMono (reflQ _) hc
  exact ⟨mulMono (productMono hl df) (sqMono (bracket df).1),
         mulMono (productMono hu df) (sqMono (bracket df).2),
         mn (bracket 0).1 piB.1, mn (bracket 0).2 piB.2⟩

-- CDF threshold corresponding to survival p in millionths, squared.
def cut (p : Nat) := sq ⟨scale-p,scale,by decide⟩

def cross (a b : Q) := decide (a.n * b.d ≤ b.n * a.d)

theorem crossSpec (a b : Q) : cross a b = true ↔ a ≼ b := by
  simp [cross, le]

def accepts (b : Box) (l u : Nat) : Bool :=
  l ≤ u && u ≤ scale && (l == 0 || cross b.nu (mul (cut l) b.dl)) &&
  cross (mul (cut u) b.du) b.nl

def verify (w h df l u : Nat) : Bool :=
  1 ≤ df && df ≤ 10 && w+h ≤ 40000000 && accepts (box (w-h) (w+h) df) l u

-- A closed interval in the series semantics. One common depth works
-- for every rational argument in the printed band and every later truncation.
-- The survival function is clipped to [0,1] (the lower endpoint 0 is trivial).
def Encloses (w h df l u : Nat) : Prop :=
  1 ≤ df ∧ df ≤ 10 ∧ l ≤ u ∧ u ≤ scale ∧
  ∃ n, ∀ (x : Q), whole (w-h) ≼ x → x ≼ whole (w+h) → ∀ m,
    let a := pairAt df x (n+m)
    (l = 0 ∨ a.1 ≼ mul (cut l) a.2) ∧ mul (cut u) a.2 ≼ a.1

theorem certifySound {w h df l u : Nat} (ok : verify w h df l u = true) :
    Encloses w h df l u := by
  simp only [verify, accepts, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq, crossSpec] at ok
  obtain ⟨⟨⟨d1,d2⟩,limit⟩,⟨⟨⟨order,cap⟩,low⟩,high⟩⟩ := ok
  refine ⟨d1,d2,order,cap,depth,?_⟩
  intro x hx hy m
  have xmax : x ≼ whole 40000000 := transQ hy (by simpa [le, whole] using limit)
  obtain ⟨nl,nu,dl,du⟩ := boxSound hx hy xmax df m
  refine ⟨?_, transQ (mulMono (reflQ _) du) (transQ high nl)⟩
  cases low with
  | inl zero => exact Or.inl zero
  | inr pos => exact Or.inr (transQ nu (transQ pos (mulMono (reflQ _) dl)))

-- Untrusted binary search. Only verify can authorize a returned bracket.
private def search (pred : Nat → Bool) : Nat := Id.run do
  let mut lo := 0
  let mut hi := scale+1
  for _ in [:21] do
    let mid := (lo+hi)/2
    if pred mid then lo := mid else hi := mid
  return lo

def enclose (w h df : Nat) : Option (Nat × Nat) :=
  if 1 ≤ df && df ≤ 10 && w+h ≤ 40000000 then
    let b := box (w-h) (w+h) df
    let lo := search (fun p => cross b.nu (mul (cut p) b.dl))
    let hi := scale - search (fun p => cross (mul (cut (scale-p)) b.du) b.nl)
    if verify w h df lo hi then some (lo,hi) else none
  else none

theorem encloseSound {w h df l u : Nat} (ok : enclose w h df = some (l,u)) :
    Encloses w h df l u := by
  unfold enclose at ok
  split at ok
  · dsimp only at ok
    split at ok
    · rename_i hcheck
      cases ok
      exact certifySound hcheck
    · contradiction
  · contradiction

-- Each finite denominator is strictly positive. No implicit division by zero.
private theorem truncPos (r : Nat → Q) (n : Nat) : 0 < (truncSum r n).n := by
  cases n with
  | zero => exact Nat.zero_lt_one
  | succ n =>
    unfold truncSum
    rw [series]
    exact Nat.lt_of_lt_of_le (mul (r 0) (series r 1 (whole 1) n)).pos (Nat.le_add_right _ _)

private theorem factPos : ∀ n, 0 < doubleFact n
  | 0 => Nat.zero_lt_one
  | 1 => Nat.zero_lt_one
  | n+2 => Nat.mul_pos (by omega) (factPos n)

theorem positiveDen (df : Nat) (x : Q) (n : Nat) : 0 < (pairAt df x n).2.n := by
  have he := truncPos (step 0 x) n
  have hc : 0 < (norm df (truncSum arc n)).n := by
    unfold norm
    split
    · exact Nat.zero_lt_one
    · exact Nat.mul_pos (by decide : 0 < 3) (truncPos arc n)
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide : 0 < scale))
    (Nat.pow_pos (factPos df))) (Nat.mul_pos he he)) hc

-- A rational probe t is in units of 10^-6. It belongs to the lower cut
-- if the squared CDF eventually stays below (1-t/scale)^2 by a strict
-- rational margin (witness s). No choice of a finite final truncation.
def probe (s : Q) : Q := sq ⟨scale*s.d - s.n, scale*s.d, Nat.mul_pos (by decide) s.pos⟩

def TailAbove (df : Nat) (x t : Q) : Prop :=
  ∃ s : Q, ¬ s ≼ t ∧ s ≼ whole scale ∧ ∃ k, ∀ m,
    let a := pairAt df x (k+m)
    a.1 ≼ mul (probe s) a.2

private theorem probeStrict {s : Q} {u : Nat} (hs : s ≼ whole scale) (h : ¬ s ≼ whole u) :
    ¬ cut u ≼ probe s := by
  simp only [le, whole, Nat.mul_one] at hs h
  have hh : (scale*s.d - s.n) * scale < (scale-u) * (scale*s.d) := by
    have diff : scale * s.d ≤ (scale-u) * s.d + u * s.d := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_left_comm (scale-u) scale, Nat.mul_comm _ scale]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
  unfold cut probe sq
  simp only [le, mul]
  rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm (scale*s.d-s.n)]
  exact Nat.not_le_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hh))
    (Nat.mul_lt_mul_of_pos_left hh (Nat.lt_of_le_of_lt (Nat.zero_le _) hh)))

private theorem cancelQ {a b c : Q} (pos : 0 < c.n) (h : mul a c ≼ mul b c) : a ≼ b := by
  simp only [le, mul] at h
  rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm b.n] at h
  exact Nat.le_of_not_lt (fun bad => Nat.not_lt_of_ge h
    (Nat.mul_lt_mul_of_pos_right bad (Nat.mul_pos pos c.pos)))

theorem tailCutSound {w h df l u : Nat} (ok : Encloses w h df l u)
    {x : Q} (hl : whole (w-h) ≼ x) (hu : x ≼ whole (w+h)) :
    (∀ t : Q, ¬ whole l ≼ t → TailAbove df x t) ∧ ¬ TailAbove df x (whole u) := by
  obtain ⟨_,_,lu,cap,k,b⟩ := ok
  constructor
  · intro t ht
    refine ⟨whole l, ht, by simpa [le,whole] using Nat.le_trans lu cap, k, ?_⟩
    intro m
    cases (b x hl hu m).1 with
    | inl hz => simp [le,whole,hz] at ht
    | inr hh => simpa only [probe, whole, Nat.mul_one, cut] using hh
  · rintro ⟨s,gt,hs,j,ev⟩
    have e := ev k
    rw [Nat.add_comm j k] at e
    exact probeStrict hs gt (cancelQ (positiveDen df x (k+j))
      (transQ (b x hl hu j).2 e))

-- Include the interpretation of the interval in the exported proposition.
def Certified (w h df l u : Nat) : Prop :=
  Encloses w h df l u ∧ ∀ x : Q, whole (w-h) ≼ x → x ≼ whole (w+h) →
    (∀ t : Q, ¬ whole l ≼ t → TailAbove df x t) ∧ ¬ TailAbove df x (whole u)

theorem certified {w h df l u : Nat} (ok : verify w h df l u = true) :
    Certified w h df l u :=
  ⟨certifySound ok, fun _ hl hu => tailCutSound (certifySound ok) hl hu⟩

-- A decision concerns the whole band, never just its midpoint.
def sideP (l u a : Nat) : Option Bool :=
  if u ≤ a then some true else if l > a then some false else none

theorem sideSound {w h df l u alpha : Nat} {v : Bool}
    (proof : Certified w h df l u) (side : sideP l u alpha = some v)
    {x : Q} (hl : whole (w-h) ≼ x) (hu : x ≼ whole (w+h)) :
    TailAbove df x (whole alpha) ↔ v = false := by
  obtain ⟨low, high⟩ := proof.2 x hl hu
  unfold sideP at side
  split at side
  · rename_i hle
    cases side
    constructor
    · rintro ⟨s,gt,b,ev⟩
      exact False.elim (high ⟨s,fun hs => gt (transQ hs (by simpa [le,whole] using hle)),b,ev⟩)
    · intro impossible; contradiction
  · split at side
    · rename_i hlt
      cases side
      exact ⟨fun _ => rfl, fun _ => low _ (by simp [le,whole]; omega)⟩
    · contradiction

end ScienceLib.ChiSquare
