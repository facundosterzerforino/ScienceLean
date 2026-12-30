import Symbolic

namespace ScienceLean.Language.Symbolic.Guarded

abbrev F := Int × Int

-- Keep nested failures: a lost denominator must not become a valid zero.
private def checked (p : F) : Option F := if p.2 = 0 then none else some p

def binary (op : String) (a b : F) : Option F :=
  match op with
  | "*" => checked (a.1*b.1, a.2*b.2)
  | "/" => checked (a.1*b.2, a.2*b.1)
  | "+" => checked (a.1*b.2+a.2*b.1, a.2*b.2)
  | "-" => checked (a.1*b.2-a.2*b.1, a.2*b.2)
  | _ => none

def eval (xs : List F) : Recipe → Option F
  | .input i => (xs.get? i).bind checked
  | .external _ => none
  | .scale k a => (eval xs a).bind (binary "*" (k.num,k.den))
  | .binary op a b => (eval xs a).bind fun u => (eval xs b).bind (binary op u)

-- Equivalence of two defined values, not equality by totalized division.
def same (a b : Option F) : Prop :=
  match a,b with
  | some p,some q => p.2 ≠ 0 ∧ q.2 ≠ 0 ∧ p.1*q.2 = q.1*p.2
  | _,_ => False

variable {xs : List F} {x y z : Recipe} {a b c d e f : Int}

theorem cancelFactor (hx : eval xs x = some (a,b)) (hy : eval xs y = some (c,d))
    (hb : b ≠ 0) (hd : d ≠ 0) (hc : c ≠ 0) :
    same (eval xs (.binary "/" (.binary "*" x y) y)) (eval xs x) := by
  have hbd := Int.mul_ne_zero hb hd
  have hbdc := Int.mul_ne_zero hbd hc
  simp [eval, hx, hy, binary, checked, hbd, hbdc, same, hb]
  <;> simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem divideQuotient (hx : eval xs x = some (a,b)) (hy : eval xs y = some (c,d))
    (hz : eval xs z = some (e,f)) (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0)
    (hc : c ≠ 0) (he : e ≠ 0) :
    same (eval xs (.binary "/" x (.binary "/" y z)))
      (eval xs (.binary "/" (.binary "*" x z) y)) := by
  have hde := Int.mul_ne_zero hd he
  have hbf := Int.mul_ne_zero hb hf
  have hbcf := Int.mul_ne_zero hb (Int.mul_ne_zero hc hf)
  have hbfc := Int.mul_ne_zero hbf hc
  simp [eval, hx, hy, hz, binary, checked, hde, hbf, hbcf, hbfc, same]
  <;> simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem innerPole (hx : eval xs x = some (a,b)) (hy : eval xs y = some (c,d))
    (hz : eval xs z = some (0,f)) (hb : b ≠ 0) (hf : f ≠ 0) (hc : c ≠ 0) :
    eval xs (.binary "/" x (.binary "/" y z)) = none ∧
    eval xs (.binary "/" (.binary "*" x z) y) = some (0,b*f*c) := by
  have hbf := Int.mul_ne_zero hb hf
  have hbfc := Int.mul_ne_zero hbf hc
  simp [eval, hx, hy, hz, binary, checked, hbf, hbfc]

end ScienceLean.Language.Symbolic.Guarded
