import Lean
namespace ScienceLean

inductive UnitTag where
  | cm | seconds | cmPerSec | individuals

structure Quantity (u : UnitTag) where
  value : Nat
  deriving Repr, DecidableEq

inductive Scope where
  | assumed | unknown | rejected
  deriving Repr

inductive Verdict where
  | within | outside | unresolved | outOfScope | untested | wrongCase
  deriving BEq, Repr

structure Prediction (u : UnitTag) where
  caseId : String
  expected : Quantity u
  tolerance : Quantity u
  scope : Scope

structure Reading (u : UnitTag) where
  caseId : String
  source : String
  revision : Nat
  measured : Quantity u

def assess {u} (p : Prediction u) (obs : Option (Reading u)) : Verdict :=
  match p.scope, obs with
  | .rejected, _ => .outOfScope
  | .unknown, _ => .unresolved
  | .assumed, none => .untested
  | .assumed, some r =>
    if r.caseId != p.caseId then .wrongCase else
    let x := p.expected.value
    let y := r.measured.value
    if max x y - min x y <= p.tolerance.value then .within else .outside

def displacement (v : Quantity .cmPerSec) (t : Quantity .seconds) : Quantity .cm :=
  ⟨v.value * t.value⟩

theorem cartLaw (d : Quantity .cm) (uniform : d = displacement ⟨300⟩ ⟨4⟩) :
    d.value = 1200 := by subst d; rfl

def cart : Prediction .cm := ⟨"cartA/0-4s", displacement ⟨300⟩ ⟨4⟩, ⟨20⟩, .assumed⟩
def tracker : Reading .cm := ⟨cart.caseId, "tracker", 1, ⟨1190⟩⟩

def corrected : Reading .cm := {tracker with revision := 2, measured := ⟨900⟩}

def population (start births deaths : Nat) : Option (Quantity .individuals) :=
  if deaths <= start + births then some ⟨start + births - deaths⟩ else none

theorem growth (start births deaths : Nat) (h : births > deaths) :
    population start births deaths = some ⟨start + births - deaths⟩ ∧
    start + births - deaths > start := by
  unfold population
  split <;> simp <;> omega

def island : Prediction .individuals :=
  ⟨"island/year1", (population 100 12 5).get (by decide), ⟨0⟩, .assumed⟩
def census : Reading .individuals := ⟨island.caseId, "census", 1, ⟨107⟩⟩

end ScienceLean
