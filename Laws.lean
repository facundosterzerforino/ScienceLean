import Lean
namespace ScienceLib.Laws

abbrev Value := Lean.Rat × String

def evaluate (rule : String) (args : List Value) : Except String Value := do
  match rule, args with
  | "force", [(m,"kg"),(a,"m/s²")] =>
    if m <= 0 then throw "mass must be positive"
    return (m*a,"N")
  | "gravity", [(mu,"m³/s²"),(r,"m")] =>
    if mu <= 0 || r <= 0 then throw "positive gravitational parameter and radius required"
    return (mu/(r*r),"m/s²")
  | "ohm", [(i,"A"),(r,"Ω")] =>
    if r < 0 then throw "negative resistance"
    return (i*r,"V")
  | "electric", [(v,"V"),(i,"A")] => return (v*i,"W")
  | "joule", [(i,"A"),(r,"Ω")] =>
    if r < 0 then throw "negative resistance"
    return (i*i*r,"W")
  | "wave", [(l,"m"),(f,"Hz")] =>
    if l <= 0 || f <= 0 then throw "positive wavelength and frequency required"
    return (l*f,"m/s")
  | "medium", [(n,"1")] =>
    if n <= 0 then throw "positive refractive index required"
    return (299792458/n,"m/s")
  | "carnot", [(h,"K"),(c,"K")] =>
    if c <= 0 || h <= c then throw "expected hot > cold > 0 kelvin"
    return (1-c/h,"1")
  | "entropy", [(q,"J"),(t,"K")] =>
    if t <= 0 then throw "positive absolute temperature required"
    return (q/t,"J/K")
  | "bayes", [(p,"1"),(a,"1"),(b,"1")] =>
    unless [p,a,b].all (fun x => 0 <= x && x <= 1) do throw "invalid probability"
    let evidence := p*a + (1-p)*b
    if evidence == 0 then throw "zero probability evidence"
    return (p*a/evidence,"1")
  | _, _ => throw s!"unknown law or invalid argument units: {rule}"

-- Incompatibility is about a shared exact target, never an observation alone.
theorem inconsistent {α : Type} {a b : α} (h : a ≠ b) :
    ¬ ∃ trueValue, trueValue = a ∧ trueValue = b := by
  intro ⟨_, ha, hb⟩
  exact h (ha.symm.trans hb)

-- Integer-scaled models. Premises are explicit; no rounding or natural division.
theorem inverseSquare (r g g₂ mu : Nat) (hr : 0 < r)
    (near : g * (r*r) = mu) (far : g₂ * (4*(r*r)) = mu) : g = g₂*4 := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hr hr)
  rw [Nat.mul_assoc g₂, near, far]

theorem resistivePower (v i r : Nat) (ohmic : v = i*r) : v*i = i*i*r := by
  rw [ohmic, Nat.mul_assoc, Nat.mul_comm r, Nat.mul_assoc]

-- Heat q leaves the hot reservoir and enters the cold reservoir.
theorem entropyBound (hot cold q lost gained : Nat) (hc : 0 < cold) (order : cold ≤ hot)
    (a : lost*hot = q) (b : gained*cold = q) : lost ≤ gained := by
  apply Nat.le_of_mul_le_mul_left _ hc
  rw [Nat.mul_comm cold lost, Nat.mul_comm cold gained, b, ← a]
  exact Nat.mul_le_mul_left lost order

theorem speedDeterminesFrequency (l f₁ f₂ v : Nat) (hl : 0 < l)
    (a : l*f₁ = v) (b : l*f₂ = v) : f₁ = f₂ :=
  Nat.eq_of_mul_eq_mul_left hl (a.trans b.symm)

-- The posterior numerator cannot exceed the total evidence weight.
theorem posteriorBound (yes no like alt : Nat) :
    yes*like ≤ yes*like + no*alt := Nat.le_add_right _ _

-- Search by quantity role, never by dimension alone.
structure Rule where
  name : String
  target : String
  needs : List String
  premise : String

def catalog : List Rule := [
  ⟨"force","force",["mass","acceleration"],"constant mass on one axis"⟩,
  ⟨"gravity","acceleration",["mu","radius"],"point source radial magnitude"⟩,
  ⟨"ohm","voltage",["current","resistance"],"ideal resistor"⟩,
  ⟨"electric","power",["voltage","current"],"DC passive sign"⟩,
  ⟨"joule","power",["current","resistance"],"ideal resistor"⟩,
  ⟨"wave","phaseSpeed",["wavelength","frequency"],"same wave"⟩,
  ⟨"medium","phaseSpeed",["index"],"phase index at wave frequency"⟩,
  ⟨"carnot","idealEfficiency",["hot","cold"],"reversible two-reservoir engine"⟩,
  ⟨"entropy","entropyChange",["heat","temperature"],"reversible isothermal transfer"⟩,
  ⟨"bayes","posterior",["prior","likelihood","alternative"],"complementary hypotheses"⟩]

def roles : List (String × String) := [
  ("mass","kg"),("acceleration","m/s²"),("force","N"),("mu","m³/s²"),("radius","m"),
  ("voltage","V"),("current","A"),("resistance","Ω"),("power","W"),
  ("wavelength","m"),("frequency","Hz"),("index","1"),("phaseSpeed","m/s"),
  ("hot","K"),("cold","K"),("idealEfficiency","1"),("temperature","K"),("heat","J"),
  ("entropyChange","J/K"),("prior","1"),("likelihood","1"),("alternative","1"),("posterior","1")]

structure Prediction where
  value : Value
  path : String
  premises : List String

-- Enumerate each argument combination, including alternative derivations.
def combinations : List (List Prediction) → List (List Prediction)
  | [] => [[]]
  | xs :: rest => xs.bind fun x => (combinations rest).map (x :: ·)

def search (facts : List (String × Value)) (goal : String) : Nat → Except String (List Prediction)
  | 0 => pure <| facts.filterMap fun (k,v) => if k == goal then some ⟨v,k,[]⟩ else none
  | depth+1 => do
    let mut results : List Prediction := facts.filterMap fun (k,v) => if k == goal then some ⟨v,k,[]⟩ else none
    for rule in catalog do
      if rule.target != goal then continue
      let choices ← rule.needs.mapM fun k => search facts k depth
      for args in combinations choices do
        let v ← evaluate rule.name (args.map (·.value))
        let names := String.intercalate "," (args.map (·.path))
        results := results ++ [⟨v,s!"{rule.name}({names})",(args.bind (·.premises)) ++ [rule.premise]⟩]
    return results

-- Enumerate only the small, trusted catalog vocabulary, never raw input names.
private def subsets : List String → List (List String)
  | [] => [[]]
  | p :: ps => let rest := subsets ps; rest ++ rest.map (p :: ·)

-- Each conflict must lose a premise. Keep every inclusion-minimal alternative.
def revisions (conflicts : List (List String)) : List (List String) :=
  let hits := fun (s : List String) => conflicts.all fun edge => edge.any (s.contains ·)
  (subsets conflicts.join.eraseDups).filter fun s =>
    hits s && s.all fun x => !(hits (s.erase x))

def diagnose (goal unit : String) (center cap : Lean.Rat) (paths : List Prediction) : List String := Id.run do
  let first :: _ := paths | return [s!"{goal}: insufficient inputs"]
  let mut low := first.value.1
  let mut high := low
  let mut conflicts := []
  for p in paths do
    let x := p.value.1
    if x < low then low := x
    if high < x then high := x
    if x < center-cap || center+cap < x then conflicts := p.premises :: conflicts
    for other in paths do
      if x < other.value.1 then conflicts := (p.premises ++ other.premises) :: conflicts
  if conflicts.isEmpty then return [s!"{goal}: consistent under stated premises"]
  let below := center-cap-low
  let above := high-center-cap
  let extra := if above > below then above else below
  let mut lines := [s!"{goal}: minimum extra tolerance {if extra > 0 then extra else 0} {unit}"]
  if low < high then
    lines := lines ++ [s!"{goal}: prediction spread {high-low} {unit}; claim changes alone cannot reconcile"]
  for choice in revisions conflicts do
    let names := String.intercalate " + " choice
    let empty := paths.all fun p => p.premises.any (choice.contains ·)
    let note := if empty then " (no prediction remains)" else ""
    lines := lines ++ [s!"{goal}: reconsider {names}{note}"]
  return lines

-- Hard tolerances, in a common integer tick scale.
theorem minimumExpansion (center cap low high extra : Int) :
    max 0 (max (center-cap-low) (high-center-cap)) ≤ extra ↔
    0 ≤ extra ∧ center-(cap+extra) ≤ low ∧ high ≤ center+(cap+extra) := by
  omega

end ScienceLib.Laws
