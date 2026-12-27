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

end ScienceLib.Laws
