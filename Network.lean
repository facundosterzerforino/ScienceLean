namespace ScienceLean.Network

structure Formula (α : Type) where
  name : String
  parents : List String
  compute : List α → Except String α

structure Graph (α : Type) where
  private mk ::
  inputs : List String
  plan : List (Formula α)
  values : List (String × α)
  steps : List String

variable {α : Type}

def lookup (g : Graph α) (key : String) : Option α := g.values.lookup key

private def evaluate (g : Graph α) (f : Formula α) : Except String (Graph α) := do
  let args ← f.parents.mapM fun k => do
    let some x := lookup g k | throw s!"missing: {k}"
    pure x
  let v ← f.compute args
  return {g with values := (f.name, v) :: g.values.filter (fun p => p.1 != f.name),
                 steps := g.steps ++ [f.name]}

def build (xs : List (String × α)) (fs : List (Formula α)) : Except String (Graph α) := do
  let inputs := xs.map Prod.fst
  let names := inputs ++ fs.map Formula.name
  if names.eraseDups.length != names.length then throw "duplicate node"
  for f in fs do
    for k in f.parents do
      unless names.contains k do throw s!"missing: {k}"
  let mut pending := fs
  let mut known := inputs
  let mut plan := []
  for _ in fs do
    let some f := pending.find? (fun r => r.parents.all known.contains)
      | throw "dependency cycle"
    plan := f :: plan
    known := f.name :: known
    pending := pending.filter (fun r => r.name != f.name)
  let ordered := plan.reverse
  ordered.foldlM evaluate (⟨inputs, ordered, xs, []⟩ : Graph α)

def revise (g : Graph α) (key : String) (value : α) : Except String (Graph α) := do
  unless g.inputs.contains key do throw s!"not an input: {key}"
  let values := (key, value) :: g.values.filter (fun p => p.1 != key)
  let mut next := {g with values, steps := []}
  for f in g.plan do
    if f.parents.any (fun k => k == key || next.steps.contains k) then
      next ← evaluate next f
  return next

end ScienceLean.Network
