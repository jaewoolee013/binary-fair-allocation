import Lean
import Lean.Replay
open Lean

/-- Read ONLY locally built modules. Rebuild the environment above Std using
    Lean's kernel and audit all safe declarations, including unused ones. -/
def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let mut env ← Lean.importModules #[{module := `Std}] {} 0
  let mut allSeen : NameSet := {}
  let mut targets : Array Name := #[]
  for file in args do
    if file.startsWith "@" then
      targets := targets.push (file.drop 1).toName
      continue
    let (data, _) ← Lean.readModuleData file
    let mut todo : Std.HashMap Name ConstantInfo := {}
    let mut skipped := 0
    for ci in data.constants do
      if allSeen.contains ci.name || env.contains ci.name then
        throw (IO.userError s!"duplicate declaration {ci.name}")
      allSeen := allSeen.insert ci.name
      if ci.isUnsafe || ci.isPartial then
        IO.println s!"skip {ci.name}, unsafe={ci.isUnsafe}, partial={ci.isPartial}"
        skipped := skipped + 1
      if let .axiomInfo ax := ci then
        throw (IO.userError s!"unexpected local axiom {ax.name}")
      todo := todo.insert ci.name ci
    IO.println s!"{file}: {todo.size} declarations, skipped {skipped}, replay {todo.size-skipped}"
    env ← Environment.replay todo env
    let mut s : CollectAxioms.State := {}
    for ci in data.constants do
      if !ci.isUnsafe && !ci.isPartial then
        if !env.contains ci.name then throw (IO.userError s!"missing {ci.name}")
        s := (((CollectAxioms.collect ci.name).run env).run s).2
    IO.println s!"Transitive axioms of all safe declarations: {s.axioms}"
    for ax in s.axioms do
      if !#[`propext,`Classical.choice,`Quot.sound].contains ax then
        throw (IO.userError s!"unexpected transitive axiom {ax}")
  if targets.isEmpty then throw (IO.userError "specify @target")
  for name in targets do
    unless allSeen.contains name do throw (IO.userError s!"not local {name}")
    let some (.thmInfo _) := env.find? name | throw (IO.userError s!"not theorem {name}")
    let (_,s) := ((CollectAxioms.collect name).run env).run {}
    IO.println s!"Replayed {name}: {s.axioms}"
  IO.println "PASS"
