import Lean
import Lean.Util.FoldConsts

namespace Bloom.OnceGeo.Compiler
open Lean

abbrev Dict := Std.HashMap Name Name

def leaves : Dict := .ofList [
  (`Bloom.Compact.Emit.register,`Bloom.OnceGeo.swap),
  (`Bloom.Angular.ready,`Bloom.OnceGeo.ready),
  (`Bloom.Plan.EmitPlane.Instrument.feeX,`Bloom.OnceGeo.wx),
  (`Bloom.Plan.EmitPlane.Instrument.feeY,`Bloom.OnceGeo.wy),
  (`Bloom.Plan.EmitPlane.Instrument.x_time,`Bloom.OnceGeo.x_time),
  (`Bloom.Plan.EmitPlane.Instrument.y_time,`Bloom.OnceGeo.y_time)]

def fresh (n : Name) := `Retargeted ++ n

def localName (n : Name) :=
  (`Bloom).isPrefixOf n || (`_private.Blooming).isPrefixOf n ||
  (`_private.Bloom).isPrefixOf n || (`Blooming).isPrefixOf n

structure State where
  visited : NameSet := .ofList [`Bloom.Angular.rules,`Bloom.Compact.Emit.graph]
  names : Dict := leaves
  count : Nat := 0

partial def substitute (scope : Name) (map : Dict) (e : Expr) : Expr := e.replace fun a =>
  match a with
  | .const c lvls => (map[c]?).map fun d => .const d lvls
  | .proj n i v => (map[n]?).map fun d => .proj d i (substitute scope map v)
  | .app _ arg =>
    let fn := a.getAppFn
    if fn.isConstOf `Bloom.Compact.test && arg.isApp && arg.getAppFn.isConstOf `Bloom.Compact.Emit.Fixed.b then
      some (mkApp (mkConst `Bloom.OnceGeo.swap) (substitute scope map arg.appArg!))
    else if arg.isApp && (arg.getAppFn.isConstOf `Bloom.Compact.Emit.graph ||
                     arg.getAppFn.isConstOf `Bloom.Angular.rules) then
      let v := substitute scope map arg.appArg!
      if fn.isConstOf `Bloom.Logic.Graph.bounds then some (mkApp (mkConst `Bloom.OnceGeo.bounds) v)
      else if fn.isConstOf `Bloom.Route.witnesses then some (mkApp (mkConst `Bloom.OnceGeo.witnesses) v)
      else if fn.isConstOf `Bloom.Logic.Graph.positive || fn.isConstOf `Bloom.Logic.Graph.bounded then
        some (mkApp (substitute scope (map.erase `Bloom.Compact.Emit.register) a.appFn!) (substitute scope map arg))
      else none
    else if scope == `Bloom.Angular.Sense.prices && arg.isApp &&
        (fn.isConstOf `Bloom.Compact.first || fn.isConstOf `Bloom.Compact.second) then
      some (mkApp (mkConst (if fn.isConstOf `Bloom.Compact.first then
        `Bloom.OnceGeo.ix else `Bloom.OnceGeo.iy)) arg.appArg!)
    else none
  | _ => none

abbrev Pass := StateRefT State CoreM

def push (n : Name) (d : Declaration) : Pass Unit := do
  try
    addDecl d
    modify fun s => { s with count := s.count + 1 }
  catch err =>
    throwError "In the proof of {n} (after {(← get).count} declarations)\n{err.toMessageData}"

partial def visit (env : Environment) (n : Name) : Pass Unit := do
  if !localName n || (← get).visited.contains n || (← get).names.contains n then return
  modify fun s => { s with visited := s.visited.insert n }
  let some ci := env.find? n | throwError "No declaration {n}"
  let mut deps := ci.getUsedConstantsAsSet
  match ci with
  | .ctorInfo x => visit env x.induct; return
  | .recInfo x =>
    for d in x.all do visit env d
    return
  | .inductInfo x =>
    for c in x.ctors do
      let some cd := env.find? c | throwError "No constructor {c}"
      deps := deps ++ cd.type.getUsedConstantsAsSet
  | _ => pure ()
  for d in deps do visit env d
  let names := (← get).names
  unless (deps.toList.any fun d => names.contains d) ||
    deps.contains `Bloom.Angular.rules ||
    (deps.contains `Bloom.Compact.test && deps.contains `Bloom.Compact.Emit.Fixed.b) do return
  let f := fresh n
  modify fun s => { s with names := s.names.insert n f }
  let p := substitute n names
  match ci with
  | .defnInfo x =>
    push n (.defnDecl {x with name := f,type := p x.type,value := p x.value,all := [f]})
  | .thmInfo x =>
    push n (.thmDecl {x with name := f,type := p x.type,value := p x.value,all := [f]})
  | .opaqueInfo x =>
    push n (.opaqueDecl {x with name := f,type := p x.type,value := p x.value,all := [f]})
  | .inductInfo x =>
    unless x.all == [n] do throwError "Mutual inductive {n}"
    let recName := n ++ `rec
    modify fun s => { s with names := s.names.insert recName (fresh recName) }
    let q := substitute n (← get).names
    let cs ← x.ctors.mapM fun c => do
      let some cd := env.find? c | throwError "No constructor {c}"
      modify fun s => { s with names := s.names.insert c (fresh c) }
      pure ({name := fresh c, type := q cd.type} : Constructor)
    push n (.inductDecl x.levelParams x.numParams [{name := f, type := p x.type, ctors := cs}] false)
  | _ => throwError "Unsupported {n}"

def check (n : Name) : CoreM Unit := do
  let (_,s) ← (visit (← getEnv) n).run {}
  logInfo m!"Generated {s.count} declarations for {n}."

end Bloom.OnceGeo.Compiler
