/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public meta import Lean

public meta section

/-! `port_level n`: for a declaration `n` with the hypothesis `2 ≤ m` on the level `m`, add the declaration `LV1.n`: the same statement and the same proof term
with `1 ≤ m` in the place of `2 ≤ m`, where each used declaration with that hypothesis is replaced by its copy for `1 ≤ m` (`K1.*` where it exists, else `LV1.*`).
The kernel checks each new declaration as any other one; nothing is assumed. A term that needs `2 ≤ m` in arithmetic fails here and is proved by hand. -/
open Lean Meta Elab
namespace LevelPort

def isTwo (e : Expr) : Bool := e.nat? == some 2
/-- replace `2 ≤ m` by `1 ≤ m`, for a bound variable with the name `m`; `ctx` lists the names of the bound variables -/
partial def low (ctx : List Name) (e : Expr) : Expr :=
  match e with
  | .app .. =>
    if e.isAppOfArity ``LE.le 4 && (e.getArg! 0).isConstOf ``Nat && isTwo (e.getArg! 2) &&
      (match e.getArg! 3 with | .bvar i => (ctx[i]?.map (·.eraseMacroScopes)) == some `m | _ => false) then
      mkApp4 e.getAppFn (e.getArg! 0) (e.getArg! 1) (mkNatLit 1) (e.getArg! 3)
    else .app (low ctx e.appFn!) (low ctx e.appArg!)
  | .lam n t b i => .lam n (low ctx t) (low (n :: ctx) b) i
  | .forallE n t b i => .forallE n (low ctx t) (low (n :: ctx) b) i
  | .letE n t v b d => .letE n (low ctx t) (low ctx v) (low (n :: ctx) b) d
  | .mdata _ b => low ctx b
  | .proj s i b => .proj s i (low ctx b)
  | e => e
def low0 (e : Expr) : Expr := low [] e
def strip (e : Expr) : Expr := match e with
  | .app f a => .app (strip f) (strip a)
  | .lam n t b i => .lam n (strip t) (strip b) i
  | .forallE n t b i => .forallE n (strip t) (strip b) i
  | .letE n t v b d => .letE n (strip t) (strip v) (strip b) d
  | .mdata _ b => strip b
  | .proj s i b => .proj s i (strip b)
  | e => e
def has (e : Expr) : Bool := (low0 e) != (strip e)

def isLib (env : Environment) (n : Name) : Bool := match env.getModuleIdxFor? n with
  | some i => let r := (env.header.moduleNames[i.toNat]!).getRoot; r == `Library || r == `MilnorFibres
  | none => false
def newName (n : Name) : Name := `LV1 ++ (privateToUserName? n).getD n

/-- a definition whose value has the bound, directly or through other definitions of the library -/
partial def defBad (n : Name) : StateT (NameMap Bool) MetaM Bool := do
  if let some b := (← get).find? n then return b
  let env ← getEnv
  let some (.defnInfo d) := env.find? n | return false
  unless isLib env n do return false
  modify (·.insert n false)
  let mut r := has d.value || has d.type
  unless r do
    for c in d.value.getUsedConstants ++ d.type.getUsedConstants do
      if ← defBad c then r := true; break
  modify (·.insert n r)
  return r
initialize badRef : IO.Ref (NameMap Bool) ← IO.mkRef {}
def bad (n : Name) : MetaM Bool := do
  let some ci := (← getEnv).find? n | return false
  if has ci.type then return true
  let (r, s) ← (do
    if ← defBad n then return true
    for c in ci.type.getUsedConstants do
      if ← defBad c then return true
    return false : StateT (NameMap Bool) MetaM Bool).run (← badRef.get)
  badRef.set s
  return r

/-- prove `ty` by linear arithmetic in the present context -/
def arith (ty : Expr) : MetaM (Option Expr) := do
  let s ← saveState
  try
    let g ← mkFreshExprSyntheticOpaqueMVar ty
    let (l, _) ← Term.TermElabM.run <| Tactic.run g.mvarId! do
      Tactic.evalTactic (← `(tactic| (intros; first | assumption | omega | (exfalso; omega))))
    if l.isEmpty then return some (← instantiateMVars g)
    s.restore; return none
  catch _ => s.restore; return none

def isLow (t : Expr) : Bool := t.isAppOfArity ``LE.le 4 && (t.getArg! 0).isConstOf ``Nat && (t.getArg! 2).nat? == some 1
/-- repair a proof term: where `1 ≤ m` stands in a place for `2 ≤ m`, the smallest enclosing subterm with an arithmetic statement is proved again -/
partial def fix (e : Expr) : MetaM (Expr × Bool) := do
  let up (e' : Expr) (b : Bool) : MetaM (Expr × Bool) := do
    unless b do return (e', false)
    let t ← instantiateMVars (← inferType e)
    unless ← isProp t do return (e', true)
    match ← arith t with
    | some p => return (p, false)
    | none => return (e', true)
  match e with
  | .lam .. => lambdaBoundedTelescope e 1 fun xs b => do
      let (b', f) ← fix b
      return (← mkLambdaFVars xs b', f)
  | .letE n t v b nd => do
     let (v', f1) ← fix v
     withLetDecl n t v fun x => do
      let (b', f2) ← fix (b.instantiate1 x)
      return (.letE n t v' (b'.abstract #[x]) nd, f1 || f2)
  | .app .. =>
      let f := e.getAppFn; let as := e.getAppArgs
      let (f', bf) ← if f.isConst || f.isFVar then pure (f, false) else fix f
      let mut b := bf
      let mut as' := #[]
      let mut ft ← inferType f
      let mut j := 0
      for i in [0:as.size] do
        let a := as[i]!
        unless ft.isForall do ft ← whnf (ft.instantiateRevRange j i as); j := i
        let (a', ba) ← if a.isConst || a.isFVar || a.isSort then pure (a, false) else fix a
        b := b || ba
        if ft.isForall then
          let ex := ft.bindingDomain!.instantiateRevRange j i as
          if a.isFVar || a.isProj || a.isApp then
            if ex.isAppOfArity ``LE.le 4 && (ex.getArg! 2).nat? == some 2 then
              let at' ← instantiateMVars (← inferType a)
              if isLow at' then
                match ← arith ex with
                | some p => as' := as'.push p; ft := ft.bindingBody!; continue
                | none => b := true
          ft := ft.bindingBody!
        as' := as'.push a'
      up (mkAppN f' as') b
  | .mdata _ e => fix e
  | .proj s i x => let (x', b) ← fix x; up (.proj s i x') b
  | e => return (e, false)

/-- returns the image of `n` -/
partial def port (diag : Bool) (n : Name) : StateT (NameMap Name × Array Name) MetaM Name := do
  if let some k := (← get).1.find? n then return k
  let env ← getEnv
  unless isLib env n && (← bad n) do return n
  let set' (k : Name) := modify fun s => (s.1.insert n k, s.2)
  let some ci := env.find? n | return n
  let mapE (e : Expr) : StateT (NameMap Name × Array Name) MetaM Expr := do
    let mut r : NameMap Name := {}
    for c in e.getUsedConstants do
      let k ← port diag c
      if k != c then r := r.insert c k
    return (low0 e).replace fun x => match x with | .const c us => (r.find? c).map (Expr.const · us) | _ => none
  let ty ← mapE ci.type
  for k in [`K1 ++ n, newName n] do
    if let some ck := (← getEnv).find? k then
      let okv ← match ck, ci with
        | .defnInfo c, .defnInfo d => if ← isProp (← inferType d.value) then pure true else do
            let v ← mapE d.value; withNewMCtxDepth <| isDefEq c.value v
        | _, _ => pure true
      if okv && (← (withNewMCtxDepth <| isDefEq ck.type ty)) then set' k; return k
      else if diag then IO.println s!"TYPE-DIFF {k}"
  let nn := if (← getEnv).contains (newName n) then newName n ++ `alt else newName n
  let val ← match ci.value? (allowOpaque := true) with | some v => mapE v | none => throwError "no value {n}"
  let d : Declaration := match ci with
    | .defnInfo d => .defnDecl { d with name := nn, type := ty, value := val, all := [nn] }
    | _ => .thmDecl { name := nn, levelParams := ci.levelParams, type := ty, value := val, all := [nn] }
  let e0 ← getEnv
  let add (v : Expr) : MetaM Unit := do
    let d := match d with
      | .defnDecl d => .defnDecl { d with value := v }
      | .thmDecl d => .thmDecl { d with value := v }
      | d => d
    withOptions (Elab.async.set · false) (addDecl d (forceExpose := true))
    if ci matches .defnInfo _ then
      if (← getReducibilityStatus n) == .reducible then setReducibilityStatus nn .reducible
  try add val
  catch ex =>
    setEnv e0
    let r ← (if ci matches .defnInfo _ then pure none else arith ty : MetaM (Option Expr))
    try
      match r with
      | some p => add p
      | none =>
        let (v, _) ← fix val
        add v
      IO.println s!"REPAIRED {n}"
    catch ex =>
      setEnv e0
      IO.println s!"FAIL {n}: {((← ex.toMessageData.toString).take 1500)}"
      throw ex
  set' nn; return nn

elab "port_level" ns:ident* : command => Command.liftTermElabM do
  let mut st := ({}, #[])
  for i in ns do
    let n := i.getId
    let (k, s) ← (port false n).run st
    st := s
    IO.println s!"DONE {n} -> {k}"
  IO.println s!"TOTAL ported {st.1.size}"
/-- port the declarations that `n` uses, but not `n` -/
elab "port_deps" ns:ident* : command => Command.liftTermElabM do
  let mut st := ({}, #[])
  for i in ns do
    let some n := (← getEnv).constants.fold (init := none) (fun r c _ => if (privateToUserName? c).getD c == i.getId then some c else r) | throwError "no {i}"
    let some ci := (← getEnv).find? n | throwError "no {n}"
    for c in ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
      -- side lemmas of `n` itself are proved again with `n`
      unless c.isInternalDetail && !(isPrivateName c) || (c.isInternalDetail && (n.isPrefixOf c)) do
        let e0 ← getEnv
        try
          let (_, s) ← (port false c).run st
          st := s
        catch _ =>
          setEnv e0
          IO.println s!"SKIPPED {c}"
  IO.println s!"DEPS {st.1.size} failures {st.2}"
end LevelPort
