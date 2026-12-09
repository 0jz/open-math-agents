import Lean
/-!
OMA statement guard (trusted; tools/check.sh inserts this file right after a submission's imports).

`#oma_guard "<kind> <solution> <target> [args]"` checks, from the environment alone, that the submitted theorem's
type is the catalogued statement. No term is elaborated, so nothing the submission declares (instances, coercions,
section variables, shadowing names, unification hints) can take part; the comparison is the kernel's own
definitional equality. Every name is absolute (no namespace or `open` applies).

  kind      proof | disproof | value <placeholder> | reduction [<H1> <H2> ...]
  target    `@X`: the statement is the TYPE of constant X (catalogue theorems, `type_of% @X`)
            `X` : the statement is the proposition X itself (a step target)

Expected type: proof `S`, disproof `¬ S`, value `<placeholder> = OMA.answer → S`, reduction `H1 → ... → S`,
where S is the statement. The target (and a placeholder) must come from an imported module, never from the file.
-/
-- scoped: the `open` must not reach the submission that follows (its own `State`, `Position` would become ambiguous)
section
open Lean Elab Command

private def omaFind (env : Environment) (n : String) : CommandElabM ConstantInfo := do
  match env.find? n.toName with
  | some c => pure c
  | none => throwError "OMA guard: unknown constant {n}"

private def omaImported (env : Environment) (c : ConstantInfo) : CommandElabM Unit := do
  if (env.getModuleIdxFor? c.name).isNone then
    throwError "OMA guard: {c.name} is declared in this file, not the catalogue's"

private def omaPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (omaPerms xs).flatMap fun l => (List.range (l.length + 1)).map fun i => l.take i ++ x :: l.drop i

elab "#oma_guard " spec:str : command => do
  let ws := (spec.getString.splitOn " ").filter (· ≠ "")
  let env ← getEnv
  let (kind, sol, tgt, rest) ← match ws with
    | k :: s :: t :: r => pure (k, s, t, r)
    | _ => throwError "OMA guard: bad spec {spec.getString}"
  let s ← omaFind env sol
  unless s matches .thmInfo _ do throwError "OMA guard: {s.name} is not a theorem"
  -- The statement's universe parameters must map one-to-one onto the solution's; Lean names and orders the solution's
  -- parameters by first occurrence, so every renaming is tried (each check is the kernel's).
  let us := s.levelParams.map Level.param
  let Ss ← if tgt.startsWith "@" then do
      let t ← omaFind env (tgt.drop 1).toString
      omaImported env t
      unless t.levelParams.length == s.levelParams.length do
        throwError "OMA guard: {s.name} has universe parameters {s.levelParams}, the statement {t.levelParams}"
      unless t.levelParams.length ≤ 5 do throwError "OMA guard: too many universe parameters"
      pure ((omaPerms us).map fun p => t.type.instantiateLevelParams t.levelParams p)
    else do
      let t ← omaFind env tgt
      omaImported env t
      unless t.levelParams.isEmpty do throwError "OMA guard: the target {t.name} is universe polymorphic"
      pure [mkConst t.name]
  let mk (S : Expr) : CommandElabM Expr := match kind, rest with
    | "proof", [] => pure S
    | "disproof", [] => pure (mkNot S)
    | "value", [ph] => do
        let p ← omaFind env ph
        omaImported env p
        let a ← omaFind env "OMA.answer"
        unless p.levelParams.isEmpty && a.levelParams.isEmpty do
          throwError "OMA guard: universe polymorphic value"
        let lvl ← liftTermElabM <| Meta.getLevel p.type
        pure (mkForall `h .default (mkApp3 (mkConst ``Eq [lvl]) p.type (mkConst p.name) (mkConst a.name)) S)
    | "reduction", hs => do
        let mut e := S
        for h in hs.reverse do
          let c ← omaFind env h
          unless c.levelParams.isEmpty do throwError "OMA guard: universe polymorphic hypothesis {c.name}"
          e := mkForall `h .default (mkConst c.name) e
        pure e
    | _, _ => throwError "OMA guard: bad spec {spec.getString}"
  for S in Ss do
    let expected ← mk S
    match Kernel.isDefEq env {} s.type expected with
    | .ok true => logInfo m!"OMA guard: ok"; return
    | .ok false => pure ()
    | .error _ => throwError "OMA guard: the kernel could not compare {s.name} with the catalogued statement"
  throwError "OMA guard: {s.name} does not have the catalogued statement's type"

end
