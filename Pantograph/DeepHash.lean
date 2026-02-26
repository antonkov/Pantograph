import Lean

namespace Pantograph

open Lean Meta

/-- Recursively collects binder names to ensure names like (a : ℕ) vs (b : ℕ) result in different hashes -/
def hashBinderDetails (e : Expr) : UInt64 :=
  match e with
  | .forallE n d b bi => mixHash (hash n) (mixHash (hash bi) (mixHash (hashBinderDetails d) (hashBinderDetails b)))
  | .lam n d b bi     => mixHash (hash n) (mixHash (hash bi) (mixHash (hashBinderDetails d) (hashBinderDetails b)))
  | .letE n t v b _  => mixHash (hash n) (mixHash (hashBinderDetails t) (mixHash (hashBinderDetails v) (hashBinderDetails b)))
  | .app f a         => mixHash (hashBinderDetails f) (hashBinderDetails a)
  | .mdata _ e       => hashBinderDetails e
  | .proj n i e      => mixHash (hash n) (mixHash (hash i) (hashBinderDetails e))
  | .bvar _
  | .fvar _
  | .mvar _
  | .sort _
  | .const _ _
  | .lit _           => 0

partial def getDeepHash (e : Expr) : StateRefT NameSet MetaM UInt64 := do
  -- 1. Start with the hash of the expression structure itself
  let mut h := e.hash
  h := mixHash h (hashBinderDetails e)
  let env ← getEnv

  -- 2. Iterate over all constants used in this expression
  for constName in e.getUsedConstants do
    if (← get).contains constName then continue
    modify (·.insert constName)

    -- Only recurse into constants defined in the CURRENT module (this file).
    -- `getModuleIdxFor?` returns `none` for local definitions.
    -- If we don't do this, we will hash the entire Prelude/Std lib.
    if env.getModuleIdxFor? constName |>.isNone then
      if let some info := env.find? constName then
        -- Standard value hashing
        if let some value := info.value? then
          h := mixHash h (← getDeepHash value)

        else if let .inductInfo val := info then
          -- Loop through all types in the mutual block
          for typeName in val.all do
            h := mixHash h (hash typeName)
            if let some typeInfo := env.find? typeName then
              h := mixHash h (← getDeepHash typeInfo.type)

              -- Make sure to recognize structures with distinct field names as distinct
              if isStructure env typeName then
                let fieldNames := getStructureFields env typeName
                for fieldName in fieldNames do
                  h := mixHash h (hash fieldName)

              -- Hash all constructors as before
              if let .inductInfo typeVal := typeInfo then
                for ctor in typeVal.ctors do
                  h := mixHash h (hash ctor)
                  if let some ctorInfo := env.find? ctor then
                    h := mixHash h (← getDeepHash ctorInfo.type)
  return h

/-- Compute deep hash for a goal: revert all, infer type, run getDeepHash -/
def computeGoalHash (goal : MVarId) : MetaM UInt64 := do
  let saved ← Meta.saveState
  let g ← goal.revertAll
  let t ← inferType (.mvar g)
  let t ← instantiateMVars t
  let (h, _) ← (getDeepHash t).run {}
  saved.restore
  return h

end Pantograph
